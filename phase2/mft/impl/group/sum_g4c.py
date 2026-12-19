"""
Summing program of the group-term run (task C2, 7 December 2026).  It reads the "W_C_lower" lines that run_g4c.py
prints (for example the stdout file of the Nomad job) and recomputes the lower bound in exact rational arithmetic:

    W_rule >= (pi_lo / 2) * (sum over all rows i of the row double acc[i]) / (n q s)^4 ,   pi_lo = 3.141592653589793,

rounded down to 15 significant digits.  It refuses a final value (exit code 1, no FINAL line) unless
  - all lines have the same rule, kappa, c, n, q, s, size grid, nstrip and manifest (sha256 of the code),
  - no line is a sample (sample=1:0 only),
  - every row 0 <= i < (n + 1) // 2 occurs exactly once over the lines, and every row double is finite and >= 0,
  - every line's own exact_lower equals the value recomputed from its rows.
With --partial it prints a PARTIAL value over the rows present when the rows are incomplete (still a valid lower
bound, because rows that are left out add nothing), but never a FINAL line.
With --rule R it accepts only lines of that rule (m, mfc5t, mft, mtab) and ignores the others.

usage: python3 sum_g4c.py [--partial] [--rule R] [--selftest] <file> [<file> ...]
"""
import re
import sys
import math
from fractions import Fraction

PI_LO = 3.141592653589793
KEYS = ("rule", "kappa", "c", "h", "q", "s", "nstrip", "manifest", "size")


def floor_decimal(x, digits=15):
    if x <= 0:
        return "0"
    e = math.floor(math.log10(float(x)))
    while Fraction(10) ** e > x:
        e -= 1
    while Fraction(10) ** (e + 1) <= x:
        e += 1
    scale = digits - 1 - e
    if scale >= 0:
        y = x * 10 ** scale
        txt = str(y.numerator // y.denominator)
        if scale > 0:
            txt = txt.rjust(scale + 1, "0")
            txt = txt[:-scale] + "." + txt[-scale:]
        return txt
    y = x / 10 ** (-scale)
    return str((y.numerator // y.denominator) * 10 ** (-scale))


def parse_line(line):
    """dict of the fields of one W_C_lower line"""
    d = {}
    m = re.search(r"size_intervals=(\d+) \(first edge ([^,]+), ratio ([^,]+), last edge ([^)]+)\)", line)
    d["size"] = m.group(0) if m else ("closed_form" if "size=closed_form" in line else None)
    for k in ("rule", "kappa", "c", "h", "q", "s", "nstrip", "manifest", "sample", "exact_lower", "rows_hex", "nrows"):
        m = re.search(r"(?:^| )" + k + r"=(\S+)", line)
        d[k] = m.group(1) if m else None
    return d


def check_and_sum(lines, partial=False, rule=None, out=print):
    recs = []
    for ln in lines:
        if ln.startswith("W_C_SAMPLE"):
            out("refused: a sample line was given: " + ln[:80])
            return None
        if not ln.startswith("W_C_lower"):
            continue
        d = parse_line(ln)
        if rule is not None and d["rule"] != rule:
            continue
        recs.append(d)
    if not recs:
        out("refused: no W_C_lower line")
        return None
    for k in KEYS:
        vals = set(r[k] for r in recs)
        if len(vals) != 1 or None in vals:
            out(f"refused: field {k} differs between lines or is missing: {sorted(map(str, vals))}")
            return None
    if any(r["sample"] != "1:0" for r in recs):
        out("refused: a line is a sample")
        return None
    n = int(recs[0]["h"].split("/")[1]); q = int(recs[0]["q"]); s = int(recs[0]["s"])
    nh = (n + 1) // 2
    rows = {}
    for r in recs:
        own = Fraction(0)
        items = r["rows_hex"].split(",") if r["rows_hex"] else []
        if r["nrows"] is None or len(items) != int(r["nrows"]):
            out("refused: the number of rows of a line does not match its rows_hex")
            return None
        for it in items:
            i, hx = it.split(":")
            i = int(i); v = float.fromhex(hx)
            if not (math.isfinite(v) and v >= 0.0):
                out(f"refused: row {i} has the value {hx}")
                return None
            if i in rows:
                out(f"refused: row {i} occurs twice")
                return None
            if not (0 <= i < nh):
                out(f"refused: row {i} is outside 0..{nh - 1}")
                return None
            rows[i] = v
            own += Fraction(v)
        own_val = Fraction(PI_LO) / 2 * own / Fraction(n * q * s) ** 4
        if floor_decimal(own_val) != r["exact_lower"]:
            out(f"refused: a line's exact_lower {r['exact_lower']} differs from the recomputed {floor_decimal(own_val)}")
            return None
    tot = Fraction(0)
    for i in sorted(rows):
        tot += Fraction(rows[i])
    val = Fraction(PI_LO) / 2 * tot / Fraction(n * q * s) ** 4
    missing = [i for i in range(nh) if i not in rows]
    head = (f"rule={recs[0]['rule']} kappa={recs[0]['kappa']} c={recs[0]['c']} h={recs[0]['h']} q={q} s={s} "
            f"{recs[0]['size']} nstrip={recs[0]['nstrip']} manifest={recs[0]['manifest']} lines={len(recs)} "
            f"rows={len(rows)}/{nh}")
    if missing:
        if partial:
            out(f"PARTIAL lower bound (rows missing: {len(missing)}, first {missing[:10]}): {head} "
                f"value_floor15={floor_decimal(val)}")
            return ("partial", val)
        out(f"refused: {len(missing)} rows missing (first {missing[:10]}); use --partial for a partial lower bound")
        return None
    out(f"FINAL lower bound: {head} value_floor15={floor_decimal(val)} value_fraction_digest="
        f"{hash_fraction(val)}")
    return ("final", val)


def hash_fraction(x):
    import hashlib
    return hashlib.sha256(f"{x.numerator}/{x.denominator}".encode()).hexdigest()[:16]


def selftest():
    """exact arithmetic and refusal checks on synthetic lines"""
    ok = True
    def mk(rows, rule="mfc5t", man="ab", sample="1:0", n=8, bad_exact=False):
        tot = sum((Fraction(v) for _, v in rows), Fraction(0))
        ex = floor_decimal(Fraction(PI_LO) / 2 * tot / Fraction(n * 2 * 2) ** 4)
        if bad_exact:
            ex = "1"
        rh = ",".join(f"{i}:{float(v).hex()}" for i, v in rows)
        return (f"W_C_lower rule={rule} kappa=0.54 c=-0.08 h=1/{n} q=2 s=2 size_intervals=3 (first edge 0.08, ratio "
                f"1.015, last edge 0.083) rows=x nrows={len(rows)} sample={sample} nstrip=1000 manifest={man} "
                f"exact_lower={ex} rows_hex={rh}")
    sink = []
    put = sink.append
    a = mk([(0, 1.5), (1, 2.25)]); b = mk([(2, 0.125), (3, 3.0)])
    r = check_and_sum([a, b], out=put)
    want = Fraction(PI_LO) / 2 * Fraction(1.5 + 2.25 + 0.125 + 3.0) / Fraction(8 * 2 * 2) ** 4
    ok &= r is not None and r[0] == "final" and r[1] == want
    ok &= check_and_sum([a], out=put) is None                       # rows missing
    ok &= check_and_sum([a], partial=True, out=put)[0] == "partial"
    ok &= check_and_sum([a, a, b], out=put) is None                  # duplicate rows
    ok &= check_and_sum([a, mk([(2, 0.125), (3, 3.0)], man="cd")], out=put) is None
    ok &= check_and_sum([a, mk([(2, 0.125), (3, 3.0)], rule="m")], out=put) is None
    ok &= check_and_sum([a, mk([(2, 0.125), (3, 3.0)], sample="4:1")], out=put) is None
    ok &= check_and_sum([a, mk([(2, 0.125), (3, -1.0)])], out=put) is None
    ok &= check_and_sum([a, mk([(2, 0.125), (3, 3.0)], bad_exact=True)], out=put) is None
    ok &= check_and_sum([a, mk([(2, 0.125), (4, 3.0)])], out=put) is None   # row outside 0..3
    ok &= check_and_sum([a, mk([(2, 0.125), (3, 3.0)], rule="m"), b], rule="mfc5t", out=put)[0] == "final"
    print("selftest " + ("passed" if ok else "FAILED"))
    return ok


def main(argv):
    partial = False; rule = None; files = []
    k = 0
    while k < len(argv):
        if argv[k] == "--partial":
            partial = True; k += 1
        elif argv[k] == "--rule":
            rule = argv[k + 1]; k += 2
        elif argv[k] == "--selftest":
            return 0 if selftest() else 1
        else:
            files.append(argv[k]); k += 1
    lines = []
    for f in files:
        with open(f) as fh:
            lines += [ln.strip() for ln in fh if ln.startswith("W_C_lower") or ln.startswith("W_C_SAMPLE")]
    r = check_and_sum(lines, partial=partial, rule=rule)
    return 0 if (r is not None and r[0] == "final") else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
