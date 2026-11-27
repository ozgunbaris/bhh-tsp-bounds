"""
Acceptance check of a job of the independent program for W against the production log, in exact arithmetic.

usage: python3 -I -B accept_w.py <stdout of the independent job> <production log> <n> <q> <s> <r_first> <r_last>
                                 <ratio> [--archive SHA256] [--cores K] [--limit L]

The production log is the stdout of the production job bhh-g4j-c08 (or a copy of it, for example
production_log_bhh-g4j-c08_snapshot_*.txt); the line "W_lower kappa=0.54 c=-0.08 h=1/<n> q=<q> s=<s>
size_intervals=..." of the grid is used.

Every comparison of a value with production is two-sided: with W_prod the production double and W_indep the exact
decimal (rounded down) printed by the independent program, it requires |W_indep - W_prod| <= L * W_prod in exact
rational arithmetic (default L = 2e-7).  The scripts inside the job archive (regress_w.py and the --expect-prod check
of run_w.py) test only the upper side W_indep - W_prod <= L * W_prod, so their PASS lines are required here but do not
decide the acceptance.  Rules (each prints PASS or FAIL):
  R1 header: "source archive sha256 <SHA256>" (if given), "reserved cores <K>" (if given), numpy 2.3.5,
     numba 0.62.1; every command ends with "=== exit code 0"; the log ends with "failed commands: 0".
  R2 regression: "PRODUCTION REGRESSION PASS" (required) and "REGRESSION EQUAL" (expected; a difference is reported,
     it does not fail the check).  Required as well: one line of regress_w.py for each grid of its list CASES, in
     that order, with counters (coarse_cells, positive, fine_cells, volume_count, union_cases) equal to its table
     PROD, the printed production double equal to PROD, value_hex at or below value_decimal_down, and
     |W_indep - W_prod| <= L * W_prod.  CASES and PROD are read with ast.literal_eval (no import) from the file
     regress_w.py next to this script, which job_check.py shows to be equal to the member of the job archive.
  R3 the main line "W_indep ..." of the grid exists once, after the PROGRESS line of its last chunk, with the same
     size grid text as production (size_intervals, first edge, ratio, last edge).
  R4 counters: coarse_cells, positive, fine_cells, volume and union_cases equal those of the production line.
  R5 value: W_prod > 0, W_indep >= 0, the printed double of W_indep (value_hex) at or below its decimal, and
     |W_indep - W_prod| <= L * W_prod.
After R1 to R5 the script prints min(W_indep, W_prod) rounded down to ten decimals (the value the paper can state; it
is a lower bound of W when either program is correct) and then "ACCEPTANCE PASS" when R1 to R5 pass, or
"ACCEPTANCE FAIL" (exit code 3).
"""
import ast
import hashlib
import os
import re
import sys
from decimal import Decimal
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
REGRESS = os.path.join(HERE, "regress_w.py")


def field(line, name):
    m = re.search(r"(?:^| )" + re.escape(name) + r"=(\[[^\]]*\]|\S+)", line)
    return m.group(1) if m else None


def size_text(line):
    m = re.search(r"size_intervals=\d+ \(first edge [^)]*\)", line)
    return m.group(0) if m else None


def floor_dec(F, places):
    q = Fraction(10) ** places
    return Decimal(int(F * q // 1)) / Decimal(10) ** places


def regress_table(path):
    """CASES and PROD of regress_w.py, read without importing the file"""
    vals = {}
    for node in ast.parse(open(path).read()).body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id in ("CASES", "PROD")):
            vals[node.targets[0].id] = ast.literal_eval(node.value)
    return vals["CASES"], vals["PROD"]


def check_regression(text, L, path=REGRESS):
    """two-sided check of the lines printed by regress_w.py; returns (ok, note)"""
    cases, prod = regress_table(path)
    digest = hashlib.sha256(open(path, "rb").read()).hexdigest()[:16]
    lines = [l for l in text if l.startswith("kappa=") and " | production " in l]
    if len(lines) != len(cases):
        return False, f"{len(lines)} regression lines, expected {len(cases)} (table of regress_w.py {digest})"
    bad = []
    rels = []
    for t, (line, case, (ph, pinfo)) in enumerate(zip(lines, cases, prod)):
        kappa, c, n, q, s, rmode = case
        head = f"kappa={kappa!r} c={c!r} n={n} q={q} s={s} rmode={rmode} "
        try:
            if not line.startswith(head):
                raise ValueError(f"does not begin with '{head}'")
            mine = [int(field(line, x)) for x in ("coarse_cells", "positive", "fine_cells", "volume_count")]
            mine += [int(x) for x in ast.literal_eval(field(line, "union_cases"))]
            m = re.search(r" \| production (\S+) relative excess ", line)
            V = Fraction(float.fromhex(ph))
            Wd = Fraction(Decimal(field(line, "value_decimal_down")))
            Wh = Fraction(float.fromhex(field(line, "value_hex")))
        except (TypeError, ValueError, SyntaxError, ArithmeticError) as e:
            bad.append(f"line {t + 1}: cannot be read ({e})")
            continue
        if mine != pinfo:
            bad.append(f"line {t + 1}: counters {mine} against {pinfo}")
        if m is None or float(m.group(1)) != float.fromhex(ph):
            bad.append(f"line {t + 1}: printed production double differs from {ph}")
        if not Wh <= Wd:
            bad.append(f"line {t + 1}: value_hex above value_decimal_down")
        if V <= 0:
            bad.append(f"line {t + 1}: production double {ph} not positive")
            continue
        rel = (Wd - V) / V
        rels.append(rel)
        if abs(rel) > L:
            bad.append(f"line {t + 1}: (W_indep - W_prod)/W_prod = {float(rel):.3e} outside [-L, L]")
    if bad:
        return False, "; ".join(bad) + f" (table of regress_w.py {digest})"
    return True, (f"{len(lines)} lines with counters equal to PROD of regress_w.py {digest}, (W_indep - W_prod)/W_prod "
                  f"from {float(min(rels)):.3e} to {float(max(rels)):.3e}, limit L = {float(L):.0e} on both sides")


def main(argv):
    pos, opts = [], {"archive": None, "cores": None, "limit": "2e-7"}
    i = 0
    while i < len(argv):
        if argv[i] in ("--archive", "--cores", "--limit"):
            opts[argv[i][2:]] = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    if len(pos) != 8:
        print(__doc__)
        return 2
    indep_path, prod_path = pos[0], pos[1]
    n, q, s = pos[2], pos[3], pos[4]
    rf, rl, ratio = pos[5], pos[6], pos[7]
    L = Fraction(Decimal(opts["limit"]))
    text = open(indep_path).read().splitlines()
    prod = open(prod_path).read().splitlines()
    grid = f"h=1/{n} q={q} s={s} "
    results = []

    # R1
    ok = True
    notes = []
    if opts["archive"] and not any(l.strip() == "source archive sha256 " + opts["archive"] for l in text):
        ok = False
        notes.append("archive digest not found")
    if opts["cores"] and not any(("reserved cores " + opts["cores"]) in l for l in text):
        ok = False
        notes.append("reserved cores line not found")
    if not any(l.startswith("numpy 2.3.5, numba 0.62.1") for l in text):
        ok = False
        notes.append("numpy/numba versions not found")
    cmds = [l for l in text if l.startswith("=== command:")]
    exits = [l for l in text if l.startswith("=== exit code")]
    if not cmds or len(cmds) != len(exits) or not all(l.startswith("=== exit code 0 ") for l in exits):
        ok = False
        notes.append(f"{len(cmds)} commands, exit lines {exits}")
    if not (text and text[-1].rstrip().endswith("failed commands: 0")):
        ok = False
        notes.append("last line is not 'failed commands: 0'")
    results.append(("R1 header and exit codes", ok, "; ".join(notes)))

    # R2
    pass_line = any(l.startswith("PRODUCTION REGRESSION PASS") for l in text)
    eq = any(l.strip() == "REGRESSION EQUAL" for l in text)
    try:
        ok_lines, note = check_regression(text, L)
    except (OSError, KeyError, ValueError, SyntaxError) as e:
        ok_lines, note = False, f"table of {REGRESS} cannot be read ({e!r})"
    results.append(("R2 regression against production", pass_line and ok_lines,
                    ("" if pass_line else "no line 'PRODUCTION REGRESSION PASS'; ") + note + "; "
                    + ("REGRESSION EQUAL" if eq else "Mac doubles differ (explanation needed, not a failure)")))

    # R3
    mains = [k for k, l in enumerate(text) if l.startswith("W_indep kappa=") and grid in l]
    pl = [l for l in prod if l.startswith("W_lower kappa=") and grid in l and f"ratio {ratio}," in l
          and f"first edge {rf}," in l]
    ok = len(mains) == 1 and len(pl) == 1
    note = f"{len(mains)} main lines, {len(pl)} production lines"
    if ok:
        mi = mains[0]
        line = text[mi]
        prog = [l for l in text[:mi] if l.startswith("PROGRESS chunk ")]
        last = prog[-1] if prog else ""
        m = re.match(r"PROGRESS chunk (\d+)/(\d+) ", last)
        if not (m and m.group(1) == m.group(2)):
            ok = False
            note += "; the last PROGRESS line before the main line is not the last chunk"
        if size_text(line) != size_text(pl[0]):
            ok = False
            note += f"; size grid {size_text(line)} against {size_text(pl[0])}"
    results.append(("R3 main line", ok, note))
    if not ok:
        for r in results:
            print(f"{r[0]}: {'PASS' if r[1] else 'FAIL'} {r[2]}")
        print("ACCEPTANCE FAIL")
        return 3
    line = text[mains[0]]
    pline = pl[0]

    # R4
    diffs = []
    for name in ("coarse_cells", "positive", "fine_cells", "volume", "union_cases"):
        a, b = field(line, name), field(pline, name)
        if a != b:
            diffs.append(f"{name}: {a} against {b}")
    results.append(("R4 counters equal to production", not diffs, "; ".join(diffs) if diffs else
                    ", ".join(f"{x}={field(line, x)}" for x in ("coarse_cells", "positive", "fine_cells", "volume",
                                                              "union_cases"))))

    # R5 (two-sided)
    Wd = Fraction(Decimal(field(line, "value_decimal_down")))
    Wh = Fraction(float.fromhex(field(line, "value_hex")))
    V = Fraction(float.fromhex(field(pline, "value_hex")))
    rel = (Wd - V) / V if V > 0 else None
    ok = V > 0 and Wd >= 0 and Wh <= Wd and abs(rel) <= L
    reltxt = "undefined (W_prod <= 0)" if rel is None else f"{float(rel):.6e}"
    results.append(("R5 value", ok, f"W_indep (decimal) = {field(line, 'value_decimal_down')}, W_prod = "
                    f"{float(V)!r} ({field(pline, 'value_hex')}), W_indep - W_prod = {float(Wd - V):.6e}, relative "
                    f"{reltxt}, limit -{opts['limit']} to +{opts['limit']}; double of W_indep at or below its "
                    f"decimal: {Wh <= Wd}"))
    allok = all(r[1] for r in results)
    for r in results:
        print(f"{r[0]}: {'PASS' if r[1] else 'FAIL'} {r[2]}")
    mn = min(Wd, V)
    print(f"min(W_indep, W_prod) = {float(mn)!r}, rounded down to ten decimals {floor_dec(mn, 10)}")
    print("ACCEPTANCE PASS" if allok else "ACCEPTANCE FAIL")
    return 0 if allok else 3


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
