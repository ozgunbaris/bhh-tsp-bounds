"""
Driver of the verified group term (task C2, 7 December 2026): cert/run_g4j.py with the claim rule, row shards,
cell samples and an exact rational sum of the row values.

  python3 run_g4c.py <rule> <kappa> <c> <n> <q> <s> [<r_first> <r_last> <ratio>] [options]

  rule    : m (phase-1 M, phase-1 code path; gives the phase-1 W), mfc5t (claim Mfc.5t, Option 1 of
            mft/design/DESIGN_MFT.md), mft (Option 3), mtab (M through the tables of mfc5t and mft; a test)
  n, q, s : grids as in cert/run_g4j.py (coarse squares 1/n, q x q fine squares, s x s sub-squares)
  c < 0   : size intervals r_first * ratio^t up to the first edge at or above r_last (cert/verified_g4j.r_grid_geom)
  c = 0   : closed form in the size when the three size arguments are omitted
  options : --rows a:b        rows a <= i < b only (default all rows 0 <= i < (n + 1) // 2)
            --shard t/T       rows i with i % T == t
            --sample M:R      only coarse cells with cell_hash % M == R (estimates only; the value is then a lower
                              bound of a part of W and is labelled SAMPLE)
            --nstrip N        strips of the fallback of the union-area routine (default 1000, as phase 1)
            --json FILE       also write the result as JSON (per-row doubles in hexadecimal)
            --clear-cache     delete the compiled files in numba_cache/ before the import (as run_g4j.py does)
            --expect-json F   compare the row doubles with those of the JSON file F of an earlier run with the same
                              arguments (another machine); prints EXPECT equal / EXPECT DIFFERENT, exit code 1 if
                              they differ
            --no-compile-run  skip the compile call on a grid of 4 squares
            --order natural   evaluate the rows in increasing order (default: decreasing estimated cost, rowcost.py;
                              the order changes only the wall time, not any row double)

Output: one line that starts with "W_C_lower" (rule m: the phase-1 W) with
  value_dnchain  the double of the phase-1 formula dn(dn(pi_lo/2 * dn-sum of the rows) / (n q s)^4);
  exact_lower    floor to 15 significant digits of (pi_lo / 2) * (exact rational sum of the row doubles) / (n q s)^4,
                 where pi_lo = 3.141592653589793 (the double below pi); this is the value to quote; it is at least
                 value_dnchain whenever all rows are evaluated;
  rows_hex       i:hex for every evaluated row (the inputs of the exact sum; sum_g4c.py recomputes it);
  manifest       sha256 of the source files that determine the value.
Every row double is a lower bound of the sum over its coarse cells of |Sigma C| times the cell value (prop:cells4),
so the exact sum over any set of rows, times pi_lo / (2 (n q s)^4), is a lower bound of W_rule (rows that are left
out add nothing, which prop:cells4 allows).  The threads come from NUMBA_NUM_THREADS.
"""
import os
import sys
import time
import math
import json
import hashlib
from fractions import Fraction

import g4c_env  # noqa: F401  (must precede numba)

RULES = {"m": 0, "mfc5t": 1, "mft": 2, "mtab": 3, "0": 0, "1": 1, "2": 2, "3": 3}
RULE_TAG = {0: "m", 1: "mfc5t", 2: "mft", 3: "mtab"}
PI_LO = 3.141592653589793
MANIFEST_FILES = [("mft/impl/group", "verified_g4c.py"), ("mft/impl/group", "g4c_env.py"),
                  ("mft/impl/group", "run_g4c.py"), ("cert", "verified.py"), ("cert", "verified_ext.py"),
                  ("cert", "verified_union.py")]


def stop(msg):
    print("run_g4c.py: " + msg, file=sys.stderr, flush=True)
    sys.exit(2)


COMPUTE_FILES = ("mft/impl/group/verified_g4c.py", "cert/verified.py", "cert/verified_ext.py", "cert/verified_union.py")


def manifest():
    """(digest, list of (path, sha256), digest of the four files that compute the row doubles)"""
    root = os.path.normpath(os.path.join(g4c_env.HERE, "..", "..", ".."))
    items = []
    for d, f in MANIFEST_FILES:
        path = os.path.join(root, d, f)
        items.append((d + "/" + f, hashlib.sha256(open(path, "rb").read()).hexdigest()))
    dig = hashlib.sha256("\n".join(p + " " + h for p, h in items).encode()).hexdigest()
    cdig = hashlib.sha256("\n".join(p + " " + h for p, h in items if p in COMPUTE_FILES).encode()).hexdigest()
    return dig, items, cdig


def floor_decimal(x, digits=15):
    """the largest decimal with the given number of significant digits that is <= the positive rational x"""
    if x <= 0:
        return "0"
    e = math.floor(math.log10(float(x)))
    while Fraction(10) ** e > x:
        e -= 1
    while Fraction(10) ** (e + 1) <= x:
        e += 1
    scale = digits - 1 - e
    if scale >= 0:
        k = (x * 10 ** scale).numerator // (x * 10 ** scale).denominator
        txt = str(k)
        if scale > 0:
            txt = txt.rjust(scale + 1, "0")
            txt = txt[:-scale] + "." + txt[-scale:]
        return txt
    k = (x / 10 ** (-scale)).numerator // (x / 10 ** (-scale)).denominator
    return str(k * 10 ** (-scale))


def exact_value(row_values, n, q, s):
    """(pi_lo / 2) * sum of the row doubles / (n q s)^4 as a Fraction"""
    tot = Fraction(0)
    for v in row_values:
        tot += Fraction(v)
    return Fraction(PI_LO) / 2 * tot / Fraction(n * q * s) ** 4


def parse_args(argv):
    opts = {"rows": None, "shard": None, "sample": (1, 0), "nstrip": 1000, "json": None, "clear": False,
            "compile": True, "expect": None, "order": "cost"}
    pos = []
    k = 0
    while k < len(argv):
        a = argv[k]
        if a == "--rows":
            lo, hi = argv[k + 1].split(":"); opts["rows"] = (int(lo), int(hi)); k += 2
        elif a == "--shard":
            t, T = argv[k + 1].split("/"); opts["shard"] = (int(t), int(T)); k += 2
        elif a == "--sample":
            M, R = argv[k + 1].split(":"); opts["sample"] = (int(M), int(R)); k += 2
        elif a == "--nstrip":
            opts["nstrip"] = int(argv[k + 1]); k += 2
        elif a == "--json":
            opts["json"] = argv[k + 1]; k += 2
        elif a == "--order":
            opts["order"] = argv[k + 1]; k += 2
            if opts["order"] not in ("cost", "natural"):
                stop("--order must be cost or natural")
        elif a == "--expect-json":
            opts["expect"] = argv[k + 1]; k += 2
        elif a == "--clear-cache":
            opts["clear"] = True; k += 1
        elif a == "--no-compile-run":
            opts["compile"] = False; k += 1
        elif a.startswith("--"):
            stop("unknown option " + a)
        else:
            pos.append(a); k += 1
    return pos, opts


def main(argv):
    pos, opts = parse_args(argv)
    if len(pos) not in (6, 9):
        stop("usage: run_g4c.py <rule> <kappa> <c> <n> <q> <s> [<r_first> <r_last> <ratio>] [options]")
    if pos[0] not in RULES:
        stop("rule must be one of m, mfc5t, mft, mtab")
    rule = RULES[pos[0]]
    kappa = float(pos[1]); c = float(pos[2]); n = int(pos[3]); q = int(pos[4]); s = int(pos[5])
    if not (0.0 < kappa < 1.0 and c <= 0.0 and n >= 4 and q >= 1 and s >= 1 and n * q * s <= 8192 and n <= 4000):
        stop("an argument is out of range (n <= 4000 keeps the cell codes distinct)")
    if opts["clear"]:
        g4c_env.clear_cache()
    import numpy as np
    import numba
    from verified_g4c import V4_core, r_grid_geom
    numba.set_parallel_chunksize(1)
    if len(pos) == 9:
        rf = float(pos[6]); rl = float(pos[7]); ratio = float(pos[8])
        if not (0.0 < rf < rl and ratio > 1.0):
            stop("the size grid is invalid")
        re = r_grid_geom(rf, rl, ratio); rmode = 1
        rtxt = f"size_intervals={len(re)-1} (first edge {float(re[0])!r}, ratio {ratio!r}, last edge {float(re[-1]):.6f})"
        rgrid = [rf, rl, ratio]
    else:
        if c != 0.0:
            stop("c < 0 needs the three arguments of the size grid")
        re = np.array([0.0, 1.0]); rmode = 0
        rtxt = "size=closed_form"
        rgrid = None
    nh = (n + 1) // 2
    if opts["rows"] is not None and opts["shard"] is not None:
        stop("give --rows or --shard, not both")
    if opts["rows"] is not None:
        lo, hi = opts["rows"]
        if not (0 <= lo < hi <= nh):
            stop(f"rows must satisfy 0 <= a < b <= {nh}")
        rows = list(range(lo, hi)); rtag = f"{lo}:{hi}"
    elif opts["shard"] is not None:
        t, T = opts["shard"]
        if not (T >= 1 and 0 <= t < T):
            stop("shard must be t/T with 0 <= t < T")
        rows = [i for i in range(nh) if i % T == t]; rtag = f"shard {t}/{T}"
        if not rows:
            stop("the shard has no rows")
    else:
        rows = list(range(nh)); rtag = f"0:{nh}"
    smod, sres = opts["sample"]
    if not (smod >= 1 and 0 <= sres < smod):
        stop("sample must be M:R with 0 <= R < M")
    rows = sorted(rows)
    if opts["order"] == "cost":
        from rowcost import order_rows
        to = time.time()
        run_order, _ = order_rows(rows, n, q, s)
        order_txt = f"cost ({time.time() - to:.0f} s)"
    else:
        run_order = rows; order_txt = "natural"
    rows_arr = np.array(run_order, dtype=np.int64)
    dig, items, cdig = manifest()
    tc = time.time()
    if opts["compile"]:
        V4_core(kappa, c, 4, 1, 1, re[:2].copy(), rmode, opts["nstrip"], rule, np.arange(2, dtype=np.int64), 1, 0)
    tc = time.time() - tc
    t0 = time.time(); p0 = time.process_time()
    v, acc, info = V4_core(kappa, c, n, q, s, re, rmode, opts["nstrip"], rule, rows_arr, smod, sres)
    wall = time.time() - t0; cpu = time.process_time() - p0
    row_vals = [float(acc[i]) for i in rows]
    ex = exact_value(row_vals, n, q, s)
    vol = info[3] / float(n * q * s) ** 4
    label = "W_C_lower" if smod == 1 else "W_C_SAMPLE"
    rows_hex = ",".join(f"{i}:{float(acc[i]).hex()}" for i in rows)
    line = (f"{label} rule={RULE_TAG[rule]} kappa={kappa!r} c={c!r} h=1/{n} q={q} s={s} {rtxt} rows={rtag} "
            f"nrows={len(rows)} sample={smod}:{sres} nstrip={opts['nstrip']} threads={numba.get_num_threads()} "
            f"coarse_cells={int(info[0])} positive={int(info[1])} fine_cells={int(info[2])} volume={vol:.6f} "
            f"union_cases={[int(x) for x in info[4:10]]} value_dnchain={v!r} value_dnchain_hex={float(v).hex()} "
            f"exact_lower={floor_decimal(ex)} manifest={dig} compute_digest={cdig} seconds={wall:.1f} cpu_seconds={cpu:.1f} "
            f"compile_seconds={tc:.0f} order={order_txt.split()[0]} rows_hex={rows_hex}")
    print(line, flush=True)
    if opts["json"]:
        out = dict(label=label, rule=RULE_TAG[rule], kappa=kappa, c=c, n=n, q=q, s=s, rgrid=rgrid, rmode=rmode,
                   nh=nh, rows=rows, sample=[smod, sres], nstrip=opts["nstrip"], threads=numba.get_num_threads(),
                   info=[float(x) for x in info], value_dnchain_hex=float(v).hex(), exact_lower=floor_decimal(ex),
                   rows_hex={str(i): float(acc[i]).hex() for i in rows}, manifest=dig, manifest_files=items,
                   compute_digest=cdig,
                   seconds=round(wall, 1), cpu_seconds=round(cpu, 1),
                   finished_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
        with open(opts["json"], "w") as f:
            json.dump(out, f, indent=1)
    if opts["expect"]:
        ref = json.load(open(opts["expect"]))
        same_args = (ref["rule"] == RULE_TAG[rule] and ref["kappa"] == kappa and ref["c"] == c and ref["n"] == n
                     and ref["q"] == q and ref["s"] == s and ref["rgrid"] == rgrid and ref["rows"] == rows
                     and ref["sample"] == [smod, sres] and ref["nstrip"] == opts["nstrip"])
        diff = [i for i in rows if ref["rows_hex"].get(str(i)) != float(acc[i]).hex()]
        if same_args and not diff and ref["compute_digest"] == cdig:
            print(f"EXPECT equal: all {len(rows)} row doubles and the computing code equal those of {opts['expect']} "
                  f"(exact_lower {ref['exact_lower']})", flush=True)
            return 0
        print(f"EXPECT DIFFERENT: arguments equal {same_args}, code equal {ref['compute_digest'] == cdig}, rows that differ "
              f"{len(diff)} (first {diff[:10]})", flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
