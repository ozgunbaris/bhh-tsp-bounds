"""
Exact acceptance check of the two parts of the independent T3 bound (job bhh-indep-t3, command 5).

  python3 combine_t3.py <high.json> <low.json>

The JSON files are written by run_t3.py --out.  Both must describe the final grid of Section 8.7 (h = 2^-9, level step
0.00125, cells 1 to 399, d = 0.04, d_theta = 0.005, kappa and c the doubles nearest 0.54 and -0.08).  All comparisons
use exact rational arithmetic on the exact sums written by run_t3.py.  The script prints one line per comparison and
"ACCEPTANCE PASS" (exit code 0) when both rules hold, otherwise "ACCEPTANCE FAIL" (exit code 3).

Rule 1 (paper values): high >= TjHigh = 0.00140884528, low >= TjLow = 0.00004546973 and high + low >= Tj = 0.0014543150
(macros of paper/bhh_bounds.tex, lines 49 to 51).

Rule 2 (excess over production): in each part, (independent - production) / production <= MAX_EXCESS = 1e-8, where
production is the double of the job bhh-t3-c08 (cert/results/cluster_log.txt line 10, high: 0.0014088452811669492;
line 9, low: 4.5469731517664424e-05).  Rule 1 alone would report a defect that inflates the independent bound as a
confirmation.  The limit lies above
  - the loss of a running sum of the 31,976,658 production cell values rounded downward after each addition, which is
    below 31,976,658 x 2^-52 = 7.1e-9 relative (each addition loses less than one unit in the last place of its
    result, and that unit is at most 2^-52 times the final sum);
  - the excess of the independent cell values over the production cell values: 2.5e-12 (high) and 5.4e-12 (low)
    relative in the sums of 20,000 random cells of the final grid, at most 2.9e-11 relative in four whole level cells
    (logs/test_prod_cells_20000.log, logs/speed_t3.log);
and 75 times below 7.5e-7 relative (mutant T26), the smallest excess over production in the sums of those 20,000
cells among the 36 changes of the cell code in the review of 26 November 2026 that raise these sums above the unchanged
program by more than 1e-13; the weight h instead of h^2 (mutant T34) gives 512 times the production sum on the final
grid.  Three changes that the per-cell tests flag escape this rule: T44 (sample excess 2.49e-12) and T40 and T51,
whose sums lie below production.  An independent sum below the production double is not a failure; it is printed,
and rule 1 decides.
"""
import sys
import json
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_FLOOR

PAPER_DEC = {"high": "0.00140884528", "low": "0.00004546973", "sum": "0.0014543150"}
PAPER = {k: Fraction(v) for k, v in PAPER_DEC.items()}
PROD_DBL = {"high": 0.0014088452811669492, "low": 4.5469731517664424e-05}
PROD = {k: Fraction(v) for k, v in PROD_DBL.items()}
MAX_EXCESS_DEC = "1e-8"
MAX_EXCESS = Fraction(1, 10 ** 8)
GRID = {"kappa": 0.54, "c": -0.08, "kxy": 8, "zeta_step": 0.00125, "cells": [1, 399], "dstep": 0.04, "dbin": 0.005,
        "squares": 80142}


def dec(q, digits=12):
    getcontext().prec = digits
    getcontext().rounding = ROUND_FLOOR
    return str(Decimal(q.numerator) / Decimal(q.denominator))


def main():
    vals = {}
    ok = True
    for path, part in ((sys.argv[1], "high"), (sys.argv[2], "low")):
        d = json.load(open(path))
        if d["part"] != part:
            print(f"{path}: part {d['part']}, expected {part}")
            ok = False
        for key, want in GRID.items():
            if d[key] != want:
                print(f"{path}: {key} = {d[key]!r}, the final grid has {want!r}")
                ok = False
        vals[part] = Fraction(int(d["numerator"]), int(d["denominator"]))
    total = vals["high"] + vals["low"]
    for part in ("high", "low"):
        v = vals[part]
        good = v >= PAPER[part]
        ok = ok and good
        print(f"T3 {part}: independent sum {dec(v, 25)} >= paper {PAPER_DEC[part]} : {good} "
              f"(margin {dec(v - PAPER[part], 6)})", flush=True)
        excess = v - PROD[part]
        good = excess <= MAX_EXCESS * PROD[part]
        ok = ok and good
        print(f"T3 {part}: (independent - production double {PROD_DBL[part]!r}) / production = "
              f"{float(excess / PROD[part]):.4e} <= {MAX_EXCESS_DEC} : {good} "
              f"(independent - production = {dec(excess, 6)})", flush=True)
        if not good:
            print(f"T3 {part}: the independent sum exceeds the production double by more than {MAX_EXCESS_DEC} "
                  f"relative; it does not count as a confirmation until a cell-level comparison explains the excess",
                  flush=True)
    good = total >= PAPER["sum"]
    ok = ok and good
    print(f"T3 high + low: {dec(total, 25)} >= paper Tj {PAPER_DEC['sum']} : {good} (margin {dec(total - PAPER['sum'], 6)})",
          flush=True)
    print("ACCEPTANCE PASS" if ok else "ACCEPTANCE FAIL", flush=True)
    sys.exit(0 if ok else 3)


if __name__ == "__main__":
    main()
