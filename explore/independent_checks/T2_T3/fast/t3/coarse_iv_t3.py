"""
Coarse interval sum of T3 with ../../cell_iv.py (mpmath interval arithmetic, 113 bits), the check proposed in
explore/independent_checks/record/RESULTS.md (open point 1, Option 1), compared with the fast program (run_t3.t3_sum)
and the production routines T3j_lower_u, T3j_low_lower_u on the same grid.

  python3 coarse_iv_t3.py part <kxy> <zeta_step> <zeta_max> <Q0:Q1> <out_part.json>
  python3 coarse_iv_t3.py combine <kxy> <zeta_step> <zeta_max> <out.json> <part1.json> [<part2.json> ...]

Grid: squares of side 2^-(kxy+1) contained in D (t3_cells.squares_inside, the squares Q0 <= q < Q1 in the first form),
level cells [i step, (i+1) step], the cell with the edge 0 not used, d = 0.04, d_theta = 0.005.  The interval cell
values (lower ends of the interval sums of cell_iv.psi3_cell) are added exactly as rationals with the weights
h^2 (zeta_l - zeta_{l-1}); the form "combine" adds the parts, multiplies by 4 pi kappa with the double nearest to pi
(below pi), checks that the parts cover every square once, and compares with the fast program and production.
"""
import os
import sys
import json
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                     # noqa: E402
from mpmath import mpf                 # noqa: E402
import run_t3 as R                     # noqa: E402
import t3_cells as TC                  # noqa: E402
from t3_core import PI_LO              # noqa: E402

KAPPA, C = 0.54, -0.08
mode = sys.argv[1]
kxy, step, zmax = int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
h = 2.0 ** -(kxy + 1)
i1 = R.level_count(step, zmax)
edges = np.array([i * step for i in range(0, i1 + 1)])
corners = TC.squares_inside(h)


def mpf_frac(x):
    man, ex = mpf(x).man_exp
    return Fraction(int(man)) * (Fraction(2) ** int(ex))


if mode == "part":
    import cell_iv as CI
    a, b = sys.argv[5].split(":")
    q0, q1 = int(a), min(int(b), len(corners))
    out = sys.argv[6]
    t0 = time.time()
    sums = {"high": Fraction(0), "low": Fraction(0)}
    n = 0
    for q in range(q0, q1):
        ix, ie = int(corners[q, 0]), int(corners[q, 1])
        cell = CI.Cell((ix + 0.5) * h, (ie + 0.5) * h, h)
        for l in range(1, i1):
            z0, z1 = float(edges[l]), float(edges[l + 1])
            w = Fraction(h) ** 2 * (Fraction(z1) - Fraction(z0))
            for part in ("high", "low"):
                sums[part] += w * mpf_frac(CI.psi3_cell(cell, z0, z1, part))
            n += 1
        print(f"square {q + 1} of {q0 + 1}..{q1}, {n} cells, {time.time() - t0:.0f} s", flush=True)
    json.dump({"kxy": kxy, "zeta_step": step, "zeta_max": zmax, "squares": [q0, q1], "cells": n,
               "seconds": round(time.time() - t0), "union_fallbacks": CI.STATS["union_fallback"],
               "choiceA": CI.STATS["choiceA"],
               "high": [str(sums["high"].numerator), str(sums["high"].denominator)],
               "low": [str(sums["low"].numerator), str(sums["low"].denominator)]}, open(out, "w"))
    print(f"done: squares {q0}..{q1 - 1}, {n} cells, {time.time() - t0:.0f} s, union fallbacks "
          f"{CI.STATS['union_fallback']}, choice (A) {CI.STATS['choiceA']}", flush=True)
    sys.exit(0)

import prod_cells as P                 # noqa: E402
out = sys.argv[5]
parts = [json.load(open(p)) for p in sys.argv[6:]]
covered = sorted(tuple(p["squares"]) for p in parts)
pos = 0
for (a, b) in covered:
    if a != pos:
        sys.exit(f"the parts do not cover the squares contiguously: {covered}")
    pos = b
if pos != len(corners):
    sys.exit(f"the parts cover {pos} of {len(corners)} squares")
for p in parts:
    if (p["kxy"], p["zeta_step"], p["zeta_max"]) != (kxy, step, zmax):
        sys.exit("a part belongs to another grid")
fpk = 4 * Fraction(PI_LO) * Fraction(KAPPA)
res = {"kxy": kxy, "h": h, "zeta_step": step, "zeta_cells_used": i1 - 1, "squares": len(corners),
       "cells": sum(p["cells"] for p in parts), "seconds_interval": sum(p["seconds"] for p in parts),
       "union_fallbacks": sum(p["union_fallbacks"] for p in parts), "choiceA": sum(p["choiceA"] for p in parts)}
for part in ("high", "low"):
    S_iv = fpk * sum(Fraction(int(p[part][0]), int(p[part][1])) for p in parts)
    S_fast, info = R.t3_sum(part, KAPPA, C, kxy, step, 0, i1, 0.04, 0.005)
    fn = P.T3j_lower_u if part == "high" else P.T3j_low_lower_u
    pv = fn(KAPPA, C, kxy, edges, 0.04, 0.005, 1000, 48, 2)
    res[part] = {"interval_sum": R.frac_floor_str(S_iv, 30), "fast_sum": R.frac_floor_str(S_fast, 30),
                 "production": repr(pv),
                 "fast_minus_interval_relative": float((S_fast - S_iv) / S_iv),
                 "production_minus_interval_relative": float((Fraction(pv) - S_iv) / S_iv),
                 "fast_minus_production_relative": float((S_fast - Fraction(pv)) / Fraction(pv))}
    print(f"[{part}] interval sum {res[part]['interval_sum']}, fast {res[part]['fast_sum']}, production {pv!r}; "
          f"fast - interval {res[part]['fast_minus_interval_relative']:.3e}, production - interval "
          f"{res[part]['production_minus_interval_relative']:.3e}, fast - production "
          f"{res[part]['fast_minus_production_relative']:.3e} (relative)", flush=True)
json.dump(res, open(out, "w"), indent=1)
print(json.dumps(res, indent=1), flush=True)
