"""
Per-cell comparison of the independent T3 cell bounds (t3_cells.one_cell) with the production cell routines
psi3j_cell_u and psi3j_low_cell_u, called through their interfaces by ../../prod_cells.py (archive prod_t3/ of the
job bhh-t3-c08), on random cells of the final grid: h = 2^-9, level cells [0.00125 i, 0.00125 (i+1)], i = 1..399,
d = 0.04, d_theta = 0.005, umode 2.

  python3 test_prod_cells.py <ncells> <seed> <out.jsonl>

Prints the distribution of the ratio independent/production per part, the number of cells where the independent
value is below the production value, and the time per cell of both programs (one thread, same cells).  Then the
exact sums of the sampled cell values of both programs (each double added exactly; all cells have the weight h^2 times
a level width that differs from 0.00125 only by the rounding of the level edges, so the sums are unweighted) and the
relative excess (independent sum - production sum) / production sum.  Prints "TEST PASS" (exit code 0) when, in both
parts, no cell value of the independent program is below the production value and this excess is at most
MAX_EXCESS = 1e-8, the limit that combine_t3.py applies to the sums of the final grid; otherwise "TEST FAIL" (exit 1).
"""
import os
import sys
import json
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))      # T2_T3: prod_cells.py
import numpy as np                     # noqa: E402
import t3_cells as TC                  # noqa: E402
from prod_cells import CellEval, squares, GRIDS   # noqa: E402

ncells, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = np.random.default_rng(seed)
p = GRIDS["T3"]
sq = squares(p["kxy"])
ze = p["zeta_edges"]
h = 0.5 / (1 << p["kxy"])
ev = CellEval("T3")
# compile both
ix, ie, x0, x1, e0, e1 = sq[0]
ev.set_square(x0, x1, e0, e1)
ev.value(100, "high"); ev.value(100, "low")
TC.one_cell(0, ix, ie, h, float(ze[100]), float(ze[101]), 0.54, -0.08, 0.04, 0.005)
TC.one_cell(1, ix, ie, h, float(ze[100]), float(ze[101]), 0.54, -0.08, 0.04, 0.005)
tp = {"high": 0.0, "low": 0.0}
tm = {"high": 0.0, "low": 0.0}
rat = {"high": [], "low": []}
below = {"high": 0, "low": 0}
zero_mismatch = {"high": [0, 0], "low": [0, 0]}      # (production 0 and mine > 0, mine 0 and production > 0)
MAX_EXCESS = Fraction(1, 10 ** 8)
SUB = 1074                                            # every double is an integer multiple of 2^-1074
tot = {"high": [0, 0], "low": [0, 0]}                 # exact sums in units of 2^-1074: production, independent
lower = {"high": [], "low": []}                       # cells with independent value < production value (any sign)


def units(v):
    a, b = float(v).as_integer_ratio()
    return a * ((1 << SUB) // b)


fo = open(out, "w")
for n in range(ncells):
    isq = int(rng.integers(len(sq)))
    iz = int(rng.integers(1, len(ze) - 1))
    ix, ie, x0, x1, e0, e1 = sq[isq]
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    rec = {"isq": isq, "ix": ix, "ie": ie, "iz": iz}
    for part, code in (("high", 0), ("low", 1)):
        t0 = time.perf_counter()
        ev.set_square(x0, x1, e0, e1)
        pv = float(ev.value(iz, part))
        tp[part] += time.perf_counter() - t0
        t0 = time.perf_counter()
        mv, cnt = TC.one_cell(code, ix, ie, h, z0, z1, 0.54, -0.08, 0.04, 0.005)
        tm[part] += time.perf_counter() - t0
        rec[part] = [float.hex(pv), float.hex(float(mv))]
        tot[part][0] += units(pv)
        tot[part][1] += units(mv)
        if float(mv) < pv:
            lower[part].append((iz, pv))
        if pv > 0 and mv > 0:
            rat[part].append(mv / pv)
            if mv < pv:
                below[part] += 1
        elif pv > 0 >= mv:
            zero_mismatch[part][1] += 1
        elif mv > 0 >= pv:
            zero_mismatch[part][0] += 1
    fo.write(json.dumps(rec) + "\n")
fo.close()
print(f"{ncells} random cells of the final grid (seed {seed}); results in {out}", flush=True)
for part in ("high", "low"):
    r = np.array(rat[part]) - 1.0
    if r.size:
        q = np.percentile(r, [0, 1, 10, 50, 90, 99, 100])
        print(f"[{part}] cells with both values > 0: {r.size}; independent/production - 1: min {q[0]:.3e}, 1% {q[1]:.3e}, "
              f"10% {q[2]:.3e}, median {q[3]:.3e}, 90% {q[4]:.3e}, 99% {q[5]:.3e}, max {q[6]:.3e}; independent below "
              f"production in {below[part]} cells; production 0 and independent > 0: {zero_mismatch[part][0]}; "
              f"independent 0 and production > 0: {zero_mismatch[part][1]}", flush=True)
    print(f"[{part}] time per cell, one thread: production {tp[part] / ncells * 1e3:.3f} ms, independent "
          f"{tm[part] / ncells * 1e3:.3f} ms, ratio {tm[part] / tp[part]:.3f}", flush=True)
allok = True
for part in ("high", "low"):
    sp = Fraction(tot[part][0], 1 << SUB)
    sm = Fraction(tot[part][1], 1 << SUB)
    exc = (sm - sp) / sp
    lv = lower[part]
    ok = not lv and exc <= MAX_EXCESS
    allok = allok and ok
    print(f"[{part}] exact sample sums: production cells {float(sp)!r}, independent cells {float(sm)!r}, relative excess "
          f"{float(exc):.4e} (limit 1e-8); cells with independent value below production: {len(lv)} (levels "
          f"{sorted({a for a, _ in lv})[:10]}, largest production value among them "
          f"{max((b for _, b in lv), default=None)!r}): {'ok' if ok else 'FAIL'}", flush=True)
print("TEST PASS" if allok else "TEST FAIL", flush=True)
sys.exit(0 if allok else 1)
