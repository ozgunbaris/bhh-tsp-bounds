"""
Point checks of t2_core.psi2_cell against the exact integrand of T2 (exact_mp.F2, explore/independent_checks/T2_T3).

The proof of Proposition prop:cells2 shows that the numbers of a cell are admissible data of Proposition
prop:scale2 at every point (z, zeta) of the cell Z x [zeta_{l-1}, zeta_l].  Hence the cell value
sum_k Psi_{Z,l,k} is at most F2(z, zeta) = sum_k int_{r_min(zeta)}^inf 2 r^4 P(gamma > 2 kappa r zeta + c, O_k) dr
at every such point.  exact_mp.F2 computes F2 by adaptive Gauss-Legendre quadrature with an error estimate.
For random cells of the final grid the check uses one random interior point and the 8 corners of the cell moved
inside by 1e-9 of the cell size (the points of compare_cells.py).  A violation is v > F2 + error estimate.

usage: python3 test_exact_points.py <ncells> <seed> <out.jsonl>
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                     # noqa: E402
from mpmath import mp, mpf             # noqa: E402
import t2_core as C                    # noqa: E402
import exact_mp as E                   # noqa: E402

ncells, seed, outname = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = np.random.default_rng(seed)
h = 2.0 ** -10
corners = C.squares(9)
ze = C.zeta_edges(0.000625, 0.575)
KAPPA, CC, D, NR = 0.54, -0.08, 0.02, 192
cnt = np.zeros(C.NCNT, dtype=np.int64)
mp.dps = 30
E.RTOL = mpf(10) ** -10
fo = open(outname, "w")
done = viol = 0
margins = []
t0 = time.time()
while done < ncells:
    ix, ie = (int(x) for x in corners[int(rng.integers(len(corners)))])
    iz = int(rng.integers(1, len(ze) - 1))
    sq = C.square_row(ix, ie, h)
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    v = C.psi2_cell(KAPPA, CC, sq, z0, z1, D, NR, cnt)
    if not (v > 0.0):
        continue
    x0, x1, e0, e1 = ix * h, (ix + 1) * h, ie * h, (ie + 1) * h
    pts = [(x0 + (x1 - x0) * rng.random(), e0 + (e1 - e0) * rng.random(), z0 + (z1 - z0) * rng.random())]
    eps = 1e-9
    for a in (x0 + eps * (x1 - x0), x1 - eps * (x1 - x0)):
        for b in (e0 + eps * (e1 - e0), e1 - eps * (e1 - e0)):
            for zz in (z0 + eps * (z1 - z0), z1 - eps * (z1 - z0)):
                pts.append((a, b, zz))
    t1 = time.time()
    vals = [E.F2(*p, n=10) for p in pts]
    j = min(range(len(vals)), key=lambda q: vals[q][0])
    F, er = vals[j][0], vals[j][1]
    bad = mpf(v) > F + er
    viol += bad
    m = float((F - mpf(v)) / F)
    margins.append(m)
    rec = {"ix": ix, "ie": ie, "iz": iz, "mine": float(v).hex(), "Fmin": mp.nstr(F, 20), "err": mp.nstr(er, 3),
           "argmin_point": j, "rel_margin": m, "violation": bool(bad), "seconds": round(time.time() - t1, 1)}
    fo.write(json.dumps(rec) + "\n")
    fo.flush()
    done += 1
    print(f"{done} cell ix={ix} ie={ie} iz={iz}: v={v:.6e} min F2={float(F):.6e} (point {j}) relative margin "
          f"{m:.4e}{' VIOLATION' if bad else ''}  {time.time() - t1:.0f} s", flush=True)
margins.sort()
print(f"{done} cells, 9 points each: violations {viol}; relative margin (F2min - v)/F2min: min {margins[0]:.4e}, "
      f"median {margins[len(margins) // 2]:.4e}, max {margins[-1]:.4e}; total {time.time() - t0:.0f} s")
print("EXACT POINT TEST PASS" if viol == 0 else "EXACT POINT TEST FAIL")
