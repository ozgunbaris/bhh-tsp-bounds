"""
Coarse independent lower sum of T2 (Proposition 8.13 with the interval routines of cell_iv.py) and the production
routine T2p_lower_u2 on the same coarse grid.

    python3 coarse_T2.py <kxy> <zeta_step> <zeta_max> <outfile.json>

Grid: squares of side h = 2^-(kxy+1) contained in D (the enumeration of the production loops), zeta edges i * step
(i = 0 .. ceil(zeta_max/step)); the first zeta cell is not used (c < 0).  d = 0.02 and n_rho = 192 as in the
logged run.  The sum 4 pi kappa sum h^2 (z1 - z0) Psi is accumulated in interval arithmetic and its lower end is
reported.
"""
import sys, json, time, math
import numpy as np
from mpmath import iv, mpf
import cell_iv as CI
from prod_cells import squares, uniform_grid, T2p_lower_u2, KAPPA, C

kxy, step, zmax, out = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
edges = uniform_grid(step, zmax)
h = 0.5 / (1 << kxy)
sq = squares(kxy)
t0 = time.time()
prod = T2p_lower_u2(KAPPA, C, 2.0, kxy, edges, 0.02, 1000, 192, 1)
t_prod = time.time() - t0
print(f"grid h=2^-{kxy+1}: {len(sq)} squares, {len(edges)-1} zeta cells (step {step}); production T2p_lower_u2 = {prod!r} "
      f"({t_prod:.1f} s)", flush=True)
S = iv.mpf(0)
H2 = iv.mpf(h) * iv.mpf(h)
t0 = time.time()
cells = 0
for n, (ix, ie, x0, x1, e0, e1) in enumerate(sq):
    cell = CI.Cell(0.5 * (x0 + x1), 0.5 * (e0 + e1), h)
    for iz in range(1, len(edges) - 1):
        z0, z1 = float(edges[iz]), float(edges[iz + 1])
        v = CI.psi2_cell(cell, z0, z1)
        w = H2 * (iv.mpf(z1) - iv.mpf(z0)) * iv.mpf(v)
        S = S + iv.mpf([mpf(w.a), mpf(w.a)])
        cells += 1
    print(f"square {n+1}/{len(sq)}  running sum {float(4 * math.pi * KAPPA * float(S.a)):.12e}  {time.time()-t0:.0f} s",
          flush=True)
tot = 4 * iv.pi * iv.mpf(KAPPA) * iv.mpf([mpf(S.a), mpf(S.a)])
mine = mpf(tot.a)
res = {"kxy": kxy, "h": h, "zeta_step": step, "zeta_cells": len(edges) - 1, "squares": len(sq), "cells": cells,
       "independent_lower_sum": str(mine), "production": repr(prod), "relative_difference": float((mine - prod) / prod),
       "seconds_independent": round(time.time() - t0), "union_fallbacks": CI.STATS["union_fallback"]}
print(json.dumps(res, indent=1), flush=True)
json.dump(res, open(out, "w"), indent=1)
