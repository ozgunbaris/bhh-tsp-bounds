"""
Per-cell comparison of t2_core.psi2_cell with the production cell routine psi2_cell_u2, called through its
interface (prod_cells.CellEval, extracted job archive prod_t3/), on random cells of the final grid
(h = 2^-10, level cells i = 1 .. 919 of width 0.000625, d = 0.02, n_rho = 192, umode 1, ce = 2).

The production interface returns the sum over the three open vertices of one cell, so the comparison is per cell.
Reported: the distribution of the ratio (double value of t2_core) / (production value) over the cells with a positive
production value, the cells where one value is 0 and the other is not, negative production values, and the cells
where the t2_core value is below the production value.

usage: python3 test_prod_cells.py <ncells> <seed> <out.npz>
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                     # noqa: E402
import t2_core as C                    # noqa: E402
import prod_cells as P                 # noqa: E402

ncells, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = np.random.default_rng(seed)
h = 2.0 ** -10
corners = C.squares(9)
ze = C.zeta_edges(0.000625, 0.575)
assert all(float(a) == float(b) for a, b in zip(ze, P.GRIDS["T2"]["zeta_edges"]))
KAPPA, CC, D, NR = 0.54, -0.08, 0.02, 192
ev = P.CellEval("T2")
cnt = np.zeros(C.NCNT, dtype=np.int64)
qs = rng.integers(len(corners), size=ncells)
izs = rng.integers(1, len(ze) - 1, size=ncells)
order = np.lexsort((izs, qs))
mine = np.zeros(ncells)
prod = np.zeros(ncells)
t_m = t_p = 0.0
t0 = time.time()
last = None
for n, j in enumerate(order):
    q, iz = int(qs[j]), int(izs[j])
    ix, ie = (int(x) for x in corners[q])
    if q != last:
        sq = C.square_row(ix, ie, h)
        ev.set_square(ix * h, (ix + 1) * h, ie * h, (ie + 1) * h)
        last = q
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    t1 = time.time()
    mine[j] = C.psi2_cell(KAPPA, CC, sq, z0, z1, D, NR, cnt)
    t2 = time.time()
    prod[j] = float(ev.value(iz))
    t3 = time.time()
    t_m += t2 - t1
    t_p += t3 - t2
    if (n + 1) % 20000 == 0:
        print(f"{n + 1} cells, {time.time() - t0:.0f} s", flush=True)
np.savez(out, ix=corners[qs, 0], ie=corners[qs, 1], iz=izs, mine=mine, prod=prod)
pp = prod > 0
r = mine[pp] / prod[pp]
print(f"{ncells} random cells of the final grid (seed {seed}); time per cell: t2_core {1e3 * t_m / ncells:.3f} ms, "
      f"production {1e3 * t_p / ncells:.3f} ms (one thread, Mac)")
print(f"production value > 0: {pp.sum()}; = 0: {(prod == 0).sum()}; < 0: {(prod < 0).sum()} "
      f"(smallest {prod.min():.3e})")
print(f"t2_core value > 0: {(mine > 0).sum()}; production <= 0 and t2_core > 0: {((prod <= 0) & (mine > 0)).sum()}; "
      f"production > 0 and t2_core = 0: {((prod > 0) & (mine <= 0)).sum()}")
qv = np.quantile(r - 1.0, [0.0, 0.001, 0.01, 0.5, 0.99, 0.999, 1.0])
print("ratio t2_core/production - 1 over cells with production > 0: min %.3e, 0.1%% %.3e, 1%% %.3e, median %.3e, "
      "99%% %.3e, 99.9%% %.3e, max %.3e" % tuple(qv))
below = mine[pp] < prod[pp]
print(f"cells with t2_core below production: {below.sum()} of {pp.sum()}; largest relative shortfall "
      f"{(1 - r[below]).max() if below.any() else 0.0:.3e}; sum of shortfalls {(prod[pp] - mine[pp])[below].sum():.3e} "
      f"against the sum of production values {prod[pp].sum():.6e}")
print(f"sum over the sample: t2_core {mine.sum():.15e}, production {prod.sum():.15e}, "
      f"relative difference {(mine.sum() - prod.sum()) / prod.sum():.3e}")
