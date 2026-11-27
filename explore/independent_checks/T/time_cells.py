"""Run time per cell of the final grid: production routine (through prod_harness) and independent paper-mode cell.
usage: python3 time_cells.py <n> <seed>"""
import sys, time
import numpy as np
import numba
from numba import njit, prange
import tind_cells as TC
import prod_harness as PH
from tind_core import dn

@njit(parallel=True, cache=True)
def mine(kappa, c, IX, IE, H, ZA, ZB, d):
    n = IX.shape[0]
    out = np.empty(n)
    un = np.zeros(n, dtype=np.int64)
    for k in prange(n):
        cnt = np.zeros(2, dtype=np.int64)
        sq = TC.square_lower(IX[k], IE[k], H[k], 0)
        out[k] = TC.psi_lower(kappa, c, sq, ZA[k], ZB[k], d, 0, cnt)
        un[k] = cnt[0]
    return out, un

n, seed = int(sys.argv[1]), int(sys.argv[2])
kappa, c, d = 0.54, -0.08, 0.00125
ze = TC.zeta_edges(0.00075, 1.001, 5.5); isplit = int(np.searchsorted(ze, 1.0)); nz = len(ze) - 1
sqf, sqc = TC.squares_inside(2.0**-9), TC.squares_inside(2.0**-8)
nf, nc = len(sqf) * (isplit - 1), len(sqc) * (nz - isplit)
rng = np.random.default_rng(seed)
u = rng.integers(0, nf + nc, size=n)
fine = u < nf
cellf = 1 + (u % (isplit - 1)); sqif = u // (isplit - 1)
w = u - nf; cellc = isplit + np.where(fine, 0, w % (nz - isplit)); sqic = np.where(fine, 0, w // (nz - isplit))
cell = np.where(fine, cellf, cellc)
IX = np.where(fine, sqf[np.minimum(sqif, len(sqf)-1), 0], sqc[sqic, 0]).astype(np.int64)
IE = np.where(fine, sqf[np.minimum(sqif, len(sqf)-1), 1], sqc[sqic, 1]).astype(np.int64)
H = np.where(fine, 2.0**-9, 2.0**-8)
# warm up both
PH.prod_cells(kappa, c, 8, ze[:isplit+1].copy(), d, 1000, 1, IE[:2], IX[:2], cell[:2])
mine(kappa, c, IX[:2], IE[:2], H[:2], ze[cell[:2]], ze[cell[:2]+1], d)
t0 = time.time()
sel = np.where(fine)[0]; pf = PH.prod_cells(kappa, c, 8, ze[:isplit+1].copy(), d, 1000, 1, IE[sel], IX[sel], cell[sel])
sel2 = np.where(~fine)[0]; pc = PH.prod_cells(kappa, c, 7, ze[isplit:].copy(), d, 1000, 1, IE[sel2], IX[sel2], cell[sel2] - isplit)
t1 = time.time()
m, un = mine(kappa, c, IX, IE, H, ze[cell], ze[cell+1], d)
t2 = time.time()
th = numba.get_num_threads()
print(f"{n} uniform cells of the final grid, {th} threads: production {(t1-t0)/n*1e3*th:.2f} ms per cell and thread, "
      f"independent paper mode {(t2-t1)/n*1e3*th:.2f} ms per cell and thread, mean unions per cell {un.mean():.1f}")
tot_cells = nf + nc
print(f"extrapolated to all {tot_cells} cells: production {(t1-t0)/n*th*tot_cells/3600:.0f} thread-hours, "
      f"independent {(t2-t1)/n*th*tot_cells/3600:.0f} thread-hours (this machine)")
