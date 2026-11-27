"""
Ratio of the exact-mode to the paper-mode cell values on uniform random cells of the final grid (estimate of the
gain of the sharper side, angle and psi bounds on the full grid; a sample statistic, not a bound).
usage: python3 estimate_exact_gain.py <n> <seed>
"""
import sys, time
import numpy as np
from numba import njit, prange
import tind_cells as TC
from tind_core import dn


@njit(parallel=True, cache=True)
def both(kappa, c, IX, IE, H, ZA, ZB, d):
    n = IX.shape[0]
    out = np.empty((n, 2))
    for k in prange(n):
        cnt = np.zeros(2, dtype=np.int64)
        w = dn(dn(H[k] * H[k]) * dn(ZB[k] - ZA[k]))
        for mode in range(2):
            sq = TC.square_lower(IX[k], IE[k], H[k], mode)
            out[k, mode] = dn(w * TC.psi_lower(kappa, c, sq, ZA[k], ZB[k], d, mode, cnt))
    return out


n, seed = int(sys.argv[1]), int(sys.argv[2])
kappa, c, d = 0.54, -0.08, 0.00125
ze = TC.zeta_edges(0.00075, 1.001, 5.5)
isplit = int(np.searchsorted(ze, 1.0))
nz = len(ze) - 1
sqf, sqc = TC.squares_inside(2.0 ** -9), TC.squares_inside(2.0 ** -8)
nf, nc = len(sqf) * (isplit - 1), len(sqc) * (nz - isplit)
rng = np.random.default_rng(seed)
u = rng.integers(0, nf + nc, size=n)
fine = u < nf
cell = np.where(fine, 1 + u % (isplit - 1), isplit + (u - nf) % (nz - isplit))
qf = np.minimum(u // (isplit - 1), len(sqf) - 1)
qc = np.where(fine, 0, (u - nf) // (nz - isplit))
IX = np.where(fine, sqf[qf, 0], sqc[qc, 0]).astype(np.int64)
IE = np.where(fine, sqf[qf, 1], sqc[qc, 1]).astype(np.int64)
H = np.where(fine, 2.0 ** -9, 2.0 ** -8)
t0 = time.time()
out = both(kappa, c, IX, IE, H, ze[cell], ze[cell + 1], d)
tot = nf + nc
s0, s1 = out[:, 0].sum(), out[:, 1].sum()
print(f"{n} uniform cells (seed {seed}), {time.time() - t0:.0f} s: sum paper {s0:.12e}, sum exact {s1:.12e}, ratio {s1 / s0:.8f}; "
      f"exact >= paper in {int(np.sum(out[:, 1] >= out[:, 0]))} cells")
print(f"estimate for the full grid: 4 pi kappa x (sum / n) x {tot} cells: paper {4 * np.pi * kappa * s0 / n * tot:.6e}, "
      f"exact {4 * np.pi * kappa * s1 / n * tot:.6e}")
for p in (True, False):
    s = fine == p
    print(f"  {'h=2^-9' if p else 'h=2^-8'}: {int(s.sum())} cells, ratio exact/paper {out[s, 1].sum() / out[s, 0].sum():.8f}")
