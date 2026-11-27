"""
Audit of random cells of the final grid of T (Section 8.7): h = 2^-9 for the 847 used level cells up to the edge
zeta = 1.000487306453591, h = 2^-8 for the 1,274 cells above, first edge 0.00075, growth 1.001, last edge 5.504227,
d = 0.00125, 1000 fallback strips, kappa and c the doubles nearest 0.54 and -0.08.

For each sampled cell C = Z x [zeta_l, zeta_{l+1}]:
  P   production contribution wz * val of cert/verified_ext_u.py::T3_lower_u (through prod_harness.py)
  M   independent contribution h^2 (zeta_{l+1} - zeta_l) Psi_{Z,l} of the same Proposition 6.7 (paper mode)
  Xlo, Xhi  independent enclosure of the exact cell integral E = (1/kappa) int_C F(z, zeta) dzeta dz:
      Xlo = sum over sub-cells of vol Psi_lower (exact-mode data), Xhi = sum over sub-cells of vol Psi_upper,
      with m x m sub-squares, mz level sub-intervals and step dsub.
  T receives 4 pi kappa times each of these numbers.
Errors: P > Xhi (a production lower bound above the independent upper enclosure), M > Xhi, Xlo > Xhi.

usage: python3 audit.py --n N --strat K [--m 2] [--mz 1] [--dsub 0.000625] [--seed 1] [--tag name]
  N cells uniformly over all used (square, level cell) pairs, K further cells with the level cell uniform over the
  2,121 used cells and the square uniform.
"""
import sys, time, argparse, platform
import numpy as np
import numba
from numba import njit, prange
import tind_cells as TC
from tind_core import up, dn
import prod_harness as PH

KAPPA = 0.54
C = -0.08
D = 0.00125
NSTRIP = 1000


@njit(cache=True)
def enclosure(kappa, c, ix, ie, h, za, zb, dsub, m, mz, cnt):
    hs = h / m
    lo = 0.0
    hi = 0.0
    hs2 = hs * hs
    for a in range(m):
        for b in range(m):
            sql = TC.square_lower(ix * m + a, ie * m + b, hs, 1)
            squ = TC.square_upper((ix * m + a) * hs, (ie * m + b) * hs, hs)
            for j in range(mz):
                e0 = za if j == 0 else za + (zb - za) * (j / mz)
                e1 = zb if j == mz - 1 else za + (zb - za) * ((j + 1) / mz)
                if not (c < 0.0 and e0 <= 0.0):
                    pl = TC.psi_lower(kappa, c, sql, e0, e1, dsub, 1, cnt)
                    lo = dn(lo + dn(dn(hs2 * dn(e1 - e0)) * pl))
                pu = TC.psi_upper(kappa, c, squ, e0, e1, dsub, cnt)
                hi = up(hi + up(up(hs2 * up(e1 - e0)) * pu))
    return lo, hi


@njit(parallel=True, cache=True)
def independent(kappa, c, IX, IE, H, ZA, ZB, d, dsub, m, mz):
    n = IX.shape[0]
    res = np.empty((n, 3))
    cnts = np.zeros((n, 4), dtype=np.int64)
    for k in prange(n):
        cnt = np.zeros(2, dtype=np.int64)
        h = H[k]
        sq = TC.square_lower(IX[k], IE[k], h, 0)
        psi = TC.psi_lower(kappa, c, sq, ZA[k], ZB[k], d, 0, cnt)
        w = dn(dn(h * h) * dn(ZB[k] - ZA[k]))
        res[k, 0] = dn(w * psi)
        cnts[k, 0] = cnt[0]
        cnt2 = np.zeros(2, dtype=np.int64)
        lo, hi = enclosure(kappa, c, IX[k], IE[k], h, ZA[k], ZB[k], dsub, m, mz, cnt2)
        res[k, 1] = lo
        res[k, 2] = hi
        cnts[k, 1] = cnt2[0]
    return res, cnts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=1000)
    ap.add_argument("--strat", type=int, default=0)
    ap.add_argument("--m", type=int, default=2)
    ap.add_argument("--mz", type=int, default=1)
    ap.add_argument("--dsub", type=float, default=D / 2)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--tag", default="audit")
    a = ap.parse_args()
    kappa = float(KAPPA)
    c = float(C)
    ze = TC.zeta_edges(0.00075, 1.001, 5.5)
    isplit = int(np.searchsorted(ze, 1.0))
    n = len(ze) - 1
    hf, hc = 2.0 ** -9, 2.0 ** -8
    sq_f = TC.squares_inside(hf)
    sq_c = TC.squares_inside(hc)
    nf_cells = isplit - 1           # cells 1 .. isplit-1 (the first cell [0, zeta_1] is not used)
    nc_cells = n - isplit
    nf = len(sq_f) * nf_cells
    nc = len(sq_c) * nc_cells
    rng = np.random.default_rng(a.seed)
    # uniform over all used pairs
    u = rng.integers(0, nf + nc, size=a.n)
    # stratified: level cell uniform over the used cells, square uniform
    lv = rng.integers(0, nf_cells + nc_cells, size=a.strat)
    part, sqi, cell = [], [], []
    for v in u:
        if v < nf:
            part.append(0); sqi.append(v // nf_cells); cell.append(1 + v % nf_cells)
        else:
            w = v - nf
            part.append(1); sqi.append(w // nc_cells); cell.append(isplit + w % nc_cells)
    for v in lv:
        if v < nf_cells:
            part.append(0); sqi.append(int(rng.integers(0, len(sq_f)))); cell.append(1 + v)
        else:
            part.append(1); sqi.append(int(rng.integers(0, len(sq_c)))); cell.append(isplit + v - nf_cells)
    part = np.array(part); sqi = np.array(sqi); cell = np.array(cell)
    N = len(part)
    IX = np.where(part == 0, sq_f[np.minimum(sqi, len(sq_f) - 1), 0], sq_c[np.minimum(sqi, len(sq_c) - 1), 0])
    IE = np.where(part == 0, sq_f[np.minimum(sqi, len(sq_f) - 1), 1], sq_c[np.minimum(sqi, len(sq_c) - 1), 1])
    H = np.where(part == 0, hf, hc)
    ZA = ze[cell]
    ZB = ze[cell + 1]
    print(f"machine {platform.machine()}, numpy {np.__version__}, numba {numba.__version__}, threads {numba.get_num_threads()}")
    print(f"final grid: {n} level cells, split index {isplit}, used cells {nf_cells} + {nc_cells}, squares {len(sq_f)} + {len(sq_c)}, "
          f"used (square, cell) pairs {nf + nc}; sample {a.n} uniform + {a.strat} stratified, seed {a.seed}; "
          f"enclosure m={a.m} mz={a.mz} dsub={a.dsub!r}", flush=True)
    # production values, one harness call per part
    t0 = time.time()
    prod = np.full((N, 2), np.nan)
    for p, kxy, zsl, off in ((0, 8, ze[:isplit + 1].copy(), 0), (1, 7, ze[isplit:].copy(), isplit)):
        sel = np.where(part == p)[0]
        if len(sel):
            prod[sel] = PH.prod_cells(kappa, c, kxy, zsl, D, NSTRIP, 1, IE[sel], IX[sel], cell[sel] - off)
    t1 = time.time()
    print(f"production cells: {N} in {t1 - t0:.0f} s, NaN (cell not used by production) {int(np.isnan(prod[:, 0]).sum())}", flush=True)
    res, cnts = independent(kappa, c, IX.astype(np.int64), IE.astype(np.int64), H, ZA, ZB, D, a.dsub, a.m, a.mz)
    t2 = time.time()
    P = prod[:, 1] * prod[:, 0]                       # contribution wz * val (rounding irrelevant for the audit)
    P_dn = np.nextafter(P, -np.inf)
    M, Xlo, Xhi = res[:, 0], res[:, 1], res[:, 2]
    print(f"independent cells: {N} in {t2 - t1:.0f} s ({(t2 - t1) / N * 1e3:.1f} ms per cell with "
          f"{numba.get_num_threads()} threads)", flush=True)
    err_P = np.sum(P_dn > Xhi)
    err_M = np.sum(M > Xhi)
    err_X = np.sum(Xlo > Xhi)
    pos = Xhi > 1e-250
    rP = P[pos] / Xhi[pos]
    rM = M[pos] / Xhi[pos]
    width = (Xhi[pos] - Xlo[pos]) / Xhi[pos]
    big = pos & (M > 1e-13)
    rd = np.abs(P[big] - M[big]) / M[big]
    print(f"ERRORS: production above upper enclosure {int(err_P)}, independent above upper enclosure {int(err_M)}, "
          f"lower enclosure above upper {int(err_X)}")
    print(f"P / Xhi: max {rP.max():.6f}, median {np.median(rP):.6f}; M / Xhi: max {rM.max():.6f}")
    print(f"(Xhi - Xlo) / Xhi: median {np.median(width):.4e}, 90th percentile {np.percentile(width, 90):.4e}, max {width.max():.4e}")
    print(f"|P - M| / M for cells with M > 1e-13 ({int(big.sum())} cells): median {np.median(rd):.3e}, "
          f"99th percentile {np.percentile(rd, 99):.3e}, max {rd.max():.3e}; P > M in {int(np.sum(P[big] > M[big]))} cells")
    tot = lambda x: float(np.sum(x[pos]))
    print(f"sums over the sample (x 4 pi kappa = contribution to T): P {4*np.pi*kappa*tot(P):.12e}, M {4*np.pi*kappa*tot(M):.12e}, "
          f"Xlo {4*np.pi*kappa*tot(Xlo):.12e}, Xhi {4*np.pi*kappa*tot(Xhi):.12e}")
    for p in (0, 1):
        s = pos & (part == p)
        if s.sum():
            print(f"  part {'h=2^-9' if p == 0 else 'h=2^-8'}: cells {int(s.sum())}, max P/Xhi {np.max(P[s] / Xhi[s]):.6f}, "
                  f"median width {np.median((Xhi[s] - Xlo[s]) / Xhi[s]):.3e}")
    np.savez_compressed(f"logs/{a.tag}.npz", part=part, IX=IX, IE=IE, cell=cell, ZA=ZA, ZB=ZB, prod=prod, M=M, Xlo=Xlo, Xhi=Xhi,
                        unions_M=cnts[:, 0], unions_X=cnts[:, 1])
    if err_P or err_M or err_X:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
