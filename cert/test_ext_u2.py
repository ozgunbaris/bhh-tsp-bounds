"""
Test of verified_ext_u2.psi2_cell_u2 for ce = 2.0 (term = smallest of the three excesses).

For random cells of the shape domain and random cells of zeta, the value of the cell routine must not exceed the
exact integrand at any point of the cell.  The exact integrand comes from the float quadrature
f2_full_quad.term_k_ce with ce = 2.0, which is independent of the cell routine.  Both union modes are tested.
The same loop with ce = 4.0 and f2_proto.term_k repeats test 5 of test_ext.py for the new routine.

usage: python3 test_ext_u2.py [number of cells per pair of constants]
"""
import sys, math, random
import numpy as np
from verified import up, SQRT2_HALF_HI
from verified_ext import cell_geometry
from verified_union import union_geometry
from verified_ext_u2 import psi2_cell_u2
from f2_full_quad import term_k_ce

ncells = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
random.seed(7)

def random_cell(kxy):
    n_xy = 1 << kxy; h = 0.5 / n_xy
    while True:
        ix = random.randrange(-n_xy, n_xy); ie = random.randrange(0, int(0.8660254 / h) + 1)
        x0 = ix * h; x1 = x0 + h; e1 = (ie + 1) * h
        if x1 <= 0.5 and (1 - x0) ** 2 + e1 ** 2 <= 1.0:
            return 0.5 * (x0 + x1), (ie + 0.5) * h, h

def tri(zx, zy):
    X = np.array([0.0, 1.0, zx]); Y = np.array([0.0, 0.0, zy]); lam = np.zeros((3, 3))
    for a in range(3):
        for b in range(3):
            lam[a, b] = math.hypot(X[a] - X[b], Y[a] - Y[b])
    return X, Y, lam

gx, gw = np.polynomial.legendre.leggauss(16)
for ce in (2.0, 4.0):
    for (kappa, c) in [(0.5, 0.0), (0.515, -0.03), (0.555, -0.12)]:
        ratios = []; ncell = 0; skipped = 0
        for _ in range(ncells):
            kxy = random.choice([5, 6, 7, 8])
            xc, yc, h = random_cell(kxy)
            delta = up(h * SQRT2_HALF_HI)
            Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); mm = np.zeros(3); mlo = np.zeros(3); oh = np.zeros(3); ol = np.zeros(3)
            cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, oh, ol)
            geo = np.zeros(16); stats = np.zeros(6); rad = np.zeros(3)
            union_geometry(xc, yc, geo)
            z0 = random.choice([0.0, random.uniform(0, 0.3), random.uniform(0, 0.6)]); z1 = z0 + random.choice([0.00125, 0.0025, 0.005])
            dstep = random.choice([0.0025, 0.005, 0.01, 0.02]); nring = random.choice([24, 48, 96])
            v0 = psi2_cell_u2(kappa, c, ce, xc, yc, delta, z0, z1, dstep, 1000, nring, Llo, Lhi, mm, mlo, oh, ol, rad, 0, geo, stats)
            v1 = psi2_cell_u2(kappa, c, ce, xc, yc, delta, z0, z1, dstep, 1000, nring, Llo, Lhi, mm, mlo, oh, ol, rad, 1, geo, stats)
            ncell += 1
            for t in range(3):
                zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
                # the domain D requires |z| <= |z - (1,0)| <= 1; points of the cell outside D are not part of the integral
                if zx > 0.5 or (1 - zx) ** 2 + zy ** 2 > 1.0 or zy <= 0.0:
                    skipped += 1
                    continue
                zeta = z0 + (z1 - z0) * random.random()
                if zeta <= 0.0:
                    zeta = 1e-9
                X, Y, lam = tri(zx, zy)
                ex = sum(term_k_ce(k, zeta, X, Y, lam, kappa, c, gx, gw, 16, ce) for k in range(3))
                # the reference quadrature has a relative error of up to 1e-4 at kinks of the integrand
                assert v0 <= ex * (1 + 2e-4) + 1e-12, ("strip mode", ce, kappa, c, xc, yc, h, z0, z1, v0, ex)
                assert v1 <= ex * (1 + 2e-4) + 1e-12, ("exact-union mode", ce, kappa, c, xc, yc, h, z0, z1, v1, ex)
                if ex > 1e-4:
                    ratios.append(v1 / ex)
        print(f"ce={ce} kappa={kappa} c={c}: cell value <= exact integrand at up to 3 points of each of {ncell} cells "
              f"(exact-union mode: mean ratio {np.mean(ratios):.3f}, min {np.min(ratios):.3f}, max {np.max(ratios):.4f}; {skipped} points outside D skipped)", flush=True)
print("all tests passed")
