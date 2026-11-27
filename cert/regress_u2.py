"""
Regression test for verified_ext_u2.py.

For ce = 4.0 the routine T2p_lower_u2 must return the same doubles as verified_ext_u.T2p_lower_u, for both union
modes, on the four test grids of regress_u.py.  The script also prints the values for ce = 2.0 (the term without the
halved entry), which must not be below the values for ce = 4.0, and compares one cell value of psi2_cell_u2 with
psi2_cell_u at random cells.

usage: python3 regress_u2.py
"""
import numpy as np
from verified import up, SQRT2_HALF_HI
from verified_ext import uniform_grid, cell_geometry
from verified_union import union_geometry
from verified_ext_u import T2p_lower_u, psi2_cell_u
from verified_ext_u2 import T2p_lower_u2, psi2_cell_u2

ok = True
for kappa, c in ((0.5, 0.0), (0.555, -0.12)):
    for kxy, zs, zm, dstep, nstrip, nring in ((4, 0.01, 0.45, 0.02, 400, 12), (5, 0.02, 0.4, 0.04, 200, 8)):
        ze = uniform_grid(zs, zm)
        for umode in (0, 1):
            a = T2p_lower_u(kappa, c, kxy, ze, dstep, nstrip, nring, umode)
            b = T2p_lower_u2(kappa, c, 4.0, kxy, ze, dstep, nstrip, nring, umode)
            f = T2p_lower_u2(kappa, c, 2.0, kxy, ze, dstep, nstrip, nring, umode)
            print(f"kappa={kappa!r} c={c!r} kxy={kxy} zeta=({zs},{zm}) d={dstep} strips={nstrip} rings={nring} umode={umode}: "
                  f"T2p_lower_u {a!r}  u2(ce=4) {b!r}  u2(ce=2) {f!r}")
            ok = ok and (a == b) and (f >= b)

# single cells: ce = 4.0 against the original cell routine, at random cells of the domain D
rng = np.random.default_rng(5)
ncell = 0
for trial in range(4000):
    h = float(rng.choice([1 / 64, 1 / 128, 1 / 512]))
    xc = float(rng.uniform(-0.5, 0.5)); yc = float(rng.uniform(0.02, 0.86))
    if (1.0 - (xc - h / 2)) ** 2 + (yc + h / 2) ** 2 > 1.0 or xc + h / 2 > 0.5:
        continue
    delta = up(h * SQRT2_HALF_HI)
    Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); mm = np.zeros(3); mlo = np.zeros(3); om_hi = np.zeros(3); om_lo = np.zeros(3)
    geo = np.zeros(16); stats = np.zeros(6); rad = np.zeros(3)
    cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om_hi, om_lo)
    union_geometry(xc, yc, geo)
    z0 = float(rng.uniform(0.0, 0.5)); z1 = z0 + float(rng.uniform(0.001, 0.02))
    kappa, c = ((0.5, 0.0), (0.555, -0.12), (0.52, -0.03))[trial % 3]
    for umode in (0, 1):
        a = psi2_cell_u(kappa, c, xc, yc, delta, z0, z1, 0.01, 300, 16, Llo, Lhi, mm, mlo, om_hi, om_lo, rad, umode, geo, stats)
        b = psi2_cell_u2(kappa, c, 4.0, xc, yc, delta, z0, z1, 0.01, 300, 16, Llo, Lhi, mm, mlo, om_hi, om_lo, rad, umode, geo, stats)
        ok = ok and (a == b)
    ncell += 1
print(f"single cells compared: {ncell}")
print("consistent" if ok else "INCONSISTENT")
if not ok:
    raise SystemExit(1)
