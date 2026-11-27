"""
Regression doubles of the independent routines on the four small grids of cert/regress_u.py (paper and exact mode),
printed in hexadecimal so that two machines can be compared bit for bit, and a check against the production values
of these grids (logged in cert/results/regress_u_mac.out, umode 1): the independent paper-mode value must agree
with the production value to a relative 1e-11.

usage: python3 regress_tind.py
"""
import numpy as np
import numba
import tind_cells as TC
from tind_core import PI_LO

PROD = {(0.5, 0.0, 4): 0.01639086617976538, (0.5, 0.0, 5): 0.015973675632184773,
        (0.555, -0.12, 4): 0.014069741746185856, (0.555, -0.12, 5): 0.012823033302293604}


def grid_value(kappa, c, kxy, zf, zg, zm, d, mode):
    h = 2.0 ** -(kxy + 1)
    ze = TC.zeta_edges(zf, zg, zm)
    SQ = TC.build_lower(TC.squares_inside(h), h, mode)
    nb = 4 * numba.get_num_threads()
    part, cn = TC.grid_lower(kappa, c, SQ, 0, SQ.shape[0], ze, 0, len(ze) - 1, d, mode, h, nb)
    cells = [TC.sum_dn(part[:, j]) for j in range(part.shape[1])]
    S = TC.sum_dn(cells)
    s4 = float(np.nextafter(np.nextafter(4.0 * PI_LO, -np.inf) * kappa, -np.inf))
    return float(np.nextafter(s4 * S, -np.inf))


ok = True
for kappa, c in ((0.5, 0.0), (0.555, -0.12)):
    for kxy, zf, zg, zm, d in ((4, 0.02, 1.03, 5.5, 0.02), (5, 0.05, 1.05, 3.0, 0.05)):
        vp = grid_value(kappa, c, kxy, zf, zg, zm, d, 0)
        ve = grid_value(kappa, c, kxy, zf, zg, zm, d, 1)
        p = PROD[(kappa, c, kxy)]
        rel = (vp - p) / p
        ok = ok and abs(rel) < 1e-11 and ve >= vp
        print(f"T kappa={kappa!r} c={c!r} h=2^-{kxy + 1} zeta=({zf},{zg},{zm}) d={d}: paper {vp!r} ({vp.hex()}) "
              f"exact {ve!r} ({ve.hex()}) production {p!r} relative difference {rel:.3e}")
print("consistent" if ok else "INCONSISTENT")
if not ok:
    raise SystemExit(1)
