"""
Regression values on small grids for the routines of verified_ext.py and verified_ext_u.py.

Prints the full doubles, so that two runs of this script (for example before and after an edit of the source
files) can be compared bit for bit.  For each problem it prints
  old     : verified_ext.T3_lower / T2p_lower            (strip bound, general incomplete-gamma routines)
  umode 0 : verified_ext_u.T3_lower_u / T2p_lower_u      (must equal 'old')
  umode 1 : exact union areas and, for rmin = 0, closed forms
The script exits with an error if 'old' and 'umode 0' differ or if 'umode 1' is below 'umode 0'.

usage: python3 regress_u.py
"""
import numpy as np
from verified import zeta_grid
from verified_ext import T3_lower, T2p_lower, uniform_grid
from verified_ext_u import T3_lower_u, T2p_lower_u

ok = True
for kappa, c in ((0.5, 0.0), (0.555, -0.12)):
    for kxy, zf, zg, zm, dleg, nstrip in ((4, 0.02, 1.03, 5.5, 0.02, 400), (5, 0.05, 1.05, 3.0, 0.05, 200)):
        ze = zeta_grid(zf, zg, zm)
        a = T3_lower(kappa, c, kxy, ze, dleg, nstrip)
        b = T3_lower_u(kappa, c, kxy, ze, dleg, nstrip, 0)
        u = T3_lower_u(kappa, c, kxy, ze, dleg, nstrip, 1)
        print(f"T3  kappa={kappa!r} c={c!r} kxy={kxy} zeta=({zf},{zg},{zm}) d={dleg} strips={nstrip}: "
              f"old {a!r}  umode0 {b!r}  umode1 {u!r}")
        ok = ok and (a == b) and (u >= b)
    for kxy, zs, zm, dstep, nstrip, nring in ((4, 0.01, 0.45, 0.02, 400, 12), (5, 0.02, 0.4, 0.04, 200, 8)):
        ze = uniform_grid(zs, zm)
        a = T2p_lower(kappa, c, kxy, ze, dstep, nstrip, nring)
        b = T2p_lower_u(kappa, c, kxy, ze, dstep, nstrip, nring, 0)
        u = T2p_lower_u(kappa, c, kxy, ze, dstep, nstrip, nring, 1)
        print(f"T2p kappa={kappa!r} c={c!r} kxy={kxy} zeta=({zs},{zm}) d={dstep} strips={nstrip} rings={nring}: "
              f"old {a!r}  umode0 {b!r}  umode1 {u!r}")
        ok = ok and (a == b) and (u >= b)
print("consistent" if ok else "INCONSISTENT")
if not ok:
    raise SystemExit(1)
