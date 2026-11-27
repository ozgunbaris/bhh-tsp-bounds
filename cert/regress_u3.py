"""
Regression values on small grids for the routines of verified_ext_u3.py.

Prints the full doubles of T3j_lower_u (high part) and T3j_low_lower_u (low part) for the three union modes, for
two pairs of constants and two grids, so that two runs of this script can be compared bit for bit.
The script also checks two properties that every valid implementation has on these grids:
  the value with umode = 1 is at least the value with umode = 0 for c = 0 (smaller union areas, same free areas);
  refining the bins in delta from 0.04 to 0.02 does not reduce the value by more than 1 percent.
Both are plausibility checks, not consequences of the proof.

The script deletes the compile cache of Numba in its folder before it imports the routines, and it stops when the
variable NUMBA_CACHE_DIR is set.

usage: python3 regress_u3.py
"""
import sys, os, glob
HERE = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("NUMBA_CACHE_DIR"):
    print("regress_u3.py: NUMBA_CACHE_DIR is set; unset it", file=sys.stderr)
    sys.exit(2)
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
from verified_ext import uniform_grid
from verified_ext_u3 import T3j_lower_u, T3j_low_lower_u

ok = True
for kappa, c in ((0.5, 0.0), (0.545, -0.08)):
    for kxy, zs, zm, dstep, dbin, nstrip, nring in ((3, 0.02, 0.36, 0.04, 0.04, 400, 12), (4, 0.02, 0.36, 0.04, 0.04, 200, 8),
                                                    (4, 0.02, 0.36, 0.04, 0.02, 200, 8)):
        ze = uniform_grid(zs, zm)
        vals = []
        for umode in (0, 1, 2):
            a = T3j_lower_u(kappa, c, kxy, ze, dstep, dbin, nstrip, nring, umode)
            b = T3j_low_lower_u(kappa, c, kxy, ze, dstep, dbin, nstrip, nring, umode)
            vals.append((a, b))
            print(f"kappa={kappa!r} c={c!r} kxy={kxy} zeta=({zs},{zm}) dstep={dstep} dbin={dbin} strips={nstrip} rings={nring} umode={umode}: "
                  f"high {a!r}  low {b!r}")
        if c == 0.0:
            ok = ok and vals[1][0] >= vals[0][0] and vals[1][1] >= vals[0][1]
    ze = uniform_grid(0.02, 0.36)
    for umode in (1, 2):
        a4 = T3j_lower_u(kappa, c, 4, ze, 0.04, 0.04, 200, 8, umode)
        a2 = T3j_lower_u(kappa, c, 4, ze, 0.04, 0.02, 200, 8, umode)
        ok = ok and a2 >= 0.99 * a4
print("consistent" if ok else "INCONSISTENT")
if not ok:
    raise SystemExit(1)
