"""
Values of verified_g4j.V4_core (lower bounds of the joint group term W) on the eight small grids of regress_g4.py,
printed as full doubles and in hexadecimal, next to the values of verified_g4.V4_core (lower bounds of V4').
The same doubles are expected on every machine with IEEE 754 arithmetic; a difference shows a different order of
the operations or a different rounding.  The sums over rows are added in a fixed order, so the number of threads
has no influence.
The script checks three facts and prints one line for each:
  (1) the eight doubles of W equal W_MAC, the doubles of the run on the Mac on 24 November 2026;
  (2) the eight doubles of V4' equal V4_LOG, the doubles of cert/results/regress_g4.out;
  (3) every double of W is below the double of V4' on the same grid.  The exact values satisfy W <= V4', and every
      cell bound of W is below the cell bound of V4'; with directed rounding a sum can still lose one unit in the
      last place per addition, so (3) is a test of the margin, which is 9 to 74 percent of V4' on these grids.
The exit code is 1 when a check fails.

usage: python3 regress_g4j.py
"""
import sys, os, glob
if os.environ.get("NUMBA_CACHE_DIR"):
    print("regress_g4j.py: NUMBA_CACHE_DIR is set; unset it", file=sys.stderr)
    sys.exit(2)
for _f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import numba
from verified_g4j import V4_core as W_core, r_grid_geom
from verified_g4 import V4_core as V4_core

numba.set_parallel_chunksize(1)
re = r_grid_geom(0.12, 2.0, 1.03)
cases = [(0.5, 0.0, 8, 1, 4, 0), (0.5, 0.0, 10, 2, 2, 0), (0.5, 0.0, 16, 1, 4, 0), (0.5, 0.0, 12, 3, 1, 0),
         (0.5, 0.0, 10, 1, 4, 1), (0.54, -0.08, 8, 1, 4, 1), (0.54, -0.08, 10, 2, 2, 1), (0.52, -0.03, 12, 1, 3, 1)]
V4_LOG = [3.871403127521999e-05, 0.00016745846856726091, 0.00014649638814706215, 0.0002430436813354542,
          6.820064178633801e-05, 2.4044725593217114e-05, 9.660736779243487e-05, 0.00011379383555021258]
W_MAC = [1.0198378529990442e-05, 0.0001406261076855294, 0.0001152954383001086, 0.0002201184135684962,
         3.617232778151869e-05, 6.789061438025167e-06, 7.965211206806972e-05, 7.748234903379448e-05]
ok1 = W_MAC is not None; ok2 = True; ok3 = True
for t, (kappa, c, n, q, s, rmode) in enumerate(cases):
    r = re if rmode == 1 else np.array([0.0, 1.0])
    w, info = W_core(kappa, c, n, q, s, r, rmode, 1000)
    v, _ = V4_core(kappa, c, n, q, s, r, rmode, 1000)
    print(f"kappa={kappa!r} c={c!r} n={n} q={q} s={s} rmode={rmode} intervals={len(r)-1 if rmode else 0} value={w!r} "
          f"value_hex={float(w).hex()} V4_value={v!r} fine_cells={int(info[2])} union_cases={[int(x) for x in info[4:10]]}",
          flush=True)
    if W_MAC is not None and w != W_MAC[t]:
        ok1 = False
    if v != V4_LOG[t]:
        ok2 = False
    if not (w < v):
        ok3 = False
print("(1) W equal to the doubles of the Mac run: " + ("yes" if ok1 else ("NO" if W_MAC is not None else "no reference set")))
print("(2) V4' equal to the doubles of cert/results/regress_g4.out: " + ("yes" if ok2 else "NO"))
print("(3) W below V4' on every grid: " + ("yes" if ok3 else "NO"))
if not (ok1 and ok2 and ok3):
    sys.exit(1)
