"""
Whole sums of the independent T3 program (run_t3.t3_sum) on coarse grids, compared with the production top-level
routines T3j_lower_u and T3j_low_lower_u (archive prod_t3/ of the job bhh-t3-c08, called through their interfaces
as in ../../test_prod_interface.py) on the same grids, with the parameters of the final run (kappa, c the doubles
nearest 0.54 and -0.08, d = 0.04, d_theta = 0.005, umode 2, 1000 strips and 48 rings for the production fallbacks).
Also compares the square counts with the production enumeration (prod_cells.squares) and with the paper.

  python3 test_coarse.py <grid> [<grid> ...]      grid = kxy:step:zeta_max, for example 3:0.05:0.5
"""
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))      # T2_T3: prod_cells.py
import numpy as np                     # noqa: E402
import numba                           # noqa: E402
import run_t3 as R                     # noqa: E402
import t3_cells as TC                  # noqa: E402
import prod_cells as P                 # noqa: E402

numba.set_parallel_chunksize(1)
KAPPA, C = 0.54, -0.08
PAPER_SQUARES = {7: 19946, 8: 80142, 9: 321296}
for kxy in (2, 3, 4, 5, 6, 7, 8, 9):
    mine = TC.squares_inside(2.0 ** -(kxy + 1))
    prod = P.squares(kxy)
    same = sorted(map(tuple, mine.tolist())) == sorted((a, b) for (a, b, *_r) in prod)
    extra = f", paper {PAPER_SQUARES[kxy]}" if kxy in PAPER_SQUARES else ""
    print(f"h = 2^-{kxy + 1}: {len(mine)} squares, production enumeration {len(prod)}, same squares: {same}{extra}",
          flush=True)
# warm up the production routines (compilation outside the timing)
P.T3j_lower_u(KAPPA, C, 2, np.array([0.1, 0.11]), 0.04, 0.005, 1000, 48, 2)
P.T3j_low_lower_u(KAPPA, C, 2, np.array([0.1, 0.11]), 0.04, 0.005, 1000, 48, 2)
for spec in sys.argv[1:]:
    a, b, z = spec.split(":")
    kxy, step, zmax = int(a), float(b), float(z)
    i1 = R.level_count(step, zmax)
    edges = np.array([i * step for i in range(0, i1 + 1)])
    for part in ("high", "low"):
        t0 = time.time()
        if part == "high":
            pv = P.T3j_lower_u(KAPPA, C, kxy, edges, 0.04, 0.005, 1000, 48, 2)
        else:
            pv = P.T3j_low_lower_u(KAPPA, C, kxy, edges, 0.04, 0.005, 1000, 48, 2)
        tp = time.time() - t0
        S, info = R.t3_sum(part, KAPPA, C, kxy, step, 0, i1, 0.04, 0.005)
        d = S - Fraction(pv)
        print(f"grid h=2^-{kxy + 1} step {step} cells {info['cells_used'][0]}..{info['cells_used'][1]} squares "
              f"{info['squares']} part {part}: independent {R.frac_floor_str(S, 20)} (double {R.frac_floor_double(S).hex()}), "
              f"production {pv!r}; independent - production = {float(d):.4e} (relative {float(d / Fraction(pv)):.3e}); "
              f"time production {tp:.1f} s, independent {info['seconds']:.1f} s ({numba.get_num_threads()} threads)",
              flush=True)
