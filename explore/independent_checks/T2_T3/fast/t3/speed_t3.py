"""
Speed and value comparison on whole level cells of the final grid (all 80,142 squares of side 2^-9): for each given
level cell [0.00125 l, 0.00125 (l+1)] the production routines T3j_lower_u and T3j_low_lower_u (archive prod_t3/,
through their interfaces) and the independent program (run_t3.t3_sum) with the threads of NUMBA_NUM_THREADS.

  python3 speed_t3.py <l> [<l> ...]

Prints per level cell and part the two values, their difference and both wall times, and the ratio of the total times.
"""
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                     # noqa: E402
import numba                           # noqa: E402
import run_t3 as R                     # noqa: E402
import prod_cells as P                 # noqa: E402

numba.set_parallel_chunksize(1)
KAPPA, C = 0.54, -0.08
P.T3j_lower_u(KAPPA, C, 2, np.array([0.1, 0.11]), 0.04, 0.005, 1000, 48, 2)
P.T3j_low_lower_u(KAPPA, C, 2, np.array([0.1, 0.11]), 0.04, 0.005, 1000, 48, 2)
tot = {"high": [0.0, 0.0], "low": [0.0, 0.0]}
for l in map(int, sys.argv[1:]):
    ze = np.array([l * 0.00125, (l + 1) * 0.00125])
    for part in ("high", "low"):
        t0 = time.time()
        fn = P.T3j_lower_u if part == "high" else P.T3j_low_lower_u
        pv = fn(KAPPA, C, 8, ze, 0.04, 0.005, 1000, 48, 2)
        tp = time.time() - t0
        S, info = R.t3_sum(part, KAPPA, C, 8, 0.00125, l, l + 1, 0.04, 0.005)
        tm = info["seconds"]
        tot[part][0] += tp
        tot[part][1] += tm
        d = S - Fraction(pv)
        rel = float(d / Fraction(pv)) if pv > 0 else float("nan")
        print(f"level cell {l} [{ze[0]!r}, {ze[1]!r}] part {part}: production {pv!r}, independent "
              f"{R.frac_floor_double(S)!r}, difference {float(d):.4e} (relative {rel:.3e}); time production {tp:.1f} s, "
              f"independent {tm:.1f} s; squares {info['squares']}, threads {numba.get_num_threads()}", flush=True)
for part in ("high", "low"):
    tp, tm = tot[part]
    print(f"[{part}] total time production {tp:.1f} s, independent {tm:.1f} s, ratio independent/production "
          f"{tm / tp:.3f}", flush=True)
