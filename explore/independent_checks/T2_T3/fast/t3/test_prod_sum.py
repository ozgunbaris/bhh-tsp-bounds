"""
Summation loss of the production T3 sums and excess of the independent cell values on one coarse grid, as evidence
for the limit MAX_EXCESS of combine_t3.py.

  python3 test_prod_sum.py <kxy> <zeta_step> <zeta_max>

Grid: squares of side h = 2^-(kxy+1) contained in D, level cells [i step, (i+1) step] for i = 0 to n-1 (edges as in
run_t3.py and the production runner), kappa and c the doubles nearest 0.54 and -0.08, d = 0.04, d_theta = 0.005,
umode 2, 1000 strips and 48 rings for the production fallbacks.  Per part (high, low) the script computes
  Pd  the double returned by the production routine T3j_lower_u or T3j_low_lower_u on this grid (archive prod_t3/ of
      the job bhh-t3-c08, through its interface, as in test_coarse.py);
  P   the exact sum 4 PI_LO kappa sum_l h^2 (zeta_{l+1} - zeta_l) sum_Z p(Z, l) over the cells l = 1 to n-1 of the
      production cell values p (psi3j_cell_u, psi3j_low_cell_u through ../../prod_cells.CellEval, set up for this grid
      as in ../../test_prod_interface.py), each double added exactly;
  M   the exact sum of run_t3.t3_sum (independent cell values, the same weights and factor).
It prints (P - Pd)/Pd, the summation loss of production (the double of 4 pi kappa of production may differ from
4 PI_LO kappa by a few units in the last place, about 1e-16 relative); (M - P)/P, the excess of the independent cell
values over the production cell values; and (M - Pd)/Pd, the quantity that combine_t3.py limits on the final grid.
The weighted sum of the production cell values of the level cell l = 0, which run_t3.py does not use for c < 0, is
printed separately.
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
from t3_core import PI_LO              # noqa: E402
import prod_cells as P                 # noqa: E402

numba.set_parallel_chunksize(1)
KAPPA, C, DSTEP, DBIN, NSTRIP, NRING, UMODE = 0.54, -0.08, 0.04, 0.005, 1000, 48, 2
SUB = 1074                             # every double is an integer multiple of 2^-1074


def units(v):
    """the double v as an integer multiple of 2^-1074 (exact)"""
    a, b = float(v).as_integer_ratio()
    return a * ((1 << SUB) // b)


kxy, step, zmax = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
n = R.level_count(step, zmax)
edges = np.array([i * step for i in range(0, n + 1)])
ev = P.CellEval("T3")
ev.p = dict(ev.p)
ev.p["kxy"] = kxy
ev.p["zeta_edges"] = edges
ev.h = 0.5 / (1 << kxy)
ev.delta = P.up(ev.h * P.SQRT2_HALF_HI)
sq = P.squares(kxy)
w = [Fraction(ev.h) ** 2 * (Fraction(float(edges[l + 1])) - Fraction(float(edges[l]))) for l in range(n)]
four_pi_kappa = 4 * Fraction(PI_LO) * Fraction(KAPPA)
P.T3j_lower_u(KAPPA, C, 2, np.array([0.1, 0.11]), DSTEP, DBIN, NSTRIP, NRING, UMODE)        # compilation
P.T3j_low_lower_u(KAPPA, C, 2, np.array([0.1, 0.11]), DSTEP, DBIN, NSTRIP, NRING, UMODE)
print(f"grid h=2^-{kxy + 1} squares {len(sq)} level cells 0 to {n - 1} (step {step!r}, edges {float(edges[0])!r} to "
      f"{float(edges[-1])!r}); cells used 1 to {n - 1}, {len(sq) * (n - 1)} cells per part; threads {numba.get_num_threads()}",
      flush=True)
for part in ("high", "low"):
    t0 = time.time()
    fn = P.T3j_lower_u if part == "high" else P.T3j_low_lower_u
    Pd = fn(KAPPA, C, kxy, edges, DSTEP, DBIN, NSTRIP, NRING, UMODE)
    t_prod = time.time() - t0
    t0 = time.time()
    lev = [0] * n
    negative = 0
    for (ix, ie, x0, x1, e0, e1) in sq:
        ev.set_square(x0, x1, e0, e1)
        for iz in range(n):
            v = float(ev.value(iz, part))
            negative += v < 0
            lev[iz] += units(v)
    t_cells = time.time() - t0
    Pex = four_pi_kappa * sum(w[l] * Fraction(lev[l], 1 << SUB) for l in range(1, n))
    l0 = four_pi_kappa * w[0] * Fraction(lev[0], 1 << SUB)
    M, info = R.t3_sum(part, KAPPA, C, kxy, step, 0, n, DSTEP, DBIN)
    Pdf = Fraction(Pd)
    loss = (Pex - Pdf) / Pdf
    excess = (M - Pex) / Pex
    total = (M - Pdf) / Pdf
    print(f"[{part}] production double {Pd!r} ({t_prod:.0f} s); exact sum of the production cell values "
          f"{R.frac_floor_str(Pex, 25)} ({t_cells:.0f} s, one thread; negative cell values {negative}); independent "
          f"exact sum {R.frac_floor_str(M, 25)} ({info['seconds']:.0f} s)", flush=True)
    print(f"[{part}] production summation loss (P - Pd)/Pd = {float(loss):.4e}; excess of the independent cell values "
          f"(M - P)/P = {float(excess):.4e}; independent sum over production double (M - Pd)/Pd = {float(total):.4e}; "
          f"weighted level cell 0 (not used): production {float(l0):.3e}", flush=True)
