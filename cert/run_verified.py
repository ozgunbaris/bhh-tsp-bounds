"""
Runs one piece of the verified computation and appends the result to results/verified_log.txt

  python3 run_verified.py J <k> <kappa> <c> <kexp>            upper bound for J (k = 2 or 3)
  python3 run_verified.py R <kappa> <c> <kxy> <nstrip>        lower bound for Ref (k = 3 rule)
"""
import sys, time
import numpy as np
from verified import J_upper, Ref_lower, tau_grid

what = sys.argv[1]
t0 = time.time()
if what == "J":
    k = int(sys.argv[2]); kappa = float(sys.argv[3]); c = float(sys.argv[4]); kexp = int(sys.argv[5])
    v = J_upper(kappa, c, k, kexp)
    line = f"J_upper k={k} kappa={kappa!r} c={c!r} grid={3*(1<<kexp)}x{1<<(kexp+1)} value={v!r} seconds={time.time()-t0:.0f}"
else:
    kappa = float(sys.argv[2]); c = float(sys.argv[3]); kxy = int(sys.argv[4]); nstrip = int(sys.argv[5])
    edges = tau_grid(0.004 * 64 / (1 << kxy), 1.01 ** (64 / (1 << kxy)), 6.0)
    v = Ref_lower(kappa, c, kxy, edges, nstrip)
    line = f"Ref_lower kappa={kappa!r} c={c!r} h=2^-{kxy+1} tau_cells={len(edges)-1} strips={nstrip} value={v!r} seconds={time.time()-t0:.0f}"
print(line, flush=True)
with open("results/verified_log.txt", "a") as f:
    f.write(line + "\n")
