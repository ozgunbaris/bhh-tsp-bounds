"""
Runs the lower bound for the integral of the term of the triples with one open vertex with the routine
verified_ext_u2.T2p_lower_u2 (exact union areas) and appends the result to results/verified_log.txt.

  python3 run_ext_u2.py <ce> <kappa> <c> <kxy> <zeta_step> <zeta_max> <dstep> <nstrip> <nring> [<zeta_min>] [nolog]

ce = 2 : term min{w(e,f), w(f,q), w(e,q)};  ce = 4 : the halved third entry of the first version of Section 8.
The zeta cells are [i*step, (i+1)*step].  Without zeta_min the run uses all cells from 0 to the first edge at or
above zeta_max.  With zeta_min, which must be a multiple of the step, it uses only the cells above zeta_min; the
value of such a run and the value of the run that ends at zeta_min are lower bounds for disjoint parts of the
integral, and their sum, rounded downward, is a lower bound for the integral over both ranges.
The script deletes the compile cache of Numba in this directory before it imports the routines.
With the last argument "nolog" the result is printed and not appended to the log.
"""
import sys, time, os, glob
for _f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import numba
from verified_ext import uniform_grid
from verified_ext_u2 import T2p_lower_u2

numba.set_parallel_chunksize(1)
args = sys.argv[1:]
log = True
if args and args[-1] == "nolog":
    log = False; args = args[:-1]
ce = float(args[0]); kappa = float(args[1]); c = float(args[2])
kxy = int(args[3]); zs = float(args[4]); zm = float(args[5]); dstep = float(args[6]); nstrip = int(args[7]); nring = int(args[8])
zmin = float(args[9]) if len(args) > 9 else 0.0
assert ce in (2.0, 4.0) and 0.0 < kappa < 1.0 and c <= 0.0
assert kxy >= 2 and zs > 0.0 and dstep > 0.0 and nstrip >= 1 and nring >= 1 and 0.0 <= zmin < zm
ze = uniform_grid(zs, zm)
i0 = int(round(zmin / zs))
assert abs(ze[i0] - zmin) <= 1e-12 * max(1.0, zmin), "zeta_min must be a multiple of the step"
ze = ze[i0:].copy()
# Sufficient condition for all radii to stay below the limit 8 of the strip bound on the grids used here.  In the
# exact-union mode of this run the union-area routine tests the limit itself, so validity does not depend on it.
assert 4.0 * ze[-1] + 1.0 / kappa + 0.1 <= 8.0, "zeta range too large for the strip fallback of the union-area routine"
t0 = time.time()
v = T2p_lower_u2(kappa, c, ce, kxy, ze, dstep, nstrip, nring, 1)
line = (f"T2p_lower_u2 exact-union ce={ce!r} kappa={kappa!r} c={c!r} h=2^-{kxy+1} zeta_cells={len(ze)-1} (step {zs}, first edge {float(ze[0])!r}, "
        f"last edge {ze[-1]:.6f}) dstep={dstep} fallback_strips={nstrip} rings={nring} threads={numba.get_num_threads()} "
        f"value={v!r} seconds={time.time()-t0:.0f}")
print(line, flush=True)
if log:
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "verified_log.txt"), "a") as f:
        f.write(line + "\n")
