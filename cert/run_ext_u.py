"""
Runs the lower bounds for T (closed triples) and T2 (triples with one open vertex) with exact union areas
(umode = 1, see verified_ext_u.py) and appends the results to results/verified_log.txt.

  python3 run_ext_u.py T3  <kappa> <c> <kxy_fine> <kxy_coarse> <zeta_split> <zeta_first> <zeta_growth> <zeta_max> <dleg> <nstrip>
        squares of side 2^-(kxy_fine+1) for the zeta cells below the split point, 2^-(kxy_coarse+1) above it
  python3 run_ext_u.py T2p <kappa> <c> <kxy> <zeta_step> <zeta_max> <dstep> <nstrip> <nring>

nstrip is used only when the exact union routine falls back to the strip bound.
The parallel chunk size is set to 1; this changes the distribution of rows over threads, not the results.

The compile cache of Numba does not notice edits of imported files.  This script deletes the cache files of the
directory before it imports the routines, so the compiled code of every run comes from the current source files.
"""
import sys, time, os, glob
for _f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import numba
from verified import zeta_grid
from verified_ext import uniform_grid
from verified_ext_u import T3_lower_u, T2p_lower_u

numba.set_parallel_chunksize(1)
what = sys.argv[1]; kappa = float(sys.argv[2]); c = float(sys.argv[3])
assert 0.0 < kappa < 1.0 and c <= 0.0
t0 = time.time()
if what == "T3":
    kf = int(sys.argv[4]); kc = int(sys.argv[5]); zsplit = float(sys.argv[6])
    zf = float(sys.argv[7]); zg = float(sys.argv[8]); zm = float(sys.argv[9]); dleg = float(sys.argv[10]); nstrip = int(sys.argv[11])
    assert kf >= 2 and kc >= 2 and zf > 0.0 and zg >= 1.0 and dleg > 0.0 and nstrip >= 1
    ze = zeta_grid(zf, zg, zm)
    assert ze[-1] + 1.0 / kappa + 0.1 <= 8.0, "zeta range too large for the strip fallback of the union-area routine"
    isplit = int(np.searchsorted(ze, zsplit))
    assert 1 <= isplit < len(ze) - 1
    lo_part = T3_lower_u(kappa, c, kf, ze[:isplit + 1].copy(), dleg, nstrip, 1)
    t1 = time.time()
    hi_part = T3_lower_u(kappa, c, kc, ze[isplit:].copy(), dleg, nstrip, 1)
    v = float(np.nextafter(lo_part + hi_part, -np.inf))
    line = (f"T3_lower_u exact-union kappa={kappa!r} c={c!r} split at zeta={float(ze[isplit])!r}: h=2^-{kf+1} below ({isplit} cells, value {lo_part!r}, {t1-t0:.0f}s), "
            f"h=2^-{kc+1} above ({len(ze)-1-isplit} cells, last edge {ze[-1]:.6f}, value {hi_part!r}, {time.time()-t1:.0f}s) "
            f"(first {zf}, growth {zg}) dleg={dleg} fallback_strips={nstrip} value={v!r} seconds={time.time()-t0:.0f}")
else:
    kxy = int(sys.argv[4]); zs = float(sys.argv[5]); zm = float(sys.argv[6]); dstep = float(sys.argv[7]); nstrip = int(sys.argv[8]); nring = int(sys.argv[9])
    assert kxy >= 2 and zs > 0.0 and dstep > 0.0 and nstrip >= 1 and nring >= 1
    ze = uniform_grid(zs, zm)
    assert 4.0 * ze[-1] + 1.0 / kappa + 0.1 <= 8.0, "zeta range too large for the strip fallback of the union-area routine"
    v = T2p_lower_u(kappa, c, kxy, ze, dstep, nstrip, nring, 1)
    line = (f"T2p_lower_u exact-union kappa={kappa!r} c={c!r} h=2^-{kxy+1} zeta_cells={len(ze)-1} (step {zs}, last edge {ze[-1]:.6f}) "
            f"dstep={dstep} fallback_strips={nstrip} rings={nring} value={v!r} seconds={time.time()-t0:.0f}")
print(line, flush=True)
with open("results/verified_log.txt", "a") as f:
    f.write(line + "\n")
