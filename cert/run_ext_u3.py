"""
Runs the lower bound for the integral T3 of the term of the triples with two closed vertices and at least two
outside points near the open vertex, with the routines of verified_ext_u3.py.

  python3 run_ext_u3.py <kappa> <c> <kxy> <zeta_step> <zeta_max> <dstep> <dbin> <nstrip> <nring> [<zeta_min>] [nolog]
                        [umode=0|1|2] [part=high|low]

kxy sets the side h = 2^-(kxy+1) of the squares in the shape domain.  The zeta cells are [i*step, (i+1)*step] for
the integers i0 <= i < i1.  The number i1 is the integer nearest to zeta_max/step when the quotient lies within
1e-9 of an integer, and the next integer above the quotient otherwise.  zeta_min must be a multiple of the step, and
i0 is that multiple (0 without zeta_min).  Two runs with the same step, one up to zeta_max = z and one from
zeta_min = z, therefore use disjoint sets of cells when z is a multiple of the step, and the sum of their values,
rounded downward, is a lower bound for the integral over both ranges.  The printed line gives i0, i1 and both edges.
dstep is the width of the strips in tau_e, dbin the width of the bins in delta = d_3(q)/r, nstrip the number of
strips of the strip bound for union areas, nring the number of rings of a ring sum for a free area.
umode (default 2): 0 strip bound for unions; 1 exact unions and ring sums for the free areas; 2 exact unions and
exact free areas.  part (default high): high is the part d_3(q) >= n_q (routine T3j_lower_u), low the part
d_3(q) < n_q (routine T3j_low_lower_u).  The two parts are disjoint, so their values may be added.

The script prints one line with the value as a full double, the wall time and the processor time of all threads.
Both times exclude the compilation, which a call on a small grid triggers before the timed call.  It appends the line to
results/verified_log.txt next to this script when the folder results exists and the argument nolog is absent.
The script deletes the compile cache of Numba in its folder before it imports the routines, and it stops when the
variable NUMBA_CACHE_DIR is set, because a cache in another folder could hold code of earlier source files.
Every wrong argument ends the run with a message; the script uses no assert statement.
"""
import sys, time, os, glob, math


def stop(msg):
    print("run_ext_u3.py: " + msg, file=sys.stderr, flush=True)
    sys.exit(2)


HERE = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("NUMBA_CACHE_DIR"):
    stop("NUMBA_CACHE_DIR is set; unset it, so that the compile cache lies in the folder that this script cleans")
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import numba
from verified_ext_u3 import T3j_lower_u, T3j_low_lower_u

numba.set_parallel_chunksize(1)
args = sys.argv[1:]
opts = {}
for a in args:
    if "=" in a:
        key, val = a.split("=", 1)
        if key not in ("umode", "part"):
            stop("unknown option " + key)
        opts[key] = val
args = [a for a in args if "=" not in a]
log = True
if args and args[-1] == "nolog":
    log = False; args = args[:-1]
if not (9 <= len(args) <= 10):
    stop("nine or ten positional arguments are required")
if opts.get("umode", "2") not in ("0", "1", "2"):
    stop("umode must be 0, 1 or 2")
umode = int(opts.get("umode", "2")); part = opts.get("part", "high")
if part not in ("high", "low"):
    stop("part must be high or low")
kappa = float(args[0]); c = float(args[1])
kxy = int(args[2]); zs = float(args[3]); zm = float(args[4]); dstep = float(args[5]); dbin = float(args[6])
nstrip = int(args[7]); nring = int(args[8])
zmin = float(args[9]) if len(args) > 9 else 0.0
if not (0.0 < kappa < 1.0 and c <= 0.0):
    stop("the routines require 0 < kappa < 1 and c <= 0")
if not (kxy >= 2 and zs > 0.0 and dstep > 0.0 and dbin > 0.0 and nstrip >= 1 and nring >= 1 and 0.0 <= zmin < zm):
    stop("a grid argument is out of range")
# level grid by cell indices
q1 = zm / zs
i1 = int(round(q1)) if abs(q1 - round(q1)) <= 1e-9 * max(1.0, abs(q1)) else int(math.ceil(q1))
q0 = zmin / zs
i0 = int(round(q0))
if abs(q0 - i0) > 1e-9 * max(1.0, abs(q0)):
    stop("zeta_min must be a multiple of the step")
if not (0 <= i0 < i1):
    stop("the level range holds no cell")
ze = np.array([i * zs for i in range(i0, i1 + 1)])
# Radii of the union routines.  A term has a positive weight only if each radius at a closed vertex is below
# rho plus the upper side bound, hence below 2 + 3 delta with delta = h sqrt(2)/2 (code review of 24 November 2026,
# largest radius 1.999 in the replayed runs).  The strip bound of the union routine needs radii of at most 8.
h = 0.5 / (1 << kxy)
if not (2.0 + 3.0 * (h * 0.7071067811865477) <= 8.0):
    stop("the squares are too large for the strip bound of the union-area routine")
# compile the routines by a call on one zeta cell of the coarsest grid, so that the times below exclude the compilation
_warm = np.array([0.1, 0.11])
T3j_lower_u(kappa, c, 2, _warm, dstep, dbin, nstrip, nring, umode)
T3j_low_lower_u(kappa, c, 2, _warm, dstep, dbin, nstrip, nring, umode)
t0 = time.time(); c0 = time.process_time()
if part == "high":
    v = T3j_lower_u(kappa, c, kxy, ze, dstep, dbin, nstrip, nring, umode)
    name = "T3j_lower_u"
else:
    v = T3j_low_lower_u(kappa, c, kxy, ze, dstep, dbin, nstrip, nring, umode)
    name = "T3j_low_lower_u"
line = (f"{name} umode={umode} kappa={kappa!r} c={c!r} h=2^-{kxy+1} zeta_cells={len(ze)-1} (step {zs!r}, cells {i0} to {i1-1}, "
        f"first edge {float(ze[0])!r}, last edge {float(ze[-1])!r}) dstep={dstep} dbin={dbin} strips={nstrip} rings={nring} "
        f"threads={numba.get_num_threads()} value={v!r} seconds={time.time()-t0:.0f} cpu_seconds={time.process_time()-c0:.0f}")
print(line, flush=True)
resdir = os.path.join(HERE, "results")
if log and os.path.isdir(resdir):
    with open(os.path.join(resdir, "verified_log.txt"), "a") as f:
        f.write(line + "\n")
