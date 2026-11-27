"""
Runs the verified lower bound verified_g4j.V4_core for the joint group term
    W = V4' - E^o[M(o); Q(o) is a closed group]
(Proposition "The integral W" of explore/joint_lemma/prover_B/joint_lemma.tex) and prints one line with the value as
a full double, the parameters and the wall time.  The line is appended to results/run_g4j_log.txt in this directory
(run_g4j_log.txt when there is no folder results) unless the last argument is "nolog".
This script is cert/run_g4.py with verified_g4j in the place of verified_g4, the label W_lower, the log file
run_g4j_log.txt and the further field value_hex.

  python3 run_g4j.py <kappa> <c> <n> <q> <s> [<r_first> <r_last> <ratio>] [nolog]

  n : the coarse squares have side h = 1/n (area bound);  q : q x q fine squares per coarse square (bound of
      Delta' minus the degree terms);  s : s x s sub-squares per fine square (volume inside Dom).
  c = 0 : the size is integrated in closed form and no further argument is needed.
  c < 0 : the size is cut at the edges r_first, r_first * ratio, r_first * ratio^2, ... up to the first edge at
          or above r_last; the part of the integral outside these edges is dropped.
          With c = 0 and the three size arguments the routine uses the size intervals as well (a test).
Fields of the value: value is the double returned by V4_core, printed as the shortest decimal that reads back as
that double (this decimal can lie above the double by less than half a unit in the last place); value_hex is the
same double in hexadecimal, which is exact; value_quote is the next double below value, and its printed decimal lies
below the returned double, so it can be quoted as a lower bound of W.
The script deletes the compile cache of Numba in this directory before it imports the routines, and it compiles
them with a call on a grid of 4 squares before the timed run.  "seconds" is the wall time of the run itself and
"cpu_seconds" is the processor time of all threads during the run.
The number of threads is set by the environment variable NUMBA_NUM_THREADS.
"""
import sys, time, os, glob, math


def stop(msg):
    print("run_g4j.py: " + msg, file=sys.stderr, flush=True)
    sys.exit(2)


if os.environ.get("NUMBA_CACHE_DIR"):
    stop("NUMBA_CACHE_DIR is set; unset it")
_here = os.path.dirname(os.path.abspath(__file__))
for _f in glob.glob(os.path.join(_here, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import numba
from verified_g4j import V4_core, r_grid_geom

numba.set_parallel_chunksize(1)
args = sys.argv[1:]
log = True
if args and args[-1] == "nolog":
    log = False; args = args[:-1]
if len(args) not in (5, 8):
    stop("usage: run_g4j.py <kappa> <c> <n> <q> <s> [<r_first> <r_last> <ratio>] [nolog]")
kappa = float(args[0]); c = float(args[1]); n = int(args[2]); q = int(args[3]); s = int(args[4])
if not (0.0 < kappa < 1.0 and c <= 0.0 and n >= 4 and q >= 1 and s >= 1 and n * q * s <= 8192 and n <= 4000):
    stop("an argument is out of range (n <= 4000 keeps the cell codes distinct)")
if len(args) > 5:
    rf = float(args[5]); rl = float(args[6]); ratio = float(args[7])
    if not (0.0 < rf < rl and ratio > 1.0):
        stop("the size grid is invalid")
    re = r_grid_geom(rf, rl, ratio); rmode = 1
    rtxt = f"size_intervals={len(re)-1} (first edge {float(re[0])!r}, ratio {ratio!r}, last edge {float(re[-1]):.6f})"
else:
    if c != 0.0:
        stop("c < 0 needs the three arguments of the size grid")
    re = np.array([0.0, 1.0]); rmode = 0
    rtxt = "size=closed_form"
tc = time.time()
V4_core(kappa, c, 4, 1, 1, re[:2].copy(), rmode, 1000)          # compiles the routines; the result is not used
tc = time.time() - tc
t0 = time.time(); p0 = time.process_time()
v, info = V4_core(kappa, c, n, q, s, re, rmode, 1000)
wall = time.time() - t0; cpu = time.process_time() - p0
vol = info[3] / float(n * q * s) ** 4
line = (f"W_lower kappa={kappa!r} c={c!r} h=1/{n} q={q} s={s} {rtxt} threads={numba.get_num_threads()} "
        f"coarse_cells={int(info[0])} positive={int(info[1])} fine_cells={int(info[2])} volume={vol:.6f} "
        f"union_cases={[int(x) for x in info[4:10]]} value={v!r} value_hex={float(v).hex()} "
        f"value_quote={math.nextafter(v, -math.inf)!r} seconds={wall:.1f} cpu_seconds={cpu:.1f} compile_seconds={tc:.0f}")
print(line, flush=True)
if log:
    with open(os.path.join(_here, "results", "run_g4j_log.txt") if os.path.isdir(os.path.join(_here, "results")) else os.path.join(_here, "run_g4j_log.txt"), "a") as f:
        f.write(line + "\n")
