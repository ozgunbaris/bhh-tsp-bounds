"""
Runs the lower bound for Mbar = E^o[M(o)], the mean of the local degree term, with the routine M_lower of
verified_deg.py.

  python3 run_deg.py <kappa> <c> <k> <zeta_step> <zeta_max> <tstep> [<ia0> <ia1>] [nolog | log=<file>]

k sets the side h = 2^-k of the squares for xi1 and xi2.  The level cells are [i*step, (i+1)*step] for
0 <= i < i1, where i1 is the integer nearest to zeta_max/step when the quotient lies within 1e-9 of an integer and
the next integer above the quotient otherwise.  The level variable is eta = x / (2 kappa D).  tstep is the step of
the size bins in -c/(2 kappa D); it is not used for c = 0 (pass 0).  ia0 and ia1 restrict the first square to the
squares ia0 <= ia < ia1 of the list of verified_deg.disk_cells(k); runs on disjoint ranges that together cover the
list may be added with sum_ranges_deg.py, and the sum, rounded downward, is a lower bound of Mbar.  Without ia0
and ia1 the run covers the whole list.

The script prints one line with the value as a full double, the numbers of evaluated and positive cell events,
the wall time, the processor time of all threads, the compile time, the number of completed first squares and the
SHA-256 values of verified_deg.py and of the files of this folder that it imports (verified.py, verified_ext.py,
verified_union.py).  The wall and processor times exclude the compilation, which a call on a small grid triggers
before the timed call.  The script appends the line to results/deg_log.txt in this folder (to deg_log.txt in this
folder when the folder results does not exist), to the file named by log=<file>, or to no file (nolog).

Production copy of explore/deg_impl/run_deg.py with the corrections F1 and F3 of explore/deg_rev_code/REPORT.md:
  - M_lower counts the iterations of its parallel loop that reached their last statement (stats[3]).  When the
    count differs from ia1 - ia0, the script writes the line with the prefix INCOMPLETE to stderr, appends nothing
    to the log and stops with exit code 3 (F1).
  - The line carries the field code=... with the SHA-256 values of the four code files (F3).  The modules must be
    imported from this folder, and the values must be the same before the import and after the run; otherwise
    the script stops with exit code 3 and appends nothing.
  - The script deletes the compile cache of Numba in this folder before it imports the routines, and it stops
    when the variable NUMBA_CACHE_DIR is set.
The value itself is computed as in the original.  Every wrong argument ends the run with a message and exit code
2; the script uses no assert statement.
"""
import sys, time, os, glob, math, hashlib


def stop(msg, code=2):
    print("run_deg.py: " + msg, file=sys.stderr, flush=True)
    sys.exit(code)


HERE = os.path.dirname(os.path.abspath(__file__))
CODE_MODULES = ("verified_deg", "verified", "verified_ext", "verified_union")


def code_hashes():
    """'verified_deg.py:<sha256>,verified.py:<sha256>,...' for the code files in this folder."""
    parts = []
    for name in CODE_MODULES:
        path = os.path.join(HERE, name + ".py")
        try:
            with open(path, "rb") as fh:
                parts.append(name + ".py:" + hashlib.sha256(fh.read()).hexdigest())
        except OSError:
            stop("cannot read " + path)
    return ",".join(parts)


if os.environ.get("NUMBA_CACHE_DIR"):
    stop("NUMBA_CACHE_DIR is set; unset it, so that the compile cache lies in the folder that this script cleans")
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
CODE = code_hashes()
import numpy as np
import numba
from verified_deg import M_lower, disk_cells

for _name in CODE_MODULES:
    _mod = sys.modules.get(_name)
    if _mod is None or os.path.realpath(os.path.dirname(os.path.abspath(_mod.__file__))) != os.path.realpath(HERE):
        stop("the module %s was not imported from %s" % (_name, HERE), 3)

numba.set_parallel_chunksize(1)
args = sys.argv[1:]
log = True
logfile = None
if args and args[-1] == "nolog":
    log = False
    args = args[:-1]
elif args and args[-1].startswith("log="):
    logfile = args[-1][4:]
    args = args[:-1]
    if not logfile:
        stop("log= needs a file name")
if len(args) not in (6, 8):
    stop("six or eight positional arguments are required")
try:
    kappa = float(args[0]); c = float(args[1]); k = int(args[2]); zs = float(args[3]); zm = float(args[4])
    tstep = float(args[5])
    ia0 = int(args[6]) if len(args) == 8 else 0
    ia1 = int(args[7]) if len(args) == 8 else -1
except ValueError:
    stop("an argument is not a number")
if not (0.0 < kappa < 1.0 and c <= 0.0):
    stop("the routine requires 0 < kappa < 1 and c <= 0")
if not (1 <= k <= 12 and zs > 0.0 and 0.0 < zm <= 4.0):
    stop("a grid argument is out of range")
if c < 0.0 and not (tstep > 1e-6):
    stop("tstep must be positive for c < 0")
q1 = zm / zs
i1 = int(round(q1)) if abs(q1 - round(q1)) <= 1e-9 * max(1.0, abs(q1)) else int(math.ceil(q1))
if i1 < 1:
    stop("the level range holds no cell")
ze = np.array([i * zs for i in range(0, i1 + 1)])
ncell = len(disk_cells(k)[0])
if ia1 < 0:
    ia1 = ncell
if not (0 <= ia0 < ia1 <= ncell):
    stop("the range of first squares must satisfy 0 <= ia0 < ia1 <= %d" % ncell)
if log and logfile is None:
    _d = os.path.join(HERE, "results")
    logfile = os.path.join(_d, "deg_log.txt") if os.path.isdir(_d) else os.path.join(HERE, "deg_log.txt")
st = np.zeros(4)
tc = time.time()
M_lower(kappa, c, 1, np.array([0.1, 0.11]), tstep if c < 0.0 else 0.0, 0, -1, st)     # compilation
tc = time.time() - tc
st[:] = 0.0
t0 = time.time(); c0 = time.process_time()
v = M_lower(kappa, c, k, ze, tstep if c < 0.0 else 0.0, ia0, ia1, st)
wall = time.time() - t0; cpu = time.process_time() - c0
done = int(st[3])
line = (f"M_lower kappa={kappa!r} c={c!r} h=2^-{k} zeta_cells={len(ze)-1} (step {zs!r}, last edge {float(ze[-1])!r}) "
        f"tstep={tstep!r} first_squares={ia0}..{ia1-1} of {ncell} threads={numba.get_num_threads()} "
        f"value={v!r} events={int(st[0])} positive={int(st[1])} seconds={wall:.0f} "
        f"cpu_seconds={cpu:.0f} compile_seconds={tc:.0f} completed={done} code={CODE}")
if done != ia1 - ia0:
    print("INCOMPLETE " + line, file=sys.stderr, flush=True)
    stop("only %d of the %d first squares of the range reached the end of their loop iteration; nothing was logged"
         % (done, ia1 - ia0), 3)
if code_hashes() != CODE:
    print("CHANGED " + line, file=sys.stderr, flush=True)
    stop("a code file changed between the import and the end of the run; nothing was logged", 3)
print(line, flush=True)
if log:
    with open(logfile, "a") as f:
        f.write(line + "\n")
