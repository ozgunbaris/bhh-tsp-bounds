"""
Runs the lower bound of the claim term E°[C(o)] with the routine claim_lower of verified_claim.py on a range of first
squares (a shard) and logs one line.

  python3 run_claim.py <mode> <kappa> <c> <k> <zeta_step> <zeta_max> <tstep> <b0> [<ia0> <ia1>] [nolog | log=<file>]

mode 1 = Mfc.5t (DESIGN_MFT.md Option 1), 2 = Mft (Option 3), 0 = M with the phase-1 rule (equal to cert/run_deg.py bit
for bit).  k sets the side h = 2^-k of the squares; the level cells are [i*step, (i+1)*step] for 0 <= i < i1 (i1 as in
cert/run_deg.py); tstep is the step of the size bins in -c/(2 kappa D) (pass 0 for c = 0); b0 is the first size bin (1
as in phase 1; a larger b0 leaves out the sizes above D_(b0-1), which only lowers the sum).  ia0 <= ia < ia1 restricts
the first square to a range of the list verified_deg.disk_cells(k) (default: the whole list).  Runs on disjoint ranges
that cover the list are added by sum_claim.py; their sum, rounded downward, is a lower bound of E°[C(o)].

The line holds the value as a full double, the numbers of cell events (cells with a usable box), positive cells, usable
boxes and positive boxes, the wall and CPU seconds (all threads; compilation excluded), the compile seconds, the
number of completed first squares and the SHA-256 values of the five code files.  It is printed and appended to
results/claim_log.txt (claim_log.txt when the folder results does not exist), to log=<file>, or to no file (nolog).
Production rules copied from cert/run_deg.py (corrections F1 and F3 of phase 1):
  - a range whose completion count differs from ia1 - ia0 is printed to stderr with the prefix INCOMPLETE, nothing is
    logged, exit code 3;
  - the code files must be imported from this folder and must not change during the run (exit code 3 otherwise);
  - the Numba compile cache of this folder is deleted before the import, and NUMBA_CACHE_DIR must not be set;
  - every wrong argument ends the run with a message and exit code 2.
"""
import sys, time, os, glob, math, hashlib


def stop(msg, code=2):
    print("run_claim.py: " + msg, file=sys.stderr, flush=True)
    sys.exit(code)


HERE = os.path.dirname(os.path.abspath(__file__))
CODE_MODULES = ("verified_claim", "verified_deg", "verified", "verified_ext", "verified_union")


def code_hashes():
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
from verified_claim import claim_lower, NSTATS
from verified_deg import disk_cells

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
if len(args) not in (8, 10):
    stop("eight or ten positional arguments are required")
try:
    mode = int(args[0]); kappa = float(args[1]); c = float(args[2]); k = int(args[3]); zs = float(args[4])
    zm = float(args[5]); tstep = float(args[6]); b0 = int(args[7])
    ia0 = int(args[8]) if len(args) == 10 else 0
    ia1 = int(args[9]) if len(args) == 10 else -1
except ValueError:
    stop("an argument is not a number")
if mode not in (0, 1, 2):
    stop("mode must be 0 (M, phase-1 rule), 1 (Mfc.5t) or 2 (Mft)")
if not (0.0 < kappa < 1.0 and c <= 0.0):
    stop("the routine requires 0 < kappa < 1 and c <= 0")
if not (1 <= k <= 12 and zs > 0.0 and 0.0 < zm <= 4.0):
    stop("a grid argument is out of range")
if c < 0.0 and not (tstep > 1e-6):
    stop("tstep must be positive for c < 0")
if b0 < 1:
    stop("b0 must be at least 1")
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
    logfile = os.path.join(_d, "claim_log.txt") if os.path.isdir(_d) else os.path.join(HERE, "claim_log.txt")
st = np.zeros(NSTATS)
tc = time.time()
claim_lower(mode, kappa, c, 1, np.array([0.1, 0.11]), tstep if c < 0.0 else 0.0, b0, 0, -1, st)     # compilation
tc = time.time() - tc
st[:] = 0.0
t0 = time.time(); c0 = time.process_time()
v = claim_lower(mode, kappa, c, k, ze, tstep if c < 0.0 else 0.0, b0, ia0, ia1, st)
wall = time.time() - t0; cpu = time.process_time() - c0
done = int(st[3])
line = (f"claim_lower mode={mode} kappa={kappa!r} c={c!r} h=2^-{k} zeta_cells={len(ze)-1} (step {zs!r}, last edge "
        f"{float(ze[-1])!r}) tstep={tstep!r} b0={b0} first_squares={ia0}..{ia1-1} of {ncell} "
        f"threads={numba.get_num_threads()} value={v!r} events={int(st[0])} positive={int(st[1])} boxes={int(st[4])} "
        f"positive_boxes={int(st[5])} seconds={wall:.0f} cpu_seconds={cpu:.0f} compile_seconds={tc:.0f} "
        f"completed={done} code={CODE}")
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
