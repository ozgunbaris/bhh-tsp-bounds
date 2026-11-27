"""
Tests of the corrections F1, F2 and F3 of explore/deg_rev_code/REPORT.md in verified_deg.py, run_deg.py and
sum_ranges_deg.py.

F2  atan_hi: 0 for z = 0 and z = -0, pi/2 rounded upward (HALF_PI_HI) for NaN, negative numbers and infinity;
    atan_lo <= atan <= atan_hi and acos_lo <= acos <= acos_hi against 40-digit values (mpmath) on fixed and
    random arguments, the special arguments included.
F1  (a) M_lower: stats[3] equals the number of first squares of the range, for whole runs and for ranges.
    (b) The completion flag detects an iteration that ends early: a compiled parallel loop of the same form as the
        loop of M_lower, with a division by zero in one iteration, either raises an error or returns a count
        below the number of iterations.
    (c) run_deg.py with a stub module in a temporary folder: a correct count gives one log line with the fields
        completed= and code=; a count one too small gives exit code 3, the prefix INCOMPLETE on stderr and no
        log line; a code file that changes during the run gives exit code 3 and no log line; NUMBA_CACHE_DIR
        set gives exit code 2.
    (d) The flag of M_lower itself, on the first squares 10..46 at k = 3: a copy of verified_deg.py in a temporary
        folder gets two injected statements in the parallel loop of M_lower, just before the iteration stores its
        part ("part[t] = acc").  They act only when the stats array has a fifth or sixth entry.  In a subprocess,
        the copy must give
          - with 4 entries (no injection): the value of M_lower bit for bit and the full count;
          - with stats[4] = the iteration of the first square with the largest value (that iteration ends with
            "continue" before it stores its part): the count one below the number of first squares and a value
            below that of M_lower;
          - with stats[5] = the iteration of the second largest first square (a division by zero in a called
            routine): an error, or a count below the number of first squares and a value below that of M_lower.
        A flag that is set before the work of the iteration (instead of as its last statement) fails the second
        requirement.
F3  sum_ranges_deg.main on synthetic logs: a valid cover gives exit code 0 and the sum with a step down after every
    addition; NaN, infinity, values below -1e-300, different code fields, a code field that differs from the
    reference (the code files of this folder, or expect_code=), a wrong completion count, overlapping ranges (also
    ranges that share exactly one square) and different level cells stop the script; values in [-1e-300, 0) (such
    as -5e-324) are added as they are, with a note; a gap gives exit code 4; identical lines count once; lines of
    the old format, lines with trailing text and lines with other constants are ignored.
The script deletes the compile cache of Numba in this folder before it imports verified_deg, and it stops when the
variable NUMBA_CACHE_DIR is set.  The subprocesses of F1 (c) are small Python programs without compilation; the
subprocess of F1 (d) compiles its copy with cache=False (about 30 s).

Usage: python3 test_deg_fixes.py
"""
import sys, os, glob, math, shutil, subprocess, tempfile, io, contextlib, json

HERE = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("NUMBA_CACHE_DIR"):
    print("test_deg_fixes.py: NUMBA_CACHE_DIR is set; unset it", file=sys.stderr)
    sys.exit(2)
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import mpmath as mp
import numba
from numba import njit, prange
import verified_deg as V
import sum_ranges_deg as S

mp.mp.dps = 40
bad = 0


def check(cond, msg):
    global bad
    if not cond:
        bad += 1
        print("  FAIL: " + msg, flush=True)


# ------------------------------------------------------------------------------------------------ F2
print("=== F2: atan_hi and acos_hi at special arguments")
nan = float("nan"); inf = float("inf")
special = [(0.0, 0.0), (-0.0, 0.0), (nan, V.HALF_PI_HI), (-1.0, V.HALF_PI_HI), (-5e-324, V.HALF_PI_HI),
           (-inf, V.HALF_PI_HI), (inf, V.HALF_PI_HI), (1e300, V.HALF_PI_HI)]
for z, want in special:
    got = V.atan_hi(z)
    print("atan_hi(%r) = %r" % (z, got))
    check(got == want, "atan_hi(%r) = %r, expected %r" % (z, got, want))
check(V.acos_hi(nan) == V.PI_HI, "acos_hi(nan)")
check(V.atan_lo(nan) == 0.0 and V.atan_lo(-1.0) == 0.0, "atan_lo at NaN or a negative argument")
print("acos_hi(nan) = %r, atan_lo(nan) = %r, atan_lo(-1) = %r" % (V.acos_hi(nan), V.atan_lo(nan), V.atan_lo(-1.0)))
rng = np.random.default_rng(31)
zs = [5e-324, 1e-300, 1e-20, 1e-8, 0.0625, np.nextafter(0.0625, 1.0), 0.3, 1.0, 2.0, 16.0, 1e8, 1e100, 1.1e100]
zs += [float(10.0 ** rng.uniform(-30, 30)) for _ in range(3000)]
viol = 0
for z in zs:
    a = mp.atan(mp.mpf(z))
    lo, hi = V.atan_lo(z), V.atan_hi(z)
    if not (mp.mpf(lo) <= a <= mp.mpf(hi)):
        viol += 1
vs = [-1.0, -0.999999, -0.5, 0.0, 0.5, 0.999999, 1.0] + [float(rng.uniform(-1, 1)) for _ in range(3000)]
for v in vs:
    a = mp.acos(mp.mpf(v))
    lo, hi = V.acos_lo(v), V.acos_hi(v)
    if not (mp.mpf(lo) <= a <= mp.mpf(hi)):
        viol += 1
print("enclosures of atan (%d arguments) and acos (%d arguments) against 40-digit values: %d violations" % (len(zs), len(vs), viol))
check(viol == 0, "atan or acos enclosure")

# ------------------------------------------------------------------------------------------------ F1 (a)
print("\n=== F1 (a): completion counts of M_lower")
st = np.zeros(4)
for (kappa, c, k, ts, ia0, ia1) in ((0.5, 0.0, 3, 0.0, 0, -1), (0.54, -0.08, 3, 0.04, 0, -1), (0.54, -0.08, 3, 0.04, 10, 47),
                                    (0.54, -0.08, 4, 0.04, 400, 428), (0.5, 0.0, 4, 0.0, 427, -1)):
    ze = np.array([i * 0.02 for i in range(16)])
    v = V.M_lower(kappa, c, k, ze, ts, ia0, ia1, st)
    nc = int(st[2]); a1 = nc if ia1 < 0 else ia1
    print("kappa=%r c=%r k=%d range %d..%d: value %r, completed %d of %d" % (kappa, c, k, ia0, ia1, v, int(st[3]), a1 - ia0))
    check(int(st[3]) == a1 - ia0, "completion count")


# ------------------------------------------------------------------------------------------------ F1 (b)
@njit(cache=False)
def _callee(x):
    return 2.0 / x


@njit(parallel=True, cache=False)
def _loop(den):
    n = den.shape[0]
    part = np.zeros(n)
    fin = np.zeros(n, np.int64)
    for t in prange(n):
        acc = 0.0
        for i in range(3):
            v = _callee(den[t])
            if v > 0.0:
                acc = acc + v
        part[t] = acc
        fin[t] = 1
    s = 0.0
    cnt = 0
    for t in range(n):
        s += part[t]
        cnt += fin[t]
    return s, cnt


print("\n=== F1 (b): completion flags in a parallel loop with a division by zero in one iteration")
numba.set_parallel_chunksize(1)
print("no zero: (sum, count) = %r for 8 iterations" % (_loop(np.ones(8)),))
for pos in (0, 4, 7, 3, 1):
    den = np.ones(8); den[pos] = 0.0
    try:
        s, cnt = _loop(den)
        print("zero at iteration %d: returned normally, count %d of 8" % (pos, cnt))
        check(cnt < 8, "an aborted iteration was counted as completed")
    except Exception as e:
        print("zero at iteration %d: raised %s" % (pos, type(e).__name__))

# ------------------------------------------------------------------------------------------------ F1 (c)
print("\n=== F1 (c): run_deg.py with a stub module")
tmp = tempfile.mkdtemp(prefix="test_deg_fixes_")
try:
    shutil.copy(os.path.join(HERE, "run_deg.py"), tmp)
    for name in ("verified", "verified_ext", "verified_union"):
        with open(os.path.join(tmp, name + ".py"), "w") as f:
            f.write("# stub for test_deg_fixes.py\n")
    with open(os.path.join(tmp, "verified_deg.py"), "w") as f:
        f.write('''# stub for test_deg_fixes.py: M_lower returns a fixed value and a completion count set by STUB_MODE
import os
import verified, verified_ext, verified_union
MODE = os.environ.get("STUB_MODE", "ok")
def disk_cells(k):
    return ([0.0] * 10, [0.0] * 10, [0.0] * 10)
def M_lower(kappa, c, k, ze, tstep, ia0, ia1, st):
    a0 = max(ia0, 0)
    a1 = 10 if (ia1 < 0 or ia1 > 10) else ia1
    st[0] = 5.0; st[1] = 3.0; st[2] = 10.0
    st[3] = (a1 - a0) - (1 if (MODE == "short" and k > 1) else 0)
    if MODE == "change" and k > 1:
        with open(__file__, "a") as fh:
            fh.write("# changed during the run\\n")
    return 1.25e-4 if k > 1 else 0.0
''')
    logp = os.path.join(tmp, "log.txt")
    env = dict(os.environ)
    env.pop("NUMBA_CACHE_DIR", None)

    def run(mode, extra_env=None, args=None):
        e = dict(env); e["STUB_MODE"] = mode
        if extra_env:
            e.update(extra_env)
        a = args if args is not None else ["0.54", "-0.08", "6", "0.005", "0.3", "0.005", "2", "7", "log=" + logp]
        return subprocess.run([sys.executable, os.path.join(tmp, "run_deg.py")] + a, env=e, capture_output=True, text=True)

    r = run("ok")
    lines = open(logp).read().splitlines() if os.path.exists(logp) else []
    print("correct count: exit %d, %d log line(s): %s" % (r.returncode, len(lines), lines[-1][:150] + " ..." if lines else ""))
    check(r.returncode == 0 and len(lines) == 1 and " completed=5 code=verified_deg.py:" in lines[0], "run_deg.py with a correct count")
    r = run("short")
    n2 = len(open(logp).read().splitlines())
    print("count one too small: exit %d, log lines %d, stderr: %s" % (r.returncode, n2, r.stderr.strip().splitlines()[-1]))
    check(r.returncode == 3 and n2 == 1 and "INCOMPLETE M_lower" in r.stderr, "run_deg.py with a wrong count")
    r = run("change")
    n3 = len(open(logp).read().splitlines())
    print("code file changed during the run: exit %d, log lines %d, stderr: %s" % (r.returncode, n3, r.stderr.strip().splitlines()[-1]))
    check(r.returncode == 3 and n3 == 1, "run_deg.py with a changed code file")
    r = run("ok", {"NUMBA_CACHE_DIR": tmp})
    print("NUMBA_CACHE_DIR set: exit %d" % r.returncode)
    check(r.returncode == 2, "run_deg.py with NUMBA_CACHE_DIR")
    r = run("ok", args=["0.54", "-0.08", "6", "0.005", "0.3", "0.005", "7", "2", "nolog"])
    print("range 7..2: exit %d" % r.returncode)
    check(r.returncode == 2, "run_deg.py with a wrong range")
finally:
    shutil.rmtree(tmp, ignore_errors=True)

# ------------------------------------------------------------------------------------------------ F1 (d)
print("\n=== F1 (d): a copy of M_lower in which one iteration ends before its last statement")
ANCHOR = "        part[t] = acc\n"
HEAD = "@njit(parallel=True, cache=True)\ndef M_lower("
INJECT = ("        if stats_out.shape[0] >= 5 and t == int(stats_out[4]):\n"
          "            continue                                 # injected by test_deg_fixes.py: no part, no flag\n"
          "        if stats_out.shape[0] >= 6 and t == int(stats_out[5]):\n"
          "            acc = acc + _injected_error(0.0)         # injected by test_deg_fixes.py: division by zero\n")
ERRF = "@njit(cache=False)\ndef _injected_error(x):\n    return 1.0 / x\n\n\n"
DRIVER = '''# driver of test_deg_fixes.py, F1 (d): M_lower of the patched copy in this folder
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import numba
import verified_deg as W
for name in ("verified_deg", "verified", "verified_ext", "verified_union"):
    if os.path.realpath(os.path.dirname(os.path.abspath(sys.modules[name].__file__))) != os.path.realpath(HERE):
        print(json.dumps({"case": "import", "module": name}), flush=True)
        sys.exit(5)
numba.set_parallel_chunksize(1)
kappa, c, k, ts = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
ia0, ia1, skip, err = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8])
ze = np.array([i * 0.02 for i in range(16)])
for case, n, s4, s5 in (("control", 4, 0, 0), ("skip", 5, skip, 0), ("error", 6, -1, err)):
    st = np.zeros(n)
    if n >= 5:
        st[4] = s4
    if n >= 6:
        st[5] = s5
    try:
        v = W.M_lower(kappa, c, k, ze, ts, ia0, ia1, st)
        print(json.dumps({"case": case, "value": repr(v), "completed": int(st[3])}), flush=True)
    except Exception as e:
        print(json.dumps({"case": case, "exception": type(e).__name__}), flush=True)
'''
src = open(os.path.join(HERE, "verified_deg.py")).read()
n_anchor, n_head = src.count(ANCHOR), src.count(HEAD)
check(n_anchor == 1 and n_head == 1, "verified_deg.py holds the line 'part[t] = acc' %d times and the head of M_lower %d times "
      "(1 and 1 expected)" % (n_anchor, n_head))
if n_anchor == 1 and n_head == 1:
    kappa, c, k, ts, ia0, ia1 = 0.54, -0.08, 3, 0.04, 10, 47
    n_it = ia1 - ia0
    ze = np.array([i * 0.02 for i in range(16)])
    st = np.zeros(4)
    v_full = V.M_lower(kappa, c, k, ze, ts, ia0, ia1, st)
    # the iterations of the two largest first squares: their parts are a large share of the sum
    one = [V.M_lower(kappa, c, k, ze, ts, ia0 + t, ia0 + t + 1, st) for t in range(n_it)]
    order = sorted(range(n_it), key=lambda t: -one[t])
    skip, err = order[0], order[1]
    v_one, v_err = one[skip], one[err]
    print("largest first squares of %d..%d: %d (%r) and %d (%r); M_lower over the range: %r"
          % (ia0, ia1 - 1, ia0 + skip, v_one, ia0 + err, v_err, v_full))
    check(v_one > 0.0 and v_err > 0.0, "two first squares of the range with a positive value")
    tmp = tempfile.mkdtemp(prefix="test_deg_fixes_d_")
    try:
        for name in ("verified.py", "verified_ext.py", "verified_union.py"):
            with open(os.path.join(HERE, name)) as fh:
                txt = fh.read()
            with open(os.path.join(tmp, name), "w") as fh:
                fh.write(txt.replace("cache=True", "cache=False"))
        with open(os.path.join(tmp, "verified_deg.py"), "w") as fh:
            fh.write(src.replace(HEAD, ERRF + HEAD).replace(ANCHOR, INJECT + ANCHOR).replace("cache=True", "cache=False"))
        with open(os.path.join(tmp, "drive.py"), "w") as fh:
            fh.write(DRIVER)
        env = dict(os.environ)
        env.pop("NUMBA_CACHE_DIR", None)
        r = subprocess.run([sys.executable, os.path.join(tmp, "drive.py"), repr(kappa), repr(c), str(k), repr(ts),
                            str(ia0), str(ia1), str(skip), str(err)], cwd=tmp, env=env, capture_output=True, text=True,
                           timeout=3600)
        res = {}
        for l in r.stdout.splitlines():
            if l.startswith("{"):
                d = json.loads(l)
                res[d.get("case")] = d
        print("driver exit code %d" % r.returncode)
        if r.returncode != 0:
            print("driver stderr: " + " | ".join(r.stderr.strip().splitlines()[-3:]))
        ctl, sk, er = res.get("control"), res.get("skip"), res.get("error")
        print("no injection:                           %s" % ctl)
        check(ctl is not None and ctl.get("value") == repr(v_full) and ctl.get("completed") == n_it,
              "the copy without injection reproduces M_lower and its count")
        print("iteration %2d ends before 'part[t] = acc': %s" % (skip, sk))
        check(sk is not None and sk.get("completed") == n_it - 1,
              "an iteration that ends before its last statement must not be counted (count %d expected)" % (n_it - 1))
        sv = float(sk["value"]) if (sk is not None and "value" in sk) else float("nan")
        check(sv < v_full, "the value without the part of iteration %d must lie below the full value" % skip)
        print("division by zero in iteration %2d:       %s" % (err, er))
        if er is None:
            ok_err = r.returncode != 0
        elif "exception" in er:
            ok_err = True
        else:
            ok_err = er.get("completed", n_it) < n_it and float(er.get("value", "nan")) < v_full
        check(ok_err, "a division by zero in one iteration must raise an error, or lower the count and the value")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

# ------------------------------------------------------------------------------------------------ F3
print("\n=== F3: sum_ranges_deg.py on synthetic logs")
CODE = "verified_deg.py:" + "a" * 64 + ",verified.py:" + "b" * 64 + ",verified_ext.py:" + "c" * 64 + ",verified_union.py:" + "d" * 64


def line(a, b, value, n=10, cells=60, last="0.3", code=CODE, done=None, kappa="0.54", c="-0.08", k=6, step="0.005", ts="0.005"):
    done = (b - a + 1) if done is None else done
    return ("M_lower kappa=%s c=%s h=2^-%d zeta_cells=%d (step %s, last edge %s) tstep=%s first_squares=%d..%d of %d "
            "threads=16 value=%s events=100 positive=50 seconds=10 cpu_seconds=160 compile_seconds=20 completed=%d code=%s"
            % (kappa, c, k, cells, step, last, ts, a, b, n, value, done, code))


def summ(lines_, ref=CODE):
    """sum_ranges_deg.main on the lines; ref: the argument expect_code= (None: no argument, reference = this folder)."""
    tf = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False)
    tf.write("\n".join(lines_) + "\n"); tf.close()
    buf = io.StringIO()
    args = ["0.54", "-0.08", "6", "0.005", "0.005"] + ([] if ref is None else ["expect_code=" + ref]) + [tf.name]
    try:
        with contextlib.redirect_stdout(buf):
            rc = S.main(args)
        msg = None
    except SystemExit as e:
        rc, msg = "stop", str(e.code)
    os.unlink(tf.name)
    return rc, msg, buf.getvalue()


def down_sum(vals):
    s = 0.0
    for v in vals:
        s = math.nextafter(s + v, -math.inf)
    return s


def sum_line(outp):
    got = [l for l in outp.splitlines() if l.startswith("sum, rounded downward")]
    return got[0].split()[3] if got else None


good = [line(0, 2, "1.25e-05"), line(3, 6, "3.5e-06"), line(7, 9, "2.0000000000000003e-07")]
rc, msg, outp = summ(good)
print("valid cover: exit %r, sum %s" % (rc, sum_line(outp) if rc != "stop" else msg))
check(rc == 0 and sum_line(outp) == repr(down_sum((1.25e-05, 3.5e-06, 2.0000000000000003e-07))), "valid cover")
rc, msg, outp = summ(good + [good[1], "M_lower kappa=0.54 c=-0.08 h=2^-6 old format line value=1.0", line(0, 9, "1.0", step="0.01")])
print("duplicate line, an old-format line and a line with another level step: exit %r" % rc)
check(rc == 0 and "1 line(s) that begin with \"M_lower kappa=\" but do not match the format of cert/run_deg.py" in outp,
      "duplicates and ignored lines")
rc, msg, outp = summ([good[0], good[1] + " trailing text", good[2]])
print("line with trailing text after the code field: exit %r" % rc)
check(rc == 4 and "do not match the format of cert/run_deg.py" in outp, "a line with trailing text is ignored")
local = S.local_code()
rc, msg, outp = summ([line(0, 2, "1.25e-05", code=local), line(3, 6, "3.5e-06", code=local), line(7, 9, "2e-07", code=local)], ref=None)
print("lines with the code field of the files in this folder, no expect_code=: exit %r" % rc)
check(rc == 0 and "equals the SHA-256 values of the code files in" in outp, "reference = the code files of this folder")
for name, v in (("value -5e-324", "-5e-324"), ("value -1e-300", "-1e-300")):
    rc, msg, outp = summ([line(0, 2, v)] + good[1:])
    want = repr(down_sum((float(v), 3.5e-06, 2.0000000000000003e-07)))
    print("%-24s -> exit %r, sum %s" % (name, rc, sum_line(outp) if rc != "stop" else msg))
    check(rc == 0 and sum_line(outp) == want and ("the value %s is negative" % v) in outp, name + " is added as it is, with a note")
cases = [("NaN value", [line(0, 2, "nan")] + good[1:], CODE, "not a finite number"),
         ("infinite value", [line(0, 2, "inf")] + good[1:], CODE, "not a finite number"),
         ("negative value", [line(0, 2, "-1e-09")] + good[1:], CODE, "not a finite number"),
         ("value below -1e-300", [line(0, 2, "-1.0000000000000002e-300")] + good[1:], CODE, "not a finite number"),
         ("other code field", [line(0, 2, "1.25e-05", code=CODE.replace("a" * 64, "e" * 64))] + good[1:], CODE, "different sets"),
         ("code not of this folder", good, None, "differs from the SHA-256 values of the code files"),
         ("code not expect_code=", good, CODE.replace("b" * 64, "f" * 64), "differs from the code field given by expect_code="),
         ("wrong completion count", [line(0, 2, "1.25e-05", done=2)] + good[1:], CODE, "completed first squares"),
         ("overlap", good + [line(6, 8, "1e-07")], CODE, "overlap"),
         ("one shared square", [line(0, 2, "1.25e-05"), line(2, 6, "3.5e-06"), line(7, 9, "2e-07")], CODE, "overlap at first square 2"),
         ("one shared last square", [line(0, 2, "1.25e-05"), line(3, 7, "3.5e-06"), line(7, 9, "2e-07")], CODE, "overlap at first square 7"),
         ("other level cells", [line(0, 2, "1.25e-05", cells=59)] + good[1:], CODE, "same level cells"),
         ("range outside the list", [line(0, 2, "1.25e-05"), line(3, 6, "3.5e-06"), line(7, 10, "2e-07")], CODE, "does not lie in the list")]
for name, ls, ref, key in cases:
    rc, msg, outp = summ(ls, ref)
    print("%-24s -> %s" % (name, ("stop: " + msg.splitlines()[0]) if rc == "stop" else "exit %r" % rc))
    check(rc == "stop" and key in msg, name)
rc, msg, outp = summ([good[0], good[2]])
print("gap (squares 3..6 missing) -> exit %r; %s" % (rc, [l for l in outp.splitlines() if l.startswith("NOTE")]))
check(rc == 4, "gap")

print("\nRESULT: %s" % ("PASS" if bad == 0 else "FAIL (%d)" % bad))
sys.exit(0 if bad == 0 else 1)
