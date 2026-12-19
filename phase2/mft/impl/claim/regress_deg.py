"""
Regression values of verified_deg.py: full doubles for a comparison before and after an edit of the code and
between machines.

The script prints
  8 values of M_lower on small grids (both sets of constants, whole lists and ranges of first squares),
  24 values of single cells (verified_deg.single_cell), with their radii and count limits,
  12 enclosures of union areas (verified_deg.union_enclosure),
  the enclosures of the size integrals for 6 parameter sets (verified_deg.g_bounds).
All inputs are fixed numbers or come from a generator with a fixed seed.  The line "digest" is the SHA-256 value
of all printed numbers.  Two runs agree bit for bit when their digests agree.

Production copy of explore/deg_impl/regress_deg.py.  The value lines and the digest are formed as in the original,
so the digest can be compared with explore/deg_impl/logs/regress_deg.out
(8d2df7b82c5d772ae5178838138b914fc71d8f0be0a5460b8295a6ed96b1eaa2, Apple arm64, Numba 0.62.1).  Lines after the
digest are not part of it: the completion counts of M_lower (correction F1 of explore/deg_rev_code/REPORT.md; each
must equal the number of first squares of its range), the SHA-256 values of the code files, and, with the argument
expect=<digest>, the comparison with that digest.  The exit code is 1 when a count is wrong or the digest differs
from the expected one.
The script deletes the compile cache of Numba in this folder before it imports the routines, and it stops when the
variable NUMBA_CACHE_DIR is set.

Usage: python3 regress_deg.py [expect=<digest>]
"""
import sys, os, glob, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("NUMBA_CACHE_DIR"):
    print("regress_deg.py: NUMBA_CACHE_DIR is set; unset it", file=sys.stderr)
    sys.exit(2)
expect = None
for a in sys.argv[1:]:
    if a.startswith("expect="):
        expect = a[7:]
    else:
        print("regress_deg.py: unknown argument " + a, file=sys.stderr)
        sys.exit(2)
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import verified_deg as V

lines = []


def out(s):
    lines.append(s)
    print(s, flush=True)


st = np.zeros(4)
counts = []
runs = [
    (0.5, 0.0, 2, 0.02, 0.3, 0.0, 0, -1),
    (0.5, 0.0, 3, 0.01, 0.3, 0.0, 0, -1),
    (0.5, 0.0, 4, 0.02, 0.3, 0.0, 100, 160),
    (0.5, 0.0, 5, 0.02, 0.2, 0.0, 700, 712),
    (0.54, -0.08, 2, 0.02, 0.3, 0.02, 0, -1),
    (0.54, -0.08, 3, 0.02, 0.3, 0.02, 0, -1),
    (0.54, -0.08, 4, 0.02, 0.3, 0.04, 200, 240),
    (0.55, -0.12, 3, 0.02, 0.3, 0.03, 0, -1),
]
for (kappa, c, k, zs, zm, ts, ia0, ia1) in runs:
    n = int(round(zm / zs))
    ze = np.array([i * zs for i in range(n + 1)])
    st[:] = 0.0
    v = V.M_lower(kappa, c, k, ze, ts, ia0, ia1, st)
    out("M_lower kappa=%r c=%r k=%d step=%r cells=%d tstep=%r range=%d..%d value=%r events=%d positive=%d"
        % (kappa, c, k, zs, n, ts, ia0, ia1, v, int(st[0]), int(st[1])))
    nc = int(st[2])
    a0 = ia0 if ia0 > 0 else 0
    a1 = nc if (ia1 < 0 or ia1 > nc) else ia1
    counts.append((int(st[3]), a1 - a0))

rng = np.random.default_rng(20261124)
info = np.zeros(13)
count = 0
tries = 0
while count < 24 and tries < 100000:
    tries += 1
    cneg = (count % 2 == 1)
    kappa = 0.54 if cneg else 0.5
    k = 4 + (count % 4)
    h = 1.0 / (1 << k)
    n = 1 << k
    i1, j1, i2, j2 = (int(x) for x in rng.integers(-n, n, 4))
    a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h)
    a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h)
    z1 = float(int(rng.integers(1, 20))) * 0.01
    if cneg:
        b = int(rng.integers(4, 16))
        D0 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * b) * 0.01)))
        D1 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * (b - 1)) * 0.01)))
        tsh = float(V.up(0.08 / V.dn(kappa * D0)))
        gm = 1
    else:
        D0 = 0.0; D1 = 1e300; tsh = 0.0; gm = 0
    v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, info)
    if v <= 0.0:
        continue
    out("cell kappa=%r h=2^-%d a1=%r a2=%r z1=%r t=%r D0=%r D1=%r value=%r rl=%r ru=%r kl=%r ku=%r"
        % (kappa, k, a1, a2, z1, tsh, D0, D1, v, tuple(float(x) for x in info[0:3]), tuple(float(x) for x in info[3:6]),
           tuple(int(x) for x in info[6:9]), tuple(int(x) for x in info[9:12])))
    count += 1

o2 = np.zeros(2)
for it in range(12):
    n = 2 + it % 3
    cx = np.zeros(n); cy = np.zeros(n); r = np.ones(n)
    cx[1:] = rng.uniform(-1, 1, n - 1); cy[1:] = rng.uniform(-1, 1, n - 1); r[1:] = rng.uniform(0.2, 1.6, n - 1)
    ok = V.union_enclosure(cx, cy, r, n, o2)
    out("union n=%d ok=%r lo=%r hi=%r" % (n, bool(ok), float(o2[0]), float(o2[1])))

glo = np.zeros(7); ghi = np.zeros(7); ta = np.zeros(7); tb = np.zeros(7); tc = np.zeros(7); td = np.zeros(7)
for (U, w, gm, D0, D1) in ((3.5, 1e-13, 0, 0.0, 1e300), (5.25, 3e-13, 0, 0.0, 1e300), (4.0, 1e-13, 1, 0.9, 1.1),
                           (6.5, 2e-13, 1, 0.4, 0.5), (3.2, 1e-14, 1, 1.5, 1e300), (9.0, 1e-12, 1, 2.0, 2.5)):
    V.g_bounds(U, U + w, gm, D0, D1, glo, ghi, ta, tb, tc, td)
    out("g U=%r width=%r mode=%d D0=%r D1=%r lo=%r hi=%r" % (U, w, gm, D0, D1, [float(x) for x in glo], [float(x) for x in ghi]))

digest = hashlib.sha256("\n".join(lines).encode()).hexdigest()
print("digest %s" % digest)
# ---- not part of the digest
bad = 0
ok_counts = all(a == b for a, b in counts)
print("completion counts of the 8 runs of M_lower (completed, squares of the range): %s: %s"
      % (counts, "all equal" if ok_counts else "A COUNT IS WRONG"))
bad += not ok_counts
code = []
for name in ("verified_deg", "verified", "verified_ext", "verified_union"):
    f = os.path.abspath(sys.modules[name].__file__)
    with open(f, "rb") as fh:
        code.append("%s:%s" % (f, hashlib.sha256(fh.read()).hexdigest()))
print("code: " + " ".join(code))
if expect is not None:
    same = digest == expect
    print("digest %s the expected value %s" % ("equals" if same else "DIFFERS FROM", expect))
    bad += not same
sys.exit(1 if bad else 0)
