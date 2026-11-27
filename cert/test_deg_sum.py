"""
Independent enumeration of the cell sum of verified_deg.M_lower (correction F5 of explore/deg_rev_code/REPORT.md,
modelled on explore/deg_rev_code/rev_enum.py).

For each grid the script
  1. lists the squares of side h = 2^-k of the whole unit disk with their area weights in exact rational
     arithmetic; the upper half must equal verified_deg.disk_cells (same squares; each weight equal to the exact
     one or smaller, the safe direction), and the lower half is its mirror image;
  2. builds the size bins (c < 0) as M_lower does and checks in exact arithmetic that their edges decrease and that
     the shift t_b of each bin satisfies t_b kappa D_b >= -c, so t_b >= -c/(kappa D) on the bin;
  3. evaluates verified_deg.single_cell for every ordered pair of squares of the whole disk, every level cell and
     every size bin with shift up to 2.6, in a serial compiled loop without symmetries and without early exits.
     No bin with shift t > 2 has a usable cell: for j = 3, |xi_3| = 1 and beta_3 <= 1, so ru_3 - rl_3 <= 2 - 4 eta - t;
  4. forms in exact rational arithmetic, with the doubles PI_LO and kappa,
       FULL = (PI_LO kappa / 2) sum over all ordered pairs (A, B) of w_A w_B sum over the cells of dz v, with the
              exact weights w,
       REP  = the same sum over the pairs that M_lower visits (A in the upper half, B a square or mirror image of a
              square of index ib >= ia of the upper half), with the factors 4 (ib > ia) and 2 (ib = ia) and the
              weights of disk_cells;
  5. requires: M_lower <= REP exactly; (REP - M_lower) / REP <= 1e-12 (size of the rounding steps);
     |M_lower - FULL| / FULL <= 1e-7 (the four images of a pair differ by about 1e-9 relative for c < 0, because
     g_bounds adds 12 (Uhi - Ulo)); the numbers of evaluated and of positive cell events of M_lower equal the
     numbers of usable and of positive cells of the visited pairs in the enumeration;
  6. runs M_lower on random consecutive ranges of first squares: the parts must add up to the whole run within
     1e-12 relative, and each completion count stats[3] must equal the length of its range (correction F1);
  7. checks the clamps of the range arguments, the value 0 for wrong arguments and for a statistics array with
     fewer than 4 entries.
It also compares disk_cells(k) with the exact list for k = 2..6 (k = 6 is the production grid) and checks the
level edges and the size bins of the production grid (kappa = 0.54, c = -0.08, both steps 0.005).
The script deletes the compile cache of Numba in this folder before it imports verified_deg, and it stops when the
variable NUMBA_CACHE_DIR is set.

Usage: python3 test_deg_sum.py [quick]
       quick: only the grids with h = 2^-3 and the checks of k = 2..4 (used for mutation tests)
"""
import sys, os, glob, math, time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("NUMBA_CACHE_DIR"):
    print("test_deg_sum.py: NUMBA_CACHE_DIR is set; unset it", file=sys.stderr)
    sys.exit(2)
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import numba
from numba import njit
import verified_deg as V

numba.set_parallel_chunksize(1)
quick = len(sys.argv) > 1 and sys.argv[1] == "quick"
bad = 0


def fail(msg):
    global bad
    bad += 1
    print("  FAIL: " + msg, flush=True)


def exact_squares(k):
    """Squares of side 2^-k of the whole disk with positive weight: (centre x, centre y, weight, row j) exactly."""
    n = 1 << k
    h = Fr(1, n)
    sq = []
    for j in range(-n, n):
        for i in range(-n, n):
            x0, x1, y0, y1 = i * h, (i + 1) * h, j * h, (j + 1) * h
            if max(x0 * x0, x1 * x1) + max(y0 * y0, y1 * y1) <= 1:
                w = h * h
            else:
                hs = h / 8
                m = 0
                for a in range(8):
                    for b in range(8):
                        u0, u1, v0, v1 = x0 + a * hs, x0 + (a + 1) * hs, y0 + b * hs, y0 + (b + 1) * hs
                        if max(u0 * u0, u1 * u1) + max(v0 * v0, v1 * v1) <= 1:
                            m += 1
                w = m * hs * hs
            if w > 0:
                sq.append(((x0 + x1) / 2, (y0 + y1) / 2, w))
    return sq


def check_disk_cells(k):
    """disk_cells(k) against the exact list; returns (upper-half list of disk_cells, exact list of the whole disk)."""
    sq = exact_squares(k)
    cx, cy, wa = V.disk_cells(k)
    mine = {(float(x), float(y)): w for (x, y, w) in sq if y > 0}
    theirs = list(zip(cx.tolist(), cy.tolist(), wa.tolist()))
    keys_ok = sorted(mine) == sorted((x, y) for (x, y, _) in theirs)
    lower = sorted((float(x), -float(y), w) for (x, y, w) in sq if y < 0)
    mirror_ok = lower == sorted((float(x), float(y), w) for (x, y, w) in sq if y > 0)
    unsafe = sum(1 for (x, y, w) in theirs if (x, y) in mine and Fr(w) > mine[(x, y)])
    smaller = sum(1 for (x, y, w) in theirs if (x, y) in mine and Fr(w) < mine[(x, y)])
    print("k=%d: %d squares in disk_cells, %d in the exact upper half; same squares: %s; weights above the exact ones: %d; "
          "below: %d; lower half is the mirror image: %s" % (k, len(theirs), len(mine), keys_ok, unsafe, smaller, mirror_ok), flush=True)
    ok = keys_ok and unsafe == 0 and mirror_ok
    if not ok:
        fail("disk_cells(%d) differs from the exact list in the unsafe direction" % k)
    return ok, (cx, cy, wa), sq


def make_bins(kappa, c, ts, tmax):
    """The size bins of pair_cell_value with shift up to tmax: lists of (D_lo, D_hi, shift), checked exactly."""
    if c == 0.0:
        return [(0.0, 1e300, 0.0)]
    bins = []
    Dup = 1e300
    b = 1
    while True:
        Dlo = float(V.dn(-c / V.up(V.up((2.0 * kappa) * b) * ts)))
        tsh = float(V.up(-c / V.dn(kappa * Dlo)))
        if not (Dlo > 0.0 and Dlo < Dup):
            fail("bins: edge %d does not decrease" % b)
            break
        if not (Fr(tsh) * Fr(kappa) * Fr(Dlo) >= Fr(-c)):
            fail("bins: the shift of bin %d is too small" % b)
        bins.append((Dlo, Dup, tsh))
        if tsh > tmax:
            break
        Dup = Dlo
        b += 1
    return bins


@njit(cache=False)
def enumerate_cells(kappa, xs, ys, h, ze, blo, bhi, bt, gm, cap, pa, pb, pl, pv, usable, positive):
    """
    Serial loop over all ordered pairs (A, B) of the squares (xs, ys), all level cells and all bins: value of
    verified_deg.single_cell.  Positive values are stored as (A, B, level, value); usable[A, B] and positive[A, B]
    count the cells with status 2 and with a positive value.  Returns (number stored or -1 on overflow, calls).
    """
    n = xs.shape[0]
    nz = ze.shape[0] - 1
    nb = blo.shape[0]
    info = np.zeros(13)
    cnt = 0
    calls = 0
    for A in range(n):
        for B in range(n):
            for l in range(nz):
                for b in range(nb):
                    v = V.single_cell(kappa, xs[A], ys[A], xs[B], ys[B], h, ze[l + 1], bt[b], gm, blo[b], bhi[b], info)
                    calls += 1
                    if info[12] == 2.0:
                        usable[A, B] += 1
                    if v > 0.0:
                        positive[A, B] += 1
                        if cnt >= cap:
                            return -1, calls
                        pa[cnt] = A
                        pb[cnt] = B
                        pl[cnt] = l
                        pv[cnt] = v
                        cnt += 1
    return cnt, calls


def run_grid(kappa, c, k, zs, zm, ts):
    t0 = time.time()
    print("\n=== grid kappa=%r c=%r h=2^-%d level step %r up to %r, bin step %r" % (kappa, c, k, zs, zm, ts), flush=True)
    ok, (cx, cy, wa), sq = check_disk_cells(k)
    if not ok:
        return
    nc = len(cx)
    nz = int(round(zm / zs))
    ze = np.array([i * zs for i in range(nz + 1)])
    if not all(ze[i + 1] > ze[i] for i in range(nz)):
        fail("level edges do not increase")
    bins = make_bins(kappa, c, ts, 2.6)
    print("level cells %d, size bins %d (last shift %r)" % (nz, len(bins), bins[-1][2]), flush=True)
    xs = np.array([float(s[0]) for s in sq]); ys = np.array([float(s[1]) for s in sq])
    W = [s[2] for s in sq]
    n = len(sq)
    blo = np.array([b[0] for b in bins]); bhi = np.array([b[1] for b in bins]); bt = np.array([b[2] for b in bins])
    gm = 1 if c < 0.0 else 0
    cap = 4000000
    pa = np.zeros(cap, np.int32); pb = np.zeros(cap, np.int32); pl = np.zeros(cap, np.int32); pv = np.zeros(cap)
    usable = np.zeros((n, n), np.int64); positive = np.zeros((n, n), np.int64)
    h = 1.0 / (1 << k)
    cnt, calls = enumerate_cells(kappa, xs, ys, h, ze, blo, bhi, bt, gm, cap, pa, pb, pl, pv, usable, positive)
    if cnt < 0:
        fail("capacity of the enumeration exceeded")
        return
    print("enumeration: %d calls of single_cell, %d positive cells, %.0f s" % (calls, cnt, time.time() - t0), flush=True)
    DZ = [Fr(float(ze[l + 1])) - Fr(float(ze[l])) for l in range(nz)]
    acc = {}
    for e in range(cnt):
        key = (int(pa[e]), int(pb[e]))
        acc[key] = acc.get(key, Fr(0)) + DZ[int(pl[e])] * Fr(float(pv[e]))
    order = {(x, y): i for i, (x, y) in enumerate(zip(cx.tolist(), cy.tolist()))}
    idx = [order[(float(s[0]), abs(float(s[1])))] for s in sq]
    Wd = [Fr(float(wa[idx[A]])) for A in range(n)]          # the weights that M_lower uses
    pref = Fr(V.PI_LO) * Fr(kappa) / 2
    full = Fr(0)
    rep = Fr(0)
    for (A, B), s in acc.items():
        full += W[A] * W[B] * s
        if sq[A][1] > 0 and idx[B] >= idx[A]:
            rep += Wd[A] * Wd[B] * s * (4 if idx[B] > idx[A] else 2)
    full *= pref
    rep *= pref
    ev_rep = 0
    pos_rep = 0
    for A in range(n):
        if sq[A][1] > 0:
            for B in range(n):
                if idx[B] >= idx[A]:
                    ev_rep += int(usable[A, B])
                    pos_rep += int(positive[A, B])
    st = np.zeros(4)
    vm = V.M_lower(kappa, c, k, ze, ts if c < 0 else 0.0, 0, -1, st)
    print("M_lower                %r  (events %d, positive %d, completed %d of %d)" % (vm, int(st[0]), int(st[1]), int(st[3]), nc))
    print("REP  (exact, visited pairs with factors 4 and 2)   %.17g" % float(rep))
    print("FULL (exact, all ordered pairs, no symmetry)       %.17g" % float(full))
    print("enumeration of the visited pairs: usable cells %d, positive cells %d" % (ev_rep, pos_rep), flush=True)
    if not (Fr(vm) <= rep):
        fail("M_lower exceeds REP")
    rel_rep = float((rep - Fr(vm)) / rep) if rep > 0 else 0.0
    rel_full = float((Fr(vm) - full) / full) if full > 0 else 0.0
    print("(REP - M_lower) / REP = %.3e   (M_lower - FULL) / FULL = %.3e" % (rel_rep, rel_full))
    if not (rep > 0 and rel_rep <= 1e-12):
        fail("M_lower differs from REP by more than the rounding")
    if not (abs(rel_full) <= 1e-7):
        fail("M_lower differs from FULL")
    if int(st[0]) != ev_rep or int(st[1]) != pos_rep:
        fail("event counts of M_lower differ from the enumeration")
    if int(st[3]) != nc:
        fail("completion count of the whole run differs from the number of first squares")
    # ranges of first squares
    rng = np.random.default_rng(k * 1000 + int(1000 * kappa))
    for r in range(3):
        cuts = sorted(set([0, nc] + [int(x) for x in rng.integers(1, nc, 3)]))
        parts = []
        okc = True
        for i in range(len(cuts) - 1):
            parts.append(V.M_lower(kappa, c, k, ze, ts if c < 0 else 0.0, cuts[i], cuts[i + 1], st))
            okc = okc and int(st[3]) == cuts[i + 1] - cuts[i]
        s = math.fsum(parts)
        rel = (s - vm) / vm if vm > 0 else 0.0
        print("ranges %s: sum %r, relative difference to the whole run %.2e, completion counts equal the range lengths: %s"
              % (cuts, s, rel, okc))
        if abs(rel) > 1e-12 or not okc:
            fail("ranges do not add up or a completion count is wrong")
    tsg = ts if c < 0 else 0.0
    v55 = V.M_lower(kappa, c, k, ze, tsg, 5, 5, st); c55 = int(st[3])
    v73 = V.M_lower(kappa, c, k, ze, tsg, 7, 3, st); c73 = int(st[3])
    vw = V.M_lower(kappa, c, k, ze, tsg, -4, nc + 9, st); cw = int(st[3])
    vn = V.M_lower(kappa, c, k, ze, tsg, nc, -1, st); cn = int(st[3])
    print("range arguments: (5,5) -> %r [%d], (7,3) -> %r [%d], (-4,nc+9) equals the whole run: %s [%d], (nc,-1) -> %r [%d]"
          % (v55, c55, v73, c73, vw == vm, cw, vn, cn))
    if not (v55 == 0.0 and v73 == 0.0 and vw == vm and vn == 0.0 and c55 == 0 and c73 == 0 and cw == nc and cn == 0):
        fail("clamps of the range arguments")
    print("grid done in %.0f s" % (time.time() - t0), flush=True)


t_start = time.time()
grids = [(0.5, 0.0, 3, 0.02, 0.3, 0.0), (0.54, -0.08, 3, 0.02, 0.3, 0.04)]
if not quick:
    grids += [(0.5, 0.0, 2, 0.005, 0.3, 0.0), (0.54, -0.08, 2, 0.005, 0.3, 0.005)]
for g in grids:
    run_grid(*g)

print("\n=== disk_cells against the exact list")
for k in ((2, 3, 4) if quick else (2, 3, 4, 5, 6)):
    check_disk_cells(k)

print("\n=== level edges and size bins of the production grid (kappa = 0.54, c = -0.08, both steps 0.005)")
zep = np.array([i * 0.005 for i in range(61)])
print("level edges: %d cells, first edge %r, last edge %r, increasing: %s" % (len(zep) - 1, zep[0], zep[-1], all(np.diff(zep) > 0)))
if not (zep[0] == 0.0 and all(np.diff(zep) > 0) and zep[-1] <= 4.0):
    fail("level edges of the production grid")
bp = make_bins(0.54, -0.08, 0.005, 2.6)
print("size bins up to shift 2.6: %d bins, edges decrease and shifts are valid (exact check)" % len(bp))

print("\n=== wrong arguments and short statistics array")
st = np.zeros(4)
ze = np.array([0.0, 0.1])
z = [V.M_lower(1.2, 0.0, 3, ze, 0.0, 0, -1, st), V.M_lower(0.5, 0.01, 3, ze, 0.0, 0, -1, st),
     V.M_lower(0.5, 0.0, 0, ze, 0.0, 0, -1, st), V.M_lower(0.5, 0.0, 3, np.array([0.1, 0.05]), 0.0, 0, -1, st),
     V.M_lower(0.54, -0.08, 3, ze, 0.0, 0, -1, st), V.M_lower(0.5, 0.0, 3, np.array([-0.1, 0.05]), 0.0, 0, -1, st),
     V.M_lower(float('nan'), 0.0, 3, ze, 0.0, 0, -1, st), V.M_lower(0.5, float('nan'), 3, ze, 0.0, 0, -1, st)]
st3 = np.array([7.0, 7.0, 7.0])
z.append(V.M_lower(0.5, 0.0, 3, np.array([0.0, 0.1]), 0.0, 0, -1, st3))
print("values for wrong arguments (kappa > 1, c > 0, k = 0, decreasing edges, tstep = 0 with c < 0, negative edge, "
      "kappa NaN, c NaN, statistics array of length 3): %s; the short array is unchanged: %s" % (z, list(st3) == [7.0, 7.0, 7.0]))
if any(v != 0.0 for v in z) or list(st3) != [7.0, 7.0, 7.0]:
    fail("wrong arguments")

print("\ntotal time %.0f s" % (time.time() - t_start))
print("RESULT: %s" % ("PASS" if bad == 0 else "FAIL (%d)" % bad))
sys.exit(0 if bad == 0 else 1)
