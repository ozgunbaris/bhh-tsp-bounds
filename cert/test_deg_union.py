"""
Test of verified_deg.union_enclosure against 40-digit areas (correction F5 of explore/deg_rev_code/REPORT.md,
modelled on explore/deg_rev_code/rev_union.py).

The reference area of a union of disks comes from inclusion and exclusion over intersections; the area of an
intersection of disks comes from its boundary arcs (Green's formula on a convex set), computed with mpmath at
40 digits.  verified_deg.py uses neither method (it uses the power-diagram formula of Lemma "power").
Configurations:
  degenerate   dyadic data: concentric, equal, tangent, nested and disjoint disks, circles through one or two
               common points, collinear and mirrored centres, very small and very large disks;
  perturbed    each degenerate configuration with radii moved by 0 to 3 ulp;
  run-like     B(o,1), disks at centres of squares of side 2^-k (k = 3..6) and a disk at (1,0), as in the cell
               events of M_lower, with mirrored pairs and equal radii;
  random       2 to 4 disks with random centres and radii over two orders of magnitude.
Requirements:  for every configuration with an enclosure, lo <= area <= hi (tolerance 1e-30), lo >= 0, and no NaN;
every run-like and random configuration has an enclosure, and its width hi - lo is at most 1e-9 (1 + area).
A degenerate or perturbed configuration may have no enclosure (then the cell is dropped, value 0); the count is
printed.

Unions of the cell events.  union_enclosure places at most four disks as the disks 0..3.  The cell events of M_lower
take their unions from _union_code instead: B(o,1) with lower disks (1, 2, 3) and upper disks (4, 5, 6) at the
sites a1, a2 and (1,0), pair data computed at their first use, third data only for pairs whose chord has a
positive upper bound, codes with absent disks mapped to the code without them, and the lower bound raised to pi
rounded down (the union contains B(o,1)).  The script calls cell_event on cells built as in M_lower: random squares
of the lists disk_cells(k), k = 3..6 (the second square also equal to the first and mirrored), upper level edges of
the production grid (step 0.005 up to 0.3), for c < 0 the size bins of the production step 0.005, and the radii and
count limits of level_radii, for (kappa, c) = (1/2, 0) and (0.54, -0.08); further cells take random radii and count
limits (absent lower disks, upper disks with ku < 0).
One work array serves all cells, as in one iteration of the loop of M_lower; the table of finished unions is set to
0 before each call, so that only the unions of that call are read.  For every union that the call finished, the
script requires Ulo <= area <= Uhi (tolerance 1e-30) for the area of B(o,1) and the disks of the code, Ulo >= pi
rounded down, no NaN and a width at most 1e-9 (1 + area).  It also requires that no union of these cells fails (a
failure drops the cell, which keeps the bound valid but lowers it), at least 2000 unions with an upper disk and at
least 500 unions of four disks in which an upper circle crosses another circle.
The script deletes the compile cache of Numba in this folder before it imports verified_deg, and it stops when the
variable NUMBA_CACHE_DIR is set.

Usage: python3 test_deg_union.py [nrandom] [seed]      (defaults 1500 and 5150)
"""
import sys, os, glob, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
if os.environ.get("NUMBA_CACHE_DIR"):
    print("test_deg_union.py: NUMBA_CACHE_DIR is set; unset it", file=sys.stderr)
    sys.exit(2)
for _f in glob.glob(os.path.join(HERE, "__pycache__", "*.nb[ci]")):
    try:
        os.remove(_f)
    except OSError:
        pass
import numpy as np
import mpmath as mp
import verified_deg as V

mp.mp.dps = 40
TOL = mp.mpf(10) ** -30
TWO_PI = 2 * mp.pi
nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 5150


def inter_area(discs):
    """Area of the intersection of the closed disks (x, y, r), r > 0, from the boundary arcs."""
    ds = []
    for d in discs:
        if not any(d[0] == e[0] and d[1] == e[1] and d[2] == e[2] for e in ds):
            ds.append(d)
    n = len(ds)
    if n == 1:
        return mp.pi * ds[0][2] ** 2
    area = mp.mpf(0)
    for i in range(n):
        xi, yi, ri = ds[i]
        comp = []                                    # arcs of circle i outside one of the other disks
        empty = False
        for k in range(n):
            if k == i:
                continue
            xk, yk, rk = ds[k]
            d = mp.sqrt((xi - xk) ** 2 + (yi - yk) ** 2)
            if d >= ri + rk:
                return mp.mpf(0)                     # two of the disks meet in at most one point
            if d + ri <= rk:
                continue                             # B_i lies in B_k: circle i lies in B_k
            if d + rk <= ri:
                empty = True                         # B_k lies in B_i: circle i lies outside B_k (but for a point)
                break
            co = (d * d + ri * ri - rk * rk) / (2 * d * ri)
            a = mp.acos(max(-1, min(1, co)))
            ph = mp.atan2(yk - yi, xk - xi)
            s = (ph + a) % TWO_PI
            e = s + (TWO_PI - 2 * a)
            if e > TWO_PI:
                comp.append((s, TWO_PI)); comp.append((mp.mpf(0), e - TWO_PI))
            else:
                comp.append((s, e))
        if empty:
            continue
        comp.sort()
        cur = mp.mpf(0)
        gaps = []
        for s, e in comp:
            if s > cur:
                gaps.append((cur, s))
            if e > cur:
                cur = e
        if cur < TWO_PI:
            gaps.append((cur, TWO_PI))
        for t1, t2 in gaps:
            area += (ri * ri * (t2 - t1) + xi * ri * (mp.sin(t2) - mp.sin(t1)) - yi * ri * (mp.cos(t2) - mp.cos(t1))) / 2
    return area


def union_area(discs):
    tot = mp.mpf(0)
    for m in range(1, len(discs) + 1):
        for S in itertools.combinations(range(len(discs)), m):
            a = inter_area([discs[i] for i in S])
            tot += a if m % 2 == 1 else -a
    return tot


rng = np.random.default_rng(seed)
cfgs = []
deg = [
    [(0, 0, 1), (0, 0, 0.5)], [(0, 0, 1), (0, 0, 1)], [(0.25, 0.5, 0.75), (0.25, 0.5, 0.75), (0, 0, 1)],
    [(0, 0, 1), (2, 0, 1)], [(0, 0, 1), (0.5, 0, 0.5)], [(0, 0, 1), (0.25, 0, 0.75), (-0.5, 0, 0.5)],
    [(0, 0, 1), (3, 0, 1), (0, 3, 0.5)],
    [(0, 0, 1), (0.75, 0, 1.25), (-0.75, 0, 1.25), (1.875, 0, 2.125)],
    [(0, 0, 1), (0.75, 0, 1.25), (-0.75, 0, 1.25)], [(0, 0, 1), (0.75, 0, 1.25), (1.875, 0, 2.125)],
    [(0, 0, 1), (2, 0, 1), (1, 1, 1)], [(0, 0, 1), (1, 1, 1), (1, -1, 1)], [(0, 0, 1), (1, 1, 1), (1, -1, 1), (2, 0, 1)],
    [(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)], [(0, 0, 1), (0.5, 0, 1), (1, 0, 1), (1.5, 0, 1)],
    [(0, 0, 1), (0.25, 0, 0.5), (0.5, 0, 1), (1, 0, 0.25)],
    [(0, 0, 1), (0.5, 0.5, 0.75), (0.5, -0.5, 0.75), (1, 0, 0.5)], [(0, 0, 1), (0.25, 0.75, 1.0), (0.25, -0.75, 1.0), (1, 0, 1.25)],
    [(0, 0, 1), (-0.5, 0, 1), (0.5, 0, 1), (0, 0, 0.5)], [(0, 0, 1), (1, 0, 1), (0.5, 0.875, 0.125)],
    [(0, 0, 1), (0, 0.5, 1e-6), (1, 0, 1e3)], [(0, 0, 1), (1, 0, 1e-9)], [(0, 0, 1), (1, 0, 1), (0.5, 0.8660254037844386, 1e-9)],
    [(0, 0, 1), (1, 0, 1), (0.5, 0.0, 0.5)], [(0, 0, 1), (0.5, 0.5, 0.5), (0.5, -0.5, 0.5), (1, 0, 0.5)],
]
for ds in deg:
    cfgs.append(('degenerate', ds))
for ds in deg:
    for rep in range(6):
        nd = []
        for (x, y, r) in ds:
            r2 = float(r)
            for _ in range(int(rng.integers(0, 4))):
                r2 = float(np.nextafter(r2, r2 + (1 if rng.random() < 0.5 else -1)))
            nd.append((x, y, r2))
        cfgs.append(('perturbed', nd))
for k in (3, 4, 5, 6):
    h = 1.0 / (1 << k); n = 1 << k
    for it in range(60):
        i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
        a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h)
        a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h) if it % 3 else (a1[0], -a1[1])
        r1 = float(rng.uniform(0.05, 2.2)); r2 = r1 if it % 3 == 0 else float(rng.uniform(0.05, 2.2))
        ds = [(0, 0, 1), (a1[0], a1[1], r1), (a2[0], a2[1], r2), (1, 0, float(rng.uniform(0.05, 2.5)))]
        cfgs.append(('run-like', ds))
        cfgs.append(('run-like', ds[:3] if it % 2 else [ds[0], ds[1], ds[3]]))
for it in range(nrand):
    n = 2 + it % 3
    ds = [(0.0, 0.0, 1.0)] if it % 2 else []
    while len(ds) < n:
        sc = 10.0 ** rng.uniform(-2, 0.4)
        ds.append((float(rng.uniform(-1.3, 1.3)), float(rng.uniform(-1.3, 1.3)), float(sc * rng.uniform(0.05, 1))))
    cfgs.append(('random', ds))

out = np.zeros(2)
stat = {}
bad = 0
for lab, ds in cfgs:
    n = len(ds)
    cx = np.array([float(d[0]) for d in ds]); cy = np.array([float(d[1]) for d in ds]); r = np.array([float(d[2]) for d in ds])
    ok = V.union_enclosure(cx, cy, r, n, out)
    st = stat.setdefault(lab, dict(n=0, fail=0, bad=0, wide=0, wmax=0.0))
    st['n'] += 1
    if not ok:
        st['fail'] += 1
        if lab in ('run-like', 'random'):
            bad += 1
            print('  NO ENCLOSURE for', lab, ds)
        continue
    A = union_area([(mp.mpf(float(d[0])), mp.mpf(float(d[1])), mp.mpf(float(d[2]))) for d in ds])
    lo, hi = float(out[0]), float(out[1])
    if np.isnan(lo) or np.isnan(hi) or lo < 0.0 or not (mp.mpf(lo) <= A + TOL and A - TOL <= mp.mpf(hi)):
        st['bad'] += 1; bad += 1
        if bad <= 12:
            print('  VIOLATION', lab, ds, repr(lo), repr(hi), mp.nstr(A, 25))
        continue
    w = hi - lo
    st['wmax'] = max(st['wmax'], w)
    if lab in ('run-like', 'random') and w > 1e-9 * (1.0 + float(A)):
        st['wide'] += 1; bad += 1
        print('  WIDE ENCLOSURE', lab, ds, repr(lo), repr(hi))
for lab, st in stat.items():
    print('%-11s configurations %5d  no enclosure %3d  violations %d  too wide %d  largest width %.3e'
          % (lab, st['n'], st['fail'], st['bad'], st['wide'], st['wmax']))

# ----------------------------------------------------------------------------- unions of the cell events
work = V.make_work()                 # one work array for all cells, as in one iteration of the loop of M_lower
Ulo_w, Uhi_w, done_w = work[8], work[9], work[10]
sx = np.zeros(4); sy = np.zeros(4); sx[3] = 1.0
sg = np.zeros((4, 4, 10)); cb = np.zeros((9, 3))
rl = np.zeros(3); ru = np.zeros(3); kl = np.zeros(3, np.int64); ku = np.zeros(3, np.int64)
PI_LO = mp.mpf(float(V.PI_LO))
ce = {}


def crossing(d1, d2):
    dd = mp.sqrt((d1[0] - d2[0]) ** 2 + (d1[1] - d2[1]) ** 2)
    return abs(d1[2] - d2[2]) < dd < d1[2] + d2[2]


def check_cell(lab, gm, D0, D1):
    """cell_event on the cell in sx, sy, rl, ru, kl, ku; compares every union that the call finished."""
    global bad
    st = ce.setdefault(lab, dict(cells=0, events=0, unions=0, upper=0, cross4=0, fail=0, bad=0, wide=0, wmax=0.0))
    done_w[:] = 0
    V.cell_event(sx, sy, sg, rl, ru, kl, ku, gm, D0, D1, work)
    st['cells'] += 1
    if any(done_w[code] == 2 for code in range(27)):
        st['fail'] += 1
    if any(done_w[code] == 1 for code in range(27)):
        st['events'] += 1
    for code in range(27):
        if done_w[code] != 1:
            continue
        ds = [(mp.mpf(0), mp.mpf(0), mp.mpf(1))]
        has_upper = False
        c_ = code
        for j in range(3):
            tj = c_ % 3
            c_ //= 3
            if tj == 1 and rl[j] > 0.0:
                ds.append((mp.mpf(float(sx[j + 1])), mp.mpf(float(sy[j + 1])), mp.mpf(float(rl[j]))))
            elif tj == 2:
                ds.append((mp.mpf(float(sx[j + 1])), mp.mpf(float(sy[j + 1])), mp.mpf(float(ru[j]))))
                has_upper = True
        A = union_area(ds)
        lo, hi = float(Ulo_w[code]), float(Uhi_w[code])
        st['unions'] += 1
        st['upper'] += has_upper
        if has_upper and len(ds) == 4 and any(crossing(ds[a], ds[b]) for a in range(1, 4) for b in range(4) if b != a):
            st['cross4'] += 1
        if np.isnan(lo) or np.isnan(hi) or mp.mpf(lo) < PI_LO or not (mp.mpf(lo) <= A + TOL and A - TOL <= mp.mpf(hi)):
            st['bad'] += 1; bad += 1
            if st['bad'] <= 8:
                print('  VIOLATION', lab, 'code', code, [tuple(float(x) for x in d) for d in ds], repr(lo), repr(hi), mp.nstr(A, 25))
            continue
        w = hi - lo
        st['wmax'] = max(st['wmax'], w)
        if w > 1e-9 * (1.0 + float(A)):
            st['wide'] += 1; bad += 1
            print('  WIDE ENCLOSURE', lab, 'code', code, [tuple(float(x) for x in d) for d in ds], repr(lo), repr(hi))


grid = [i * 0.005 for i in range(61)]
for (kappa, c, tstep) in ((0.5, 0.0, 0.0), (0.54, -0.08, 0.005)):
    for k in (3, 4, 5, 6):
        cxs, cys, was = V.disk_cells(k)
        nc = cxs.shape[0]
        h = 1.0 / (1 << k)
        delta = V.up(h * V.SQRT2_HALF_HI)
        lab = 'cells (%g, %g)' % (kappa, c)
        found = 0
        tries = 0
        while found < 60 and tries < 20000:
            tries += 1
            ia = int(rng.integers(0, nc))
            ib = ia if tries % 5 == 0 else int(rng.integers(ia, nc))
            sx[1] = cxs[ia]; sy[1] = cys[ia]
            sx[2] = cxs[ib]; sy[2] = cys[ib] if rng.random() < 0.5 else -cys[ib]
            z1 = grid[1 + int(60 * rng.random() ** 2)]
            if c == 0.0:
                tsh = 0.0; gm = 0; D0 = 0.0; D1 = V.BIG
            else:
                b = 1 + int(40 * rng.random() ** 2)
                D0 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * b) * tstep)))
                D1 = V.BIG if b == 1 else float(V.dn(-c / V.up(V.up((2.0 * kappa) * (b - 1)) * tstep)))
                tsh = float(V.up(-c / V.dn(kappa * D0)))
                gm = 1
            V.shape_geometry(sx, sy, sg)
            if not V.cell_bounds(sx, sy, sg, delta, cb):
                continue
            if V.level_radii(kappa, z1, tsh, delta, cb, rl, ru, kl, ku) != 2:
                continue
            check_cell(lab, gm, D0, D1)
            found += 1
for it in range(600):
    k = 3 + it % 4
    cxs, cys, was = V.disk_cells(k)
    nc = cxs.shape[0]
    ia = int(rng.integers(0, nc))
    ib = ia if it % 7 == 0 else int(rng.integers(ia, nc))
    sx[1] = cxs[ia]; sy[1] = cys[ia]
    sx[2] = cxs[ib]; sy[2] = cys[ib] if rng.random() < 0.5 else -cys[ib]
    V.shape_geometry(sx, sy, sg)
    for j in range(3):
        rl[j] = 0.0 if rng.random() < 0.2 else float(rng.uniform(0.02, 1.8))
        ru[j] = float(rl[j] + rng.uniform(0.0, 1.2)) if rng.random() < 0.9 else float(rl[j])
        if not (ru[j] > 0.0):
            ru[j] = 0.5
        kl[j] = int(rng.integers(0, 3))
        ku[j] = int(rng.integers(-1, kl[j] + 1))
    check_cell('random radii', 0, 0.0, V.BIG)
nup = sum(st['upper'] for st in ce.values())
ncross = sum(st['cross4'] for st in ce.values())
for lab, st in ce.items():
    print('%-19s cells %4d  with unions %4d  unions %5d  with an upper disk %5d  four disks, upper circle crossing %5d  '
          'failed %d  violations %d  too wide %d  largest width %.3e'
          % (lab, st['cells'], st['events'], st['unions'], st['upper'], st['cross4'], st['fail'], st['bad'], st['wide'], st['wmax']))
    if st['fail']:
        bad += 1
        print('  FAILED UNIONS: %d cells of %s have a union without an enclosure' % (st['fail'], lab))
if nup < 2000 or ncross < 500:
    bad += 1
    print('  TOO FEW UNIONS: %d with an upper disk (2000 required), %d of four disks with a crossing upper circle (500 required)'
          % (nup, ncross))
print('RESULT: %s' % ('PASS' if bad == 0 else 'FAIL (%d)' % bad))
sys.exit(0 if bad == 0 else 1)
