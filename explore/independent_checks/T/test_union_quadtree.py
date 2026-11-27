"""
Logic test of tind_core.union3 by a quadtree count.

For three disks with centres (0,0), (1,0), (X,Y), a square cell is counted as inside the union when its farthest
corner from some centre lies within that radius (with a relative safety margin of 1e-12 on the squared distance),
and as outside when its nearest point to every centre lies beyond the radius (same margin).  Other cells are split
until a depth limit and then counted in the outer area only.  This gives inner <= area <= outer, independent of the
arc formulas of union3.  The test requires lo <= outer and hi >= inner for the enclosure (lo, hi) of union3, and
reports how far the enclosure lies inside [inner, outer].

A second part checks configurations with closed forms at 40 digits (mpmath): disjoint disks, nested disks and
configurations where one disk lies in another, so that the union is a union of two disks (lens formula).

usage: python3 test_union_quadtree.py <n_random> <depth>
"""
import sys, math, random, time
import numpy as np
import mpmath as mp
from numba import njit
import tind_core as C


@njit(cache=True)
def _cell_status(x0, y0, s, cx, cy, r):
    # 1: inside some disk, 0: outside all disks, 2: undecided
    x1 = x0 + s
    y1 = y0 + s
    undecided = False
    for i in range(3):
        fx = max(abs(x0 - cx[i]), abs(x1 - cx[i]))
        fy = max(abs(y0 - cy[i]), abs(y1 - cy[i]))
        if fx * fx + fy * fy <= r[i] * r[i] * (1.0 - 1e-12):
            return 1
        nx = 0.0
        if cx[i] < x0:
            nx = x0 - cx[i]
        elif cx[i] > x1:
            nx = cx[i] - x1
        ny = 0.0
        if cy[i] < y0:
            ny = y0 - cy[i]
        elif cy[i] > y1:
            ny = cy[i] - y1
        if nx * nx + ny * ny < r[i] * r[i] * (1.0 + 1e-12):
            undecided = True
    if undecided:
        return 2
    return 0


@njit(cache=True)
def quadtree_area(cx, cy, r, depth):
    xmin = min(cx[0] - r[0], min(cx[1] - r[1], cx[2] - r[2])) - 1e-9
    xmax = max(cx[0] + r[0], max(cx[1] + r[1], cx[2] + r[2])) + 1e-9
    ymin = min(cy[0] - r[0], min(cy[1] - r[1], cy[2] - r[2])) - 1e-9
    ymax = max(cy[0] + r[0], max(cy[1] + r[1], cy[2] + r[2])) + 1e-9
    side = max(xmax - xmin, ymax - ymin)
    # explicit stack of cells (x0, y0, size, level)
    cap = 64 * depth + 64
    sx = np.empty(cap)
    sy = np.empty(cap)
    ss = np.empty(cap)
    sl = np.empty(cap, dtype=np.int64)
    n = 1
    sx[0] = xmin
    sy[0] = ymin
    ss[0] = side
    sl[0] = 0
    inner = 0.0
    border = 0.0
    while n > 0:
        n -= 1
        x0 = sx[n]
        y0 = sy[n]
        s = ss[n]
        lev = sl[n]
        st = _cell_status(x0, y0, s, cx, cy, r)
        if st == 1:
            inner += s * s
        elif st == 2:
            if lev >= depth:
                border += s * s
            else:
                h = 0.5 * s
                for a in range(2):
                    for b in range(2):
                        sx[n] = x0 + a * h
                        sy[n] = y0 + b * h
                        ss[n] = h
                        sl[n] = lev + 1
                        n += 1
    return inner, inner + border


@njit(cache=True)
def union_many(R, XY):
    m = R.shape[0]
    out = np.empty((m, 2))
    for i in range(m):
        g = C.make_geo(XY[i, 0], XY[i, 1])
        lo, hi = C.union3(R[i, 0], R[i, 1], R[i, 2], g)
        out[i, 0] = lo
        out[i, 1] = hi
    return out


def random_config(rng, kind):
    # centre in D (or slightly outside), radii in one of several regimes
    while True:
        X = rng.uniform(0.0, 0.5)
        Y = rng.uniform(1e-3, 0.87)
        if (1 - X) ** 2 + Y ** 2 <= 1.0 or kind == 3:
            break
    l13 = math.hypot(X, Y)
    l23 = math.hypot(1 - X, Y)
    if kind == 0:     # each disk contains the other two centres (the configurations of the bound for T)
        mu = (max(1.0, l13), max(1.0, l23), max(l13, l23))
        r = [mu[i] + rng.uniform(0, 1) * rng.choice([0.01, 0.3, 1.0, 6.0]) for i in range(3)]
    elif kind == 1:   # general radii
        r = [10 ** rng.uniform(-1.5, 0.8) for i in range(3)]
    elif kind == 2:   # disk 3 shrunk below the farther side (configurations of the audit)
        mu = (max(1.0, l13), max(1.0, l23), max(l13, l23))
        r = [mu[0] + rng.uniform(0, 2), mu[1] + rng.uniform(0, 2), max(mu[2] - rng.uniform(0, 0.05), 1e-3)]
    else:             # near-degenerate: all circles nearly through one point, or near tangencies
        px, py = rng.uniform(-1, 2), rng.uniform(-1, 2)
        r = [math.hypot(px, py), math.hypot(px - 1, py), math.hypot(px - X, py - Y)]
        j = rng.randrange(3)
        r[j] = r[j] * (1 + rng.choice([0.0, 1e-15, -1e-15, 1e-9, -1e-9]))
        r = [max(v, 1e-3) for v in r]
    return [float(v) for v in r], float(X), float(Y)


def lens_mp(a, b, d):
    a, b, d = mp.mpf(a), mp.mpf(b), mp.mpf(d)
    if d >= a + b:
        return mp.mpf(0)
    if d <= abs(a - b):
        return mp.pi * min(a, b) ** 2
    x = (d * d + a * a - b * b) / (2 * d * a)
    y = (d * d + b * b - a * a) / (2 * d * b)
    k = (-d + a + b) * (d + a - b) * (d - a + b) * (d + a + b)
    return a * a * mp.acos(x) + b * b * mp.acos(y) - mp.sqrt(k) / 2


def main():
    nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    rng = random.Random(2026)
    R = np.empty((nrand, 3))
    XY = np.empty((nrand, 2))
    kinds = np.empty(nrand, dtype=np.int64)
    for i in range(nrand):
        k = i % 4
        r, X, Y = random_config(rng, k)
        R[i] = r
        XY[i] = (X, Y)
        kinds[i] = k
    t0 = time.time()
    enc = union_many(R, XY)
    t1 = time.time()
    bad = 0
    worst_out = 0.0
    rel_width = []
    gap = []
    for i in range(nrand):
        cx = np.array([0.0, 1.0, XY[i, 0]])
        cy = np.array([0.0, 0.0, XY[i, 1]])
        inner, outer = quadtree_area(cx, cy, R[i].copy(), depth)
        lo, hi = enc[i]
        if not (lo <= outer and hi >= inner and lo <= hi):
            bad += 1
            if bad < 20:
                print("MISMATCH kind", kinds[i], "r", R[i].tolist(), "XY", XY[i].tolist(),
                      "enc", lo, hi, "quadtree", inner, outer)
        rel_width.append((hi - lo) / max(hi, 1e-300))
        gap.append((outer - inner) / outer)
        worst_out = max(worst_out, (inner - hi) / outer, (lo - outer) / outer)
    print(f"random configurations: {nrand}, union3 time {t1 - t0:.2f} s, quadtree depth {depth}")
    print(f"  enclosure outside [inner, outer]: {bad}")
    print(f"  largest relative width of the union3 enclosure {max(rel_width):.3e}, median {np.median(rel_width):.3e}")
    print(f"  quadtree relative gap: median {np.median(gap):.2e}, max {max(gap):.2e}")
    for k in range(4):
        w = [rel_width[i] for i in range(nrand) if kinds[i] == k]
        print(f"  kind {k}: max relative width {max(w):.3e}")

    # closed forms at 40 digits
    mp.mp.dps = 40
    cases = []
    for t in range(600):
        X = rng.uniform(0.0, 0.5)
        Y = rng.uniform(0.01, 0.86)
        d13 = math.hypot(X, Y)
        d23 = math.hypot(1 - X, Y)
        typ = t % 4
        if typ == 0:     # three disjoint disks
            r = [rng.uniform(0.01, 0.3) * min(1, d13, d23)] * 3
            r = [r[0], r[1] * 0.9, r[2] * 0.8]
            ref = mp.pi * sum(mp.mpf(v) ** 2 for v in r)
        elif typ == 1:   # disks 2 and 3 inside disk 1
            r1 = rng.uniform(2.5, 6)
            r = [r1, rng.uniform(0.1, r1 - 1.0 - 0.01), rng.uniform(0.1, r1 - d13 - 0.01)]
            ref = mp.pi * mp.mpf(r[0]) ** 2
        elif typ == 2:   # disk 3 inside disk 1, disks 1 and 2 cross
            r1 = rng.uniform(d13 + 0.05, 2.0)
            r = [r1, rng.uniform(abs(r1 - 1) + 0.01, r1 + 0.99), rng.uniform(0.01, r1 - d13 - 0.001)]
            ref = mp.pi * (mp.mpf(r[0]) ** 2 + mp.mpf(r[1]) ** 2) - lens_mp(r[0], r[1], 1)
        else:            # disk 1 inside disk 3, disks 2 and 3 cross
            r3 = rng.uniform(d13 + 0.05, 2.0)
            r1 = rng.uniform(0.01, r3 - d13 - 0.001)
            r2 = rng.uniform(abs(r3 - d23) + 0.01, r3 + d23 - 0.01)
            r = [r1, r2, r3]
            d23m = mp.sqrt((1 - mp.mpf(X)) ** 2 + mp.mpf(Y) ** 2)
            ref = mp.pi * (mp.mpf(r3) ** 2 + mp.mpf(r2) ** 2) - lens_mp(r2, r3, d23m)
        cases.append((r, X, Y, ref))
    Rc = np.array([c[0] for c in cases])
    XYc = np.array([[c[1], c[2]] for c in cases])
    encc = union_many(Rc, XYc)
    badc = 0
    wc = []
    for i, (r, X, Y, ref) in enumerate(cases):
        lo, hi = encc[i]
        if not (mp.mpf(lo) <= ref <= mp.mpf(hi)):
            badc += 1
            if badc < 20:
                print("CLOSED FORM FAIL", i % 4, r, X, Y, lo, hi, mp.nstr(ref, 20))
        wc.append(float((mp.mpf(hi) - mp.mpf(lo)) / ref))
    print(f"closed-form configurations: {len(cases)}, failures {badc}, max relative width {max(wc):.3e}")
    if bad or badc:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
