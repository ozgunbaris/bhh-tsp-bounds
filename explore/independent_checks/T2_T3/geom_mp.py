"""
Exact areas and arc lengths for unions of closed disks in the plane, in mpmath at the working precision of the
caller (mp.dps).  Written for the independent audit of T2 and T3 from the definitions of Sections 8.3 to 8.5 of
paper/bhh_bounds.tex; no production code is used.

Method.  The boundary of a union of closed disks consists of the arcs of the circles that lie outside the open
interiors of the other disks (exposed arcs).  Each exposed arc is traversed counterclockwise around its own centre,
and Green's theorem gives the area as (1/2) times the sum over the exposed arcs of the integral of x dy - y dx.
On the circle with centre (cx, cy) and radius r the arc from angle t1 to angle t2 > t1 contributes
    r^2 (t2 - t1) + r (cx (sin t2 - sin t1) - cy (cos t2 - cos t1)).
This holds for every configuration (nested, disjoint, crossing disks and unions with holes), because the region
on the left of every exposed arc is the union.

Functions
    cover(ci, ri, cj, rj)        part of the circle (ci, ri) inside the closed disk (cj, rj)
    exposed_arcs(covers)          complement of a set of arcs on a circle
    union_info(disks)             area of the union and, for each circle, its exposed angle
    union_area_slice(disks)       independent check: area by vertical slices and mpmath.quad
"""
from mpmath import mp, mpf


def cover(ci, ri, cj, rj):
    """Part of the circle |p - ci| = ri that lies in the closed disk B(cj, rj).
    Returns None (no arc of positive length), 'full', or (alpha, phi): the arc of directions alpha - phi to
    alpha + phi seen from ci, with 0 < phi < pi."""
    if ri <= 0:
        return None
    dx = cj[0] - ci[0]
    dy = cj[1] - ci[1]
    d2 = dx * dx + dy * dy
    d = mp.sqrt(d2)
    if d + ri <= rj:
        return 'full'
    if d >= ri + rj or d + rj <= ri:
        return None
    cphi = (ri * ri + d2 - rj * rj) / (2 * ri * d)
    if cphi >= 1:
        return None
    if cphi <= -1:
        return 'full'
    return (mp.atan2(dy, dx), mp.acos(cphi))


def exposed_arcs(covers):
    """covers: list of (alpha, phi).  Returns the list of arcs (t1, t2), t1 < t2, of directions that lie in none
    of the closed arcs [alpha - phi, alpha + phi]; an empty list when the arcs cover the whole circle."""
    twopi = 2 * mp.pi
    if not covers:
        return [(mpf(0), twopi)]
    iv = []
    for (al, ph) in covers:
        if 2 * ph >= twopi:
            return []
        s = (al - ph) % twopi
        iv.append([s, s + 2 * ph])
    iv.sort(key=lambda t: t[0])
    merged = []
    for s, e in iv:
        if merged and s <= merged[-1][1]:
            if e > merged[-1][1]:
                merged[-1][1] = e
        else:
            merged.append([s, e])
    # an interval that runs past 2 pi wraps around and may cover the first intervals
    while len(merged) > 1 and merged[-1][1] - twopi >= merged[0][0]:
        first = merged.pop(0)
        if first[1] + twopi > merged[-1][1]:
            merged[-1][1] = first[1] + twopi
    if merged[-1][1] - merged[0][0] >= twopi:
        return []
    gaps = []
    for m in range(len(merged) - 1):
        gaps.append((merged[m][1], merged[m + 1][0]))
    gaps.append((merged[-1][1], merged[0][0] + twopi))
    return [(a, b) for (a, b) in gaps if b > a]


def union_info(disks):
    """disks: sequence of (cx, cy, r) with r >= 0 (a disk of radius 0 is ignored).  Returns (area, expo), where
    area is the area of the union and expo[i] is the angle (in radians) of the part of circle i outside the open
    interiors of the other disks.  Of two identical disks only the first one is kept."""
    area = mpf(0)
    expo = []
    for i, (cx, cy, r) in enumerate(disks):
        if r <= 0:
            expo.append(mpf(0))
            continue
        covs = []
        full = False
        for j, (cxj, cyj, rj) in enumerate(disks):
            if j == i or rj <= 0:
                continue
            if cxj == cx and cyj == cy and rj == r:
                if j < i:
                    full = True
                    break
                continue
            cv = cover((cx, cy), r, (cxj, cyj), rj)
            if cv == 'full':
                full = True
                break
            if cv is not None:
                covs.append(cv)
        if full:
            expo.append(mpf(0))
            continue
        tot = mpf(0)
        for (t1, t2) in exposed_arcs(covs):
            tot += t2 - t1
            area += r * r * (t2 - t1) + r * (cx * (mp.sin(t2) - mp.sin(t1)) - cy * (mp.cos(t2) - mp.cos(t1)))
        expo.append(tot)
    return area / 2, expo


def union_area_slice(disks):
    """Area of the union of the disks by vertical slices: the length of the union of the vertical chords at the
    abscissa x, integrated over x with mpmath.quad between all abscissae where the chord structure changes.
    Independent of union_info; used only in the tests."""
    ds = [(mpf(a), mpf(b), mpf(r)) for (a, b, r) in disks if r > 0]
    brk = set()
    for (a, b, r) in ds:
        brk.add(a - r); brk.add(a + r); brk.add(a)
    for i in range(len(ds)):
        for j in range(i + 1, len(ds)):
            (a1, b1, r1), (a2, b2, r2) = ds[i], ds[j]
            dx, dy = a2 - a1, b2 - b1
            d = mp.sqrt(dx * dx + dy * dy)
            if d == 0 or d >= r1 + r2 or d <= abs(r1 - r2):
                continue
            t = (r1 * r1 - r2 * r2 + d * d) / (2 * d)
            hh = mp.sqrt(r1 * r1 - t * t)
            for sgn in (1, -1):
                brk.add(a1 + (t * dx - sgn * hh * dy) / d)
    pts = sorted(brk)

    def chord(x):
        segs = []
        for (a, b, r) in ds:
            q = r * r - (x - a) ** 2
            if q > 0:
                w = mp.sqrt(q)
                segs.append((b - w, b + w))
        segs.sort()
        tot = mpf(0)
        cur = None
        for (lo, hi) in segs:
            if cur is None or lo > cur[1]:
                if cur is not None:
                    tot += cur[1] - cur[0]
                cur = [lo, hi]
            elif hi > cur[1]:
                cur[1] = hi
        if cur is not None:
            tot += cur[1] - cur[0]
        return tot

    return mp.quad(chord, pts)


# ---------------------------------------------------------------------------------------------- fast version
class TriGeom:
    """Pair data of three fixed centres (distances, squared distances, directions and their cosines and sines),
    so that the union routine below needs no square root of a distance, no atan2 and no sine or cosine."""

    def __init__(self, centres):
        self.c = [(mpf(x), mpf(y)) for (x, y) in centres]
        self.d = {}
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                dx = self.c[j][0] - self.c[i][0]
                dy = self.c[j][1] - self.c[i][1]
                d2 = dx * dx + dy * dy
                d = mp.sqrt(d2)
                self.d[(i, j)] = (d, d2, mp.atan2(dy, dx), dx / d, dy / d)


def _cover_fast(tg, i, ri, j, rj):
    """As cover(), for the centres i, j of tg.  Returns None, 'full' or (start, length, cs, ss, ce, se): the arc of
    directions from start to start + length with the cosines and sines of its two end directions."""
    d, d2, al, ca, sa = tg.d[(i, j)]
    if d + ri <= rj:
        return 'full'
    if d >= ri + rj or d + rj <= ri:
        return None
    cphi = (ri * ri + d2 - rj * rj) / (2 * ri * d)
    if cphi >= 1:
        return None
    if cphi <= -1:
        return 'full'
    sphi = mp.sqrt(1 - cphi * cphi)
    phi = mp.acos(cphi)
    # direction al - phi (start) and al + phi (end)
    return (al - phi, 2 * phi, ca * cphi + sa * sphi, sa * cphi - ca * sphi, ca * cphi - sa * sphi, sa * cphi + ca * sphi)


def _circle_contrib(cx, cy, r, covs):
    """Exposed angle and Green integral of circle (cx, cy, r) given its covering arcs (output of _cover_fast)."""
    twopi = 2 * mp.pi
    if not covs:
        return twopi, r * r * twopi
    iv = []
    for (st, ln, cs, ss, ce, se) in covs:
        if ln >= twopi:
            return mpf(0), mpf(0)
        s = st % twopi
        iv.append([s, s + ln, cs, ss, ce, se])
    iv.sort(key=lambda t: t[0])
    merged = []
    for it in iv:
        if merged and it[0] <= merged[-1][1]:
            if it[1] > merged[-1][1]:
                merged[-1][1] = it[1]
                merged[-1][4] = it[4]
                merged[-1][5] = it[5]
        else:
            merged.append(list(it))
    while len(merged) > 1 and merged[-1][1] - twopi >= merged[0][0]:
        first = merged.pop(0)
        if first[1] + twopi > merged[-1][1]:
            merged[-1][1] = first[1] + twopi
            merged[-1][4] = first[4]
            merged[-1][5] = first[5]
    if merged[-1][1] - merged[0][0] >= twopi:
        return mpf(0), mpf(0)
    ang = mpf(0)
    green = mpf(0)
    nm = len(merged)
    for m in range(nm):
        a = merged[m]
        b = merged[(m + 1) % nm]
        t1 = a[1]
        t2 = b[0] + (twopi if m == nm - 1 else 0)
        if not (t2 > t1):
            continue
        c1, s1 = a[4], a[5]          # end of arc a
        c2, s2 = b[2], b[3]          # start of arc b
        ang += t2 - t1
        green += r * r * (t2 - t1) + r * (cx * (s2 - s1) - cy * (c2 - c1))
    return ang, green


def union3_fast(tg, radii):
    """Area of the union of the disks B(c_i, radii[i]) for the centres of tg (radius 0 ignored) and the exposed
    angle of each circle; same results as union_info for distinct centres."""
    area = mpf(0)
    expo = [mpf(0)] * 3
    for i in range(3):
        r = radii[i]
        if r <= 0:
            continue
        covs = []
        full = False
        for j in range(3):
            if j == i or radii[j] <= 0:
                continue
            cv = _cover_fast(tg, i, r, j, radii[j])
            if cv == 'full':
                full = True
                break
            if cv is not None:
                covs.append(cv)
        if full:
            continue
        ang, g = _circle_contrib(tg.c[i][0], tg.c[i][1], r, covs)
        expo[i] = ang
        area += g
    return area / 2, expo
