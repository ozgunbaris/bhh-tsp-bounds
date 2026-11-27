"""
Reference areas of unions of disks for the tests of the independent M program (mpmath, at the caller's mp.dps).

  strip_area(disks)  the area as the integral over x of the total length of the union of the vertical chords,
                     with mpmath quadrature on the intervals between the x extremes of the disks and the x
                     coordinates of all pairwise intersection points (the integrand is smooth inside each interval);
                     independent of Green's formula and of Lemma lem:power.
  uarea(disks)       union_info of explore/independent_checks/T2_T3/geom_mp.py (Green's formula over the exposed
                     arcs), guarded: the area is also computed for the configuration rotated by 0.1 radian, and if
                     the two differ by more than 1e-30 (relative, at least absolute) strip_area is returned instead
                     and STATS["guard"] is increased.  Reason: the review MW-fast found that union_info drops an
                     exposed arc when one covering arc starts within 1e-40 of angle 0 and another ends within 1e-40
                     of 2 pi (geom_mp.py lines 70 and 226); a rotation moves the arc ends away from angle 0.
disks: list of (cx, cy, r) (numbers convertible to mpf).
"""
import itertools
import os
import sys

from mpmath import mp, mpf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(1, os.path.normpath(os.path.join(HERE, "..", "T2_T3")))
from geom_mp import union_info  # noqa: E402

STATS = {"unions": 0, "guard": 0}


def _chord_len(D, x):
    iv = []
    for (cx, cy, r) in D:
        q = r * r - (x - cx) ** 2
        if q > 0:
            s = mp.sqrt(q)
            iv.append((cy - s, cy + s))
    if not iv:
        return mpf(0)
    iv.sort()
    tot = mpf(0)
    lo, hi = iv[0]
    for (a, b) in iv[1:]:
        if a > hi:
            tot += hi - lo
            lo, hi = a, b
        elif b > hi:
            hi = b
    return tot + (hi - lo)


def strip_area(disks):
    D = [(mpf(a), mpf(b), mpf(c)) for (a, b, c) in disks if mpf(c) > 0]
    if not D:
        return mpf(0)
    br = set()
    for (cx, cy, r) in D:
        br.add(cx - r)
        br.add(cx + r)
    for (p, q) in itertools.combinations(D, 2):
        dx, dy = q[0] - p[0], q[1] - p[1]
        d2 = dx * dx + dy * dy
        if d2 == 0:
            continue
        d = mp.sqrt(d2)
        a = (d2 + p[2] ** 2 - q[2] ** 2) / (2 * d)
        h2 = p[2] ** 2 - a * a
        if h2 < 0:
            continue
        hh = mp.sqrt(h2)
        xm = p[0] + a * dx / d
        br.add(xm + hh * dy / d)
        br.add(xm - hh * dy / d)
    lo = min(cx - r for (cx, cy, r) in D)
    hi = max(cx + r for (cx, cy, r) in D)
    pts = sorted(x for x in br if lo <= x <= hi)
    tiny = mpf(10) ** (5 - mp.dps)
    tot = mpf(0)
    for (a, b) in zip(pts[:-1], pts[1:]):
        if b - a > tiny:
            tot += mp.quad(lambda x: _chord_len(D, x), [a, b])
    return tot


def uarea(disks):
    STATS["unions"] += 1
    D = [(mpf(a), mpf(b), mpf(c)) for (a, b, c) in disks]
    a = union_info(D)[0]
    c, s = mp.cos(mpf(1) / 10), mp.sin(mpf(1) / 10)
    b = union_info([(x * c - y * s, x * s + y * c, r) for (x, y, r) in D])[0]
    if abs(a - b) <= mpf(10) ** -30 * max(mpf(1), abs(a)):
        return a
    STATS["guard"] += 1
    return strip_area(D)
