"""Geometry and Poisson helpers for the exact near2 far term (floating point, round to nearest; estimates only).

Origin.  lens is cellsum.lens and pge, ppois, joint, inter_area are geom.py of explore/Ao_term/design (copied
unchanged apart from the PI import, so that the numba cache stays inside this folder).  New here:
  ple(k, a)                    P(Poisson(a) <= k)
  all_inter(cx, cy, rr, n, out) areas of the intersections of every subset of n <= 4 discs in one pass over the
                               boundary arcs: out[m] = |intersection of the discs whose bits are set in m|.
Method of all_inter.  By Green's theorem the area of a convex region is (1/2) of the integral of x dy - y dx over its
boundary.  The boundary of the intersection of the discs in a set S consists of the arcs of the circles i in S that
lie inside every other disc of S.  Each circle is cut at its crossings with the other circles; an arc of circle i
whose midpoint lies inside exactly the discs of a set m contributes its Green integral to out[s + {i}] for every
subset s of m.  test_venn.py checks it against inter_area, the lens formula and grid counts.
"""
import math

import numpy as np
from numba import njit

PI = math.pi
TWO_PI = 2.0 * math.pi
KAPPA = 0.54
C = -0.08


@njit(cache=True)
def lens(d, r1, r2):
    """area of B(0,r1) intersect B(x,r2), |x| = d"""
    if r1 <= 0.0 or r2 <= 0.0:
        return 0.0
    if d >= r1 + r2:
        return 0.0
    if d <= abs(r1 - r2):
        m = min(r1, r2)
        return PI * m * m
    c1 = (d * d + r1 * r1 - r2 * r2) / (2.0 * d * r1)
    c2 = (d * d + r2 * r2 - r1 * r1) / (2.0 * d * r2)
    c1 = min(1.0, max(-1.0, c1)); c2 = min(1.0, max(-1.0, c2))
    q = (-d + r1 + r2) * (d + r1 - r2) * (d - r1 + r2) * (d + r1 + r2)
    q = max(q, 0.0)
    return r1 * r1 * math.acos(c1) + r2 * r2 * math.acos(c2) - 0.5 * math.sqrt(q)


@njit(cache=True)
def pge(k, a):
    """P(Poisson(a) >= k)"""
    if k <= 0:
        return 1.0
    s = 0.0; term = 1.0
    for i in range(k):
        if i > 0:
            term *= a / i
        s += term
    v = 1.0 - s * math.exp(-a)
    return v if v > 0.0 else 0.0


@njit(cache=True)
def ple(k, a):
    """P(Poisson(a) <= k)"""
    if k < 0:
        return 0.0
    s = 0.0; term = 1.0
    for i in range(k + 1):
        if i > 0:
            term *= a / i
        s += term
    return s * math.exp(-a)


@njit(cache=True)
def ppois(n, a):
    p = math.exp(-a)
    for i in range(1, n + 1):
        p *= a / i
    return p


@njit(cache=True)
def joint(k2, k3, a2, a3, u):
    """P(n2 + nU >= k2, n3 + nU >= k3) for independent Poisson counts of means a2, a3, u"""
    K = max(k2, k3)
    if K <= 0:
        return 1.0
    tot = 0.0; cum = 0.0
    for n in range(K):
        pn = ppois(n, u); cum += pn
        tot += pn * pge(k2 - n, a2) * pge(k3 - n, a3)
    rest = 1.0 - cum
    return tot + (rest if rest > 0.0 else 0.0)


@njit(cache=True)
def inter_area(cx, cy, rr, n):
    """area of the intersection of n <= 3 discs, by integrating x dy - y dx over boundary arcs inside all others"""
    tot = 0.0
    for i in range(n):
        br = np.empty(8); nb = 0
        br[nb] = 0.0; nb += 1
        for j in range(n):
            if j == i:
                continue
            dx = cx[j] - cx[i]; dy = cy[j] - cy[i]; D = math.sqrt(dx * dx + dy * dy)
            if D == 0.0:
                continue
            gam = (rr[i] * rr[i] + D * D - rr[j] * rr[j]) / (2 * rr[i] * D)
            if gam > -1.0 and gam < 1.0:
                al = math.atan2(dy, dx); de = math.acos(gam)
                for e in (al - de, al + de):
                    e = e % (2 * PI)
                    br[nb] = e; nb += 1
        b = np.sort(br[:nb])
        for k in range(nb):
            a0 = b[k]; a1 = b[k + 1] if k + 1 < nb else b[0] + 2 * PI
            if a1 - a0 <= 0.0:
                continue
            m = 0.5 * (a0 + a1)
            px = cx[i] + rr[i] * math.cos(m); py = cy[i] + rr[i] * math.sin(m)
            ok = True
            for j in range(n):
                if j != i and (px - cx[j]) ** 2 + (py - cy[j]) ** 2 >= rr[j] * rr[j]:
                    ok = False
            if ok:
                tot += 0.5 * (rr[i] * rr[i] * (a1 - a0) + rr[i] * (cx[i] * (math.sin(a1) - math.sin(a0))
                                                                     - cy[i] * (math.cos(a1) - math.cos(a0))))
    return tot


@njit(cache=True)
def _add_arc(out, i, mask, G):
    s = mask
    while True:
        out[s | (1 << i)] += G
        if s == 0:
            break
        s = (s - 1) & mask


@njit(cache=True)
def all_inter(cx, cy, rr, n, out):
    """out[m] = area of the intersection of the discs in the bitmask m, for m = 1 .. 2^n - 1 (n <= 4; out[0] unused).
    A disc of radius <= 0 is empty: every intersection containing it gets area 0."""
    for m in range(1 << n):
        out[m] = 0.0
    ang = np.empty(8)
    for i in range(n):
        ri = rr[i]
        if ri <= 0.0:
            continue
        nb = 0
        for j in range(n):
            if j == i or rr[j] <= 0.0:
                continue
            dx = cx[j] - cx[i]; dy = cy[j] - cy[i]; D = math.sqrt(dx * dx + dy * dy)
            if D == 0.0:
                continue
            gam = (ri * ri + D * D - rr[j] * rr[j]) / (2.0 * ri * D)
            if gam > -1.0 and gam < 1.0:
                al = math.atan2(dy, dx); de = math.acos(gam)
                e = (al - de) % TWO_PI
                ang[nb] = e; nb += 1
                e = (al + de) % TWO_PI
                ang[nb] = e; nb += 1
        if nb == 0:
            px = cx[i] + ri; py = cy[i]
            mask = 0
            for j in range(n):
                if j != i and rr[j] > 0.0 and (px - cx[j]) ** 2 + (py - cy[j]) ** 2 < rr[j] * rr[j]:
                    mask |= 1 << j
            _add_arc(out, i, mask, PI * ri * ri)
            continue
        b = np.sort(ang[:nb])
        for k in range(nb):
            a0 = b[k]
            a1 = b[k + 1] if k + 1 < nb else b[0] + TWO_PI
            if a1 - a0 <= 0.0:
                continue
            mid = 0.5 * (a0 + a1)
            px = cx[i] + ri * math.cos(mid); py = cy[i] + ri * math.sin(mid)
            mask = 0
            for j in range(n):
                if j != i and rr[j] > 0.0 and (px - cx[j]) ** 2 + (py - cy[j]) ** 2 < rr[j] * rr[j]:
                    mask |= 1 << j
            G = 0.5 * (ri * ri * (a1 - a0) + ri * (cx[i] * (math.sin(a1) - math.sin(a0))
                                                    - cy[i] * (math.cos(a1) - math.cos(a0))))
            _add_arc(out, i, mask, G)
    return out
