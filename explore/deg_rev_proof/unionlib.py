# Area of a union of disks, two independent formulas in ordinary floating-point arithmetic.
#   green_area : boundary arcs of the union and Green's theorem (reference, not from the draft).
#   power_area : formula (power) of Lemma "power" of the draft: sum r_i^2 m_i / 2 + sum d_ik L_ik / 2,
#                with ">=" (strict = False) or ">" (strict = True) in the definition of E_ik.
# Written by the referee; imports nothing from explore/deg_impl.
import numpy as np
from numba import njit

TWO_PI = 2.0 * np.pi


@njit(cache=True)
def _uncovered(i, cx, cy, r, n, lo, hi):
    """Arcs of circle i outside all other closed disks.  Returns the number of arcs (-1: circle fully covered);
    arcs are [lo[q], hi[q]] with 0 <= lo < hi <= 2 pi (a free circle is the one arc [0, 2 pi])."""
    a0 = np.empty(2 * n + 2)
    a1 = np.empty(2 * n + 2)
    na = 0
    for k in range(n):
        if k == i:
            continue
        dx = cx[k] - cx[i]
        dy = cy[k] - cy[i]
        d = np.sqrt(dx * dx + dy * dy)
        if d + r[i] <= r[k]:
            if d == 0.0 and r[i] == r[k] and i < k:
                continue  # equal disks: keep the first
            return -1
        if d + r[k] <= r[i] or d >= r[i] + r[k]:
            continue
        t = (d * d + r[i] * r[i] - r[k] * r[k]) / (2.0 * d)
        q = t / r[i]
        if q >= 1.0:
            continue
        if q <= -1.0:
            return -1
        al = np.arccos(q)
        ph = np.arctan2(dy, dx)
        s = (ph - al) % TWO_PI
        e = s + 2.0 * al
        if e <= TWO_PI:
            a0[na] = s
            a1[na] = e
            na += 1
        else:
            a0[na] = s
            a1[na] = TWO_PI
            na += 1
            a0[na] = 0.0
            a1[na] = e - TWO_PI
            na += 1
    # sort the covered intervals by their start
    for a in range(1, na):
        x0 = a0[a]
        x1 = a1[a]
        b = a - 1
        while b >= 0 and a0[b] > x0:
            a0[b + 1] = a0[b]
            a1[b + 1] = a1[b]
            b -= 1
        a0[b + 1] = x0
        a1[b + 1] = x1
    ng = 0
    cur = 0.0
    for a in range(na):
        if a0[a] > cur:
            lo[ng] = cur
            hi[ng] = a0[a]
            ng += 1
        if a1[a] > cur:
            cur = a1[a]
    if cur < TWO_PI:
        lo[ng] = cur
        hi[ng] = TWO_PI
        ng += 1
    return ng


@njit(cache=True)
def green_area(cx, cy, r, n):
    lo = np.empty(2 * n + 3)
    hi = np.empty(2 * n + 3)
    area = 0.0
    for i in range(n):
        if r[i] <= 0.0:
            continue
        ng = _uncovered(i, cx, cy, r, n, lo, hi)
        for q in range(ng):
            t1 = lo[q]
            t2 = hi[q]
            area += 0.5 * (r[i] * r[i] * (t2 - t1) + r[i] * (cx[i] * (np.sin(t2) - np.sin(t1)) - cy[i] * (np.cos(t2) - np.cos(t1))))
    return area


@njit(cache=True)
def power_area(cx, cy, r, n, strict):
    """Right side of (power).  All radii positive and all centres different."""
    lo = np.empty(2 * n + 3)
    hi = np.empty(2 * n + 3)
    area = 0.0
    for i in range(n):
        # m_i: measure of the points of circle i in the interior of no other disk
        ng = _uncovered(i, cx, cy, r, n, lo, hi)
        for q in range(ng):
            area += 0.5 * r[i] * r[i] * (hi[q] - lo[q])
    for i in range(n):
        for k in range(i + 1, n):
            dx = cx[k] - cx[i]
            dy = cy[k] - cy[i]
            d = np.sqrt(dx * dx + dy * dy)
            ex = dx / d
            ey = dy / d
            t = (d * d + r[i] * r[i] - r[k] * r[k]) / (2.0 * d)
            l2 = r[i] * r[i] - t * t
            if l2 <= 0.0:
                continue
            ell = np.sqrt(l2)
            # points z(s) = c_i + t e + s e_perp, -ell <= s <= ell; on the line f_i = t^2 + s^2 - r_i^2
            s0 = -ell
            s1 = ell
            bx = cx[i] + t * ex
            by = cy[i] + t * ey
            px = -ey
            py = ex
            for m in range(n):
                if m == i or m == k:
                    continue
                # h(s) = f_m(z(s)) - f_i(z(s)) = A + B s  (affine)
                ux = bx - cx[m]
                uy = by - cy[m]
                A = (ux * ux + uy * uy - r[m] * r[m]) - (t * t - r[i] * r[i])
                B = 2.0 * (ux * px + uy * py)
                if B == 0.0:
                    if (strict and A <= 0.0) or ((not strict) and A < 0.0):
                        s1 = s0 - 1.0
                elif B > 0.0:
                    v = -A / B
                    if v > s0:
                        s0 = v
                else:
                    v = -A / B
                    if v < s1:
                        s1 = v
            if s1 > s0:
                area += 0.5 * d * (s1 - s0)
    return area


@njit(cache=True)
def grid_area(cx, cy, r, n, g):
    """Midpoint count on a g x g grid over the bounding box (third, crude reference)."""
    x0 = 1e300
    x1 = -1e300
    y0 = 1e300
    y1 = -1e300
    for i in range(n):
        x0 = min(x0, cx[i] - r[i])
        x1 = max(x1, cx[i] + r[i])
        y0 = min(y0, cy[i] - r[i])
        y1 = max(y1, cy[i] + r[i])
    hx = (x1 - x0) / g
    hy = (y1 - y0) / g
    cnt = 0
    for a in range(g):
        x = x0 + (a + 0.5) * hx
        for b in range(g):
            y = y0 + (b + 0.5) * hy
            for i in range(n):
                if (x - cx[i]) ** 2 + (y - cy[i]) ** 2 <= r[i] * r[i]:
                    cnt += 1
                    break
    return cnt * hx * hy
