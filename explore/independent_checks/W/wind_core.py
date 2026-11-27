"""
Independent lower bound of the joint group term

    W = V4' - E^o[ M(o) ; Q(o) is a closed group ]

written from the statements only:
  explore/g4_impl/draft_section_groups.tex  (Definition Delta4, eq. (reduced), Lemmas shape4, size4, cellD, cellA,
                                             cellvol, sym4, Proposition cells4, Remark rounding4 (a)-(c))
  explore/joint_lemma/prover_B/joint_lemma.tex (Proposition W: Delta** = Delta* - sum_x M*_x, and the cell bound
                                             Mbar*_x = (1/2)(min_{p != p'} [wbar_xp - wlow_pp'])_+ of Section "W")
  paper/bhh_bounds.tex, Appendix A (Lemma union, eq. (lens)) for the area of a union of three disks.

No production routine body was read.  Enclosures of exp, arccos, arctan and the geometry helpers of three disks come
from the independent module explore/independent_checks/T/tind_core.py.  Every inexact double operation whose result
enters a bound is followed by np.nextafter in the safe direction (up / dn).

Cell sum (Proposition cells4, eq. (cells4r), with Delta_F,t replaced by the bound of Delta**):

  W >= pi / (2 (N s)^4) * sum_C |Sigma C| sum_t K(Ubar_C; rho_{t-1}, rho_t) sum_{F in C} M_F Dlow**_{F,t}

  Dlow**_{F,t} = max(0, Dlow_{F,t} - sum_x Mbar*_x),  Dlow_{F,t} the number of Lemma cellD,
  levels sigma+ = -c/rho_{t-1}, sigma- = -c/rho_t.
For c = 0 and rmode 0 the closed form (cells4c0): 15 pi^{3/2} / (32 (N s)^4) sum_C |Sigma C| Ubar_C^{-7/2} sum_F M_F D**_F.

Indices: points 0 = o, 1 = e1, 2 = v, 3 = z.  Pairs 0 = {o,e1}, 1 = {o,v}, 2 = {o,z}, 3 = {e1,v}, 4 = {e1,z},
5 = {v,z}.  Distance variables 0 = l_0v, 1 = l_1v, 2 = l_0z, 3 = l_1z, 4 = l_vz.
T0 = {e1, v, z} has the pairs 3, 4, 5;  T1 = {o, v, z} has the pairs 1, 2, 5.

Counters returned for comparison with production (their meaning is inferred from the production docstring and the
comparisons in test_compare_prod.py):
  coarse  = representative coarse cells with both squares in the square list and gap distance < 1 (evaluated)
  positive= coarse cells with a positive value
  fine    = fine cells with a positive volume count M_F
  volume  = sum of M_F * |Sigma C|
  ucase[0..5] = union calls ending with one disk, two disks, case (C), case (L), case (G), no case proven
"""
import math
import os
import sys

import numpy as np
from numba import njit, prange

HERE = os.path.dirname(os.path.abspath(__file__))
_TDIR = os.path.normpath(os.path.join(HERE, "..", "T"))
if _TDIR not in sys.path:
    sys.path.insert(0, _TDIR)
from tind_core import (up, dn, PI_LO, PI_HI, TWOPI_LO, TWOPI_HI, exp_neg, acos_pt, atan2_iv,   # noqa: E402
                       atan_iv, imul, make_geo, _side, union3, _reduce, _expm_series)

INF = np.inf

# lower bound of |B(o,1) u B(e1,1)| = 4 pi / 3 + sqrt(3) / 2  (directed operations, checked in test_enclosures.py)
C01_LO = float(np.nextafter(np.nextafter(np.nextafter(4.0 * PI_LO, -INF) / 3.0, -INF)
                            + np.nextafter(math.sqrt(3.0), -INF) * 0.5, -INF))

# the 12 paths through four points: middle pair e and one of the two perfect matchings without e.
# matchings 0 = {0, 5}, 1 = {1, 4}, 2 = {2, 3}
MATCHA = np.array([0, 1, 2], dtype=np.int64)
MATCHB = np.array([5, 4, 3], dtype=np.int64)
PATH_E = np.array([0, 0, 5, 5, 1, 1, 4, 4, 2, 2, 3, 3], dtype=np.int64)
PATH_M = np.array([1, 2, 1, 2, 0, 2, 0, 2, 0, 1, 0, 1], dtype=np.int64)
PATH_MASK = np.zeros(12, dtype=np.int64)
for _p in range(12):
    _m = PATH_M[_p]
    PATH_MASK[_p] = (1 << PATH_E[_p]) | (1 << MATCHA[_m]) | (1 << MATCHB[_m])

# Mbar*_x: for every point x and every other point p, the pair {x,p} and the two pairs at p other than {x,p}
MX_E = np.array([[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]], dtype=np.int64)          # pair {x,p}
MX_A = np.array([[3, 3, 4], [1, 1, 2], [0, 0, 2], [0, 0, 1]], dtype=np.int64)          # first pair {p,p'}
MX_B = np.array([[4, 5, 5], [2, 5, 5], [2, 4, 4], [1, 3, 3]], dtype=np.int64)          # second pair {p,p'}


def _check_tables():
    pid = {}
    k = 0
    for a in range(4):
        for b in range(a + 1, 4):
            pid[frozenset((a, b))] = k
            k += 1
    for x in range(4):
        others = [p for p in range(4) if p != x]
        for t, p in enumerate(others):
            assert MX_E[x, t] == pid[frozenset((x, p))]
            rest = [pid[frozenset((p, pp))] for pp in range(4) if pp not in (x, p)]
            assert sorted(rest) == sorted([MX_A[x, t], MX_B[x, t]])
    paths = set()
    import itertools
    for perm in itertools.permutations(range(4)):
        if perm[0] < perm[3]:
            paths.add(frozenset(pid[frozenset((perm[i], perm[i + 1]))] for i in range(3)))
    mine = set(frozenset(i for i in range(6) if (PATH_MASK[p] >> i) & 1) for p in range(12))
    assert paths == mine and len(mine) == 12


_check_tables()


# ------------------------------------------------------------------------------------------------ small helpers
@njit(cache=True)
def sqrt_dn(x):
    if x <= 0.0:
        return 0.0
    return dn(math.sqrt(x))


@njit(cache=True)
def sqrt_up(x):
    return up(math.sqrt(x))


@njit(cache=True)
def up0(x):
    """up(x), except that an exact 0 stays 0 (a computed difference of two doubles is 0 only when they are equal)"""
    if x == 0.0:
        return 0.0
    return up(x)


@njit(cache=True)
def centre_dist_hi(ax, ay, bx, by):
    """upper bound of the distance of two points given by doubles; 0 when the points are equal"""
    gx = up0(abs(ax - bx))
    gy = up0(abs(ay - by))
    if gx == 0.0 and gy == 0.0:
        return 0.0
    return sqrt_up(up(up(gx * gx) + up(gy * gy)))


@njit(cache=True)
def gpt(i, N):
    """enclosure of the grid point i / N: the two doubles next to the rounded quotient (Remark rounding4 (a))"""
    x = i / N
    return dn(x), up(x)


@njit(cache=True)
def abs_range(lo, hi):
    """smallest and largest absolute value over [lo, hi]"""
    if lo <= 0.0 <= hi:
        amin = 0.0
    else:
        amin = min(abs(lo), abs(hi))
    return amin, max(abs(lo), abs(hi))


@njit(cache=True)
def dist_iv(dxl, dxh, dyl, dyh):
    """range of |(x, y)| over the rectangle [dxl, dxh] x [dyl, dyh] (Proposition cells4 (i)); upper end not cut"""
    xmin, xmax = abs_range(dxl, dxh)
    ymin, ymax = abs_range(dyl, dyh)
    lo2 = dn(dn(xmin * xmin) + dn(ymin * ymin)) if (xmin > 0.0 or ymin > 0.0) else 0.0
    hi2 = up(up(xmax * xmax) + up(ymax * ymax))
    return sqrt_dn(lo2), sqrt_up(hi2)


@njit(cache=True)
def rect_point_dist(xlo, xhi, ylo, yhi, px):
    """distance range from the rectangle to the point (px, 0), px in {0, 1}"""
    if px == 0.0:
        return dist_iv(xlo, xhi, ylo, yhi)
    return dist_iv(dn(xlo - px), up(xhi - px), ylo, yhi)


@njit(cache=True)
def rect_rect_dist(axlo, axhi, aylo, ayhi, bxlo, bxhi, bylo, byhi):
    """distance range between points of two rectangles (rectangle of the differences a - b)"""
    return dist_iv(dn(axlo - bxhi), up(axhi - bxlo), dn(aylo - byhi), up(ayhi - bylo))


# ------------------------------------------------------------------------------------------------ lens area
@njit(cache=True)
def two_sum(a, b):
    """s = fl(a + b) and the exact error a + b - s (Knuth's TwoSum; valid without fastmath)"""
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


@njit(cache=True)
def add_lo(a, b):
    s, e = two_sum(a, b)
    return s if e >= 0.0 else dn(s)


@njit(cache=True)
def add_hi(a, b):
    s, e = two_sum(a, b)
    return s if e <= 0.0 else up(s)


@njit(cache=True)
def lens_lo(s, t, rho):
    """lower bound of the area of B(o, s) n B(u, t) with |u| = rho (doubles s, t > 0, rho >= 0), eq. (lens),
    written with the factors f1 = s + t - rho, f2 = rho + s - t, f3 = rho - s + t, f4 = rho + s + t:
      acos((rho^2 + s^2 - t^2) / (2 rho s)) = 2 atan(sqrt(f1 f3 / (f2 f4))),
      acos((rho^2 + t^2 - s^2) / (2 rho t)) = 2 atan(sqrt(f1 f2 / (f3 f4))),
      area = s^2 * first + t^2 * second - sqrt(f1 f2 f3 f4) / 2,
    with the factors enclosed by exact-when-possible sums (two_sum), so that the bound stays accurate when the
    circles are nearly tangent.  f1 <= 0 proves rho >= s + t (area 0); f2 <= 0 or f3 <= 0 proves rho <= |s - t|
    (area pi min(s, t)^2).  Used at an upper bound rho of the distance of the centres (the area decreases in it)."""
    m = min(s, t)
    cap = dn(PI_LO * dn(m * m))
    pl = add_lo(s, t)
    ph = add_hi(s, t)
    dl = add_lo(s, -t)
    dh = add_hi(s, -t)
    f1l = add_lo(pl, -rho)
    f1h = add_hi(ph, -rho)
    f2l = add_lo(rho, dl)
    f2h = add_hi(rho, dh)
    f3l = add_lo(rho, -dh)
    f3h = add_hi(rho, -dl)
    f4l = add_lo(rho, pl)
    f4h = add_hi(rho, ph)
    if f1h <= 0.0:
        return 0.0
    if f2h <= 0.0 or f3h <= 0.0:
        return cap
    f1l = max(f1l, 0.0)
    f2l = max(f2l, 0.0)
    f3l = max(f3l, 0.0)
    # lower bounds of the two angles
    r1 = dn(dn(f1l * f3l) / up(f2h * f4h))
    r2 = dn(dn(f1l * f2l) / up(f3h * f4h))
    a1, _ = atan_iv(sqrt_dn(r1), sqrt_dn(r1))
    a2, _ = atan_iv(sqrt_dn(r2), sqrt_dn(r2))
    q = up(up(f1h * f2h) * up(f3h * f4h))
    root = up(math.sqrt(q))
    val = dn(dn(dn(dn(s * s) * (2.0 * a1)) + dn(dn(t * t) * (2.0 * a2))) - root * 0.5)
    if val < 0.0:
        val = 0.0
    if val > cap:
        val = cap
    return val


# ------------------------------------------------------------------------------------------------ union of three disks
@njit(cache=True)
def _dist2_point(pxlo, pxhi, pylo, pyhi, cx, cy):
    """range of the squared distance from the point box to the centre (cx, cy)"""
    a, b = abs_range(dn(pxlo - cx), up(pxhi - cx))
    c, d = abs_range(dn(pylo - cy), up(pyhi - cy))
    lo = dn(dn(a * a) + dn(c * c)) if (a > 0.0 or c > 0.0) else 0.0
    return max(lo, 0.0), up(up(b * b) + up(d * d))


@njit(cache=True)
def u3_upper(X, Y, R, stats):
    """upper bound of |B((0,0),1) u B((1,0),1) u B((X,Y),R)| for Y > 0 by Lemma union of the paper:
    (N) removal one pair at a time, then (G), (C), (L) in this order; no case proven: the Green hull of
    tind_core.union3.  stats[0..5] count: one disk, two disks, (C), (L), (G), no case
    proven.  This is the order of the six production counters info[4:10], established by comparison on small
    grids (test_compare_prod.py); the tests themselves are made in the order (G), (C), (L)."""
    g = make_geo(X, Y)
    l13l = g[0]
    l13h = g[1]
    l23l = g[2]
    l23h = g[3]
    r2l = dn(R * R)
    r2h = up(R * R)
    pr2h = up(PI_HI * r2h)
    # (N): pair (1,2) never; pair (1,3); pair (2,3)
    has1 = True
    has2 = True
    has3 = True
    if R >= up(1.0 + l13h):
        has1 = False
    elif 1.0 >= up(R + l13h):
        has3 = False
    if has3 and has2:
        if R >= up(1.0 + l23h):
            has2 = False
        elif 1.0 >= up(R + l23h):
            has3 = False
    nd = (1 if has1 else 0) + (1 if has2 else 0) + (1 if has3 else 0)
    if nd == 1:
        stats[0] += 1
        if has3:
            return pr2h
        return PI_HI
    if nd == 2:
        stats[1] += 1
        if not has3:
            return up(up(PI_HI + PI_HI) - lens_lo(1.0, 1.0, 1.0))
        if has1:
            return up(up(PI_HI + pr2h) - lens_lo(1.0, R, l13h))
        return up(up(PI_HI + pr2h) - lens_lo(1.0, R, l23h))
    # three disks: the crossing of the pairs (1,3) and (2,3) must be proven
    s12 = _side(1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0)
    s21 = _side(1.0, 1.0, 1.0, 1.0, 1.0, 1.0, -1.0, -1.0, 0.0, 0.0)
    s13 = _side(1.0, R, g[0], g[1], g[4], g[5], g[8], g[9], g[10], g[11])
    s31 = _side(R, 1.0, g[0], g[1], g[4], g[5], -g[9], -g[8], -g[11], -g[10])
    s23 = _side(1.0, R, g[2], g[3], g[6], g[7], g[12], g[13], g[14], g[15])
    s32 = _side(R, 1.0, g[2], g[3], g[6], g[7], -g[13], -g[12], -g[15], -g[14])
    if s13[0] != 4 or s23[0] != 4 or s31[0] != 4 or s32[0] != 4 or s12[0] != 4:
        stats[5] += 1
        lo, hi = union3(1.0, 1.0, R, g)
        return hi
    w1l = g[16]
    w1h = g[17]
    w2l = g[18]
    w2h = g[19]
    w3l = g[20]
    w3h = g[21]
    # half-widths phi_ij (arc of circle i inside disk j)
    p12l = s12[1]
    p12h = s12[2]
    p21l = s21[1]
    p21h = s21[2]
    p13l = s13[1]
    p13h = s13[2]
    p31l = s31[1]
    p31h = s31[2]
    p23l = s23[1]
    p23h = s23[2]
    p32l = s32[1]
    p32h = s32[2]
    # intersection points (absolute).  _side returns P+ = t e + u e_perp and P- = t e - u e_perp relative to c_i.
    # pair (1,2): inner (side of v3, y > 0) = P+, outer = P-.
    i12xl, i12xh, i12yl, i12yh = s12[3], s12[4], s12[5], s12[6]
    o12xl, o12xh, o12yl, o12yh = s12[7], s12[8], s12[9], s12[10]
    # pair (1,3) seen from c1: v2 lies on the side of P-, so inner = P-, outer = P+
    i13xl, i13xh, i13yl, i13yh = s13[7], s13[8], s13[9], s13[10]
    o13xl, o13xh, o13yl, o13yh = s13[3], s13[4], s13[5], s13[6]
    # pair (2,3) seen from c2 = (1,0): v1 lies on the side of P+, so inner = P+, outer = P-
    i23xl, i23xh, i23yl, i23yh = dn(1.0 + s23[3]), up(1.0 + s23[4]), s23[5], s23[6]
    o23xl, o23xh, o23yl, o23yh = dn(1.0 + s23[7]), up(1.0 + s23[8]), s23[9], s23[10]
    # (G): inner points inside the third disk, outer points outside it
    a, b = _dist2_point(i12xl, i12xh, i12yl, i12yh, X, Y)
    gok = b < r2l
    a, b = _dist2_point(o12xl, o12xh, o12yl, o12yh, X, Y)
    gok = gok and a > r2h
    a, b = _dist2_point(i13xl, i13xh, i13yl, i13yh, 1.0, 0.0)
    gok = gok and b < 1.0
    a, b = _dist2_point(o13xl, o13xh, o13yl, o13yh, 1.0, 0.0)
    gok = gok and a > 1.0
    a, b = _dist2_point(i23xl, i23xh, i23yl, i23yh, 0.0, 0.0)
    gok = gok and b < 1.0
    a, b = _dist2_point(o23xl, o23xh, o23yl, o23yh, 0.0, 0.0)
    gok = gok and a > 1.0
    if gok:
        stats[4] += 1
        e1h = up(up(up(TWOPI_HI - w1l) - p12l) - p13l)
        e2h = up(up(up(TWOPI_HI - w2l) - p21l) - p23l)
        e3h = up(up(up(TWOPI_HI - w3l) - p31l) - p32l)
        tot = up(e1h + e2h)
        tot = up(tot + up(r2h * e3h))
        # (Y23 - Y12)
        tot = up(tot + up(o23yh - o12yl))
        # X (Y13 - Y23) - Y (X13 - X23)
        dyl = dn(o13yl - o23yh)
        dyh = up(o13yh - o23yl)
        dxl = dn(o13xl - o23xh)
        dxh = up(o13xh - o23xl)
        m1l, m1h = imul(X, X, dyl, dyh)
        m2l, m2h = imul(Y, Y, dxl, dxh)
        tot = up(tot + up(m1h - m2l))
        return min(up(tot * 0.5), up(up(PI_HI + PI_HI) + pr2h))
    # (C): phi_ij + phi_ik >= 2 pi - omega_i  =>  B_i inside B_j u B_k
    if dn(p12l + p13l) >= up(TWOPI_HI - w1l):
        stats[2] += 1
        return up(up(PI_HI + pr2h) - lens_lo(1.0, R, l23h))
    if dn(p21l + p23l) >= up(TWOPI_HI - w2l):
        stats[2] += 1
        return up(up(PI_HI + pr2h) - lens_lo(1.0, R, l13h))
    if dn(p31l + p32l) >= up(TWOPI_HI - w3l):
        stats[2] += 1
        return up(up(PI_HI + PI_HI) - lens_lo(1.0, 1.0, 1.0))
    # (L): omega_i + phi_ij <= phi_ik and omega_j + phi_ji <= phi_jk  =>  B_i n B_j inside B_k
    tot3 = up(up(PI_HI + PI_HI) + pr2h)
    # pair (1,2), k = 3: at v1 the angle from v2 to v3 is omega_1; at v2 the angle from v1 to v3 is omega_2
    if up(w1h + p12h) <= p13l and up(w2h + p21h) <= p23l:
        stats[3] += 1
        return up(up(tot3 - lens_lo(1.0, R, l13h)) - lens_lo(1.0, R, l23h))
    # pair (1,3), k = 2
    if up(w1h + p13h) <= p12l and up(w3h + p31h) <= p32l:
        stats[3] += 1
        return up(up(tot3 - lens_lo(1.0, 1.0, 1.0)) - lens_lo(1.0, R, l23h))
    # pair (2,3), k = 1
    if up(w2h + p23h) <= p21l and up(w3h + p32h) <= p31l:
        stats[3] += 1
        return up(up(tot3 - lens_lo(1.0, 1.0, 1.0)) - lens_lo(1.0, R, l13h))
    stats[5] += 1
    lo, hi = union3(1.0, 1.0, R, g)
    return hi


@njit(cache=True)
def u3_reflected(cx, cy, R, stats):
    """the reflections of Lemma cellA: centre into {y > 0}, and a first coordinate in (1/2, 1] into {x <= 1/2}"""
    X = cx
    Y = abs(cy)
    if 0.5 < X <= 1.0:
        X = 1.0 - X
    return u3_upper(X, Y, R, stats)


# ------------------------------------------------------------------------------------------------ size integral
@njit(cache=True)
def exp_lohi(xl, xh):
    """(lower bound of e^{-xh}, upper bound of e^{-xl}) for 0 <= xl <= xh, xh - xl small, with one series:
    xl = k ln 2 + r, r in [rlo, rhi] (tind_core._reduce), [a, b] encloses e^{-rlo} (tind_core._expm_series);
    e^{-xl} <= 2^{-k} b, and e^{-xh} >= 2^{-k} e^{-rlo} e^{-d} >= 2^{-k} a (1 - d) with d >= (rhi - rlo) + (xh - xl).
    Above 700 the bounds 0 and 1e-304 of tind_core.exp_neg are used."""
    if xh > 700.0 or xl > 700.0 or not (xh - xl < 0.5):
        return exp_neg(xl, xh)
    k, rlo, rhi = _reduce(xl)
    if k < 0:
        return exp_neg(xl, xh)
    a, b = _expm_series(rlo)
    d = up(up(rhi - rlo) + up(xh - xl))
    hi = math.ldexp(b, -k)
    lo = math.ldexp(dn(a * dn(1.0 - d)), -k)
    return max(lo, 0.0), hi


@njit(cache=True)
def edge_data(U, rho):
    """for the edge rho and the area bound U: (x_lo, x_hi) enclosing U rho^2, a lower bound of e^{-x_hi} and an upper
    bound of e^{-x_lo}"""
    xl = dn(U * dn(rho * rho))
    xh = up(U * up(rho * rho))
    el, eh = exp_lohi(max(xl, 0.0), xh)
    return xl, xh, el, eh


@njit(cache=True)
def gamma3_lo_at(x, e_lo):
    """lower bound of Gamma(3, x) = (x^2 + 2x + 2) e^{-x} at the double x >= 0, given a lower bound of e^{-x}"""
    p = dn(dn(dn(x * x) + 2.0 * x) + 2.0)
    return dn(p * e_lo)


@njit(cache=True)
def gamma3_hi_at(x, e_hi):
    p = up(up(up(x * x) + 2.0 * x) + 2.0)
    return up(p * e_hi)


@njit(cache=True)
def K_lo(U, r0, r1, x0h, e0l, x1l, e1h, e1l):
    """lower bound of K(U; r0, r1) = r0 J5 + (1/2)(r1 - r0)^2 min(phi(r0), phi(r1)) (eq. (J6)), r0 > 0.
    x0h >= U r0^2 with e0l <= e^{-x0h};  x1l <= U r1^2 with e1h >= e^{-x1l};  e1l <= e^{-U r1^2 (upper)}"""
    g0 = gamma3_lo_at(x0h, e0l)
    g1 = gamma3_hi_at(x1l, e1h)
    u3h = up(up(U * U) * U)
    j5 = dn(dn(g0 - g1) / up(2.0 * u3h))
    if j5 < 0.0:
        j5 = 0.0
    r05 = dn(dn(dn(r0 * r0) * dn(r0 * r0)) * r0)
    r15 = dn(dn(dn(r1 * r1) * dn(r1 * r1)) * r1)
    ph0 = dn(r05 * e0l)
    ph1 = dn(r15 * e1l)
    d = dn(r1 - r0)
    tail = dn(dn(0.5 * dn(d * d)) * min(ph0, ph1))
    if tail < 0.0:
        tail = 0.0
    return max(dn(dn(r0 * j5) + tail), 0.0)


@njit(cache=True)
def pow_m72_lo(U):
    """lower bound of U^{-7/2}"""
    d = up(up(up(U * U) * U) * up(math.sqrt(U)))
    return dn(1.0 / d)


# ------------------------------------------------------------------------------------------------ the reduced term
@njit(cache=True)
def a_bounds(lo, hi, kap, omkl, omkh, tkl, tkh, alo, ahi, kw):
    """bounds of the numbers a_e of eq. (amax) on a cell with distance intervals [lo, hi] (Lemma cellD (i), (ii)).
    alo, ahi: output arrays of length 6 (index 0 = {o,e1} gets 2 kappa - 1).  Returns the code mask of the
    triple sets T(k,l), (k,l) in Phi_v x Phi_z: bit c for c = [T0 in T] + 2 [T1 in T].
    kw: work array of length 20."""
    kl = kw[0:5]
    kh = kw[5:10]
    ml = kw[10:15]
    mh = kw[15:20]
    for v in range(5):
        kl[v] = dn(kap * lo[v])
        kh[v] = up(kap * hi[v])
        ml[v] = dn(omkl * lo[v])
        mh[v] = up(omkh * hi[v])
    # farthest-point candidates
    mv = max(lo[0], max(lo[1], lo[4]))
    mz = max(lo[2], max(lo[3], lo[4]))
    pv_o = hi[0] >= mv
    pv_e = hi[1] >= mv
    pv_z = hi[4] >= mv
    pz_o = hi[2] >= mz
    pz_e = hi[3] >= mz
    pz_v = hi[4] >= mz
    alo[0] = tkl
    ahi[0] = tkh
    # a_ix = max_k [kappa (1 + l_kx) - l_ix];  x = v: variables (0: o, 1: e1, 4: z); x = z: (2: o, 3: e1, 4: v)
    for x in range(2):
        if x == 0:
            vo, ve, vk, fo, fe, fk = 0, 1, 4, pv_o, pv_e, pv_z
            pair_o, pair_e = 1, 3
        else:
            vo, ve, vk, fo, fe, fk = 2, 3, 4, pz_o, pz_e, pz_v
            pair_o, pair_e = 2, 4
        for i in range(2):
            vi = vo if i == 0 else ve          # variable l_ix
            vj = ve if i == 0 else vo          # the other unit point
            fi = fo if i == 0 else fe
            fj = fe if i == 0 else fo
            # k = i: kappa - (1 - kappa) l_ix
            l1 = dn(kap - mh[vi])
            h1 = up(kap - ml[vi])
            # k = the other unit point: kappa + kappa l_jx - l_ix
            l2 = dn(dn(kap + kl[vj]) - hi[vi])
            h2 = up(up(kap + kh[vj]) - lo[vi])
            # k = the fourth point: kappa + kappa l_vz - l_ix
            l3 = dn(dn(kap + kl[vk]) - hi[vi])
            h3 = up(up(kap + kh[vk]) - lo[vi])
            a_l = max(l1, max(l2, l3))
            a_h = -INF
            if fi:
                a_h = max(a_h, h1)
            if fj:
                a_h = max(a_h, h2)
            if fk:
                a_h = max(a_h, h3)
            pe = pair_o if i == 0 else pair_e
            alo[pe] = a_l
            ahi[pe] = a_h
    # a_vz = max over k in {o, e1, z} (for v) and l in {o, e1, v} (for z) of kappa l_kv + kappa l_lz - l_vz
    # (z, v): (2 kappa - 1) l_vz
    if tkl >= 0.0:
        b_l = dn(tkl * lo[4])
        b_h = up(tkh * hi[4])
    else:
        b_l = dn(tkl * hi[4])
        b_h = up(tkh * lo[4])
    a_l = b_l
    a_h = b_h if (pv_z and pz_v) else -INF
    # (z, l) with l in {o, e1}: kappa l_lz - (1 - kappa) l_vz
    for t in range(2):
        vl = 2 + t
        fl = pz_o if t == 0 else pz_e
        b_l = dn(kl[vl] - mh[4])
        b_h = up(kh[vl] - ml[4])
        a_l = max(a_l, b_l)
        if pv_z and fl:
            a_h = max(a_h, b_h)
    # (k, v) with k in {o, e1}: kappa l_kv - (1 - kappa) l_vz
    for t in range(2):
        vk = t
        fk = pv_o if t == 0 else pv_e
        b_l = dn(kl[vk] - mh[4])
        b_h = up(kh[vk] - ml[4])
        a_l = max(a_l, b_l)
        if fk and pz_v:
            a_h = max(a_h, b_h)
    # (k, l) with k, l in {o, e1}: kappa l_kv + kappa l_lz - l_vz
    for t in range(2):
        fk = pv_o if t == 0 else pv_e
        for u in range(2):
            fl = pz_o if u == 0 else pz_e
            b_l = dn(dn(kl[t] + kl[2 + u]) - hi[4])
            b_h = up(up(kh[t] + kh[2 + u]) - lo[4])
            a_l = max(a_l, b_l)
            if fk and fl:
                a_h = max(a_h, b_h)
    alo[5] = a_l
    ahi[5] = a_h
    # codes of T(k, l)
    mask = 0
    for k in range(3):                      # 0 = o, 1 = e1, 2 = z  (for v)
        fk = pv_o if k == 0 else (pv_e if k == 1 else pv_z)
        if not fk:
            continue
        for l in range(3):                  # 0 = o, 1 = e1, 2 = v  (for z)
            fl = pz_o if l == 0 else (pz_e if l == 1 else pz_v)
            if not fl:
                continue
            code = (1 if (k == 0 or l == 0) else 0) + (2 if (k == 1 or l == 1) else 0)
            mask |= 1 << code
    return mask


@njit(cache=True)
def path_sums(wl, msum, P):
    """P[p] = lower bound of the sum of wlow over the path p (middle pair plus a matching, rounded down)"""
    for p in range(12):
        P[p] = dn(wl[PATH_E[p]] + msum[PATH_M[p]])


@njit(cache=True)
def delta_code(wl, wh, code, P):
    """min over the 12 paths Q of max over the selections sigma of L(Q, sigma) (Lemma cellD (iv)) for the triple set
    of the code (0: none, 1: {T0}, 2: {T1}, 3: {T0, T1}).  max_sigma L(Q, sigma) = sum_Q wlow - mincost(Q), where a
    selected pair e costs wlow_e if e lies on Q and wbar_e otherwise, and a pair selected by both triples costs
    its cost plus wbar_e.  P: the path sums of path_sums.  Since nextafter is increasing, the minimum of the
    rounded values equals the rounding of the minimum of the round-to-nearest values; the code uses the latter."""
    if code == 0:
        best = INF
        for p in range(12):
            if P[p] < best:
                best = P[p]
        return best
    best = INF
    for p in range(12):
        mask = PATH_MASK[p]
        c1 = 0.0
        c2 = 0.0
        c3 = 0.0
        c4 = 0.0
        if code & 1:
            c3 = wl[3] if (mask >> 3) & 1 else wh[3]
            c4 = wl[4] if (mask >> 4) & 1 else wh[4]
        if code & 2:
            c1 = wl[1] if (mask >> 1) & 1 else wh[1]
            c2 = wl[2] if (mask >> 2) & 1 else wh[2]
        c5 = wl[5] if (mask >> 5) & 1 else wh[5]
        if code == 1:
            cost = min(c3, min(c4, c5))
        elif code == 2:
            cost = min(c1, min(c2, c5))
        else:
            A = min(c3, c4)
            B = min(c1, c2)
            cost = up(min(min(A + B, A + c5), min(c5 + B, c5 + wh[5])))
        val = P[p] - cost
        if val < best:
            best = val
    return dn(best)


@njit(cache=True)
def mdeg_hi(wl, wh):
    """upper bound of sum_x Mbar*_x, Mbar*_x = (1/2)(min_{p != p'} [wbar_xp - wlow_pp'])_+ (joint lemma, Section W).
    min_p up(a_p - b_p) = up(min_p (a_p - b_p) rounded to nearest), because nextafter is increasing."""
    s = 0.0
    for x in range(4):
        mx = INF
        for t in range(3):
            b = max(wl[MX_A[x, t]], wl[MX_B[x, t]])
            d = wh[MX_E[x, t]] - b
            if d < mx:
                mx = d
        mx = up(mx)
        if mx > 0.0:
            s = up(s + mx) if s > 0.0 else mx
    if s <= 0.0:
        return 0.0
    return up(0.5 * s)


@njit(cache=True)
def fine_cell_sum(lo, hi, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0, MF, S, alo, ahi, wl, wh,
                  msum, kw, dbg):
    """adds M_F * Dlow**_{F,t} to S[t] for the size intervals t >= t0 (index t - 1 in the arrays of the levels).
    Returns the number of intervals with a positive term.  dbg[0] receives the bound of Delta** of the first
    interval that was evaluated (used by the tests)."""
    codes = a_bounds(lo, hi, kap, omkl, omkh, tkl, tkh, alo, ahi, kw)
    nt = splus.shape[0]
    # third largest lower end among the six pairs: an interval with sigma+ >= it has Dlow = 0 (Remark rounding4 (g))
    s0 = alo[0]
    s1 = -INF
    s2 = -INF
    for e in range(1, 6):
        x = alo[e]
        if x > s0:
            s2 = s1
            s1 = s0
            s0 = x
        elif x > s1:
            s2 = s1
            s1 = x
        elif x > s2:
            s2 = x
    npos = 0
    first = True
    for t in range(t0, nt):
        sp = splus[t]
        if not (s2 > sp):
            continue
        r = term_ft(alo, ahi, codes, sp, sminus[t], w01l[t], w01h[t], wl, wh, msum)
        if first:
            dbg[0] = r
            first = False
        if r > 0.0:
            S[t] = dn(S[t] + dn(MF * r))
            npos += 1
    return npos


@njit(cache=True)
def term_ft(alo, ahi, codes, sp, sm, w0l, w0h, wl, wh, msum):
    """Dlow** of one fine cell and one size interval: the excess bounds at the levels sp = sigma+, sm = sigma-,
    the minimum over the codes of the triple sets present, minus the upper bound of sum_x M*_x, clipped at 0"""
    wl[0] = w0l
    wh[0] = w0h
    for e in range(1, 6):
        x = alo[e] if sp == 0.0 else dn(alo[e] - sp)
        wl[e] = x if x > 0.0 else 0.0
        y = ahi[e] if sm == 0.0 else up(ahi[e] - sm)
        wh[e] = y if y > 0.0 else 0.0
    msum[0] = dn(wl[0] + wl[5])
    msum[1] = dn(wl[1] + wl[4])
    msum[2] = dn(wl[2] + wl[3])
    P = msum[3:15]
    path_sums(wl, msum, P)
    d = INF
    for code in range(4):
        if (codes >> code) & 1:
            v = delta_code(wl, wh, code, P)
            if v < d:
                d = v
    if d == INF or not (d > 0.0):
        return 0.0
    m = mdeg_hi(wl, wh)
    r = dn(d - m)
    return r if r > 0.0 else 0.0


@njit(cache=True)
def fine_terms(lo, hi, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, out, aux):
    """tests: out[t] = Dlow**_{F,t} for every interval (0 where the skip rule applies); aux = [a lower (6),
    a upper (6), codes, third largest a lower]"""
    alo = np.empty(6)
    ahi = np.empty(6)
    wl = np.empty(6)
    wh = np.empty(6)
    msum = np.empty(15)
    kw = np.empty(20)
    codes = a_bounds(lo, hi, kap, omkl, omkh, tkl, tkh, alo, ahi, kw)
    srt = np.sort(alo)
    s2 = srt[3]
    for e in range(6):
        aux[e] = alo[e]
        aux[6 + e] = ahi[e]
    aux[12] = codes
    aux[13] = s2
    for t in range(splus.shape[0]):
        out[t] = 0.0
        if s2 > splus[t]:
            out[t] = term_ft(alo, ahi, codes, splus[t], sminus[t], w01l[t], w01h[t], wl, wh, msum)


# ------------------------------------------------------------------------------------------------ grids and squares
@njit(cache=True)
def lens_sub(X, Y, Ns):
    """condition (i) of Lemma cellvol: the sub-square Z_{Ns}(X, Y) lies in B(o,1) n B(e1,1)"""
    Xh = max(abs(X), abs(X + 1))
    Yh = max(abs(Y), abs(Y + 1))
    X2 = max(abs(X - Ns), abs(X + 1 - Ns))
    return Xh * Xh + Yh * Yh <= Ns * Ns and X2 * X2 + Yh * Yh <= Ns * Ns


@njit(cache=True)
def square_table(n, m, Ns):
    """squares Z_n(i, j), 0 <= i < n, -n <= j < n, that contain a sub-square Z_{Ns}(X, Y) with condition (i);
    m = Ns / n sub-squares per side.  Returns (index array id[i, j + n] (-1 if absent), list of (i, j))."""
    ids = -np.ones((n, 2 * n), dtype=np.int64)
    lst = np.empty((2 * n * n, 2), dtype=np.int64)
    cnt = 0
    for i in range(n):
        for j in range(-n, n):
            ok = False
            for X in range(i * m, (i + 1) * m):
                for Y in range(j * m, (j + 1) * m):
                    if lens_sub(X, Y, Ns):
                        ok = True
                        break
                if ok:
                    break
            if ok:
                ids[i, j + n] = cnt
                lst[cnt, 0] = i
                lst[cnt, 1] = j
                cnt += 1
    return ids, lst[:cnt].copy()


@njit(cache=True)
def square_geom(i, j, n):
    """enclosing rectangle, centre, delta, distance intervals to o and e1 (upper ends cut at 1)"""
    xlo, _ = gpt(i, n)
    _, xhi = gpt(i + 1, n)
    ylo, _ = gpt(j, n)
    _, yhi = gpt(j + 1, n)
    cx = 0.5 * (xlo + xhi)
    cy = 0.5 * (ylo + yhi)
    dx = max(up(xhi - cx), up(cx - xlo))
    dy = max(up(yhi - cy), up(cy - ylo))
    delta = up(math.sqrt(up(up(dx * dx) + up(dy * dy))))
    l0l, l0h = rect_point_dist(xlo, xhi, ylo, yhi, 0.0)
    l1l, l1h = rect_point_dist(xlo, xhi, ylo, yhi, 1.0)
    return xlo, xhi, ylo, yhi, cx, cy, delta, l0l, min(l0h, 1.0), l1l, min(l1h, 1.0)


@njit(cache=True)
def _okey(I, J, K, L, B, off):
    return ((I * B + (J + off)) * B + K) * B + (L + off)


@njit(cache=True)
def orbit(n, i, j, k, l):
    """(is the index the smallest of its orbit in dictionary order, number of distinct images) under the group
    generated by (i,j,k,l) -> (k,l,i,j), (i,-1-j,k,-1-l), (n-1-i,j,n-1-k,l) (Lemma sym4, Remark rounding4 (e))"""
    B = 4 * n + 8
    off = 2 * n + 2
    jj = -1 - j
    ll = -1 - l
    ii = n - 1 - i
    kk = n - 1 - k
    k0 = _okey(i, j, k, l, B, off)
    k1 = _okey(k, l, i, j, B, off)
    k2 = _okey(i, jj, k, ll, B, off)
    k3 = _okey(ii, j, kk, l, B, off)
    k4 = _okey(k, ll, i, jj, B, off)
    k5 = _okey(kk, l, ii, j, B, off)
    k6 = _okey(ii, jj, kk, ll, B, off)
    k7 = _okey(kk, ll, ii, jj, B, off)
    rep = k0 <= k1 and k0 <= k2 and k0 <= k3 and k0 <= k4 and k0 <= k5 and k0 <= k6 and k0 <= k7
    size = 1
    if k1 != k0:
        size += 1
    if k2 != k0 and k2 != k1:
        size += 1
    if k3 != k0 and k3 != k1 and k3 != k2:
        size += 1
    if k4 != k0 and k4 != k1 and k4 != k2 and k4 != k3:
        size += 1
    if k5 != k0 and k5 != k1 and k5 != k2 and k5 != k3 and k5 != k4:
        size += 1
    if k6 != k0 and k6 != k1 and k6 != k2 and k6 != k3 and k6 != k4 and k6 != k5:
        size += 1
    if k7 != k0 and k7 != k1 and k7 != k2 and k7 != k3 and k7 != k4 and k7 != k5 and k7 != k6:
        size += 1
    return rep, size


@njit(cache=True)
def fine_table(N, s, Ns):
    """for every fine square Z_N(I, J), 0 <= I < N, -N <= J < N: rectangle, distance intervals to o and e1 (cut at 1),
    bit mask of the sub-squares with condition (i)"""
    rect = np.empty((N, 2 * N, 4))
    lam = np.empty((N, 2 * N, 4))
    mask = np.zeros((N, 2 * N), dtype=np.int64)
    for I in range(N):
        xlo, _ = gpt(I, N)
        _, xhi = gpt(I + 1, N)
        for J in range(-N, N):
            ylo, _ = gpt(J, N)
            _, yhi = gpt(J + 1, N)
            rect[I, J + N, 0] = xlo
            rect[I, J + N, 1] = xhi
            rect[I, J + N, 2] = ylo
            rect[I, J + N, 3] = yhi
            a, b = rect_point_dist(xlo, xhi, ylo, yhi, 0.0)
            lam[I, J + N, 0] = a
            lam[I, J + N, 1] = min(b, 1.0)
            a, b = rect_point_dist(xlo, xhi, ylo, yhi, 1.0)
            lam[I, J + N, 2] = a
            lam[I, J + N, 3] = min(b, 1.0)
            mk = 0
            for a2 in range(s):
                for b2 in range(s):
                    if lens_sub(I * s + a2, J * s + b2, Ns):
                        mk |= 1 << (a2 * s + b2)
            mask[I, J + N] = mk
    return rect, lam, mask


@njit(cache=True)
def pair_count(I, J, K, L, s, Ns, mv, mz):
    """M_F of Lemma cellvol for the fine squares (I, J) and (K, L) with the sub-square masks mv, mz"""
    if mv == 0 or mz == 0:
        return 0
    cnt = 0
    for a in range(s):
        for b in range(s):
            if not (mv >> (a * s + b)) & 1:
                continue
            X = I * s + a
            Y = J * s + b
            for c in range(s):
                for d in range(s):
                    if not (mz >> (c * s + d)) & 1:
                        continue
                    dx = abs(X - (K * s + c)) + 1
                    dy = abs(Y - (L * s + d)) + 1
                    if dx * dx + dy * dy <= Ns * Ns:
                        cnt += 1
    return cnt


# ------------------------------------------------------------------------------------------------ coarse cells
@njit(cache=True)
def area_bound(gv, gz, Uown_v, Rown_v, Uown_z, Rown_z, ustats):
    """upper bound Ubar of U_4 on the coarse cell of the squares with the geometry gv, gz (square_geom), Lemma cellA and
    Proposition cells4 (iv): mu_v = max(l_0v, l_1v, l_vz) upper ends cut at 1, R_v = mu_v + delta_v; the union bound of
    the square with its own radius max(l_0v, l_1v) + delta_v is reused when l_vz does not exceed it.
    Returns (Ubar, R_v, R_z)."""
    _, dvzh = rect_rect_dist(gv[0], gv[1], gv[2], gv[3], gz[0], gz[1], gz[2], gz[3])
    dvzh = min(dvzh, 1.0)
    own_v = max(gv[8], gv[10])
    own_z = max(gz[8], gz[10])
    if dvzh > own_v:
        Rv = up(dvzh + gv[6])
        Uv = u3_reflected(gv[4], gv[5], Rv, ustats)
    else:
        Rv = Rown_v
        Uv = Uown_v
    if dvzh > own_z:
        Rz = up(dvzh + gz[6])
        Uz = u3_reflected(gz[4], gz[5], Rz, ustats)
    else:
        Rz = Rown_z
        Uz = Uown_z
    vcx = gv[4]
    vcy = gv[5]
    zcx = gz[4]
    zcy = gz[5]
    # distances of the centres (upper bounds)
    dzo = centre_dist_hi(zcx, zcy, 0.0, 0.0)
    dze = centre_dist_hi(zcx, zcy, 1.0, 0.0)
    dvo = centre_dist_hi(vcx, vcy, 0.0, 0.0)
    dve = centre_dist_hi(vcx, vcy, 1.0, 0.0)
    dvz = centre_dist_hi(vcx, vcy, zcx, zcy)
    Bz = up(PI_HI * up(Rz * Rz))
    Bv = up(PI_HI * up(Rv * Rv))
    iz = max(lens_lo(Rz, 1.0, dzo), max(lens_lo(Rz, 1.0, dze), lens_lo(Rz, Rv, dvz)))
    iv = max(lens_lo(Rv, 1.0, dvo), max(lens_lo(Rv, 1.0, dve), lens_lo(Rv, Rz, dvz)))
    E1 = up(up(Uv + Bz) - iz)
    E2 = up(up(Uz + Bv) - iv)
    E3 = up(up(Uv + Uz) - C01_LO)
    return min(E1, min(E2, E3)), Rv, Rz


@njit(cache=True)
def size_sum(Ub, S, rmode, edges):
    """sum_t K(Ub; rho_{t-1}, rho_t) S[t] (rmode 1, eq. (J6)) or Ub^{-7/2} S[0] (rmode 0), rounded down"""
    if rmode == 0:
        return dn(pow_m72_lo(Ub) * S[0])
    nt = S.shape[0]
    total = 0.0
    tprev = -1
    x0h = 0.0
    e0l = 0.0
    for t in range(nt):
        if S[t] <= 0.0:
            continue
        r0 = edges[t]
        r1 = edges[t + 1]
        if r0 <= 0.0:
            continue
        if tprev != t:
            xl, xh, el, eh = edge_data(Ub, r0)
            x0h = xh
            e0l = el
        xl1, xh1, el1, eh1 = edge_data(Ub, r1)
        kv = K_lo(Ub, r0, r1, x0h, e0l, xl1, eh1, el1)
        total = dn(total + dn(kv * S[t]))
        # the right edge of t is the left edge of t + 1
        tprev = t + 1
        x0h = xh1
        e0l = el1
    return total


@njit(cache=True)
def coarse_cell(n, q, s, i, j, k, l, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0,
                rect, lam, mask, sq_geom_v, sq_geom_z, Uown_v, Rown_v, Uown_z, Rown_z, rmode, edges,
                ustats, out_cell, S, alo, ahi, wl, wh, msum, lo, hi, kw, dbg):
    """value of the coarse cell (i, j, k, l) without the orbit factor and the constant:
    sum_t K(Ubar; rho_{t-1}, rho_t) sum_F M_F D**_{F,t} (rmode 1) or Ubar^{-7/2} sum_F M_F D**_F (rmode 0);
    rmode 2 only counts the fine cells and their volume counts (value 0, no area bound).
    out_cell: [fine cells with M_F > 0, sum of M_F, Ubar, R_v, R_z]"""
    N = n * q
    Ns = N * s
    nt = splus.shape[0]
    for t in range(nt):
        S[t] = 0.0
    nf = 0
    msum_cnt = 0
    anypos = False
    for a in range(q):
        for b in range(q):
            I = q * i + a
            J = q * j + b
            mv = mask[I, J + N]
            if mv == 0:
                continue
            for c2 in range(q):
                for d2 in range(q):
                    K = q * k + c2
                    L = q * l + d2
                    mz = mask[K, L + N]
                    MF = pair_count(I, J, K, L, s, Ns, mv, mz)
                    if MF == 0:
                        continue
                    nf += 1
                    msum_cnt += MF
                    if rmode == 2:
                        continue
                    lo[0] = lam[I, J + N, 0]
                    hi[0] = lam[I, J + N, 1]
                    lo[1] = lam[I, J + N, 2]
                    hi[1] = lam[I, J + N, 3]
                    lo[2] = lam[K, L + N, 0]
                    hi[2] = lam[K, L + N, 1]
                    lo[3] = lam[K, L + N, 2]
                    hi[3] = lam[K, L + N, 3]
                    dl, dh = rect_rect_dist(rect[I, J + N, 0], rect[I, J + N, 1], rect[I, J + N, 2],
                                            rect[I, J + N, 3], rect[K, L + N, 0], rect[K, L + N, 1],
                                            rect[K, L + N, 2], rect[K, L + N, 3])
                    lo[4] = dl
                    hi[4] = min(dh, 1.0)
                    npos = fine_cell_sum(lo, hi, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0,
                                         float(MF), S, alo, ahi, wl, wh, msum, kw, dbg)
                    if npos > 0:
                        anypos = True
    out_cell[0] = nf
    out_cell[1] = msum_cnt
    out_cell[2] = 0.0
    out_cell[3] = 0.0
    out_cell[4] = 0.0
    if not anypos:
        return 0.0
    Ub, Rv, Rz = area_bound(sq_geom_v, sq_geom_z, Uown_v, Rown_v, Uown_z, Rown_z, ustats)
    out_cell[2] = Ub
    out_cell[3] = Rv
    out_cell[4] = Rz
    return size_sum(Ub, S, rmode, edges)


@njit(cache=True)
def prep_squares(n, lst, rmode, ustats):
    """geometry and the union bound with the own radius max(l_0, l_1) + delta for every square of the list"""
    ns = lst.shape[0]
    geom = np.empty((ns, 11))
    Uown = np.empty(ns)
    Rown = np.empty(ns)
    for t in range(ns):
        g = square_geom(lst[t, 0], lst[t, 1], n)
        for u in range(11):
            geom[t, u] = g[u]
        own = max(g[8], g[10])
        R = up(own + g[6])
        Rown[t] = R
        Uown[t] = u3_reflected(g[4], g[5], R, ustats)
    return geom, Uown, Rown


@njit(cache=True, parallel=True)
def run_units(n, q, s, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0, rmode, edges,
              ids, lst, unit_sv, unit_k, geom, Uown, Rown, rect, lam, mask, u_val, u_cnt, u_ust):
    """work unit u = (square of v = lst[unit_sv[u]], first index k = unit_k[u] of the square of z): the
    representative coarse cells (i, j, k, l), l = -n .. n-1, with both squares in the list and gap < 1, in a fixed
    order of l, summed with downward rounding.  u_val[u] = sum of |Sigma C| * value(C); u_cnt[u] = [coarse cells,
    positive cells, fine cells with M_F > 0, sum of M_F |Sigma C|]; u_ust[u] = union calls by case.
    The result does not depend on the number of threads: every unit is summed by one thread in a fixed order."""
    nu = unit_sv.shape[0]
    nt = splus.shape[0]
    for u in prange(nu):
        sv = unit_sv[u]
        k = unit_k[u]
        i = lst[sv, 0]
        j = lst[sv, 1]
        S = np.zeros(max(nt, 1))
        alo = np.empty(6)
        ahi = np.empty(6)
        wl = np.empty(6)
        wh = np.empty(6)
        msum = np.empty(15)
        lo = np.empty(5)
        hi = np.empty(5)
        dbg = np.zeros(4)
        kw = np.empty(20)
        out_cell = np.zeros(5)
        ust = np.zeros(6, dtype=np.int64)
        acc = 0.0
        ncoarse = 0
        npos = 0
        nfine = 0
        vol = 0
        for l in range(-n, n):
            sz = ids[k, l + n]
            if sz < 0:
                continue
            di = abs(i - k) - 1
            if di < 0:
                di = 0
            dj = abs(j - l) - 1
            if dj < 0:
                dj = 0
            if di * di + dj * dj >= n * n:
                continue
            rep, size = orbit(n, i, j, k, l)
            if not rep:
                continue
            ncoarse += 1
            val = coarse_cell(n, q, s, i, j, k, l, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0,
                              rect, lam, mask, geom[sv], geom[sz], Uown[sv], Rown[sv], Uown[sz], Rown[sz],
                              rmode, edges, ust, out_cell, S, alo, ahi, wl, wh, msum, lo, hi, kw, dbg)
            nfine += int(out_cell[0])
            vol += int(out_cell[1]) * size
            if val > 0.0:
                npos += 1
                acc = dn(acc + val * size)          # size is 1, 2, 4 or 8: the product is exact
        u_val[u] = acc
        u_cnt[u, 0] = ncoarse
        u_cnt[u, 1] = npos
        u_cnt[u, 2] = nfine
        u_cnt[u, 3] = vol
        for w in range(6):
            u_ust[u, w] = ust[w]


@njit(cache=True)
def single_fine(n, q, s, i, j, k, l, a, b, a2, b2, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0,
                rmode, edges, info):
    """the fine cell with the fine squares (q i + a, q j + b) and (q k + a2, q l + b2) inside the coarse cell
    (i, j, k, l), computed with the routines of coarse_cell: returns (value without the factor M_F, M_F).
    info receives [D** of the first evaluated interval, Ubar, R_v, R_z, l_vz lower, l_vz upper (fine), number of
    intervals with a positive term, 0]"""
    N = n * q
    Ns = N * s
    nt = splus.shape[0]
    S = np.zeros(max(nt, 1))
    alo = np.empty(6)
    ahi = np.empty(6)
    wl = np.empty(6)
    wh = np.empty(6)
    msum = np.empty(15)
    lo = np.empty(5)
    hi = np.empty(5)
    kw = np.empty(20)
    dbg = np.zeros(4)
    ust = np.zeros(6, dtype=np.int64)
    rect = np.empty((2, 4))
    I = q * i + a
    J = q * j + b
    K = q * k + a2
    L = q * l + b2
    mv = 0
    mz = 0
    for t in range(s):
        for u in range(s):
            if lens_sub(I * s + t, J * s + u, Ns):
                mv |= 1 << (t * s + u)
            if lens_sub(K * s + t, L * s + u, Ns):
                mz |= 1 << (t * s + u)
    MF = pair_count(I, J, K, L, s, Ns, mv, mz)
    for w in range(2):
        II = I if w == 0 else K
        JJ = J if w == 0 else L
        xlo, _ = gpt(II, N)
        _, xhi = gpt(II + 1, N)
        ylo, _ = gpt(JJ, N)
        _, yhi = gpt(JJ + 1, N)
        rect[w, 0] = xlo
        rect[w, 1] = xhi
        rect[w, 2] = ylo
        rect[w, 3] = yhi
        x, y = rect_point_dist(xlo, xhi, ylo, yhi, 0.0)
        lo[2 * w] = x
        hi[2 * w] = min(y, 1.0)
        x, y = rect_point_dist(xlo, xhi, ylo, yhi, 1.0)
        lo[2 * w + 1] = x
        hi[2 * w + 1] = min(y, 1.0)
    x, y = rect_rect_dist(rect[0, 0], rect[0, 1], rect[0, 2], rect[0, 3], rect[1, 0], rect[1, 1], rect[1, 2],
                          rect[1, 3])
    lo[4] = x
    hi[4] = min(y, 1.0)
    info[4] = lo[4]
    info[5] = hi[4]
    npos = fine_cell_sum(lo, hi, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0, 1.0, S, alo, ahi, wl,
                         wh, msum, kw, dbg)
    info[0] = dbg[0]
    info[6] = npos
    gv = np.empty(11)
    gz = np.empty(11)
    geom_v = square_geom(i, j, n)
    geom_z = square_geom(k, l, n)
    for u in range(11):
        gv[u] = geom_v[u]
        gz[u] = geom_z[u]
    if npos == 0:
        info[1] = 0.0
        return 0.0, MF
    Rv0 = up(max(gv[8], gv[10]) + gv[6])
    Rz0 = up(max(gz[8], gz[10]) + gz[6])
    Uv0 = u3_reflected(gv[4], gv[5], Rv0, ust)
    Uz0 = u3_reflected(gz[4], gz[5], Rz0, ust)
    Ub, Rv, Rz = area_bound(gv, gz, Uv0, Rv0, Uz0, Rz0, ust)
    info[1] = Ub
    info[2] = Rv
    info[3] = Rz
    return size_sum(Ub, S, rmode, edges), MF


@njit(cache=True)
def fine_intervals(N, I, J, K, L, lo, hi):
    """tests: the five distance intervals of the fine cell Z_N(I,J) x Z_N(K,L) as used by coarse_cell"""
    xlo, _ = gpt(I, N)
    _, xhi = gpt(I + 1, N)
    ylo, _ = gpt(J, N)
    _, yhi = gpt(J + 1, N)
    Xlo, _ = gpt(K, N)
    _, Xhi = gpt(K + 1, N)
    Ylo, _ = gpt(L, N)
    _, Yhi = gpt(L + 1, N)
    a, b = rect_point_dist(xlo, xhi, ylo, yhi, 0.0)
    lo[0] = a
    hi[0] = min(b, 1.0)
    a, b = rect_point_dist(xlo, xhi, ylo, yhi, 1.0)
    lo[1] = a
    hi[1] = min(b, 1.0)
    a, b = rect_point_dist(Xlo, Xhi, Ylo, Yhi, 0.0)
    lo[2] = a
    hi[2] = min(b, 1.0)
    a, b = rect_point_dist(Xlo, Xhi, Ylo, Yhi, 1.0)
    lo[3] = a
    hi[3] = min(b, 1.0)
    a, b = rect_rect_dist(xlo, xhi, ylo, yhi, Xlo, Xhi, Ylo, Yhi)
    lo[4] = a
    hi[4] = min(b, 1.0)


@njit(cache=True)
def run_all_cells(n, q, s, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0, rmode, edges,
                  ids, lst, geom, Uown, Rown, rect, lam, mask, out):
    """tests: the sum over all coarse cells (no symmetry), serial.  out = [sum of the cell values (rounded down),
    number of cells with gap < 1, sum of M_F]"""
    nt = splus.shape[0]
    S = np.zeros(max(nt, 1))
    alo = np.empty(6)
    ahi = np.empty(6)
    wl = np.empty(6)
    wh = np.empty(6)
    msum = np.empty(15)
    lo = np.empty(5)
    hi = np.empty(5)
    dbg = np.zeros(4)
    kw = np.empty(20)
    out_cell = np.zeros(5)
    ust = np.zeros(6, dtype=np.int64)
    acc = 0.0
    ncell = 0
    vol = 0
    ns = lst.shape[0]
    for sv in range(ns):
        i = lst[sv, 0]
        j = lst[sv, 1]
        for sz in range(ns):
            k = lst[sz, 0]
            l = lst[sz, 1]
            di = abs(i - k) - 1
            if di < 0:
                di = 0
            dj = abs(j - l) - 1
            if dj < 0:
                dj = 0
            if di * di + dj * dj >= n * n:
                continue
            ncell += 1
            val = coarse_cell(n, q, s, i, j, k, l, kap, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0,
                              rect, lam, mask, geom[sv], geom[sz], Uown[sv], Rown[sv], Uown[sz], Rown[sz],
                              rmode, edges, ust, out_cell, S, alo, ahi, wl, wh, msum, lo, hi, kw, dbg)
            vol += int(out_cell[1])
            if val > 0.0:
                acc = dn(acc + val)
    out[0] = acc
    out[1] = ncell
    out[2] = vol
