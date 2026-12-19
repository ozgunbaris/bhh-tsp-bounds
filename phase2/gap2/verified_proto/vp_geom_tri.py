"""Verified enclosures of the area of the intersection of three closed discs and of its first and second partial
derivatives, over boxes of centres and radii.  Task A2b of the verified prototype of Option 1 (gap2/design/DESIGN.md,
Section 3.4, primitives 6 and 7).  Documentation: README_A2b.md in this folder.

API (numba njit, cache=True; every interval is two doubles lo <= hi, finite; disc k = 1, 2, 3 is B((ckx, cky), rk)):
  tri_iv(c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi,
         c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
         c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi)           -> (area_lo, area_hi, code)
  tri_grad_iv(<the same 18 doubles>, g)                           -> code
  tri_area_grad_iv(<the same 18 doubles>, g)                      -> (area_lo, area_hi, code)
  tri_hess_iv(<the same 18 doubles>, g, H)                        -> (code, hess_ok)
g is a float64 array of shape (9, 2) and H one of shape (9, 9, 2); inputs are ordered x = (c1x, c1y, r1, c2x, c2y,
r2, c3x, c3y, r3).  For every point of the input box: area_lo <= A <= area_hi; g[m, 0] <= dA/dx_m <= g[m, 1] wherever
A is differentiable (A is C^1 wherever no two discs coincide); if hess_ok == 1, H[m, n, 0] <= d2A/dx_m dx_n <=
H[m, n, 1] (otherwise H is (-inf, inf)).

code: 0 nothing certified (inclusion bounds, mean-value form with a crude gradient bound; g crude); 1 area 0 on the
box; 2 one whole disc; 3 a lens of two discs; 4 arcs of three pairwise crossing circles in a fixed pattern; 5 the
structure-free arc formula (a tangency or a triple point may lie inside the box).  Codes 1 to 4 certify that the arc
structure is the same at every point of the box, so A is analytic there (Peano bounds allowed); code 5 gives valid
value and gradient enclosures but no second derivatives.

Method.  Pairwise relations (disjoint, contained, crossing) are certified by interval comparisons of the centre
distance with sums and differences of radii.  For three pairwise crossing circles, circle i carries the arc
P = dD_i n D_j (half-angle delta_ij about the direction of c_j) and the arc Q = dD_i n D_k; the arcs of circle i in the
boundary are P n Q, determined by which endpoints of P lie in D_k and which endpoints of Q lie in D_j.  Each endpoint
test compares an angle interval (angle Delta_i between c_k - c_i and c_j - c_i plus or minus a half-angle) with the
half-angle of the other arc, modulo 2 pi.  Every test must be strict on the whole box; the same vertex is tested from
both of its circles and the answers must agree.  With the boundary arcs known,
  dA/dr_i = r_i * (total angle of the arcs of circle i),
  dA/dc_i = sum over those arcs of (P1y - P0y, P0x - P1x)  (P0, P1 the arc ends, counterclockwise),
and Green's theorem gives the area as A = (1/2) sum_i [ r_i dA/dr_i + (c_i - q) . dA/dc_i ] for any point q.
If the structure is not certified, _core_univ evaluates the same two formulas with P n Q written as a union of at most
three intervals whose lengths and midpoints are continuous in (Delta_i, delta_ij, delta_ik) (code 5).
The area enclosure is the intersection of: the Green formula over the box, the mean-value form
A(m) + sum_m g_m (x_m - m_m) with the gradient enclosure of the box and A(m) at the box midpoint, the upper bound by
the smallest disc (and, for code 0, by the smallest lens) and the Bonferroni lower bound
|D_i n D_j| + |D_i n D_k| - |D_i| (code 0).  The Hessian differentiates the two formulas through the vertex angles.

Rounding: every floating-point result is moved outward with np.nextafter (up, dn of cert/verified.py, through
vp_interval.py of task A1); acos, atan, sin and cos are the verified enclosures of vp_interval.py (built on
cert/verified.py); lens_bounds of cert/verified.py gives the lens bounds.  No library transcendental function is used.
Numba cache: a cached function is not recompiled when a module it calls changes; after any change of vp_interval.py or
cert/verified.py delete numba_cache/verified_proto_*/vp_geom_tri.* (and test_vp_geom_tri.*).
"""
import math
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
if "NUMBA_CACHE_DIR" not in os.environ:
    os.environ["NUMBA_CACHE_DIR"] = os.path.join(_HERE, "numba_cache")
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import numpy as np  # noqa: E402
from numba import njit  # noqa: E402

from vp_interval import (up, dn, PI_LO, PI_HI, iv_add, iv_sub, iv_mul, iv_div, iv_sqr,  # noqa: E402
                         iv_sqrt, iv_acos, iv_atan, iv_sin, iv_cos)

_dwb = sys.dont_write_bytecode
sys.dont_write_bytecode = True
from verified import lens_bounds  # noqa: E402  (vp_interval put cert/ on sys.path)
sys.dont_write_bytecode = _dwb

CODE_NONE = 0
CODE_EMPTY = 1
CODE_DISC = 2
CODE_LENS = 3
CODE_ARCS = 4
CODE_UNIV = 5        # structure-free arc formula (a tangency or triple point may lie inside the box)
CODE_BAD = -1        # internal: two certified vertex tests disagree (never expected; reported as 0 by the API)

REL_UNC = 0
REL_SEP = 1
REL_IN_IJ = 2        # D_i inside D_j
REL_IN_JI = 3        # D_j inside D_i
REL_CROSS = 4

TWO_PI_LO = 2.0 * PI_LO
TWO_PI_HI = 2.0 * PI_HI
HALF_PI_LO = 0.5 * PI_LO
HALF_PI_HI = 0.5 * PI_HI
NPR = 21             # columns of the pair workspace


# ------------------------------------------------------------------------------------------------ small helpers
@njit(cache=True)
def _sgn(lo, hi):
    if lo > 0.0:
        return 1
    if hi < 0.0:
        return -1
    return 0


@njit(cache=True)
def _pair_of(p):
    """pair index p -> (i, j), i < j; p = i + j - 1"""
    if p == 0:
        return 0, 1
    if p == 1:
        return 0, 2
    return 1, 2


@njit(cache=True)
def _dist_range(P, i, j):
    """(dlo, dhi, wxl, wxh, wyl, wyh): w = c_j - c_i over the box and the range of |w|"""
    wxl = dn(P[j, 0] - P[i, 1])
    wxh = up(P[j, 1] - P[i, 0])
    wyl = dn(P[j, 2] - P[i, 3])
    wyh = up(P[j, 3] - P[i, 2])
    if wxl > 0.0:
        gx = wxl
    elif wxh < 0.0:
        gx = -wxh
    else:
        gx = 0.0
    if wyl > 0.0:
        gy = wyl
    elif wyh < 0.0:
        gy = -wyh
    else:
        gy = 0.0
    Gx = -wxl if -wxl > wxh else wxh
    Gy = -wyl if -wyl > wyh else wyh
    s = dn(dn(gx * gx) + dn(gy * gy))
    dlo = dn(math.sqrt(s)) if s > 0.0 else 0.0
    if dlo < 0.0:
        dlo = 0.0
    dhi = up(math.sqrt(up(up(Gx * Gx) + up(Gy * Gy))))
    return dlo, dhi, wxl, wxh, wyl, wyh


@njit(cache=True)
def _unit_comp(al, ah, bl, bh):
    """range of a / sqrt(a^2 + b^2) over a in [al, ah], b in [bl, bh] (box not containing the origin).
    The function increases in a; for fixed a > 0 it decreases in |b|, for a < 0 it increases in |b|."""
    if bl <= 0.0 <= bh:
        bmin = 0.0
    else:
        bmin = abs(bl) if abs(bl) < abs(bh) else abs(bh)
    bmax = abs(bl) if abs(bl) > abs(bh) else abs(bh)
    a = ah
    if a > 0.0:
        den = dn(math.sqrt(dn(dn(a * a) + dn(bmin * bmin))))
        hi = up(a / den) if den > 0.0 else 1.0
    elif a < 0.0:
        den = up(math.sqrt(up(up(a * a) + up(bmax * bmax))))
        hi = up(a / den)
    else:
        hi = 0.0
    a = al
    if a > 0.0:
        den = up(math.sqrt(up(up(a * a) + up(bmax * bmax))))
        lo = dn(a / den)
    elif a < 0.0:
        den = dn(math.sqrt(dn(dn(a * a) + dn(bmin * bmin))))
        lo = dn(a / den) if den > 0.0 else -1.0
    else:
        lo = 0.0
    if hi > 1.0:
        hi = 1.0
    if lo < -1.0:
        lo = -1.0
    return lo, hi


@njit(cache=True)
def _quot_corners(nl, nh, dl, dh):
    """[n] / [d] for d not containing 0, from the four corners (n/d is monotone in each argument)"""
    q1 = nl / dl
    q2 = nl / dh
    q3 = nh / dl
    q4 = nh / dh
    return dn(min(min(q1, q2), min(q3, q4))), up(max(max(q1, q2), max(q3, q4)))


@njit(cache=True)
def _atan2_iv(yl, yh, xl, xh):
    """(ok, lo, hi): polar angle of (x, y) over the box, on a branch continuous on the box; ok False if the box
    meets the origin"""
    if xl > 0.0:
        tl, th = _quot_corners(yl, yh, xl, xh)
        lo, hi = iv_atan(tl, th)
        return True, lo, hi
    if xh < 0.0:
        tl, th = _quot_corners(yl, yh, xl, xh)
        lo, hi = iv_atan(tl, th)
        return True, dn(lo + PI_LO), up(hi + PI_HI)
    if yl > 0.0:
        tl, th = _quot_corners(xl, xh, yl, yh)
        lo, hi = iv_atan(tl, th)
        return True, dn(HALF_PI_LO - hi), up(HALF_PI_HI - lo)
    if yh < 0.0:
        tl, th = _quot_corners(xl, xh, yl, yh)
        lo, hi = iv_atan(tl, th)
        return True, dn(-HALF_PI_HI - hi), up(-HALF_PI_LO - lo)
    return False, 0.0, 0.0


@njit(cache=True)
def _arc_test(al, ah, dl, dh):
    """Angle interval [al, ah] against the arc (-d, d) modulo 2 pi, d in [dl, dh] (0 <= d <= pi).
    Returns (+1, lo, hi) if every angle is strictly inside for every d, (-1, lo, hi) if strictly outside, else
    (0, lo, hi); [lo, hi] encloses the angle shifted by a multiple of 2 pi (the representative near 0)."""
    if not (ah - al < 6.0):
        return 0, al, ah
    k = math.floor((0.5 * (al + ah) + 3.141592653589793) / 6.283185307179586)
    if k > 0.0:
        slo = dn(k * TWO_PI_LO)
        shi = up(k * TWO_PI_HI)
    elif k < 0.0:
        slo = dn(k * TWO_PI_HI)
        shi = up(k * TWO_PI_LO)
    else:
        slo = 0.0
        shi = 0.0
    lo = al if shi == 0.0 else dn(al - shi)
    hi = ah if slo == 0.0 else up(ah - slo)
    if lo > -dl and hi < dl:
        return 1, lo, hi
    if lo > dh and hi < dn(TWO_PI_LO - dh):
        return -1, lo, hi
    if lo > up(dh - TWO_PI_LO) and hi < -dh:
        return -1, lo, hi
    return 0, lo, hi


# ------------------------------------------------------------------------------------------------ pair geometry
@njit(cache=True)
def _gam_pt(d, ri, rj, upw):
    """bound of gamma = (d^2 + ri^2 - rj^2) / (2 d ri) at a point (upw: upper bound), d, ri > 0"""
    if upw:
        num = up(up(up(d * d) + up(ri * ri)) - dn(rj * rj))
        if num >= 0.0:
            return up(num / (2.0 * dn(d * ri)))
        return up(num / (2.0 * up(d * ri)))
    num = dn(dn(dn(d * d) + dn(ri * ri)) - up(rj * rj))
    if num >= 0.0:
        return dn(num / (2.0 * up(d * ri)))
    return dn(num / (2.0 * dn(d * ri)))


@njit(cache=True)
def _a_pt(d, ri, rj, upw):
    """bound of a = (d^2 + ri^2 - rj^2) / (2 d) at a point (distance from c_i to the radical line), d > 0"""
    if upw:
        num = up(up(up(d * d) + up(ri * ri)) - dn(rj * rj))
        return up(num / (2.0 * d))
    num = dn(dn(dn(d * d) + dn(ri * ri)) - up(rj * rj))
    return dn(num / (2.0 * d))


@njit(cache=True)
def _h_pt(d, ri, rj, upw):
    """bound of the half chord h = sqrt((d+ri-rj)(d-ri+rj)(ri+rj-d)(ri+rj+d)) / (2 d) at a point"""
    if upw:
        f1 = up(up(d + ri) - rj)
        f2 = up(up(d - ri) + rj)
        f3 = up(up(ri + rj) - d)
        f4 = up(up(ri + rj) + d)
        if f1 <= 0.0 or f2 <= 0.0 or f3 <= 0.0:
            return 0.0
        K = up(up(up(f1 * f2) * f3) * f4)
        return up(up(math.sqrt(K)) / (2.0 * d))
    f1 = dn(dn(d + ri) - rj)
    f2 = dn(dn(d - ri) + rj)
    f3 = dn(dn(ri + rj) - d)
    f4 = dn(dn(ri + rj) + d)
    if f1 <= 0.0 or f2 <= 0.0 or f3 <= 0.0:
        return 0.0
    K = dn(dn(dn(f1 * f2) * f3) * f4)
    if K <= 0.0:
        return 0.0
    v = dn(dn(math.sqrt(K)) / (2.0 * d))
    return v if v > 0.0 else 0.0


@njit(cache=True)
def _gam_nat(dl, dh, ril, rih, rjl, rjh):
    """natural interval extension of gamma"""
    a0, a1 = iv_sqr(dl, dh)
    b0, b1 = iv_sqr(ril, rih)
    c0, c1 = iv_sqr(rjl, rjh)
    n0, n1 = iv_add(a0, a1, b0, b1)
    n0, n1 = iv_sub(n0, n1, c0, c1)
    e0, e1 = iv_mul(dl, dh, ril, rih)
    return iv_div(n0, n1, 2.0 * e0, 2.0 * e1)


@njit(cache=True)
def _a_nat(dl, dh, ril, rih, rjl, rjh):
    a0, a1 = iv_sqr(dl, dh)
    b0, b1 = iv_sqr(ril, rih)
    c0, c1 = iv_sqr(rjl, rjh)
    n0, n1 = iv_add(a0, a1, b0, b1)
    n0, n1 = iv_sub(n0, n1, c0, c1)
    return iv_div(n0, n1, 2.0 * dl, 2.0 * dh)


@njit(cache=True)
def _h_nat(dl, dh, ril, rih, rjl, rjh):
    f1l = dn(dn(dl + ril) - rjh)
    f1h = up(up(dh + rih) - rjl)
    f2l = dn(dn(dl - rih) + rjl)
    f2h = up(up(dh - ril) + rjh)
    f3l = dn(dn(ril + rjl) - dh)
    f3h = up(up(rih + rjh) - dl)
    f4l = dn(dn(ril + rjl) + dl)
    f4h = up(up(rih + rjh) + dh)
    f1l = f1l if f1l > 0.0 else 0.0
    f2l = f2l if f2l > 0.0 else 0.0
    f3l = f3l if f3l > 0.0 else 0.0
    f1h = f1h if f1h > 0.0 else 0.0
    f2h = f2h if f2h > 0.0 else 0.0
    f3h = f3h if f3h > 0.0 else 0.0
    Kl = dn(dn(dn(f1l * f2l) * f3l) * f4l)
    Kh = up(up(up(f1h * f2h) * f3h) * f4h)
    sl, sh = iv_sqrt(Kl, Kh)
    return iv_div(sl, sh, 2.0 * dl, 2.0 * dh)


@njit(cache=True)
def _pair_rel(P, i, j, PR, p):
    """certified relation of the closed discs D_i, D_j over the box; stores the distance data in PR[p]"""
    dlo, dhi, wxl, wxh, wyl, wyh = _dist_range(P, i, j)
    PR[p, 1] = dlo
    PR[p, 2] = dhi
    PR[p, 3] = wxl
    PR[p, 4] = wxh
    PR[p, 5] = wyl
    PR[p, 6] = wyh
    ril = P[i, 4]
    rih = P[i, 5]
    rjl = P[j, 4]
    rjh = P[j, 5]
    rel = REL_UNC
    if dlo >= up(rih + rjh):
        rel = REL_SEP
    elif up(dhi + rih) <= rjl:
        rel = REL_IN_IJ
    elif up(dhi + rjh) <= ril:
        rel = REL_IN_JI
    else:
        dmax1 = up(rih - rjl)
        dmax2 = up(rjh - ril)
        dmax = dmax1 if dmax1 > dmax2 else dmax2
        if dhi < dn(ril + rjl) and dlo > dmax and dlo > 0.0:
            rel = REL_CROSS
    PR[p, 0] = rel
    return rel


@njit(cache=True)
def _pair_geom(P, i, j, PR, p):
    """for a crossing pair (i < j): unit vector u = (c_j - c_i)/d, half chord h, a_ij, a_ji, half-angles delta_ij,
    delta_ji, with corner evaluations where the partial derivatives have certified signs"""
    dl = PR[p, 1]
    dh = PR[p, 2]
    wxl = PR[p, 3]
    wxh = PR[p, 4]
    wyl = PR[p, 5]
    wyh = PR[p, 6]
    ril = P[i, 4]
    rih = P[i, 5]
    rjl = P[j, 4]
    rjh = P[j, 5]
    uxl, uxh = _unit_comp(wxl, wxh, wyl, wyh)
    uyl, uyh = _unit_comp(wyl, wyh, wxl, wxh)
    PR[p, 7] = uxl
    PR[p, 8] = uxh
    PR[p, 9] = uyl
    PR[p, 10] = uyh
    d2l = dn(dl * dl)
    d2h = up(dh * dh)
    ri2l = dn(ril * ril)
    ri2h = up(rih * rih)
    rj2l = dn(rjl * rjl)
    rj2h = up(rjh * rjh)
    # sA = sign(a_ij) = sign(d^2 + ri^2 - rj^2), sB = sign(a_ji), sC = sign(ri^2 + rj^2 - d^2)
    sA = _sgn(dn(dn(d2l + ri2l) - rj2h), up(up(d2h + ri2h) - rj2l))
    sB = _sgn(dn(dn(d2l + rj2l) - ri2h), up(up(d2h + rj2h) - ri2l))
    sC = _sgn(dn(dn(ri2l + rj2l) - d2h), up(up(ri2h + rj2h) - d2l))
    # gamma_ij: decreasing in rj; sign sB in d; sign sC in ri
    if sB != 0 and sC != 0:
        g0 = _gam_pt(dl if sB > 0 else dh, ril if sC > 0 else rih, rjh, False)
        g1 = _gam_pt(dh if sB > 0 else dl, rih if sC > 0 else ril, rjl, True)
    else:
        g0, g1 = _gam_nat(dl, dh, ril, rih, rjl, rjh)
    t0, t1 = iv_acos(g0, g1)
    PR[p, 17] = t0
    PR[p, 18] = t1
    # gamma_ji: decreasing in ri; sign sA in d; sign sC in rj
    if sA != 0 and sC != 0:
        g0 = _gam_pt(dl if sA > 0 else dh, rjl if sC > 0 else rjh, rih, False)
        g1 = _gam_pt(dh if sA > 0 else dl, rjh if sC > 0 else rjl, ril, True)
    else:
        g0, g1 = _gam_nat(dl, dh, rjl, rjh, ril, rih)
    t0, t1 = iv_acos(g0, g1)
    PR[p, 19] = t0
    PR[p, 20] = t1
    # a_ij: increasing in ri, decreasing in rj, sign sB in d
    if sB != 0:
        a0 = _a_pt(dl if sB > 0 else dh, ril, rjh, False)
        a1 = _a_pt(dh if sB > 0 else dl, rih, rjl, True)
    else:
        a0, a1 = _a_nat(dl, dh, ril, rih, rjl, rjh)
    if a0 < -rih:
        a0 = -rih
    if a1 > rih:
        a1 = rih
    PR[p, 13] = a0
    PR[p, 14] = a1
    if sA != 0:
        a0 = _a_pt(dl if sA > 0 else dh, rjl, rih, False)
        a1 = _a_pt(dh if sA > 0 else dl, rjh, ril, True)
    else:
        a0, a1 = _a_nat(dl, dh, rjl, rjh, ril, rih)
    if a0 < -rjh:
        a0 = -rjh
    if a1 > rjh:
        a1 = rjh
    PR[p, 15] = a0
    PR[p, 16] = a1
    # h: dh^2/dri has sign sB, dh^2/drj sign sA, dh^2/dd sign -sA sB
    if sA != 0 and sB != 0:
        h0 = _h_pt(dh if sA * sB > 0 else dl, ril if sB > 0 else rih, rjl if sA > 0 else rjh, False)
        h1 = _h_pt(dl if sA * sB > 0 else dh, rih if sB > 0 else ril, rjh if sA > 0 else rjl, True)
    else:
        h0, h1 = _h_nat(dl, dh, ril, rih, rjl, rjh)
    hm = rih if rih < rjh else rjh
    if h1 > hm:
        h1 = hm
    if h0 < 0.0:
        h0 = 0.0
    PR[p, 11] = h0
    PR[p, 12] = h1


@njit(cache=True)
def _get_u(PR, i, j):
    """unit vector from c_i to c_j (ordered pair)"""
    p = i + j - 1
    if i < j:
        return PR[p, 7], PR[p, 8], PR[p, 9], PR[p, 10]
    return -PR[p, 8], -PR[p, 7], -PR[p, 10], -PR[p, 9]


@njit(cache=True)
def _get_w(PR, i, j):
    p = i + j - 1
    if i < j:
        return PR[p, 3], PR[p, 4], PR[p, 5], PR[p, 6]
    return -PR[p, 4], -PR[p, 3], -PR[p, 6], -PR[p, 5]


@njit(cache=True)
def _get_a(PR, i, j):
    p = i + j - 1
    if i < j:
        return PR[p, 13], PR[p, 14]
    return PR[p, 15], PR[p, 16]


@njit(cache=True)
def _get_del(PR, i, j):
    p = i + j - 1
    if i < j:
        return PR[p, 17], PR[p, 18]
    return PR[p, 19], PR[p, 20]


@njit(cache=True)
def _rot_vplus(PR, i, j):
    """rot(V_ij^+) = h u - a u_perp = (h ux + a uy, h uy - a ux): V_ij^+ = vertex left of c_i -> c_j, minus c_i"""
    p = i + j - 1
    h0 = PR[p, 11]
    h1 = PR[p, 12]
    a0, a1 = _get_a(PR, i, j)
    uxl, uxh, uyl, uyh = _get_u(PR, i, j)
    x1l, x1h = iv_mul(h0, h1, uxl, uxh)
    x2l, x2h = iv_mul(a0, a1, uyl, uyh)
    y1l, y1h = iv_mul(h0, h1, uyl, uyh)
    y2l, y2h = iv_mul(a0, a1, uxl, uxh)
    xl, xh = iv_add(x1l, x1h, x2l, x2h)
    yl, yh = iv_sub(y1l, y1h, y2l, y2h)
    return xl, xh, yl, yh


@njit(cache=True)
def _rot_vminus(PR, i, j):
    """rot(V_ij^-) = -h u - a u_perp = (-h ux + a uy, -h uy - a ux)"""
    p = i + j - 1
    h0 = PR[p, 11]
    h1 = PR[p, 12]
    a0, a1 = _get_a(PR, i, j)
    uxl, uxh, uyl, uyh = _get_u(PR, i, j)
    x1l, x1h = iv_mul(h0, h1, uxl, uxh)
    x2l, x2h = iv_mul(a0, a1, uyl, uyh)
    y1l, y1h = iv_mul(h0, h1, uyl, uyh)
    y2l, y2h = iv_mul(a0, a1, uxl, uxh)
    xl, xh = iv_sub(x2l, x2h, x1l, x1h)
    yl, yh = iv_add(y1l, y1h, y2l, y2h)
    return xl, xh, -yh, -yl


@njit(cache=True)
def _full_arc_normal(PR, i, j):
    """2 h u_ij: dA/dc_i contribution of the whole arc of circle i inside D_j"""
    p = i + j - 1
    h0 = PR[p, 11]
    h1 = PR[p, 12]
    uxl, uxh, uyl, uyh = _get_u(PR, i, j)
    xl, xh = iv_mul(2.0 * h0, 2.0 * h1, uxl, uxh)
    yl, yh = iv_mul(2.0 * h0, 2.0 * h1, uyl, uyh)
    return xl, xh, yl, yh


@njit(cache=True)
def _acc(G, m, lo, hi):
    a, b = iv_add(G[m, 0], G[m, 1], lo, hi)
    G[m, 0] = a
    G[m, 1] = b


@njit(cache=True)
def _add_arc_r(G, P, i, ll, lh):
    """dA/dr_i += r_i * (arc angle)"""
    if ll < 0.0:
        ll = 0.0
    a, b = iv_mul(P[i, 4], P[i, 5], ll, lh)
    _acc(G, 3 * i + 2, a, b)


# ------------------------------------------------------------------------------------------------ structure core
@njit(cache=True)
def _arc_rec(AR, i, j0, s0, j1, s1):
    """record the arc of circle i from vertex X_{i j0}^{s0} to vertex X_{i j1}^{s1} (counterclockwise); the vertex
    X_ij^s lies on circle i at the angle theta_ij + s delta_ij"""
    n = AR[8, 0]
    if n < 8:
        AR[n, 0] = i
        AR[n, 1] = j0
        AR[n, 2] = s0
        AR[n, 3] = j1
        AR[n, 4] = s1
        AR[8, 0] = n + 1


@njit(cache=True)
def _core(P, G, PR, AR):
    """Certified structure and gradient enclosure over the box P (rows: cx_lo, cx_hi, cy_lo, cy_hi, r_lo, r_hi).
    Fills G (9, 2), records the boundary arcs in AR and returns the code (CODE_NONE: nothing certified)."""
    AR[8, 0] = 0
    AR[8, 1] = -1
    for m in range(9):
        G[m, 0] = 0.0
        G[m, 1] = 0.0
    for i in range(3):
        if P[i, 5] <= 0.0:
            return CODE_EMPTY
    for i in range(3):
        if P[i, 4] <= 0.0:
            return CODE_NONE
    for p in range(3):
        i, j = _pair_of(p)
        if _pair_rel(P, i, j, PR, p) == REL_SEP:
            return CODE_EMPTY
    # drop every disc that certainly contains another active disc (it does not change the intersection)
    act = np.ones(3, np.int64)
    changed = True
    while changed:
        changed = False
        for p in range(3):
            i, j = _pair_of(p)
            if act[i] == 1 and act[j] == 1:
                if PR[p, 0] == REL_IN_IJ:
                    act[j] = 0
                    changed = True
                elif PR[p, 0] == REL_IN_JI:
                    act[i] = 0
                    changed = True
    na = act[0] + act[1] + act[2]
    if na == 1:
        i = 0 if act[0] == 1 else (1 if act[1] == 1 else 2)
        AR[8, 1] = i
        G[3 * i + 2, 0] = dn(TWO_PI_LO * P[i, 4])
        G[3 * i + 2, 1] = up(TWO_PI_HI * P[i, 5])
        return CODE_DISC
    if na == 2:
        i = 0 if act[0] == 1 else 1
        j = 2 if act[2] == 1 else 1
        p = i + j - 1
        if PR[p, 0] != REL_CROSS:
            return CODE_NONE
        _pair_geom(P, i, j, PR, p)
        t0, t1 = _get_del(PR, i, j)
        _add_arc_r(G, P, i, 2.0 * t0, 2.0 * t1)
        t0, t1 = _get_del(PR, j, i)
        _add_arc_r(G, P, j, 2.0 * t0, 2.0 * t1)
        xl, xh, yl, yh = _full_arc_normal(PR, i, j)
        _acc(G, 3 * i, xl, xh)
        _acc(G, 3 * i + 1, yl, yh)
        _acc(G, 3 * j, -xh, -xl)
        _acc(G, 3 * j + 1, -yh, -yl)
        _arc_rec(AR, i, j, -1, j, 1)
        _arc_rec(AR, j, i, -1, i, 1)
        return CODE_LENS
    for p in range(3):
        if PR[p, 0] != REL_CROSS:
            return CODE_NONE
    for p in range(3):
        i, j = _pair_of(p)
        _pair_geom(P, i, j, PR, p)
    fact = np.zeros(6, np.int64)          # vertex facts: index 2 p + side, +1 inside third disc, -1 outside
    narcs = 0
    for i in range(3):
        j = (i + 1) % 3
        k = (i + 2) % 3
        # angle Delta_i from c_k - c_i to c_j - c_i
        wjxl, wjxh, wjyl, wjyh = _get_w(PR, i, j)
        wkxl, wkxh, wkyl, wkyh = _get_w(PR, i, k)
        c1l, c1h = iv_mul(wkxl, wkxh, wjyl, wjyh)
        c2l, c2h = iv_mul(wkyl, wkyh, wjxl, wjxh)
        crl, crh = iv_sub(c1l, c1h, c2l, c2h)
        d1l, d1h = iv_mul(wkxl, wkxh, wjxl, wjxh)
        d2l, d2h = iv_mul(wkyl, wkyh, wjyl, wjyh)
        dtl, dth = iv_add(d1l, d1h, d2l, d2h)
        ok, Dl, Dh = _atan2_iv(crl, crh, dtl, dth)
        if not ok:
            return CODE_NONE
        dijl, dijh = _get_del(PR, i, j)
        dikl, dikh = _get_del(PR, i, k)
        # X_ij^+ (angle Delta + delta_ij from the direction of c_k) and X_ij^- against Q = arc inside D_k
        r1, a1l, a1h = _arc_test(dn(Dl + dijl), up(Dh + dijh), dikl, dikh)
        r2, a2l, a2h = _arc_test(dn(Dl - dijh), up(Dh - dijl), dikl, dikh)
        # X_ik^+ (angle delta_ik - Delta from the direction of c_j) and X_ik^- against P = arc inside D_j
        r3, a3l, a3h = _arc_test(dn(dikl - Dh), up(dikh - Dl), dijl, dijh)
        r4, a4l, a4h = _arc_test(dn(-dikh - Dh), up(-dikl - Dl), dijl, dijh)
        if r1 == 0 or r2 == 0 or r3 == 0 or r4 == 0:
            return CODE_NONE
        # global vertex facts (side 0: left of c_min -> c_max)
        pij = i + j - 1
        pik = i + k - 1
        for (pp, side, val) in ((pij, 0 if i < j else 1, r1), (pij, 1 if i < j else 0, r2),
                                (pik, 0 if i < k else 1, r3), (pik, 1 if i < k else 0, r4)):
            idx = 2 * pp + side
            if fact[idx] == 0:
                fact[idx] = val
            elif fact[idx] != val:
                return CODE_BAD
        e = (1 if r1 == 1 else 0) + (1 if r2 == 1 else 0)
        f = (1 if r3 == 1 else 0) + (1 if r4 == 1 else 0)
        lmax = up(2.0 * (dijh if dijh < dikh else dikh))
        if e == 0 and f == 0:
            continue
        if e == 2 and f == 0:
            ll = 2.0 * dijl
            lh = 2.0 * dijh
            nxl, nxh, nyl, nyh = _full_arc_normal(PR, i, j)
            _arc_rec(AR, i, j, -1, j, 1)
        elif e == 0 and f == 2:
            ll = 2.0 * dikl
            lh = 2.0 * dikh
            nxl, nxh, nyl, nyh = _full_arc_normal(PR, i, k)
            _arc_rec(AR, i, k, -1, k, 1)
        elif e == 1 and f == 1:
            if r1 == 1 and r4 == 1:
                # arc from X_ik^- to X_ij^+: angle (reduced angle of X_ij^+) + delta_ik
                ll, lh = iv_add(a1l, a1h, dikl, dikh)
                pxl, pxh, pyl, pyh = _rot_vplus(PR, i, j)
                mxl, mxh, myl, myh = _rot_vminus(PR, i, k)
                _arc_rec(AR, i, k, -1, j, 1)
            elif r2 == 1 and r3 == 1:
                # arc from X_ij^- to X_ik^+: angle delta_ik - (reduced angle of X_ij^-)
                ll, lh = iv_sub(dikl, dikh, a2l, a2h)
                pxl, pxh, pyl, pyh = _rot_vplus(PR, i, k)
                mxl, mxh, myl, myh = _rot_vminus(PR, i, j)
                _arc_rec(AR, i, j, -1, k, 1)
            else:
                return CODE_NONE
            nxl, nxh = iv_sub(pxl, pxh, mxl, mxh)
            nyl, nyh = iv_sub(pyl, pyh, myl, myh)
        elif e == 2 and f == 2:
            # two arcs: X_ik^- -> X_ij^+ and X_ij^- -> X_ik^+
            s1l, s1h = iv_add(a1l, a1h, dikl, dikh)
            s2l, s2h = iv_sub(dikl, dikh, a2l, a2h)
            ll, lh = iv_add(s1l, s1h, s2l, s2h)
            # also 2 delta_ij + 2 delta_ik - 2 pi (the arcs P and Q cover the circle)
            q0, q1 = iv_add(2.0 * dijl, 2.0 * dijh, 2.0 * dikl, 2.0 * dikh)
            q0 = dn(q0 - TWO_PI_HI)
            q1 = up(q1 - TWO_PI_LO)
            if q0 > ll:
                ll = q0
            if q1 < lh:
                lh = q1
            n1xl, n1xh, n1yl, n1yh = _full_arc_normal(PR, i, j)
            n2xl, n2xh, n2yl, n2yh = _full_arc_normal(PR, i, k)
            nxl, nxh = iv_add(n1xl, n1xh, n2xl, n2xh)
            nyl, nyh = iv_add(n1yl, n1yh, n2yl, n2yh)
            _arc_rec(AR, i, k, -1, j, 1)
            _arc_rec(AR, i, j, -1, k, 1)
        else:
            return CODE_NONE
        if lh > lmax:
            lh = lmax
        if ll > lh:
            return CODE_BAD
        narcs += 1
        _add_arc_r(G, P, i, ll, lh)
        _acc(G, 3 * i, nxl, nxh)
        _acc(G, 3 * i + 1, nyl, nyh)
    if narcs == 0:
        for m in range(9):
            G[m, 0] = 0.0
            G[m, 1] = 0.0
        AR[8, 0] = 0
        return CODE_EMPTY
    return CODE_ARCS


@njit(cache=True)
def _core_univ(P, G, PR):
    """Structure-free gradient enclosure.  For every configuration with distinct centres, the boundary arcs on
    circle i are P n Q with P = dD_i n D_j (centre angle Delta_i, half-angle a = delta_ij) and Q = dD_i n D_k
    (centre angle 0, half-angle b = delta_ik), angles measured from the direction of c_k.  With a, b in [0, pi],
    P n Q is the union over m in {-1, 0, 1} of the intervals [max(D_m - a, -b), min(D_m + a, b)], D_m = Delta_i + 2 pi m,
    of length L_m = clamp(a + b - |D_m|, 0, 2 min(a, b)) and midpoint mu_m.  Hence
      dA/dr_i = r_i sum_m L_m,   dA/dc_i = r_i sum_m 2 sin(L_m / 2) (cos mu_m u_ik + sin mu_m u_ik_perp).
    Returns CODE_UNIV, or CODE_NONE if a radius or a centre distance can be 0 or an angle is undefined."""
    for m in range(9):
        G[m, 0] = 0.0
        G[m, 1] = 0.0
    for i in range(3):
        if P[i, 4] <= 0.0:
            return CODE_NONE
    for p in range(3):
        i, j = _pair_of(p)
        dlo, dhi, wxl, wxh, wyl, wyh = _dist_range(P, i, j)
        if not (dlo > 0.0):
            return CODE_NONE
        PR[p, 1] = dlo
        PR[p, 2] = dhi
        PR[p, 3] = wxl
        PR[p, 4] = wxh
        PR[p, 5] = wyl
        PR[p, 6] = wyh
        _pair_geom(P, i, j, PR, p)
    for i in range(3):
        j = (i + 1) % 3
        k = (i + 2) % 3
        wjxl, wjxh, wjyl, wjyh = _get_w(PR, i, j)
        wkxl, wkxh, wkyl, wkyh = _get_w(PR, i, k)
        c1l, c1h = iv_mul(wkxl, wkxh, wjyl, wjyh)
        c2l, c2h = iv_mul(wkyl, wkyh, wjxl, wjxh)
        crl, crh = iv_sub(c1l, c1h, c2l, c2h)
        d1l, d1h = iv_mul(wkxl, wkxh, wjxl, wjxh)
        d2l, d2h = iv_mul(wkyl, wkyh, wjyl, wjyh)
        dtl, dth = iv_add(d1l, d1h, d2l, d2h)
        ok, Dl, Dh = _atan2_iv(crl, crh, dtl, dth)
        if not ok:
            return CODE_NONE
        al, ah = _get_del(PR, i, j)
        bl, bh = _get_del(PR, i, k)
        uxl, uxh, uyl, uyh = _get_u(PR, i, k)
        mnl = al if al < bl else bl
        mnh = ah if ah < bh else bh
        Ll = 0.0
        Lh = 0.0
        nxl = 0.0
        nxh = 0.0
        nyl = 0.0
        nyh = 0.0
        for mm in range(-1, 2):
            if mm == 0:
                el = Dl
                eh = Dh
            elif mm == 1:
                el = dn(Dl + TWO_PI_LO)
                eh = up(Dh + TWO_PI_HI)
            else:
                el = dn(Dl - TWO_PI_HI)
                eh = up(Dh - TWO_PI_LO)
            if el >= 0.0:
                abl = el
                abh = eh
            elif eh <= 0.0:
                abl = -eh
                abh = -el
            else:
                abl = 0.0
                abh = -el if -el > eh else eh
            sl = dn(dn(al + bl) - abh)
            sh = up(up(ah + bh) - abl)
            cl = sl if sl < 2.0 * mnl else 2.0 * mnl
            ch = sh if sh < 2.0 * mnh else 2.0 * mnh
            if cl < 0.0:
                cl = 0.0
            if ch <= 0.0:
                continue
            Ll, Lh = iv_add(Ll, Lh, cl, ch)
            b0l = dn(el - ah)
            if b0l < -bh:
                b0l = -bh
            b0h = up(eh - al)
            if b0h < -bl:
                b0h = -bl
            b1l = dn(el + al)
            if b1l > bl:
                b1l = bl
            b1h = up(eh + ah)
            if b1h > bh:
                b1h = bh
            mul = 0.5 * dn(b0l + b1l)
            muh = 0.5 * up(b0h + b1h)
            if mul < -bh:
                mul = -bh
            if muh > bh:
                muh = bh
            if mul > muh:
                continue          # the component is empty at every point of the box
            s2l, s2h = iv_sin(0.5 * cl, 0.5 * ch)
            if s2l < 0.0:
                s2l = 0.0
            cml, cmh = iv_cos(mul, muh)
            sml, smh = iv_sin(mul, muh)
            t1l, t1h = iv_mul(cml, cmh, uxl, uxh)
            t2l, t2h = iv_mul(sml, smh, uyl, uyh)
            vxl, vxh = iv_sub(t1l, t1h, t2l, t2h)
            t1l, t1h = iv_mul(cml, cmh, uyl, uyh)
            t2l, t2h = iv_mul(sml, smh, uxl, uxh)
            vyl, vyh = iv_add(t1l, t1h, t2l, t2h)
            q0, q1 = iv_mul(2.0 * s2l, 2.0 * s2h, vxl, vxh)
            nxl, nxh = iv_add(nxl, nxh, q0, q1)
            q0, q1 = iv_mul(2.0 * s2l, 2.0 * s2h, vyl, vyh)
            nyl, nyh = iv_add(nyl, nyh, q0, q1)
        q0, q1 = iv_mul(P[i, 4], P[i, 5], Ll, Lh)
        G[3 * i + 2, 0] = q0
        G[3 * i + 2, 1] = q1
        q0, q1 = iv_mul(P[i, 4], P[i, 5], nxl, nxh)
        G[3 * i, 0] = q0
        G[3 * i, 1] = q1
        q0, q1 = iv_mul(P[i, 4], P[i, 5], nyl, nyh)
        G[3 * i + 1, 0] = q0
        G[3 * i + 1, 1] = q1
    return CODE_UNIV


@njit(cache=True)
def _grad_any(P, G, PR):
    """certified structure (codes 1 to 4), else the structure-free formula (code 5), else CODE_NONE"""
    AR = np.empty((9, 5), np.int64)
    code = _core(P, G, PR, AR)
    if code == CODE_BAD:
        code = CODE_NONE
    if code == CODE_NONE:
        code = _core_univ(P, G, PR)
    return code


# ------------------------------------------------------------------------------------------------ bounds
@njit(cache=True)
def _crude_grad(P, G):
    """gradient bounds valid without a certified structure: 0 <= dA/dr_i <= L_i and |dA/dc_i| <= L_i, where
    L_i >= r_i * min(angle of dD_i inside D_j, angle of dD_i inside D_k) bounds the boundary length on circle i"""
    for i in range(3):
        j = (i + 1) % 3
        k = (i + 2) % 3
        rh = P[i, 5]
        if rh <= 0.0:
            L = 0.0
        else:
            m1 = _half_angle_hi(P, i, j)
            m2 = _half_angle_hi(P, i, k)
            m = m1 if m1 < m2 else m2
            L = up(up(2.0 * m) * rh)
        G[3 * i, 0] = -L
        G[3 * i, 1] = L
        G[3 * i + 1, 0] = -L
        G[3 * i + 1, 1] = L
        G[3 * i + 2, 0] = 0.0
        G[3 * i + 2, 1] = L


@njit(cache=True)
def _half_angle_hi(P, i, j):
    """upper bound over the box of the half-angle of the arc of circle i inside the closed disc D_j"""
    ril = P[i, 4]
    rih = P[i, 5]
    rjh = P[j, 5]
    if rjh <= 0.0:
        return 0.0
    if ril <= 0.0:
        return PI_HI
    dlo, dhi, wxl, wxh, wyl, wyh = _dist_range(P, i, j)
    if dlo <= 0.0:
        return PI_HI
    rjl = P[j, 4] if P[j, 4] > 0.0 else 0.0
    g0, g1 = _gam_nat(dlo, dhi, ril, rih, rjl, rjh)
    if g0 >= 1.0:
        return 0.0
    if g0 <= -1.0:
        return PI_HI
    a0, a1 = iv_acos(g0, g1)
    return a1


@njit(cache=True)
def _inclusion(P):
    """(lo, hi): 0 or |D_i n D_j| + |D_i n D_k| - |D_i| below, the smallest lens and disc above"""
    hi = np.inf
    for i in range(3):
        if P[i, 5] <= 0.0:
            return 0.0, 0.0
        v = up(PI_HI * up(P[i, 5] * P[i, 5]))
        if v < hi:
            hi = v
    lo = 0.0
    dl = np.empty(3)
    dh = np.empty(3)
    for p in range(3):
        i, j = _pair_of(p)
        dlo, dhi, wxl, wxh, wyl, wyh = _dist_range(P, i, j)
        dl[p] = dlo
        dh[p] = dhi
        lb = lens_bounds(P[i, 5], P[j, 5], dlo)
        if lb[1] < hi:
            hi = lb[1]
    if P[0, 4] > 0.0 and P[1, 4] > 0.0 and P[2, 4] > 0.0:
        for i in range(3):
            j = (i + 1) % 3
            k = (i + 2) % 3
            l1 = lens_bounds(P[i, 4], P[j, 4], dh[i + j - 1])[0]
            l2 = lens_bounds(P[i, 4], P[k, 4], dh[i + k - 1])[0]
            b = dn(dn(l1 + l2) - up(PI_HI * up(P[i, 5] * P[i, 5])))
            if b > lo:
                lo = b
    return lo, hi


@njit(cache=True)
def _euler(P, G):
    """A = (1/2) sum_i [ r_i dA/dr_i + (c_i - q) . dA/dc_i ], q = midpoint of the centre box of disc 1"""
    qx = 0.5 * (P[0, 0] + P[0, 1])
    qy = 0.5 * (P[0, 2] + P[0, 3])
    sl = 0.0
    sh = 0.0
    for i in range(3):
        a, b = iv_mul(P[i, 4], P[i, 5], G[3 * i + 2, 0], G[3 * i + 2, 1])
        sl, sh = iv_add(sl, sh, a, b)
        xl = P[i, 0] - qx
        xh = P[i, 1] - qx
        xl = 0.0 if P[i, 0] == qx else dn(xl)
        xh = 0.0 if P[i, 1] == qx else up(xh)
        a, b = iv_mul(xl, xh, G[3 * i, 0], G[3 * i, 1])
        sl, sh = iv_add(sl, sh, a, b)
        yl = 0.0 if P[i, 2] == qy else dn(P[i, 2] - qy)
        yh = 0.0 if P[i, 3] == qy else up(P[i, 3] - qy)
        a, b = iv_mul(yl, yh, G[3 * i + 1, 0], G[3 * i + 1, 1])
        sl, sh = iv_add(sl, sh, a, b)
    return 0.5 * sl, 0.5 * sh


@njit(cache=True)
def _coincidence_possible(P):
    """True if two discs may coincide somewhere in the box (A may fail to be differentiable there)"""
    for p in range(3):
        i, j = _pair_of(p)
        if (P[i, 0] <= P[j, 1] and P[j, 0] <= P[i, 1] and P[i, 2] <= P[j, 3] and P[j, 2] <= P[i, 3]
                and P[i, 4] <= P[j, 5] and P[j, 4] <= P[i, 5]):
            return True
    return False


@njit(cache=True)
def _fill_box(P, c1xl, c1xh, c1yl, c1yh, r1l, r1h, c2xl, c2xh, c2yl, c2yh, r2l, r2h,
              c3xl, c3xh, c3yl, c3yh, r3l, r3h):
    P[0, 0] = c1xl
    P[0, 1] = c1xh
    P[0, 2] = c1yl
    P[0, 3] = c1yh
    P[0, 4] = r1l
    P[0, 5] = r1h
    P[1, 0] = c2xl
    P[1, 1] = c2xh
    P[1, 2] = c2yl
    P[1, 3] = c2yh
    P[1, 4] = r2l
    P[1, 5] = r2h
    P[2, 0] = c3xl
    P[2, 1] = c3xh
    P[2, 2] = c3yl
    P[2, 3] = c3yh
    P[2, 4] = r3l
    P[2, 5] = r3h


@njit(cache=True)
def _area_grad_pos(P, G):
    """area and gradient enclosures over a box with all radii lower ends > 0 or some upper end <= 0"""
    PR = np.empty((3, NPR))
    code = _grad_any(P, G, PR)
    if code == CODE_EMPTY:
        return 0.0, 0.0, code
    if code == CODE_NONE:
        _crude_grad(P, G)
        lo, hi = _inclusion(P)
    else:
        lo = 0.0
        hi = np.inf
        for i in range(3):
            v = up(PI_HI * up(P[i, 5] * P[i, 5]))
            if v < hi:
                hi = v
        el, eh = _euler(P, G)
        if el > lo:
            lo = el
        if eh < hi:
            hi = eh
    point = True
    for i in range(3):
        for c in range(6):
            if P[i, c] != P[i, c - 1 if c % 2 == 1 else c + 1]:
                point = False
    if (not point) and (not _coincidence_possible(P)):
        M = np.empty((3, 6))
        for i in range(3):
            for c in range(3):
                a = P[i, 2 * c]
                b = P[i, 2 * c + 1]
                m = 0.5 * (a + b)
                if m < a:
                    m = a
                if m > b:
                    m = b
                M[i, 2 * c] = m
                M[i, 2 * c + 1] = m
        GM = np.empty((9, 2))
        cm = _grad_any(M, GM, PR)
        if cm > 0:
            ml, mh = _euler(M, GM)
            for i in range(3):
                for c in range(3):
                    mm = 3 * i + c
                    m = M[i, 2 * c]
                    xl = P[i, 2 * c]
                    xh = P[i, 2 * c + 1]
                    dl = 0.0 if xl == m else dn(xl - m)
                    dh = 0.0 if xh == m else up(xh - m)
                    a, b = iv_mul(G[mm, 0], G[mm, 1], dl, dh)
                    ml, mh = iv_add(ml, mh, a, b)
            if ml > lo:
                lo = ml
            if mh < hi:
                hi = mh
    if lo < 0.0:
        lo = 0.0
    return lo, hi, code


@njit(cache=True)
def _area_grad(P, G):
    """area enclosure, gradient enclosure and code over the box P"""
    for i in range(3):
        if P[i, 5] <= 0.0:
            for m in range(9):
                G[m, 0] = 0.0
                G[m, 1] = 0.0
            return 0.0, 0.0, CODE_EMPTY
    strad = False
    for i in range(3):
        if P[i, 4] <= 0.0:
            strad = True
    if not strad:
        return _area_grad_pos(P, G)
    # a radius interval contains 0: A = 0 where a radius is <= 0, and A increases in each radius, so
    # 0 <= A <= (upper bound over the box with every such radius at its upper end)
    P2 = P.copy()
    for i in range(3):
        if P2[i, 4] <= 0.0:
            P2[i, 4] = P2[i, 5]
    G2 = np.empty((9, 2))
    lo2, hi2, c2 = _area_grad_pos(P2, G2)
    lo, hi = _inclusion(P)
    if hi2 < hi:
        hi = hi2
    _crude_grad(P, G)
    return 0.0, hi, CODE_NONE


# ------------------------------------------------------------------------------------------------ second derivatives
@njit(cache=True)
def _vertex_dalpha(P, PR, i, j, s, D):
    """Vertex X_ij^s on circle i at the angle alpha = theta_ij + s delta_ij.  Fills D (9, 2) with enclosures of
    d alpha / d x_n (n in the input order) and returns (ok, cos_lo, cos_hi, sin_lo, sin_hi) of alpha.
      d alpha/dc_j = u_perp/d - s (a_ji/(d h)) u = -d alpha/dc_i,
      d alpha/dr_i = -s (r_i^2 + r_j^2 - d^2)/(2 d h r_i),   d alpha/dr_j = s r_j/(d h),
      (cos alpha, sin alpha) = (a_ij u + s h u_perp)/r_i,  u = (c_j - c_i)/d, u_perp = (-u_y, u_x).
    ok is False when the half chord h may be 0 on the box (a tangency: the second derivatives are unbounded)."""
    for n in range(9):
        D[n, 0] = 0.0
        D[n, 1] = 0.0
    p = i + j - 1
    dl = PR[p, 1]
    dh = PR[p, 2]
    hl = PR[p, 11]
    hh = PR[p, 12]
    if not (hl > 0.0 and dl > 0.0):
        return False, -1.0, 1.0, -1.0, 1.0
    aijl, aijh = _get_a(PR, i, j)
    ajil, ajih = _get_a(PR, j, i)
    uxl, uxh, uyl, uyh = _get_u(PR, i, j)
    ril = P[i, 4]
    rih = P[i, 5]
    rjl = P[j, 4]
    rjh = P[j, 5]
    dhl, dhh = iv_mul(dl, dh, hl, hh)                    # d h
    ql, qh = iv_div(ajil, ajih, dhl, dhh)                # a_ji / (d h)
    if s < 0:
        ql, qh = -qh, -ql                                # s a_ji / (d h)
    idl, idh = iv_div(1.0, 1.0, dl, dh)                  # 1 / d
    # d alpha / dc_j = (-u_y, u_x)/d - (s q) u
    t1l, t1h = iv_mul(-uyh, -uyl, idl, idh)
    t2l, t2h = iv_mul(ql, qh, uxl, uxh)
    axl, axh = iv_sub(t1l, t1h, t2l, t2h)
    t1l, t1h = iv_mul(uxl, uxh, idl, idh)
    t2l, t2h = iv_mul(ql, qh, uyl, uyh)
    ayl, ayh = iv_sub(t1l, t1h, t2l, t2h)
    D[3 * j, 0] = axl
    D[3 * j, 1] = axh
    D[3 * j + 1, 0] = ayl
    D[3 * j + 1, 1] = ayh
    D[3 * i, 0] = -axh
    D[3 * i, 1] = -axl
    D[3 * i + 1, 0] = -ayh
    D[3 * i + 1, 1] = -ayl
    # d alpha / dr_j = s r_j / (d h)
    vl, vh = iv_div(rjl, rjh, dhl, dhh)
    if s < 0:
        vl, vh = -vh, -vl
    D[3 * j + 2, 0] = vl
    D[3 * j + 2, 1] = vh
    # d alpha / dr_i = -s (r_i^2 + r_j^2 - d^2) / (2 d h r_i)
    a0, a1 = iv_sqr(ril, rih)
    b0, b1 = iv_sqr(rjl, rjh)
    c0, c1 = iv_sqr(dl, dh)
    n0, n1 = iv_add(a0, a1, b0, b1)
    n0, n1 = iv_sub(n0, n1, c0, c1)
    e0, e1 = iv_mul(dhl, dhh, ril, rih)
    vl, vh = iv_div(n0, n1, 2.0 * e0, 2.0 * e1)
    if s > 0:
        vl, vh = -vh, -vl
    D[3 * i + 2, 0] = vl
    D[3 * i + 2, 1] = vh
    # cos alpha = (a_ij u_x - s h u_y)/r_i,  sin alpha = (a_ij u_y + s h u_x)/r_i
    p1l, p1h = iv_mul(aijl, aijh, uxl, uxh)
    p2l, p2h = iv_mul(hl, hh, uyl, uyh)
    if s > 0:
        cl, ch = iv_sub(p1l, p1h, p2l, p2h)
    else:
        cl, ch = iv_add(p1l, p1h, p2l, p2h)
    cl, ch = iv_div(cl, ch, ril, rih)
    p1l, p1h = iv_mul(aijl, aijh, uyl, uyh)
    p2l, p2h = iv_mul(hl, hh, uxl, uxh)
    if s > 0:
        sl, sh = iv_add(p1l, p1h, p2l, p2h)
    else:
        sl, sh = iv_sub(p1l, p1h, p2l, p2h)
    sl, sh = iv_div(sl, sh, ril, rih)
    cl = cl if cl > -1.0 else -1.0
    ch = ch if ch < 1.0 else 1.0
    sl = sl if sl > -1.0 else -1.0
    sh = sh if sh < 1.0 else 1.0
    return True, cl, ch, sl, sh


@njit(cache=True)
def _hess_from_arcs(P, G, PR, AR, code, H):
    """H[m, n] encloses d^2 A / dx_m dx_n on a box with a certified structure (codes 1 to 4): differentiate
    dA/dr_i = r_i sum (alpha1 - alpha0) and dA/dc_i = r_i sum (sin alpha1 - sin alpha0, cos alpha0 - cos alpha1)
    through the vertex angles; then intersect H with its transpose.  Returns False if a half chord may vanish."""
    for m in range(9):
        for n in range(9):
            H[m, n, 0] = 0.0
            H[m, n, 1] = 0.0
    if code == CODE_EMPTY:
        return True
    if code == CODE_DISC:
        i = AR[8, 1]
        H[3 * i + 2, 3 * i + 2, 0] = TWO_PI_LO
        H[3 * i + 2, 3 * i + 2, 1] = TWO_PI_HI
        return True
    D0 = np.empty((9, 2))
    D1 = np.empty((9, 2))
    seen = np.zeros(3, np.int64)
    for q in range(AR[8, 0]):
        i = AR[q, 0]
        seen[i] = 1
        ok0, c0l, c0h, s0l, s0h = _vertex_dalpha(P, PR, i, AR[q, 1], AR[q, 2], D0)
        ok1, c1l, c1h, s1l, s1h = _vertex_dalpha(P, PR, i, AR[q, 3], AR[q, 4], D1)
        if not (ok0 and ok1):
            return False
        ril = P[i, 4]
        rih = P[i, 5]
        for n in range(9):
            # d/dx_n of r_i (alpha1 - alpha0), without the explicit r_i factor
            vl, vh = iv_sub(D1[n, 0], D1[n, 1], D0[n, 0], D0[n, 1])
            vl, vh = iv_mul(ril, rih, vl, vh)
            a, b = iv_add(H[3 * i + 2, n, 0], H[3 * i + 2, n, 1], vl, vh)
            H[3 * i + 2, n, 0] = a
            H[3 * i + 2, n, 1] = b
            # d/dx_n of r_i (sin alpha1 - sin alpha0): r_i (cos alpha1 alpha1' - cos alpha0 alpha0')
            w1l, w1h = iv_mul(c1l, c1h, D1[n, 0], D1[n, 1])
            w0l, w0h = iv_mul(c0l, c0h, D0[n, 0], D0[n, 1])
            vl, vh = iv_sub(w1l, w1h, w0l, w0h)
            vl, vh = iv_mul(ril, rih, vl, vh)
            a, b = iv_add(H[3 * i, n, 0], H[3 * i, n, 1], vl, vh)
            H[3 * i, n, 0] = a
            H[3 * i, n, 1] = b
            # d/dx_n of r_i (cos alpha0 - cos alpha1): r_i (sin alpha1 alpha1' - sin alpha0 alpha0')
            w1l, w1h = iv_mul(s1l, s1h, D1[n, 0], D1[n, 1])
            w0l, w0h = iv_mul(s0l, s0h, D0[n, 0], D0[n, 1])
            vl, vh = iv_sub(w1l, w1h, w0l, w0h)
            vl, vh = iv_mul(ril, rih, vl, vh)
            a, b = iv_add(H[3 * i + 1, n, 0], H[3 * i + 1, n, 1], vl, vh)
            H[3 * i + 1, n, 0] = a
            H[3 * i + 1, n, 1] = b
    # explicit r_i factor: d/dr_i of r_i X = X + r_i dX/dr_i, with X = (dA/dr_i, dA/dc_i) / r_i
    for i in range(3):
        if seen[i] == 0:
            continue
        for c in range(3):
            vl, vh = iv_div(G[3 * i + c, 0], G[3 * i + c, 1], P[i, 4], P[i, 5])
            a, b = iv_add(H[3 * i + c, 3 * i + 2, 0], H[3 * i + c, 3 * i + 2, 1], vl, vh)
            H[3 * i + c, 3 * i + 2, 0] = a
            H[3 * i + c, 3 * i + 2, 1] = b
    for m in range(9):
        for n in range(m + 1, 9):
            lo = H[m, n, 0] if H[m, n, 0] > H[n, m, 0] else H[n, m, 0]
            hi = H[m, n, 1] if H[m, n, 1] < H[n, m, 1] else H[n, m, 1]
            if lo > hi:
                return False
            H[m, n, 0] = lo
            H[n, m, 0] = lo
            H[m, n, 1] = hi
            H[n, m, 1] = hi
    return True


# ------------------------------------------------------------------------------------------------ API
@njit(cache=True)
def tri_area_grad_iv(c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi,
                     c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
                     c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi, g):
    """(area_lo, area_hi, code) and g (9, 2) gradient enclosure in the input order (c1x, c1y, r1, c2x, ...)"""
    P = np.empty((3, 6))
    _fill_box(P, c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi, c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
              c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi)
    return _area_grad(P, g)


@njit(cache=True)
def tri_iv(c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi,
           c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
           c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi):
    """(area_lo, area_hi, code): enclosure of |D1 n D2 n D3| over the box"""
    P = np.empty((3, 6))
    G = np.empty((9, 2))
    _fill_box(P, c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi, c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
              c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi)
    return _area_grad(P, G)


@njit(cache=True)
def tri_grad_iv(c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi,
                c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
                c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi, g):
    """code; g (9, 2) encloses the partial derivatives of the area (certified formula if code > 0, crude if 0)"""
    P = np.empty((3, 6))
    PR = np.empty((3, NPR))
    _fill_box(P, c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi, c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
              c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi)
    for i in range(3):
        if P[i, 5] <= 0.0:
            for m in range(9):
                g[m, 0] = 0.0
                g[m, 1] = 0.0
            return CODE_EMPTY
    code = _grad_any(P, g, PR)
    if code == CODE_NONE:
        _crude_grad(P, g)
    return code


@njit(cache=True)
def tri_hess_iv(c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi,
                c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
                c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi, g, H):
    """(code, hess_ok).  g (9, 2) as in tri_grad_iv.  H (9, 9, 2): H[m, n, 0] <= d^2 A/dx_m dx_n <= H[m, n, 1] at every
    point of the box, provided hess_ok == 1, which needs a certified fixed structure (code 1 to 4) and no tangency
    on the box; then A is analytic on the box.  If hess_ok == 0, H is filled with (-inf, inf)."""
    P = np.empty((3, 6))
    PR = np.empty((3, NPR))
    AR = np.empty((9, 5), np.int64)
    _fill_box(P, c1x_lo, c1x_hi, c1y_lo, c1y_hi, r1_lo, r1_hi, c2x_lo, c2x_hi, c2y_lo, c2y_hi, r2_lo, r2_hi,
              c3x_lo, c3x_hi, c3y_lo, c3y_hi, r3_lo, r3_hi)
    ok = False
    for i in range(3):
        if P[i, 5] <= 0.0:
            for m in range(9):
                g[m, 0] = 0.0
                g[m, 1] = 0.0
                for n in range(9):
                    H[m, n, 0] = 0.0
                    H[m, n, 1] = 0.0
            return CODE_EMPTY, 1
    code = _core(P, g, PR, AR)
    if code == CODE_BAD:
        code = CODE_NONE
    if code >= CODE_EMPTY and code <= CODE_ARCS:
        ok = _hess_from_arcs(P, g, PR, AR, code, H)
    else:
        code = _core_univ(P, g, PR)
        if code == CODE_NONE:
            _crude_grad(P, g)
    if not ok:
        for m in range(9):
            for n in range(9):
                H[m, n, 0] = -np.inf
                H[m, n, 1] = np.inf
        return code, 0
    return code, 1
