"""Verified half-angles of circle arcs and lens areas over boxes, with outward rounding (task A2a of the gap2
verified prototype, DESIGN.md Section 3.4 primitives 2 and 6, Lemma 11 and Lemma 12).

Every function is a numba-compiled scalar routine (njit, cache=True).  A box is passed as (lo, hi) pairs of doubles,
which are treated as exact real numbers.  Every floating-point result that may be inexact is moved one double
outward with np.nextafter (up and dn of cert/verified.py), so each returned lower bound is at most the true value
and each upper bound at least the true value, provided that IEEE-754 +, -, *, / and sqrt are correctly rounded.
arctan comes from cert/verified.py atan_lo and atan_hi (series with truncation bounds); lens areas at points come
from cert/verified.py lens_bounds.  No library transcendental function is called.  The mathematics (formulas,
monotonicity proofs, candidate points) is in README_A2a.md.

API
  half_angle_iv(rho_lo, rho_hi, r_lo, r_hi, R_lo, R_hi) -> (alo, ahi)
      half-angle H of the arc {x : |x| = rho, |x - p| <= R}, |p| = r, over the box.  Coded value:
      -1 = empty arc, arccos((rho^2 + r^2 - R^2)/(2 rho r)) in [0, pi) = proper arc (0 = one point),
      PI_HI (the smallest double above pi) = whole circle (rho + r <= R).  alo <= H <= ahi for every point of the box.
      alo == PI_HI certifies the whole circle at every point; ahi == PI_HI means "possibly the whole circle";
      alo == -1 means "possibly empty"; ahi == -1 certifies an empty arc at every point.  For alo < PI_HI, alo is a
      lower bound of the true half-angle; ahi is always an upper bound of the true half-angle (pi for the circle).
  lens_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi) -> (Alo, Ahi)
      area of B(0, a) n B(z, b), |z| = d (0 for a <= 0 or b <= 0).
  lens_region_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi) -> int
      0: area identically 0 on the box (a <= 0, b <= 0 or d >= a + b at every point)
      1: proper lens at every point (a, b > 0 and |a - b| < d < a + b)
      2: B(0, a) inside B(z, b) at every point (0 < a, d <= b - a), area pi a^2
      3: B(z, b) inside B(0, a) at every point (0 < b, d <= a - b), area pi b^2
     -1: not certified (the box meets a tangency surface d = a + b or d = |a - b|, or a = 0 or b = 0, or rounding
         cannot decide)
  half_chord_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi) -> (hlo, hhi)
      half length h of the common chord (0 when there is no proper lens).
  lens_grad_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi) -> (Ad_lo, Ad_hi, Aa_lo, Aa_hi, Ab_lo, Ab_hi)
      dA/dd = -2 h, dA/da = 2 a alpha, dA/db = 2 b beta (alpha, beta: half-angles at the centres 0 and z).
      Valid on every box: A is Lipschitz, C^1 off the point set {d = 0, a = b}, and the enclosure contains every
      one-sided derivative there.
  lens_hess_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi) -> (nonsmooth, Hdd_lo, Hdd_hi, Hda_lo, Hda_hi, Hdb_lo, Hdb_hi,
                                                      Haa_lo, Haa_hi, Hab_lo, Hab_hi, Hbb_lo, Hbb_hi)
      second partial derivatives of A in (d, a, b).  nonsmooth = 1 when lens_region_iv is -1 (the second
      derivatives are unbounded at tangency, so callers fall back to first-order bounds) or when the angle at the
      intersection point cannot be bounded away from 0 and pi; the twelve bounds are then -inf and +inf.
      nonsmooth = 0 otherwise, and A is C^infinity on the box.

Inputs: finite doubles with lo <= hi.  Negative lower bounds of rho, r, d (distances) are replaced by 0, which is
valid because these quantities are nonnegative.  R, a, b may be negative (empty disc).

Import: P2/cert is put on sys.path for cert/verified.py (as in vp_interval.py of task A1), bytecode writing is off
during that import, and numba caches go to NUMBA_CACHE_DIR (default: numba_cache next to this file), so nothing is
written into cert/.  The interval helpers below are private to this module (vp_interval.py appeared during this
task and was not used, so that the tests here do not depend on a file that was still being written).
"""
import math
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
if "NUMBA_CACHE_DIR" not in os.environ:
    os.environ["NUMBA_CACHE_DIR"] = os.path.join(_HERE, "numba_cache")

import numba  # noqa: E402

if not numba.config.CACHE_DIR:
    numba.config.CACHE_DIR = os.environ["NUMBA_CACHE_DIR"]

import numpy as np  # noqa: E402
from numba import njit  # noqa: E402


def _cert_dir():
    for d in (os.path.normpath(os.path.join(_HERE, "..", "..", "cert")), _HERE, os.getcwd()):
        if os.path.exists(os.path.join(d, "verified.py")):
            return d
    raise ImportError("vp_geom_lens: cert/verified.py not found")


_CD = _cert_dir()
if _CD not in sys.path:
    sys.path.insert(0, _CD)
_dwb = sys.dont_write_bytecode
sys.dont_write_bytecode = True
from verified import up, dn, atan_lo, atan_hi, lens_bounds, PI_LO, PI_HI  # noqa: E402
sys.dont_write_bytecode = _dwb

TWO_PI_LO = 2.0 * PI_LO          # exact doubling: TWO_PI_LO < 2 pi < TWO_PI_HI
TWO_PI_HI = 2.0 * PI_HI
ZCAP = 1e150                     # tan(H/2) above this is treated as H close to pi (see half_angle_iv)
INF = np.inf

# lens_region_iv codes
REG_ZERO = 0
REG_LENS = 1
REG_A_IN_B = 2
REG_B_IN_A = 3
REG_MIXED = -1


# ----------------------------------------------------------------------------- private interval helpers
@njit(inline='always')
def _mul_iv(a_lo, a_hi, b_lo, b_hi):
    """enclosure of {x*y : x in [a_lo, a_hi], y in [b_lo, b_hi]}"""
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    lo = min(min(p1, p2), min(p3, p4))
    hi = max(max(p1, p2), max(p3, p4))
    return dn(lo), up(hi)


@njit(inline='always')
def _div_pos_iv(x_lo, x_hi, y_lo, y_hi):
    """enclosure of {x/y : x in [x_lo, x_hi], y in [y_lo, y_hi]} for y_lo > 0"""
    lo = dn(x_lo / y_hi) if x_lo >= 0.0 else dn(x_lo / y_lo)
    hi = up(x_hi / y_lo) if x_hi >= 0.0 else up(x_hi / y_hi)
    return lo, hi


@njit(inline='always')
def _sign_iv(lo, hi):
    """+1 if the interval is >= 0, -1 if it is <= 0, 0 if its sign is not certified"""
    if lo >= 0.0:
        return 1
    if hi <= 0.0:
        return -1
    return 0


@njit(inline='always')
def _sq_diff_lo(x, y):
    """lower bound of x^2 - y^2 = (x - y)(x + y) for x, y >= 0"""
    s_lo = dn(x + y)
    s_hi = up(x + y)
    t_lo = dn(x - y)
    return dn(t_lo * s_hi) if t_lo < 0.0 else dn(t_lo * s_lo)


@njit(inline='always')
def _sq_diff_hi(x, y):
    """upper bound of x^2 - y^2 for x, y >= 0"""
    s_lo = dn(x + y)
    s_hi = up(x + y)
    t_hi = up(x - y)
    return up(t_hi * s_lo) if t_hi < 0.0 else up(t_hi * s_hi)


# ----------------------------------------------------------------------------- half-angles
@njit(cache=True)
def _zc_lo(rho, r, R):
    """lower bound of z = tan(H/2) = sqrt((R + r - rho)(R + rho - r) / ((rho + r - R)(rho + r + R))) at one point
    with rho, r > 0, R >= 0 that is known to be nonempty (|rho - r| <= R); inf when the point is surely whole"""
    s_hi = up(rho + r)
    f3 = up(s_hi - R)
    if f3 <= 0.0:
        return INF
    f4 = up(s_hi + R)
    f1 = dn(dn(R + r) - rho)
    f2 = dn(dn(R + rho) - r)
    if f1 <= 0.0 or f2 <= 0.0:
        return 0.0
    q = dn(dn(f1 * f2) / up(f3 * f4))
    z = dn(math.sqrt(q))
    return z if z > 0.0 else 0.0


@njit(cache=True)
def _zc_hi(rho, r, R):
    """upper bound of z = tan(H/2) at one point with rho, r > 0, R >= 0, for the coded half-angle: 0 when the point
    is surely empty or a single point (then H <= 0), inf when it is possibly whole"""
    f1 = up(up(R + r) - rho)
    f2 = up(up(R + rho) - r)
    if f1 <= 0.0 or f2 <= 0.0:
        return 0.0
    s_lo = dn(rho + r)
    f3 = dn(s_lo - R)
    if f3 <= 0.0:
        return INF
    f4 = dn(s_lo + R)
    den = dn(f3 * f4)
    if den <= 0.0:
        return INF
    q = up(up(f1 * f2) / den)
    return up(math.sqrt(q))


@njit(cache=True)
def _zcrit_hi(v, R):
    """upper bound of tan(H*/2) with H* = arcsin(min(1, R/v)), the largest half-angle on the line where one of
    rho, r equals v > 0 and the other is free, R >= 0: tan(H*/2) = R / (v + sqrt((v - R)(v + R)))"""
    a = dn(v - R)
    if a < 0.0:
        a = 0.0
    p = dn(a * dn(v + R))
    if p < 0.0:
        p = 0.0
    sq = dn(math.sqrt(p))
    if sq < 0.0:
        sq = 0.0
    den = dn(v + sq)
    if den <= 0.0:
        return INF
    return up(R / den)


@njit(cache=True)
def _edge_monotone(v, w_lo, w_hi, R):
    """True if, on the edge where one of rho, r equals v and the other runs over [w_lo, w_hi] (w_lo >= 0), the
    derivative of the argument C along the edge has a certified constant sign.  That derivative has the sign of
    g(w) = w^2 + (R - v)(R + v), which increases in w >= 0."""
    a_lo = dn(R - v)
    a_hi = up(R - v)
    b_lo = dn(R + v)
    b_hi = up(R + v)
    p_lo = dn(a_lo * b_hi) if a_lo < 0.0 else dn(a_lo * b_lo)
    if dn(dn(w_lo * w_lo) + p_lo) >= 0.0:
        return True
    p_hi = up(a_hi * b_lo) if a_hi < 0.0 else up(a_hi * b_hi)
    if up(up(w_hi * w_hi) + p_hi) <= 0.0:
        return True
    return False


@njit(cache=True)
def half_angle_iv(rho_lo, rho_hi, r_lo, r_hi, R_lo, R_hi):
    """(alo, ahi) enclosing the coded half-angle (-1 empty, arccos(C) in [0, pi), PI_HI whole circle) of the arc of
    the circle |x| = rho inside the closed disc B(p, R), |p| = r, over all (rho, r, R) in the box.
    Comparisons are closed: whole iff rho + r <= R, empty iff |rho - r| > R (or R < 0).
    Lower end: C is largest at a corner of the box with R = R_lo (README_A2a.md, Proposition H).  Upper end: C is
    smallest at R = R_hi, at a corner or at the minimum along an edge whose monotonicity is not certified."""
    if rho_lo < 0.0:
        rho_lo = 0.0
    if r_lo < 0.0:
        r_lo = 0.0
    if R_hi < 0.0:
        return -1.0, -1.0
    # surely empty at every point: min |rho - r| > R_hi
    if dn(rho_lo - r_hi) > R_hi or dn(r_lo - rho_hi) > R_hi:
        return -1.0, -1.0
    # surely whole at every point: max (rho + r) <= R_lo
    if up(rho_hi + r_hi) <= R_lo:
        return PI_HI, PI_HI
    pos_whole = dn(rho_lo + r_lo) <= R_hi
    pos_empty = (R_lo < 0.0) or (up(rho_hi - r_lo) > R_lo) or (up(r_hi - rho_lo) > R_lo)
    degen = (rho_hi <= 0.0) or (r_hi <= 0.0)   # every point has rho r = 0: whole or empty only
    # ---- lower end
    if pos_empty:
        alo = -1.0
    elif degen:
        alo = PI_HI        # every point has rho r = 0, is whole or empty, and none is empty
    else:
        z = INF
        if rho_lo > 0.0 and r_lo > 0.0:
            z = min(z, _zc_lo(rho_lo, r_lo, R_lo))
        if rho_lo > 0.0:
            z = min(z, _zc_lo(rho_lo, r_hi, R_lo))
        if r_lo > 0.0:
            z = min(z, _zc_lo(rho_hi, r_lo, R_lo))
        z = min(z, _zc_lo(rho_hi, r_hi, R_lo))
        if z == INF:
            alo = PI_LO
        else:
            if z > ZCAP:
                z = ZCAP
            alo = 2.0 * atan_lo(z)
            if alo > PI_LO:
                alo = PI_LO
            if alo < 0.0:
                alo = 0.0
    # ---- upper end
    if pos_whole:
        ahi = PI_HI
    elif degen:
        ahi = -1.0
    else:
        R = R_hi
        z = 0.0
        if rho_lo > 0.0 and r_lo > 0.0:
            z = max(z, _zc_hi(rho_lo, r_lo, R))
        if rho_lo > 0.0:
            z = max(z, _zc_hi(rho_lo, r_hi, R))
        if r_lo > 0.0:
            z = max(z, _zc_hi(rho_hi, r_lo, R))
        z = max(z, _zc_hi(rho_hi, r_hi, R))
        if rho_lo > 0.0 and not _edge_monotone(rho_lo, r_lo, r_hi, R):
            z = max(z, _zcrit_hi(rho_lo, R))
        if not _edge_monotone(rho_hi, r_lo, r_hi, R):
            z = max(z, _zcrit_hi(rho_hi, R))
        if r_lo > 0.0 and not _edge_monotone(r_lo, rho_lo, rho_hi, R):
            z = max(z, _zcrit_hi(r_lo, R))
        if not _edge_monotone(r_hi, rho_lo, rho_hi, R):
            z = max(z, _zcrit_hi(r_hi, R))
        if z >= ZCAP:
            ahi = PI_HI
        else:
            ahi = 2.0 * atan_hi(z)
            if ahi > PI_HI:
                ahi = PI_HI
    return alo, ahi


# ----------------------------------------------------------------------------- lens areas
@njit(cache=True)
def lens_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """(Alo, Ahi) enclosing |B(0, a) n B(z, b)|, |z| = d, over the box.  The area is nonincreasing in d and
    nondecreasing in a and b (README_A2a.md, Proposition L), so the corners (d_hi, a_lo, b_lo) and (d_lo, a_hi, b_hi)
    give the range; cert/verified.py lens_bounds encloses the area at each corner."""
    if d_lo < 0.0:
        d_lo = 0.0
    if d_hi < 0.0:
        d_hi = 0.0
    lo = lens_bounds(a_lo, b_lo, d_hi)[0]
    hi = lens_bounds(a_hi, b_hi, d_lo)[1]
    return lo, hi


@njit(cache=True)
def lens_region_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """region code of the box: 0 area identically 0, 1 proper lens, 2 a-disc inside b-disc, 3 b-disc inside
    a-disc, -1 not certified (see the module docstring)"""
    if d_lo < 0.0:
        d_lo = 0.0
    if d_hi < 0.0:
        d_hi = 0.0
    if a_hi <= 0.0 or b_hi <= 0.0:
        return REG_ZERO
    if d_lo >= up(a_hi + b_hi):
        return REG_ZERO
    if a_lo <= 0.0 or b_lo <= 0.0:
        return REG_MIXED
    if d_hi < dn(a_lo + b_lo) and d_lo > up(a_hi - b_lo) and d_lo > up(b_hi - a_lo):
        return REG_LENS
    if d_hi <= dn(b_lo - a_hi):
        return REG_A_IN_B
    if d_hi <= dn(a_lo - b_hi):
        return REG_B_IN_A
    return REG_MIXED


@njit(cache=True)
def _h_pt_lo(d, a, b):
    """lower bound of the half-chord h = sqrt(K)/(2d), K = (a+b-d)(d+a-b)(d-a+b)(a+b+d), at a point, d > 0"""
    f1 = dn(dn(a + b) - d)
    f2 = dn(dn(d + a) - b)
    f3 = dn(dn(d + b) - a)
    if f1 <= 0.0 or f2 <= 0.0 or f3 <= 0.0:
        return 0.0
    f4 = dn(dn(a + b) + d)
    K = dn(dn(dn(f1 * f2) * f3) * f4)
    if K <= 0.0:
        return 0.0
    h = dn(dn(math.sqrt(K)) / (2.0 * d))
    return h if h > 0.0 else 0.0


@njit(cache=True)
def _h_pt_hi(d, a, b):
    """upper bound of the half-chord at a point, d > 0 (0 when there is surely no proper lens at the point)"""
    f1 = up(up(a + b) - d)
    f2 = up(up(d + a) - b)
    f3 = up(up(d + b) - a)
    if f1 <= 0.0 or f2 <= 0.0 or f3 <= 0.0:
        return 0.0
    f4 = up(up(a + b) + d)
    K = up(up(up(f1 * f2) * f3) * f4)
    h = up(up(math.sqrt(K)) / (2.0 * d))
    m = a if a < b else b
    return h if h < m else m


@njit(cache=True)
def _S_signs(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """certified signs (+1, -1 or 0) over a box with d, a, b > 0 of
    S1 = d^2 + a^2 - b^2 (= 2 d p_a), S2 = d^2 + b^2 - a^2 (= 2 d p_b), S3 = a^2 + b^2 - d^2"""
    s1 = _sign_iv(dn(dn(d_lo * d_lo) + _sq_diff_lo(a_lo, b_hi)), up(up(d_hi * d_hi) + _sq_diff_hi(a_hi, b_lo)))
    s2 = _sign_iv(dn(dn(d_lo * d_lo) + _sq_diff_lo(b_lo, a_hi)), up(up(d_hi * d_hi) + _sq_diff_hi(b_hi, a_lo)))
    s3 = _sign_iv(dn(dn(a_lo * a_lo) + _sq_diff_lo(b_lo, d_hi)), up(up(a_hi * a_hi) + _sq_diff_hi(b_hi, d_lo)))
    return s1, s2, s3


@njit(cache=True)
def _pa_pt_lo(d, a, b):
    """lower bound of p_a = (d^2 + a^2 - b^2)/(2d) at a point, d > 0"""
    return dn(dn(dn(d * d) + _sq_diff_lo(a, b)) / (2.0 * d))


@njit(cache=True)
def _pa_pt_hi(d, a, b):
    return up(up(up(d * d) + _sq_diff_hi(a, b)) / (2.0 * d))


@njit(cache=True)
def _pa_box(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, s2):
    """enclosure of p_a = (d^2 + a^2 - b^2)/(2d) over a box with d, a, b > 0.  p_a increases in a, decreases in b
    and has d-derivative p_b/d, whose sign is s2; with s2 != 0 the corners give the range."""
    if s2 != 0:
        dm = d_lo if s2 > 0 else d_hi
        dM = d_hi if s2 > 0 else d_lo
        return _pa_pt_lo(dm, a_lo, b_hi), _pa_pt_hi(dM, a_hi, b_lo)
    # p_a = d/2 + (a^2 - b^2)/(2d)
    n_lo = _sq_diff_lo(a_lo, b_hi)
    n_hi = _sq_diff_hi(a_hi, b_lo)
    q_lo, q_hi = _div_pos_iv(n_lo, n_hi, 2.0 * d_lo, 2.0 * d_hi)
    return dn(0.5 * d_lo + q_lo), up(0.5 * d_hi + q_hi)


@njit(cache=True)
def _h_box_lens(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, s1, s2):
    """enclosure of the half-chord over a box of region 1 (proper lens everywhere).
    dh/da = a p_b/(d h), dh/db = b p_a/(d h), dh/dd = -p_a p_b/(d h): with s1, s2 != 0 the corners give the range."""
    if s1 != 0 and s2 != 0:
        am = a_lo if s2 > 0 else a_hi
        aM = a_hi if s2 > 0 else a_lo
        bm = b_lo if s1 > 0 else b_hi
        bM = b_hi if s1 > 0 else b_lo
        dm = d_hi if s1 * s2 > 0 else d_lo
        dM = d_lo if s1 * s2 > 0 else d_hi
        return _h_pt_lo(dm, am, bm), _h_pt_hi(dM, aM, bM)
    # interval forms: h = sqrt(K)/(2d), h^2 = a^2 - p_a^2 = b^2 - p_b^2, h <= min(a, b)
    f1l = dn(dn(a_lo + b_lo) - d_hi)
    f2l = dn(dn(d_lo + a_lo) - b_hi)
    f3l = dn(dn(d_lo + b_lo) - a_hi)
    f4l = dn(dn(a_lo + b_lo) + d_lo)
    h_lo = 0.0
    if f1l > 0.0 and f2l > 0.0 and f3l > 0.0:
        K = dn(dn(dn(f1l * f2l) * f3l) * f4l)
        if K > 0.0:
            h_lo = dn(dn(math.sqrt(K)) / (2.0 * d_hi))
    f1h = up(up(a_hi + b_hi) - d_lo)
    f2h = up(up(d_hi + a_hi) - b_lo)
    f3h = up(up(d_hi + b_hi) - a_lo)
    f4h = up(up(a_hi + b_hi) + d_hi)
    K = up(up(up(f1h * f2h) * f3h) * f4h)
    h_hi = up(up(math.sqrt(K)) / (2.0 * d_lo))
    if a_hi < h_hi:
        h_hi = a_hi
    if b_hi < h_hi:
        h_hi = b_hi
    pa_lo, pa_hi = _pa_box(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, s2)
    pb_lo, pb_hi = _pa_box(d_lo, d_hi, b_lo, b_hi, a_lo, a_hi, s1)
    for k in range(2):
        if k == 0:
            x_lo = a_lo; x_hi = a_hi; p_lo = pa_lo; p_hi = pa_hi
        else:
            x_lo = b_lo; x_hi = b_hi; p_lo = pb_lo; p_hi = pb_hi
        pmax2 = max(up(p_lo * p_lo), up(p_hi * p_hi))
        if p_lo <= 0.0 <= p_hi:
            pmin2 = 0.0
        else:
            pmin2 = min(dn(p_lo * p_lo), dn(p_hi * p_hi))
        t = dn(dn(x_lo * x_lo) - pmax2)
        if t > 0.0:
            c = dn(math.sqrt(t))
            if c > h_lo:
                h_lo = c
        t = up(up(x_hi * x_hi) - pmin2)
        if t < 0.0:
            t = 0.0
        c = up(math.sqrt(t))
        if c < h_hi:
            h_hi = c
    if h_lo < 0.0:
        h_lo = 0.0
    if h_lo > h_hi:      # cannot happen for exact arithmetic; keep the wider of the two valid statements
        h_lo = 0.0
    return h_lo, h_hi


@njit(cache=True)
def half_chord_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """(hlo, hhi) enclosing the half-chord h of B(0, a) n B(z, b), |z| = d (h = 0 without a proper lens)"""
    if d_lo < 0.0:
        d_lo = 0.0
    if d_hi < 0.0:
        d_hi = 0.0
    reg = lens_region_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
    if reg == REG_ZERO or reg == REG_A_IN_B or reg == REG_B_IN_A:
        return 0.0, 0.0
    if reg == REG_LENS:
        s1, s2, s3 = _S_signs(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
        return _h_box_lens(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, s1, s2)
    # mixed box: h is 0 at points without a proper lens and at most min(a, b) and sqrt(K)/(2d) elsewhere
    ah = a_hi if a_hi > 0.0 else 0.0
    bh = b_hi if b_hi > 0.0 else 0.0
    h_hi = ah if ah < bh else bh
    if d_lo > 0.0:
        f1h = up(up(ah + bh) - d_lo)
        f2h = up(up(d_hi + ah) - b_lo)
        f3h = up(up(d_hi + bh) - a_lo)
        f4h = up(up(ah + bh) + d_hi)
        if f1h <= 0.0 or f2h <= 0.0 or f3h <= 0.0:
            return 0.0, 0.0
        K = up(up(up(f1h * f2h) * f3h) * f4h)
        c = up(up(math.sqrt(K)) / (2.0 * d_lo))
        if c < h_hi:
            h_hi = c
    return 0.0, h_hi


@njit(inline='always')
def _clamp_angle(alo, ahi):
    """map a coded half-angle enclosure to an enclosure of the angle in [0, pi] used by the area derivatives
    (empty arc -> 0, whole circle -> pi)"""
    lo = alo
    if lo < 0.0:
        lo = 0.0
    if lo > PI_LO:
        lo = PI_LO
    hi = ahi
    if hi < 0.0:
        hi = 0.0
    if hi > PI_HI:
        hi = PI_HI
    return lo, hi


@njit(cache=True)
def _z_range_proper(rho_lo, rho_hi, r_lo, r_hi, R_lo, R_hi):
    """(zlo, zhi) enclosing z = tan(H/2) over a box with rho_lo, r_lo > 0 on which every arc is proper (used for
    the three angles of the triangle with sides a, b, d on a proper-lens box).  The candidate points are those of
    half_angle_iv.  zlo = 0 when rounding cannot exclude an empty arc, zhi = inf when it cannot exclude the circle."""
    pos_whole = dn(rho_lo + r_lo) <= R_hi
    pos_empty = (R_lo < 0.0) or (up(rho_hi - r_lo) > R_lo) or (up(r_hi - rho_lo) > R_lo)
    if pos_empty:
        zlo = 0.0
    else:
        zlo = min(min(_zc_lo(rho_lo, r_lo, R_lo), _zc_lo(rho_lo, r_hi, R_lo)),
                  min(_zc_lo(rho_hi, r_lo, R_lo), _zc_lo(rho_hi, r_hi, R_lo)))
        if zlo == INF:
            zlo = 0.0
    if pos_whole:
        zhi = INF
    else:
        R = R_hi
        zhi = max(max(_zc_hi(rho_lo, r_lo, R), _zc_hi(rho_lo, r_hi, R)),
                  max(_zc_hi(rho_hi, r_lo, R), _zc_hi(rho_hi, r_hi, R)))
        if not _edge_monotone(rho_lo, r_lo, r_hi, R):
            zhi = max(zhi, _zcrit_hi(rho_lo, R))
        if not _edge_monotone(rho_hi, r_lo, r_hi, R):
            zhi = max(zhi, _zcrit_hi(rho_hi, R))
        if not _edge_monotone(r_lo, rho_lo, rho_hi, R):
            zhi = max(zhi, _zcrit_hi(r_lo, R))
        if not _edge_monotone(r_hi, rho_lo, rho_hi, R):
            zhi = max(zhi, _zcrit_hi(r_hi, R))
        if zhi >= ZCAP:
            zhi = INF
    return zlo, zhi


@njit(inline='always')
def _angle_from_z(zlo, zhi):
    """enclosure of 2 atan(z) for z in [zlo, zhi], 0 <= zlo"""
    zl = zlo if zlo < ZCAP else ZCAP
    lo = 2.0 * atan_lo(zl)
    if lo > PI_LO:
        lo = PI_LO
    if lo < 0.0:
        lo = 0.0
    if zhi >= ZCAP:
        hi = PI_HI
    else:
        hi = 2.0 * atan_hi(zhi)
        if hi > PI_HI:
            hi = PI_HI
    return lo, hi


@njit(inline='always')
def _cos_from_z(zlo, zhi):
    """enclosure of cos(2 atan z) = 2/(1 + z^2) - 1, decreasing in z >= 0"""
    if zhi == INF:
        lo = -1.0
    else:
        lo = dn(dn(2.0 / up(1.0 + up(zhi * zhi))) - 1.0)
    hi = up(up(2.0 / dn(1.0 + dn(zlo * zlo))) - 1.0)
    if lo < -1.0:
        lo = -1.0
    if hi > 1.0:
        hi = 1.0
    return lo, hi


@njit(cache=True)
def _lens_angles(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """on a proper-lens box (region 1): ranges of z = tan(angle/2) for the angles alpha (at 0), beta (at z) and gamma
    (at an intersection point) of the triangle with sides a, b, d, where cos alpha = (a^2 + d^2 - b^2)/(2 a d),
    cos beta = (b^2 + d^2 - a^2)/(2 b d), cos gamma = (a^2 + b^2 - d^2)/(2 a b)"""
    za_lo, za_hi = _z_range_proper(a_lo, a_hi, d_lo, d_hi, b_lo, b_hi)
    zb_lo, zb_hi = _z_range_proper(b_lo, b_hi, d_lo, d_hi, a_lo, a_hi)
    zg_lo, zg_hi = _z_range_proper(a_lo, a_hi, b_lo, b_hi, d_lo, d_hi)
    return za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi


@njit(cache=True)
def _hess_from_angles(za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi):
    """second derivatives of the lens area from the triangle angles (README_A2a.md, Hessian in angle form):
    A_dd = 2 cos(alpha) cos(beta)/sin(gamma), A_da = -2 cos(beta)/sin(gamma), A_db = -2 cos(alpha)/sin(gamma),
    A_aa = 2 alpha - 2 cot(gamma), A_ab = 2/sin(gamma), A_bb = 2 beta - 2 cot(gamma).
    Returns (ok, 12 bounds); ok = 0 if gamma is not bounded away from 0 and pi."""
    if not (zg_lo > 0.0) or zg_hi == INF:
        return 0, -INF, INF, -INF, INF, -INF, INF, -INF, INF, -INF, INF, -INF, INF
    al_lo, al_hi = _angle_from_z(za_lo, za_hi)
    be_lo, be_hi = _angle_from_z(zb_lo, zb_hi)
    ca_lo, ca_hi = _cos_from_z(za_lo, za_hi)
    cb_lo, cb_hi = _cos_from_z(zb_lo, zb_hi)
    # 1/sin(gamma) = (z + 1/z)/2, decreasing on (0, 1], increasing on [1, inf)
    f1 = 0.5 * up(zg_lo + up(1.0 / zg_lo))
    f2 = 0.5 * up(zg_hi + up(1.0 / zg_hi))
    is_hi = f1 if f1 > f2 else f2
    if zg_lo <= 1.0 <= zg_hi:
        is_lo = 1.0
    else:
        g1 = 0.5 * dn(zg_lo + dn(1.0 / zg_lo))
        g2 = 0.5 * dn(zg_hi + dn(1.0 / zg_hi))
        is_lo = g1 if g1 < g2 else g2
        if is_lo < 1.0:
            is_lo = 1.0
    # cot(gamma) = (1/z - z)/2, decreasing in z
    ct_lo = 0.5 * dn(dn(1.0 / zg_hi) - zg_hi)
    ct_hi = 0.5 * up(up(1.0 / zg_lo) - zg_lo)
    Hab_lo = 2.0 * is_lo
    Hab_hi = 2.0 * is_hi
    q_lo, q_hi = _mul_iv(cb_lo, cb_hi, is_lo, is_hi)
    Hda_lo = -2.0 * q_hi
    Hda_hi = -2.0 * q_lo
    q_lo, q_hi = _mul_iv(ca_lo, ca_hi, is_lo, is_hi)
    Hdb_lo = -2.0 * q_hi
    Hdb_hi = -2.0 * q_lo
    c_lo, c_hi = _mul_iv(ca_lo, ca_hi, cb_lo, cb_hi)
    q_lo, q_hi = _mul_iv(c_lo, c_hi, is_lo, is_hi)
    Hdd_lo = 2.0 * q_lo
    Hdd_hi = 2.0 * q_hi
    Haa_lo = dn(2.0 * al_lo - 2.0 * ct_hi)
    Haa_hi = up(2.0 * al_hi - 2.0 * ct_lo)
    Hbb_lo = dn(2.0 * be_lo - 2.0 * ct_hi)
    Hbb_hi = up(2.0 * be_hi - 2.0 * ct_lo)
    return 1, Hdd_lo, Hdd_hi, Hda_lo, Hda_hi, Hdb_lo, Hdb_hi, Haa_lo, Haa_hi, Hab_lo, Hab_hi, Hbb_lo, Hbb_hi


@njit(cache=True)
def _deriv_corner(d, a, b, lower):
    """bound of 2 a alpha at the point (d, a, b) of a proper lens, alpha = half-angle of |x| = a inside B(z, b):
    lower bound if lower is True, else upper bound"""
    if lower:
        z = _zc_lo(a, d, b)
        if z == INF:
            return dn(TWO_PI_LO * a)
        zl = z if z < ZCAP else ZCAP
        return 2.0 * dn(a * (2.0 * atan_lo(zl)))
    z = _zc_hi(a, d, b)
    if z >= ZCAP:
        return up(TWO_PI_HI * a)
    al = 2.0 * atan_hi(z)
    if al > PI_HI:
        al = PI_HI
    return 2.0 * up(a * al)


@njit(cache=True)
def lens_grad_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """(Ad_lo, Ad_hi, Aa_lo, Aa_hi, Ab_lo, Ab_hi) enclosing dA/dd = -2h, dA/da = 2 a alpha, dA/db = 2 b beta over the
    box, where alpha (beta) is the half-angle of the arc of the circle |x| = a (|x - z| = b) inside the other disc
    (0 if that arc is empty, pi if it is the whole circle).  On proper-lens boxes where the signs of the second
    derivatives are certified, dA/da and dA/db are monotone in each variable and their ranges come from corners."""
    if d_lo < 0.0:
        d_lo = 0.0
    if d_hi < 0.0:
        d_hi = 0.0
    reg = lens_region_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
    if reg == REG_ZERO:
        return 0.0, 0.0, 0.0, 0.0, 0.0, 0.0
    if reg == REG_A_IN_B:
        return 0.0, 0.0, dn(TWO_PI_LO * a_lo), up(TWO_PI_HI * a_hi), 0.0, 0.0
    if reg == REG_B_IN_A:
        return 0.0, 0.0, 0.0, 0.0, dn(TWO_PI_LO * b_lo), up(TWO_PI_HI * b_hi)
    ap_lo = a_lo if a_lo > 0.0 else 0.0
    ap_hi = a_hi if a_hi > 0.0 else 0.0
    bp_lo = b_lo if b_lo > 0.0 else 0.0
    bp_hi = b_hi if b_hi > 0.0 else 0.0
    t_lo, t_hi = half_angle_iv(ap_lo, ap_hi, d_lo, d_hi, b_lo, b_hi)
    al_lo, al_hi = _clamp_angle(t_lo, t_hi)
    t_lo, t_hi = half_angle_iv(bp_lo, bp_hi, d_lo, d_hi, a_lo, a_hi)
    be_lo, be_hi = _clamp_angle(t_lo, t_hi)
    Aa_lo = 2.0 * dn(ap_lo * al_lo)
    Aa_hi = 2.0 * up(ap_hi * al_hi)
    Ab_lo = 2.0 * dn(bp_lo * be_lo)
    Ab_hi = 2.0 * up(bp_hi * be_hi)
    if Aa_lo < 0.0:
        Aa_lo = 0.0
    if Ab_lo < 0.0:
        Ab_lo = 0.0
    h_lo, h_hi = half_chord_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
    if reg == REG_LENS:
        za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi = _lens_angles(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
        r = _hess_from_angles(za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi)
        if r[0] == 1:
            # dA/da: increasing in b (A_ab > 0); d-direction from the sign of A_da = -2 cos(beta)/sin(gamma);
            # a-direction from the sign of A_aa
            sda = _sign_iv(r[3], r[4])
            saa = _sign_iv(r[7], r[8])
            if sda != 0 and saa != 0:
                am = a_lo if saa > 0 else a_hi
                aM = a_hi if saa > 0 else a_lo
                dm = d_hi if sda < 0 else d_lo
                dM = d_lo if sda < 0 else d_hi
                v = _deriv_corner(dm, am, b_lo, True)
                if v > Aa_lo:
                    Aa_lo = v
                v = _deriv_corner(dM, aM, b_hi, False)
                if v < Aa_hi:
                    Aa_hi = v
            # dA/db: increasing in a; d-direction from A_db = -2 cos(alpha)/sin(gamma); b-direction from A_bb
            sdb = _sign_iv(r[5], r[6])
            sbb = _sign_iv(r[11], r[12])
            if sdb != 0 and sbb != 0:
                bm = b_lo if sbb > 0 else b_hi
                bM = b_hi if sbb > 0 else b_lo
                dm = d_hi if sdb < 0 else d_lo
                dM = d_lo if sdb < 0 else d_hi
                v = _deriv_corner(dm, bm, a_lo, True)
                if v > Ab_lo:
                    Ab_lo = v
                v = _deriv_corner(dM, bM, a_hi, False)
                if v < Ab_hi:
                    Ab_hi = v
    return -2.0 * h_hi, -2.0 * h_lo, Aa_lo, Aa_hi, Ab_lo, Ab_hi


@njit(cache=True)
def _Aaa_leaf(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi, cur_lo, cur_hi):
    """narrow the enclosure [cur_lo, cur_hi] of A_aa = 2 alpha - 2 cot(gamma) over a proper-lens box: if the signs of
      dA_aa/da = -2 cot(gamma)/a - 2 cos(alpha) q,  dA_aa/db = 2/(a sin gamma) - 2 cos(beta) q,
      dA_aa/dd = -2 cot(beta)/d + 2 q,  q = d/(a b sin^3 gamma)
    are certified on the box, A_aa is monotone in each variable and two corners give its range; otherwise a centred
    mean-value form is used.  Returns (lo, hi, corner) with corner = 1 if the corner rule was used.
    A_bb is the same function with a and b (alpha and beta) exchanged."""
    if not (zb_lo > 0.0) or zb_hi == INF or not (zg_lo > 0.0) or zg_hi == INF:
        return cur_lo, cur_hi, 0
    ca_lo, ca_hi = _cos_from_z(za_lo, za_hi)
    cb_lo, cb_hi = _cos_from_z(zb_lo, zb_hi)
    f1 = 0.5 * up(zg_lo + up(1.0 / zg_lo))
    f2 = 0.5 * up(zg_hi + up(1.0 / zg_hi))
    is_hi = f1 if f1 > f2 else f2
    if zg_lo <= 1.0 <= zg_hi:
        is_lo = 1.0
    else:
        g1 = 0.5 * dn(zg_lo + dn(1.0 / zg_lo))
        g2 = 0.5 * dn(zg_hi + dn(1.0 / zg_hi))
        is_lo = g1 if g1 < g2 else g2
        if is_lo < 1.0:
            is_lo = 1.0
    ct_lo = 0.5 * dn(dn(1.0 / zg_hi) - zg_hi)
    ct_hi = 0.5 * up(up(1.0 / zg_lo) - zg_lo)
    cb2_lo = 0.5 * dn(dn(1.0 / zb_hi) - zb_hi)        # cot(beta)
    cb2_hi = 0.5 * up(up(1.0 / zb_lo) - zb_lo)
    is3_lo = dn(dn(is_lo * is_lo) * is_lo)
    is3_hi = up(up(is_hi * is_hi) * is_hi)
    q_lo = dn(dn(d_lo * is3_lo) / up(a_hi * b_hi))
    q_hi = up(up(d_hi * is3_hi) / dn(a_lo * b_lo))
    t1_lo, t1_hi = _div_pos_iv(ct_lo, ct_hi, a_lo, a_hi)
    t2_lo, t2_hi = _mul_iv(ca_lo, ca_hi, q_lo, q_hi)
    Ta_lo = -2.0 * up(t1_hi + t2_hi)
    Ta_hi = -2.0 * dn(t1_lo + t2_lo)
    u2_lo, u2_hi = _mul_iv(cb_lo, cb_hi, q_lo, q_hi)
    Tb_lo = 2.0 * dn(dn(is_lo / a_hi) - u2_hi)
    Tb_hi = 2.0 * up(up(is_hi / a_lo) - u2_lo)
    v1_lo, v1_hi = _div_pos_iv(cb2_lo, cb2_hi, d_lo, d_hi)
    Td_lo = 2.0 * dn(q_lo - v1_hi)
    Td_hi = 2.0 * up(q_hi - v1_lo)
    sa = _sign_iv(Ta_lo, Ta_hi)
    sb = _sign_iv(Tb_lo, Tb_hi)
    sd = _sign_iv(Td_lo, Td_hi)
    if sa == 0 or sb == 0 or sd == 0:
        # centred mean-value form: A_aa(x) = A_aa(c) + sum_i dA_aa/dx_i(xi) (x_i - c_i), c a point of the box
        ac = 0.5 * (a_lo + a_hi)
        bc = 0.5 * (b_lo + b_hi)
        dc = 0.5 * (d_lo + d_hi)
        if not (a_lo <= ac <= a_hi and b_lo <= bc <= b_hi and d_lo <= dc <= d_hi):
            return cur_lo, cur_hi, 0
        z1 = _zc_lo(ac, dc, bc)
        g1 = _zc_lo(ac, bc, dc)
        z2 = _zc_hi(ac, dc, bc)
        g2 = _zc_hi(ac, bc, dc)
        if z1 == INF or not (g1 > 0.0) or g1 == INF or z2 >= ZCAP or not (g2 > 0.0) or g2 >= ZCAP:
            return cur_lo, cur_hi, 0
        zl = z1 if z1 < ZCAP else ZCAP
        c_lo = dn(2.0 * (2.0 * atan_lo(zl)) - 2.0 * (0.5 * up(up(1.0 / g1) - g1)))
        al2 = 2.0 * atan_hi(z2)
        if al2 > PI_HI:
            al2 = PI_HI
        c_hi = up(2.0 * al2 - 2.0 * (0.5 * dn(dn(1.0 / g2) - g2)))
        m1, M1 = _mul_iv(Ta_lo, Ta_hi, dn(a_lo - ac), up(a_hi - ac))
        m2, M2 = _mul_iv(Tb_lo, Tb_hi, dn(b_lo - bc), up(b_hi - bc))
        m3, M3 = _mul_iv(Td_lo, Td_hi, dn(d_lo - dc), up(d_hi - dc))
        lo = dn(dn(dn(c_lo + m1) + m2) + m3)
        hi = up(up(up(c_hi + M1) + M2) + M3)
        if lo < cur_lo:
            lo = cur_lo
        if hi > cur_hi:
            hi = cur_hi
        return lo, hi, 0
    am = a_lo if sa > 0 else a_hi
    aM = a_hi if sa > 0 else a_lo
    bm = b_lo if sb > 0 else b_hi
    bM = b_hi if sb > 0 else b_lo
    dm = d_lo if sd > 0 else d_hi
    dM = d_hi if sd > 0 else d_lo
    lo = cur_lo
    hi = cur_hi
    # lower bound at the minimizing corner: alpha from below, cot(gamma) from above
    z = _zc_lo(am, dm, bm)
    zg = _zc_lo(am, bm, dm)
    if z != INF and zg > 0.0 and zg != INF:
        zl = z if z < ZCAP else ZCAP
        al = 2.0 * atan_lo(zl)
        cth = 0.5 * up(up(1.0 / zg) - zg)
        v = dn(2.0 * al - 2.0 * cth)
        if v > lo:
            lo = v
    # upper bound at the maximizing corner: alpha from above, cot(gamma) from below
    z = _zc_hi(aM, dM, bM)
    zg = _zc_hi(aM, bM, dM)
    if z < ZCAP and zg < ZCAP and zg > 0.0:
        al = 2.0 * atan_hi(z)
        if al > PI_HI:
            al = PI_HI
        ctl = 0.5 * dn(dn(1.0 / zg) - zg)
        v = up(2.0 * al - 2.0 * ctl)
        if v < hi:
            hi = v
    return lo, hi, 1


@njit(cache=True)
def _Aaa_refine(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi, cur_lo, cur_hi):
    """enclosure of A_aa over a proper-lens box: the corner rule or the mean-value form of _Aaa_leaf on the box; when
    the corner rule does not apply, also the hull of _Aaa_leaf over the 8 half-boxes (each with its own angle
    ranges), intersected with the whole-box result.  A_bb: call with a and b (alpha and beta) exchanged."""
    lo, hi, corner = _Aaa_leaf(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi,
                               cur_lo, cur_hi)
    if corner == 1:
        return lo, hi
    dm = 0.5 * (d_lo + d_hi)
    am = 0.5 * (a_lo + a_hi)
    bm = 0.5 * (b_lo + b_hi)
    if not (d_lo <= dm <= d_hi and a_lo <= am <= a_hi and b_lo <= bm <= b_hi):
        return lo, hi
    L = INF
    U = -INF
    for k in range(8):
        if k & 1:
            sd_lo = dm; sd_hi = d_hi
        else:
            sd_lo = d_lo; sd_hi = dm
        if k & 2:
            sa_lo = am; sa_hi = a_hi
        else:
            sa_lo = a_lo; sa_hi = am
        if k & 4:
            sb_lo = bm; sb_hi = b_hi
        else:
            sb_lo = b_lo; sb_hi = bm
        qa_lo, qa_hi, qb_lo, qb_hi, qg_lo, qg_hi = _lens_angles(sd_lo, sd_hi, sa_lo, sa_hi, sb_lo, sb_hi)
        l2, h2, c2 = _Aaa_leaf(sd_lo, sd_hi, sa_lo, sa_hi, sb_lo, sb_hi, qa_lo, qa_hi, qb_lo, qb_hi, qg_lo, qg_hi,
                               -INF, INF)
        if l2 == -INF or h2 == INF:
            return lo, hi
        if l2 < L:
            L = l2
        if h2 > U:
            U = h2
    if L > lo:
        lo = L
    if U < hi:
        hi = U
    return lo, hi


@njit(inline='always')
def _sin_from_z(zlo, zhi):
    """enclosure of sin(2 atan z) = 2z/(1 + z^2) for z in [zlo, zhi], 0 <= zlo; increasing for z <= 1, decreasing
    for z >= 1, maximum 1 at z = 1"""
    if zhi == INF:
        s_lo_hi = 0.0
    else:
        s_lo_hi = dn(dn(2.0 * zhi) / up(1.0 + up(zhi * zhi)))
    s_lo_lo = dn(dn(2.0 * zlo) / up(1.0 + up(zlo * zlo)))
    if zhi <= 1.0:
        lo = s_lo_lo
        hi = up(up(2.0 * zhi) / dn(1.0 + dn(zhi * zhi)))
    elif zlo >= 1.0:
        lo = s_lo_hi
        hi = up(up(2.0 * zlo) / dn(1.0 + dn(zlo * zlo)))
    else:
        lo = s_lo_lo if s_lo_lo < s_lo_hi else s_lo_hi
        hi = 1.0
    if lo < 0.0:
        lo = 0.0
    if hi > 1.0:
        hi = 1.0
    return lo, hi


@njit(inline='always')
def _csc_from_z(zlo, zhi):
    """enclosure of 1/sin(2 atan z) = (z + 1/z)/2 for z in [zlo, zhi], 0 < zlo <= zhi < inf"""
    f1 = 0.5 * up(zlo + up(1.0 / zlo))
    f2 = 0.5 * up(zhi + up(1.0 / zhi))
    hi = f1 if f1 > f2 else f2
    if zlo <= 1.0 <= zhi:
        lo = 1.0
    else:
        g1 = 0.5 * dn(zlo + dn(1.0 / zlo))
        g2 = 0.5 * dn(zhi + dn(1.0 / zhi))
        lo = g1 if g1 < g2 else g2
        if lo < 1.0:
            lo = 1.0
    return lo, hi


@njit(inline='always')
def _cot_from_z(zlo, zhi):
    """enclosure of cot(2 atan z) = (1/z - z)/2, decreasing in z, for 0 < zlo <= zhi < inf"""
    return 0.5 * dn(dn(1.0 / zhi) - zhi), 0.5 * up(up(1.0 / zlo) - zlo)


@njit(inline='always')
def _sqr_iv(lo, hi):
    if lo >= 0.0:
        return dn(lo * lo), up(hi * hi)
    if hi <= 0.0:
        return dn(hi * hi), up(lo * lo)
    m = -lo if -lo > hi else hi
    return 0.0, up(m * m)


@njit(cache=True)
def _Add_point(d, a, b):
    """enclosure of A_dd = 2 cos(alpha) cos(beta)/sin(gamma) at one point of a proper lens; (-inf, inf) when the
    angle gamma at the point cannot be bounded away from 0 and pi"""
    za_lo = _zc_lo(a, d, b)
    za_hi = _zc_hi(a, d, b)
    zb_lo = _zc_lo(b, d, a)
    zb_hi = _zc_hi(b, d, a)
    zg_lo = _zc_lo(a, b, d)
    zg_hi = _zc_hi(a, b, d)
    if not (zg_lo > 0.0) or zg_lo == INF or zg_hi >= ZCAP or za_lo == INF or zb_lo == INF:
        return -INF, INF
    if za_hi >= ZCAP:
        za_hi = INF
    if zb_hi >= ZCAP:
        zb_hi = INF
    ca_lo, ca_hi = _cos_from_z(za_lo, za_hi)
    cb_lo, cb_hi = _cos_from_z(zb_lo, zb_hi)
    cs_lo, cs_hi = _csc_from_z(zg_lo, zg_hi)
    c_lo, c_hi = _mul_iv(ca_lo, ca_hi, cb_lo, cb_hi)
    q_lo, q_hi = _mul_iv(c_lo, c_hi, cs_lo, cs_hi)
    return 2.0 * q_lo, 2.0 * q_hi


@njit(cache=True)
def _Add_refine(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi, cur_lo, cur_hi):
    """narrow the enclosure [cur_lo, cur_hi] of A_dd = 2 cos(alpha) cos(beta)/sin(gamma) over a proper-lens box with
    the partial derivatives (README_A2a.md, Section 4), with s = 1/sin(gamma), c = cot(gamma):
      dA_dd/dd = 2 s [(sin a cos b cot b + cos a sin b cot a)/d - d cos a cos b c s/(a b)]
      dA_dd/da = 2 s [sin a cos b c/a - cos a sin b s/b + d cos^2 a cos b c s/(a b)]
      dA_dd/db = 2 s [-sin a cos b s/a + cos a sin b c/b + d cos a cos^2 b c s/(a b)]
    (a, b in the trigonometric functions stand for alpha, beta).  Certified signs: two corners give the range;
    otherwise a centred mean-value form is intersected with [cur_lo, cur_hi]."""
    if not (za_lo > 0.0) or za_hi == INF or not (zb_lo > 0.0) or zb_hi == INF or not (zg_lo > 0.0) \
            or zg_hi == INF:
        return cur_lo, cur_hi
    sa_lo, sa_hi = _sin_from_z(za_lo, za_hi)
    ca_lo, ca_hi = _cos_from_z(za_lo, za_hi)
    ka_lo, ka_hi = _cot_from_z(za_lo, za_hi)
    sb_lo, sb_hi = _sin_from_z(zb_lo, zb_hi)
    cb_lo, cb_hi = _cos_from_z(zb_lo, zb_hi)
    kb_lo, kb_hi = _cot_from_z(zb_lo, zb_hi)
    s_lo, s_hi = _csc_from_z(zg_lo, zg_hi)
    c_lo, c_hi = _cot_from_z(zg_lo, zg_hi)
    ab_lo = dn(a_lo * b_lo)
    ab_hi = up(a_hi * b_hi)
    # w = d c s / (a b)
    w_lo, w_hi = _mul_iv(c_lo, c_hi, s_lo, s_hi)
    w_lo, w_hi = _mul_iv(w_lo, w_hi, d_lo, d_hi)
    w_lo, w_hi = _div_pos_iv(w_lo, w_hi, ab_lo, ab_hi)
    sacb_lo, sacb_hi = _mul_iv(sa_lo, sa_hi, cb_lo, cb_hi)
    casb_lo, casb_hi = _mul_iv(ca_lo, ca_hi, sb_lo, sb_hi)
    cacb_lo, cacb_hi = _mul_iv(ca_lo, ca_hi, cb_lo, cb_hi)
    # T_d
    x1_lo, x1_hi = _mul_iv(sacb_lo, sacb_hi, kb_lo, kb_hi)
    x2_lo, x2_hi = _mul_iv(casb_lo, casb_hi, ka_lo, ka_hi)
    x_lo, x_hi = _div_pos_iv(dn(x1_lo + x2_lo), up(x1_hi + x2_hi), d_lo, d_hi)
    y_lo, y_hi = _mul_iv(cacb_lo, cacb_hi, w_lo, w_hi)
    Td_lo, Td_hi = _mul_iv(s_lo, s_hi, dn(x_lo - y_hi), up(x_hi - y_lo))
    Td_lo = 2.0 * Td_lo
    Td_hi = 2.0 * Td_hi
    # T_a
    ca2_lo, ca2_hi = _sqr_iv(ca_lo, ca_hi)
    t1_lo, t1_hi = _mul_iv(sacb_lo, sacb_hi, c_lo, c_hi)
    t1_lo, t1_hi = _div_pos_iv(t1_lo, t1_hi, a_lo, a_hi)
    t2_lo, t2_hi = _mul_iv(casb_lo, casb_hi, s_lo, s_hi)
    t2_lo, t2_hi = _div_pos_iv(t2_lo, t2_hi, b_lo, b_hi)
    t3_lo, t3_hi = _mul_iv(ca2_lo, ca2_hi, cb_lo, cb_hi)
    t3_lo, t3_hi = _mul_iv(t3_lo, t3_hi, w_lo, w_hi)
    Ta_lo, Ta_hi = _mul_iv(s_lo, s_hi, dn(dn(t1_lo - t2_hi) + t3_lo), up(up(t1_hi - t2_lo) + t3_hi))
    Ta_lo = 2.0 * Ta_lo
    Ta_hi = 2.0 * Ta_hi
    # T_b
    cb2_lo, cb2_hi = _sqr_iv(cb_lo, cb_hi)
    u1_lo, u1_hi = _mul_iv(sacb_lo, sacb_hi, s_lo, s_hi)
    u1_lo, u1_hi = _div_pos_iv(u1_lo, u1_hi, a_lo, a_hi)
    u2_lo, u2_hi = _mul_iv(casb_lo, casb_hi, c_lo, c_hi)
    u2_lo, u2_hi = _div_pos_iv(u2_lo, u2_hi, b_lo, b_hi)
    u3_lo, u3_hi = _mul_iv(ca_lo, ca_hi, cb2_lo, cb2_hi)
    u3_lo, u3_hi = _mul_iv(u3_lo, u3_hi, w_lo, w_hi)
    Tb_lo, Tb_hi = _mul_iv(s_lo, s_hi, dn(dn(u2_lo - u1_hi) + u3_lo), up(up(u2_hi - u1_lo) + u3_hi))
    Tb_lo = 2.0 * Tb_lo
    Tb_hi = 2.0 * Tb_hi
    sd = _sign_iv(Td_lo, Td_hi)
    sa = _sign_iv(Ta_lo, Ta_hi)
    sb = _sign_iv(Tb_lo, Tb_hi)
    lo = cur_lo
    hi = cur_hi
    if sd != 0 and sa != 0 and sb != 0:
        dm = d_lo if sd > 0 else d_hi
        dM = d_hi if sd > 0 else d_lo
        am = a_lo if sa > 0 else a_hi
        aM = a_hi if sa > 0 else a_lo
        bm = b_lo if sb > 0 else b_hi
        bM = b_hi if sb > 0 else b_lo
        v = _Add_point(dm, am, bm)[0]
        if v > lo:
            lo = v
        v = _Add_point(dM, aM, bM)[1]
        if v < hi:
            hi = v
        return lo, hi
    ac = 0.5 * (a_lo + a_hi)
    bc = 0.5 * (b_lo + b_hi)
    dc = 0.5 * (d_lo + d_hi)
    if not (a_lo <= ac <= a_hi and b_lo <= bc <= b_hi and d_lo <= dc <= d_hi):
        return cur_lo, cur_hi
    c0_lo, c0_hi = _Add_point(dc, ac, bc)
    if c0_lo == -INF or c0_hi == INF:
        return cur_lo, cur_hi
    m1, M1 = _mul_iv(Td_lo, Td_hi, dn(d_lo - dc), up(d_hi - dc))
    m2, M2 = _mul_iv(Ta_lo, Ta_hi, dn(a_lo - ac), up(a_hi - ac))
    m3, M3 = _mul_iv(Tb_lo, Tb_hi, dn(b_lo - bc), up(b_hi - bc))
    v = dn(dn(dn(c0_lo + m1) + m2) + m3)
    if v > lo:
        lo = v
    v = up(up(up(c0_hi + M1) + M2) + M3)
    if v < hi:
        hi = v
    return lo, hi


@njit(cache=True)
def lens_hess_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi):
    """(nonsmooth, Hdd_lo, Hdd_hi, Hda_lo, Hda_hi, Hdb_lo, Hdb_hi, Haa_lo, Haa_hi, Hab_lo, Hab_hi, Hbb_lo, Hbb_hi):
    second partial derivatives of the lens area in (d, a, b) over the box.  On a proper-lens box they are functions
    of the angles alpha, beta, gamma of the triangle with sides a, b, d (see _hess_from_angles), whose ranges come
    from the candidate points of half_angle_iv.  nonsmooth = 1 (all bounds infinite) when the box is not certified
    inside one region (lens_region_iv = -1), where the second derivatives are unbounded near tangency."""
    if d_lo < 0.0:
        d_lo = 0.0
    if d_hi < 0.0:
        d_hi = 0.0
    reg = lens_region_iv(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
    if reg == REG_ZERO:
        return 0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0
    if reg == REG_A_IN_B:
        return 0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, TWO_PI_LO, TWO_PI_HI, 0.0, 0.0, 0.0, 0.0
    if reg == REG_B_IN_A:
        return 0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, TWO_PI_LO, TWO_PI_HI
    if reg == REG_MIXED:
        return 1, -INF, INF, -INF, INF, -INF, INF, -INF, INF, -INF, INF, -INF, INF
    za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi = _lens_angles(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi)
    r = _hess_from_angles(za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi)
    if r[0] == 0:
        return 1, -INF, INF, -INF, INF, -INF, INF, -INF, INF, -INF, INF, -INF, INF
    Haa_lo, Haa_hi = _Aaa_refine(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi,
                                 r[7], r[8])
    Hbb_lo, Hbb_hi = _Aaa_refine(d_lo, d_hi, b_lo, b_hi, a_lo, a_hi, zb_lo, zb_hi, za_lo, za_hi, zg_lo, zg_hi,
                                 r[11], r[12])
    Hdd_lo, Hdd_hi = _Add_refine(d_lo, d_hi, a_lo, a_hi, b_lo, b_hi, za_lo, za_hi, zb_lo, zb_hi, zg_lo, zg_hi,
                                 r[1], r[2])
    return 0, Hdd_lo, Hdd_hi, r[3], r[4], r[5], r[6], Haa_lo, Haa_hi, r[9], r[10], Hbb_lo, Hbb_hi
