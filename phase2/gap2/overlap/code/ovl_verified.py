"""Verified table entries Corr-(Z; t) of the overlap correction (gap2/overlap/DESIGN_OVERLAP.md, Sections 4.1 to 4.8).

For a correction box Z = [r3lo, r3hi] x [slo, shi] x [phlo, phhi] (s = r3 - r2, phi the angle of p2) and a level t,
corr_box returns a double V with  0 <= V <= int_{r3 < |x| <= r3 + ucut, x not in R2 u R3} c_x(F) dx  for every
configuration F of Z (Proposition O8), where c_x is the per-point correction of Lemma O2.  Every operation whose
result may be inexact is rounded outward with up/dn of cert/verified.py (through vp_interval); exp, cos and sin come
from the audited primitives (expneg, cos_pt, sin_pt), never from a library function.  The audited modules are imported
read-only (vp_interval, vp_poisson, vp_main, vp_tables); nothing in them is changed.

Ingredients (design lemma in brackets):
- discs uniform over the box and the piece [O4]: wtent_min/max give min over r3 of W_{r3}(r3 + off) - |r3 - r3c| and
  max of W + |r3 - r3c| (affine minus/plus a tent, so the extremes sit at the two ends of [r3lo, r3hi]); every disc
  centre is a double point c0 with an upper bound err of its distance to the exact centre, and the radius is moved
  inward (inner discs) or outward (outer discs) by err [O4(a)];
- sure and possible radial intervals of a disc on the rays of an angular sector around the double point xc0 [O5]:
  b(psi) = (c - xc0).e(psi) is bounded over the sector from its values and derivative signs at the two sector ends
  (a sinusoid has at most one critical point in a sector of width < pi); the ray set {r >= 0 : r^2 - 2 b r + p <= 0},
  p = |c - xc0|^2 - R^2, is monotone in (b up, p down), so the sure set is taken at (b_min_lo, p_hi) and the possible
  set at (b_max_hi, p_lo), with inward/outward rounded roots;
- sectors: M sectors with double ends from -PI_HI to PI_HI; lower bounds use widths rounded down and subtract the
  double-covered sliver (PI_HI - PI_LO) g^2, upper bounds use widths rounded up;
- shared-atom lower bounds vs23, vs2, vs3 and p1-region bounds f_i-, f_i+ [O4, O5]; main areas a2, a3, U and
  pattern fractions pi_i over the box from vp_main.geom_box_jets (order 1, mean-value form; order 0 must not be used
  because its derivative rows are not filled) [O7];
- count states per sub-piece from verified distance ranges (convex quadratic in the two radii: maximum at a corner,
  minimum on an edge in closed form), and the R exclusion |x - p3| > ub/kappa, |x - p2| > (shi + ub)/kappa [O7];
- the Harris loss by the covariance expansion with factor minima (Corollary O3, D_cov), the coupling part c^cpl and
  the p1 mixing of Lemma O6 (c_state).
Pieces with any doubt get the value 0 (allowed because c_x >= 0, Lemma O2).
"""
import math

import ovl_env  # noqa: F401  (paths and numba cache; must precede the vp_* imports)
import numpy as np
from numba import njit, prange

from vp_interval import (up, dn, dnp, iv_add, iv_sub, iv_mul, iv_cos, cos_pt, sin_pt,  # noqa: E402
                         PI_LO, PI_HI)
from vp_poisson import pois_tab_iv, pois_pmf_iv, pois_cdf_iv, _vpart, NROW, KC, R_PLO  # noqa: E402
import vp_main as VM  # noqa: E402
import vp_tables as VT  # noqa: E402

KAPPA = VM.KAPPA
C = VM.C
INVK_LO = VM.INVK_LO
INVK_HI = VM.INVK_HI
TWO_PI_LO = 2.0 * PI_LO
TWO_PI_HI = 2.0 * PI_HI
WT = 6                      # largest w' kept in Corollary O3 (dropped terms are >= 0)
QCUT = 1e-13                # u loop stops when an upper bound of Q(0, A-) is below this (safe: later terms >= 0)
NSTMAX = 64                 # sub-pieces with more count states get 0
# disc rows of D (cx, cy, R): R < 0 marks an empty disc
D_B2IN = 0
D_B2OUT = 1
D_B3IN = 2
D_B3OUT = 3
D_OOUT = 4
D_P1IN = 5
D_P1OUT = 6
ND = 7
# info columns of corr_box
I_VAL = 0
I_NPIECE = 1        # pieces whose sweep was evaluated
I_NSUBKEPT = 2      # sub-pieces with R excluded and at most NSTMAX states
I_NSUBR = 3         # sub-pieces dropped by the R test
I_NSUBMULTI = 4     # kept sub-pieces with more than one state
I_FLAG = 5          # 0 ok, 1 invalid box (value 0)
I_NU = 6            # u steps evaluated
NI = 7


# ============================================================================================ sectors
def sector_table(m):
    """angles psi_0 = -PI_HI < ... < psi_m = PI_HI (doubles) and enclosures of cos and sin at them"""
    ang = np.array([-PI_HI + k * (TWO_PI_HI / m) for k in range(m + 1)])
    ang[0] = -PI_HI
    ang[m] = PI_HI
    for k in range(1, m + 1):
        if not ang[k] > ang[k - 1]:
            raise ValueError('sector angles not increasing')
    cs = np.empty((m + 1, 4))
    for k in range(m + 1):
        cs[k, 0], cs[k, 1] = cos_pt(ang[k])
        cs[k, 2], cs[k, 3] = sin_pt(ang[k])
    return ang, cs


# ============================================================================================ small helpers
@njit(inline='always')
def _mx(a, b):
    return a if a > b else b


@njit(inline='always')
def _mn(a, b):
    return a if a < b else b


@njit(cache=True)
def w_iv(t, r3, qlo, qhi):
    """W_{r3}(q) = (q - c - t)/kappa - r3 for q in [qlo, qhi] (r3 an exact double)"""
    a0, a1 = iv_sub(qlo, qhi, C, C)
    a0, a1 = iv_sub(a0, a1, t, t)
    a0, a1 = iv_mul(a0, a1, INVK_LO, INVK_HI)
    return iv_sub(a0, a1, r3, r3)


@njit(cache=True)
def wtent_min(t, r3lo, r3hi, r3c, off):
    """lower bound of min over r3 in [r3lo, r3hi] of W_{r3}(r3 + off) - |r3 - r3c| (concave in r3: an end)"""
    q0, q1 = iv_add(r3lo, r3lo, off, off)
    w0, _ = w_iv(t, r3lo, q0, q1)
    v1 = dn(w0 - up(r3c - r3lo))
    q0, q1 = iv_add(r3hi, r3hi, off, off)
    w0, _ = w_iv(t, r3hi, q0, q1)
    v2 = dn(w0 - up(r3hi - r3c))
    return _mn(v1, v2)


@njit(cache=True)
def wtent_max(t, r3lo, r3hi, r3c, off):
    """upper bound of max over r3 in [r3lo, r3hi] of W_{r3}(r3 + off) + |r3 - r3c| (convex: an end)"""
    q0, q1 = iv_add(r3lo, r3lo, off, off)
    _, w1 = w_iv(t, r3lo, q0, q1)
    v1 = up(w1 + up(r3c - r3lo))
    q0, q1 = iv_add(r3hi, r3hi, off, off)
    _, w1 = w_iv(t, r3hi, q0, q1)
    v2 = up(w1 + up(r3hi - r3c))
    return _mx(v1, v2)


@njit(cache=True)
def centre_pt(qlo, qhi, ang):
    """a double point (x0, y0) and err >= |q e(ang) - (x0, y0)| for every q in [qlo, qhi] (|ang| <= 4)"""
    cl, ch = cos_pt(ang)
    sl, sh = sin_pt(ang)
    xl, xh = iv_mul(qlo, qhi, cl, ch)
    yl, yh = iv_mul(qlo, qhi, sl, sh)
    x0 = 0.5 * (xl + xh)
    y0 = 0.5 * (yl + yh)
    ex = _mx(up(xh - x0), up(x0 - xl))
    ey = _mx(up(yh - y0), up(y0 - yl))
    e2 = up(up(ex * ex) + up(ey * ey))
    return x0, y0, up(math.sqrt(e2))


@njit(cache=True)
def box_discs(t, r3lo, r3hi, slo, shi, phlo, phhi, D):
    """the seven discs of Lemma O4(c) for the box, as double centres and inward/outward rounded radii (rows D_*);
    returns False if the box is not usable (r2 may reach 0)"""
    r2lo = dn(r3lo - shi)
    if not r2lo > 0.0:
        return False
    r2hi = up(r3hi - slo)
    r3c = 0.5 * (r3lo + r3hi)
    phc = 0.5 * (phlo + phhi)
    hph = _mx(up(phc - phlo), up(phhi - phc))
    # B2 inner: centre (r3 - shi) e(phi), radius W_{r3}(r3 - shi)
    q0, q1 = iv_sub(r3c, r3c, shi, shi)
    if q0 > 0.0:
        x0, y0, err = centre_pt(q0, q1, phc)
        R = dn(dn(wtent_min(t, r3lo, r3hi, r3c, -shi) - up(q1 * hph)) - err)
        D[D_B2IN, 0] = x0
        D[D_B2IN, 1] = y0
        D[D_B2IN, 2] = R if R > 0.0 else -1.0
    else:
        D[D_B2IN, 0] = 0.0
        D[D_B2IN, 1] = 0.0
        D[D_B2IN, 2] = -1.0
    # B2 outer: centre (r3 - slo) e(phi), radius W_{r3}(r3 - slo)
    q0, q1 = iv_sub(r3c, r3c, slo, slo)
    if q0 < 0.0:
        q0 = 0.0
    x0, y0, err = centre_pt(q0, q1, phc)
    R = up(up(wtent_max(t, r3lo, r3hi, r3c, -slo) + up(q1 * hph)) + err)
    D[D_B2OUT, 0] = x0
    D[D_B2OUT, 1] = y0
    D[D_B2OUT, 2] = R
    # B3: centre (r3, 0), radius W_{r3}(r3); the double point (r3c, 0) is exact
    R = wtent_min(t, r3lo, r3hi, r3c, 0.0)
    D[D_B3IN, 0] = r3c
    D[D_B3IN, 1] = 0.0
    D[D_B3IN, 2] = R if R > 0.0 else -1.0
    D[D_B3OUT, 0] = r3c
    D[D_B3OUT, 1] = 0.0
    D[D_B3OUT, 2] = wtent_max(t, r3lo, r3hi, r3c, 0.0)
    # O outer, p1 discs
    D[D_OOUT, 0] = 0.0
    D[D_OOUT, 1] = 0.0
    D[D_OOUT, 2] = r3hi
    D[D_P1IN, 0] = 0.0
    D[D_P1IN, 1] = 0.0
    D[D_P1IN, 2] = r2lo
    D[D_P1OUT, 0] = 0.0
    D[D_P1OUT, 1] = 0.0
    D[D_P1OUT, 2] = r2hi
    return True


@njit(cache=True)
def x_discs(t, r3lo, r3hi, ua, ub, tha, thb):
    """centre (x0, y0) of the sweep and the radii gs (Xs inside every X of the piece, rounded down) and ge (Xe
    containing every X, rounded up) of Lemma O4(c) for u in [ua, ub], th in [tha, thb]"""
    r3c = 0.5 * (r3lo + r3hi)
    thc = 0.5 * (tha + thb)
    hth = _mx(up(thc - tha), up(thb - thc))
    q0, q1 = iv_add(r3c, r3c, ua, ua)
    x0, y0, err = centre_pt(q0, q1, thc)
    arc = up(q1 * hth)
    gs = dn(dn(wtent_min(t, r3lo, r3hi, r3c, ua) - arc) - err)
    ge = up(up(up(wtent_max(t, r3lo, r3hi, r3c, ub) + up(ub - ua)) + arc) + err)
    return x0, y0, gs, ge


# ============================================================================================ ray intervals (Lemma O5)
@njit(cache=True)
def disc_rel(cx, cy, R, x0, y0):
    """(dx_lo, dx_hi, dy_lo, dy_hi, p_lo, p_hi, dnorm_hi) for c - xc0 and p = |c - xc0|^2 - R^2"""
    dxl, dxh = iv_sub(cx, cx, x0, x0)
    dyl, dyh = iv_sub(cy, cy, y0, y0)
    ax = _mx(abs(dxl), abs(dxh))
    ay = _mx(abs(dyl), abs(dyh))
    if dxl <= 0.0 and dxh >= 0.0:
        bx = 0.0
    else:
        bx = _mn(abs(dxl), abs(dxh))
    if dyl <= 0.0 and dyh >= 0.0:
        by = 0.0
    else:
        by = _mn(abs(dyl), abs(dyh))
    n2lo = dn(dn(bx * bx) + dn(by * by))
    if n2lo < 0.0:
        n2lo = 0.0
    n2hi = up(up(ax * ax) + up(ay * ay))
    r2lo = dnp(R * R)
    r2hi = up(R * R)
    plo = dn(n2lo - r2hi)
    phi = up(n2hi - r2lo)
    return dxl, dxh, dyl, dyh, plo, phi, up(math.sqrt(n2hi))


@njit(cache=True)
def b_ends(dxl, dxh, dyl, dyh, CS, BE):
    """BE[k] = enclosures of b(psi_k) = dx cos + dy sin (cols 0, 1) and b'(psi_k) = -dx sin + dy cos (cols 2, 3)"""
    for k in range(CS.shape[0]):
        a0, a1 = iv_mul(dxl, dxh, CS[k, 0], CS[k, 1])
        b0, b1 = iv_mul(dyl, dyh, CS[k, 2], CS[k, 3])
        BE[k, 0], BE[k, 1] = iv_add(a0, a1, b0, b1)
        a0, a1 = iv_mul(dyl, dyh, CS[k, 0], CS[k, 1])
        b0, b1 = iv_mul(dxl, dxh, CS[k, 2], CS[k, 3])
        BE[k, 2], BE[k, 3] = iv_sub(a0, a1, b0, b1)


@njit(cache=True)
def sure_iv(b, p):
    """inner enclosure of {r >= 0 : r^2 - 2 b r + p <= 0} at the doubles b (a lower bound of b) and p (an upper
    bound of p): (lo, hi), empty if lo > hi"""
    if p <= 0.0:
        q = dn(dnp(b * b) - p)
        if q < 0.0:
            q = 0.0
        rp = dn(b + dnp(math.sqrt(q)))
        if rp <= 0.0:
            return 1.0, 0.0
        return 0.0, rp
    if b <= 0.0:
        return 1.0, 0.0
    b2 = dnp(b * b)
    if b2 < p:
        return 1.0, 0.0
    q = dn(b2 - p)
    if q < 0.0:
        q = 0.0
    rp = dn(b + dnp(math.sqrt(q)))
    if rp <= 0.0:
        return 1.0, 0.0
    rm = up(p / rp)
    return rm, rp


@njit(cache=True)
def poss_iv(b, p):
    """outer enclosure of {r >= 0 : r^2 - 2 b r + p <= 0} at the doubles b (an upper bound) and p (a lower bound)"""
    if p <= 0.0:
        q = up(up(b * b) - p)
        rp = up(b + up(math.sqrt(q)))
        return 0.0, rp
    if b <= 0.0:
        return 1.0, 0.0
    q = up(up(b * b) - p)
    if q < 0.0:
        return 1.0, 0.0
    rp = up(b + up(math.sqrt(q)))
    rm = dnp(p / rp)
    return rm, rp


@njit(cache=True)
def sector_b(BE, k, dnh):
    """(b_min lower bound, b_max upper bound) of b over the sector [psi_k, psi_{k+1}]"""
    if BE[k, 2] >= 0.0 or BE[k + 1, 3] <= 0.0:
        bmin = _mn(BE[k, 0], BE[k + 1, 0])
    else:
        bmin = -dnh
    if BE[k, 3] <= 0.0 or BE[k + 1, 2] >= 0.0:
        bmax = _mx(BE[k, 1], BE[k + 1, 1])
    else:
        bmax = dnh
    return bmin, bmax


# ============================================================================================ radial measures
@njit(cache=True)
def _sort_iv(J, nj):
    for i in range(1, nj):
        a = J[i, 0]
        b = J[i, 1]
        j = i - 1
        while j >= 0 and J[j, 0] > a:
            J[j + 1, 0] = J[j, 0]
            J[j + 1, 1] = J[j, 1]
            j -= 1
        J[j + 1, 0] = a
        J[j + 1, 1] = b


@njit(cache=True)
def meas(lo, hi, J, nj, upper):
    """int r dr over [lo, hi] minus the union of the nj intervals J[k] (lo_k > hi_k: empty), rounded down
    (upper = False) or up; lo >= 0.  The remaining set is formed exactly from the double ends."""
    if not hi > lo:
        return 0.0
    m = 0
    for k in range(nj):
        a = J[k, 0]
        b = J[k, 1]
        if b >= a and b > lo and a < hi:
            J[m, 0] = a
            J[m, 1] = b
            m += 1
    _sort_iv(J, m)
    tot = 0.0
    cur = lo
    for k in range(m):
        a = J[k, 0]
        b = J[k, 1]
        if a > cur:
            e = a if a < hi else hi
            if upper:
                tot = up(tot + up(0.5 * up(up(e - cur) * up(e + cur))))
            else:
                tot = dn(tot + dnp(0.5 * dnp(dn(e - cur) * dn(e + cur))))
        if b > cur:
            cur = b
        if cur >= hi:
            break
    if cur < hi:
        if upper:
            tot = up(tot + up(0.5 * up(up(hi - cur) * up(hi + cur))))
        else:
            tot = dn(tot + dnp(0.5 * dnp(dn(hi - cur) * dn(hi + cur))))
    return tot if tot > 0.0 else 0.0


@njit(cache=True)
def sweep_v(x0, y0, gs, ge, D, ANG, CS, BE, SP, J, res):
    """Lemma O5 around (x0, y0): res[0:3] lower bounds of the shared atoms vs23, vs2, vs3 inside B(xc0, gs);
    res[3:7] lower bounds of |B(o, r2) n X n R_i| (i = 00, 10, 01, 11) inside B(xc0, gs); res[7:11] upper bounds of
    the same inside B(xc0, ge).  BE (ND, M+1, 4), SP (ND, 4) and J (4, 2) are scratch."""
    m = ANG.shape[0] - 1
    for k in range(11):
        res[k] = 0.0
    dnh = np.empty(ND)
    pl = np.empty(ND)
    ph = np.empty(ND)
    emp = np.zeros(ND, np.int64)
    for d in range(ND):
        if D[d, 2] < 0.0:
            emp[d] = 1
            continue
        dxl, dxh, dyl, dyh, plo, phi, nh = disc_rel(D[d, 0], D[d, 1], D[d, 2], x0, y0)
        pl[d] = plo
        ph[d] = phi
        dnh[d] = nh
        b_ends(dxl, dxh, dyl, dyh, CS, BE[d])
    for q in range(m):
        wl = dn(ANG[q + 1] - ANG[q])
        wu = up(ANG[q + 1] - ANG[q])
        for d in range(ND):
            if emp[d] == 1:
                SP[d, 0] = 1.0
                SP[d, 1] = 0.0
                SP[d, 2] = 1.0
                SP[d, 3] = 0.0
                continue
            bmin, bmax = sector_b(BE[d], q, dnh[d])
            SP[d, 0], SP[d, 1] = sure_iv(bmin, ph[d])
            SP[d, 2], SP[d, 3] = poss_iv(bmax, pl[d])
        if gs > 0.0:
            # vs23: S(B2in) n S(B3in) minus P(Oout)
            lo = _mx(0.0, _mx(SP[D_B2IN, 0], SP[D_B3IN, 0]))
            hi = _mn(gs, _mn(SP[D_B2IN, 1], SP[D_B3IN, 1]))
            J[0, 0] = SP[D_OOUT, 2]
            J[0, 1] = SP[D_OOUT, 3]
            res[0] = dn(res[0] + dnp(wl * meas(lo, hi, J, 1, False)))
            # vs2: S(B2in) minus P(B3out), P(Oout)
            lo = _mx(0.0, SP[D_B2IN, 0])
            hi = _mn(gs, SP[D_B2IN, 1])
            J[0, 0] = SP[D_B3OUT, 2]
            J[0, 1] = SP[D_B3OUT, 3]
            J[1, 0] = SP[D_OOUT, 2]
            J[1, 1] = SP[D_OOUT, 3]
            res[1] = dn(res[1] + dnp(wl * meas(lo, hi, J, 2, False)))
            # vs3: S(B3in) minus P(B2out), P(Oout)
            lo = _mx(0.0, SP[D_B3IN, 0])
            hi = _mn(gs, SP[D_B3IN, 1])
            J[0, 0] = SP[D_B2OUT, 2]
            J[0, 1] = SP[D_B2OUT, 3]
            J[1, 0] = SP[D_OOUT, 2]
            J[1, 1] = SP[D_OOUT, 3]
            res[2] = dn(res[2] + dnp(wl * meas(lo, hi, J, 2, False)))
            # p1 regions inside S(P1in)
            lo5 = _mx(0.0, SP[D_P1IN, 0])
            hi5 = _mn(gs, SP[D_P1IN, 1])
            J[0, 0] = SP[D_B2OUT, 2]
            J[0, 1] = SP[D_B2OUT, 3]
            J[1, 0] = SP[D_B3OUT, 2]
            J[1, 1] = SP[D_B3OUT, 3]
            res[3] = dn(res[3] + dnp(wl * meas(lo5, hi5, J, 2, False)))
            J[0, 0] = SP[D_B3OUT, 2]
            J[0, 1] = SP[D_B3OUT, 3]
            res[4] = dn(res[4] + dnp(wl * meas(_mx(lo5, SP[D_B2IN, 0]), _mn(hi5, SP[D_B2IN, 1]), J, 1, False)))
            J[0, 0] = SP[D_B2OUT, 2]
            J[0, 1] = SP[D_B2OUT, 3]
            res[5] = dn(res[5] + dnp(wl * meas(_mx(lo5, SP[D_B3IN, 0]), _mn(hi5, SP[D_B3IN, 1]), J, 1, False)))
            res[6] = dn(res[6] + dnp(wl * meas(_mx(lo5, _mx(SP[D_B2IN, 0], SP[D_B3IN, 0])),
                                               _mn(hi5, _mn(SP[D_B2IN, 1], SP[D_B3IN, 1])), J, 0, False)))
        # upper bounds inside P(P1out) n [0, ge]
        lo6 = _mx(0.0, SP[D_P1OUT, 2])
        hi6 = _mn(ge, SP[D_P1OUT, 3])
        J[0, 0] = SP[D_B2IN, 0]
        J[0, 1] = SP[D_B2IN, 1]
        J[1, 0] = SP[D_B3IN, 0]
        J[1, 1] = SP[D_B3IN, 1]
        res[7] = up(res[7] + up(wu * meas(lo6, hi6, J, 2, True)))
        J[0, 0] = SP[D_B3IN, 0]
        J[0, 1] = SP[D_B3IN, 1]
        res[8] = up(res[8] + up(wu * meas(_mx(lo6, SP[D_B2OUT, 2]), _mn(hi6, SP[D_B2OUT, 3]), J, 1, True)))
        J[0, 0] = SP[D_B2IN, 0]
        J[0, 1] = SP[D_B2IN, 1]
        res[9] = up(res[9] + up(wu * meas(_mx(lo6, SP[D_B3OUT, 2]), _mn(hi6, SP[D_B3OUT, 3]), J, 1, True)))
        res[10] = up(res[10] + up(wu * meas(_mx(lo6, _mx(SP[D_B2OUT, 2], SP[D_B3OUT, 2])),
                                            _mn(hi6, _mn(SP[D_B2OUT, 3], SP[D_B3OUT, 3])), J, 0, True)))
    # the sectors cover [-PI_HI, PI_HI]: remove the double-covered sliver from the lower bounds
    if gs > 0.0:
        sl = up((PI_HI - PI_LO) * up(gs * gs))
        for k in range(7):
            v = dn(res[k] - sl)
            res[k] = v if v > 0.0 else 0.0


# ============================================================================================ distances, angles
@njit(cache=True)
def cos_range_v(alo, ahi):
    """(lo, hi) enclosing cos over [alo, ahi] (|alo|, |ahi| <= 12)"""
    if up(ahi - alo) >= TWO_PI_LO:
        return -1.0, 1.0
    lo = 1.0
    hi = -1.0
    for e in range(2):
        x = alo if e == 0 else ahi
        k = math.floor(x / (2.0 * math.pi) + 0.5)
        if k == 0:
            c0, c1 = cos_pt(x)
        else:
            m0, m1 = iv_mul(float(k), float(k), TWO_PI_LO, TWO_PI_HI)
            r0, r1 = iv_sub(x, x, m0, m1)
            c0, c1 = iv_cos(r0, r1)
        lo = _mn(lo, c0)
        hi = _mx(hi, c1)
    for k in range(-2, 3):
        m0, m1 = iv_mul(float(k), float(k), TWO_PI_LO, TWO_PI_HI)
        if ahi >= m0 and alo <= m1:
            hi = 1.0
        m0, m1 = iv_mul(float(2 * k + 1), float(2 * k + 1), PI_LO, PI_HI)
        if ahi >= m0 and alo <= m1:
            lo = -1.0
    if lo < -1.0:
        lo = -1.0
    if hi > 1.0:
        hi = 1.0
    return lo, hi


@njit(cache=True)
def _edge_min(a, blo, bhi, ch, omc2):
    """lower bound of min over b in [blo, bhi] of (b - a ch)^2 + a^2 (1 - ch^2) (a, ch exact; omc2 a lower bound
    of 1 - ch^2 >= 0)"""
    m0, m1 = iv_mul(a, a, ch, ch)
    if m1 < blo:
        d = dnp(blo - m1)
    elif m0 > bhi:
        d = dnp(m0 - bhi)
    else:
        d = 0.0
    return dn(dnp(d * d) + dnp(dnp(a * a) * omc2))


@njit(cache=True)
def dist_range_v(rlo1, rhi1, rlo2, rhi2, dlo, dhi):
    """(dmin_lo, dmax_hi) of |P - Q| for |P| in [rlo1, rhi1], |Q| in [rlo2, rhi2] (all >= 0) and an angle
    difference in [dlo, dhi]; f(a, b) = a^2 + b^2 - 2 a b cos is decreasing in cos, convex in (a, b) for |cos| <= 1,
    convex in each variable separately: maximum at a corner with the smallest cos, minimum on an edge with the
    largest cos (the unconstrained minimizers a = b ch = ... meet the boundary of the box)"""
    cl, ch = cos_range_v(dlo, dhi)
    omc2 = dnp(1.0 - up(ch * ch))
    mn = np.inf
    for e in range(2):
        a = rlo1 if e == 0 else rhi1
        v = _edge_min(a, rlo2, rhi2, ch, omc2)
        if v < mn:
            mn = v
        b = rlo2 if e == 0 else rhi2
        v = _edge_min(b, rlo1, rhi1, ch, omc2)
        if v < mn:
            mn = v
    mx = 0.0
    for e1 in range(2):
        a = rlo1 if e1 == 0 else rhi1
        for e2 in range(2):
            b = rlo2 if e2 == 0 else rhi2
            ab0 = dn(2.0 * dn(a * b))
            ab1 = up(2.0 * up(a * b))
            t0, t1 = iv_mul(ab0, ab1, cl, cl)
            v = up(up(up(a * a) + up(b * b)) - t0)
            if v > mx:
                mx = v
    if mn < 0.0:
        mn = 0.0
    return dnp(math.sqrt(mn)), up(math.sqrt(mx))


# ============================================================================================ Corollary O3, Lemma O6
@njit(cache=True)
def _plo(tab, k):
    """lower bound of the minimum of P(N = k) over the mean interval of tab (0 outside 0..KC-1)"""
    if k < 0 or k >= KC:
        return 0.0
    return tab[R_PLO, k]


@njit(cache=True)
def _vlo(which, m2, m3, ta, tb, ts):
    """lower bound of v10 (0), v01 (1), v11 (2) at (m2, m3) over the mean intervals of the tables"""
    if m2 > 6 or m3 > 6:
        return 0.0
    lo, _ = _vpart(which, m2, m3, 0, 0, 0, ta, tb, ts)
    return lo if lo > 0.0 else 0.0


@njit(cache=True)
def build_cov(Alo, Ahi, a2lo, a2hi, a3lo, a3hi, Ulo, Uhi, s2, s3, s23, CT):
    """factor tables of Corollary O3 (need 1, k = 0..KC-1): CT[0..2] at the exact shared means s2, s3, s23;
    CT[3..5] Pois(A - s2), Pois(A - s2 - s3), Pois(A - s2 - s3 - s23) over A in [Alo, Ahi];
    CT[6] Pois(a2 - s2); CT[7] Pois(a3); CT[8] Pois(a3 - s3); CT[9] Pois(U); CT[10] Pois(U - s23)"""
    km = KC - 1
    pois_tab_iv(s2, s2, km, 1, CT[0])
    pois_tab_iv(s3, s3, km, 1, CT[1])
    pois_tab_iv(s23, s23, km, 1, CT[2])
    pois_tab_iv(dn(Alo - s2), up(Ahi - s2), km, 1, CT[3])
    e0 = up(s2 + s3)
    e1 = dn(s2 + s3)
    pois_tab_iv(dn(Alo - e0), up(Ahi - e1), km, 1, CT[4])
    f0 = up(e0 + s23)
    f1 = dn(e1 + s23)
    pois_tab_iv(dn(Alo - f0), up(Ahi - f1), km, 1, CT[5])
    pois_tab_iv(dn(a2lo - s2), up(a2hi - s2), km, 1, CT[6])
    pois_tab_iv(a3lo, a3hi, km, 1, CT[7])
    pois_tab_iv(dn(a3lo - s3), up(a3hi - s3), km, 1, CT[8])
    pois_tab_iv(Ulo, Uhi, km, 1, CT[9])
    pois_tab_iv(dn(Ulo - s23), up(Uhi - s23), km, 1, CT[10])


@njit(cache=True)
def _prange_lo(tab, lo, hi):
    tot = 0.0
    a = lo if lo > 0 else 0
    for n in range(a, hi + 1):
        tot = dn(tot + _plo(tab, n))
    return tot if tot > 0.0 else 0.0


@njit(cache=True)
def D_cov(K, m2, m3, s2, s3, s23, CT):
    """lower bound of Phi(0) - Phi(s2, s3, s23) (Lemma O3 / Corollary O3): three single-atom steps, every term a
    product of factor minima, terms with w' > WT dropped"""
    if K < 0:
        return 0.0
    tot = 0.0
    if s2 > 0.0:
        V = np.zeros(WT)
        for y in range(WT):
            V[y] = _vlo(0, m2 - y, m3, CT[6], CT[7], CT[9])
        for w in range(K + 1):
            for wp in range(w + 1, WT + 1):
                pp = dnp(_plo(CT[0], w) * _plo(CT[0], wp))
                if pp == 0.0:
                    continue
                px = _prange_lo(CT[3], K - wp + 1, K - w)
                if px == 0.0:
                    continue
                vs = 0.0
                for y in range(w, wp):
                    vs = dn(vs + V[y])
                if vs <= 0.0:
                    continue
                tot = dn(tot + dnp(dnp(pp * px) * vs))
    if s3 > 0.0:
        for j in range(K + 1):
            pj = _plo(CT[0], j)
            if pj == 0.0:
                continue
            V = np.zeros(WT)
            for y in range(WT):
                V[y] = _vlo(1, m2 - j, m3 - y, CT[6], CT[8], CT[9])
            for w in range(K - j + 1):
                for wp in range(w + 1, WT + 1):
                    pp = dnp(dnp(pj * _plo(CT[1], w)) * _plo(CT[1], wp))
                    if pp == 0.0:
                        continue
                    px = _prange_lo(CT[4], K - j - wp + 1, K - j - w)
                    if px == 0.0:
                        continue
                    vs = 0.0
                    for y in range(w, wp):
                        vs = dn(vs + V[y])
                    if vs <= 0.0:
                        continue
                    tot = dn(tot + dnp(dnp(pp * px) * vs))
    if s23 > 0.0:
        for j2 in range(K + 1):
            for j3 in range(K + 1 - j2):
                pj = dnp(_plo(CT[0], j2) * _plo(CT[1], j3))
                if pj == 0.0:
                    continue
                V = np.zeros(WT)
                for y in range(WT):
                    a = _vlo(0, m2 - j2 - y, m3 - j3 - y, CT[6], CT[8], CT[10])
                    b = _vlo(1, m2 - j2 - y, m3 - j3 - y, CT[6], CT[8], CT[10])
                    c = _vlo(2, m2 - j2 - y, m3 - j3 - y, CT[6], CT[8], CT[10])
                    V[y] = dn(dn(a + b) + c)
                for w in range(K - j2 - j3 + 1):
                    for wp in range(w + 1, WT + 1):
                        pp = dnp(dnp(pj * _plo(CT[2], w)) * _plo(CT[2], wp))
                        if pp == 0.0:
                            continue
                        px = _prange_lo(CT[5], K - j2 - j3 - wp + 1, K - j2 - j3 - w)
                        if px == 0.0:
                            continue
                        vs = 0.0
                        for y in range(w, wp):
                            vs = dn(vs + V[y])
                        if vs <= 0.0:
                            continue
                        tot = dn(tot + dnp(dnp(pp * px) * vs))
    return tot if tot > 0.0 else 0.0


@njit(cache=True)
def c_state(k0, m2e, m3e, Alo, Ahi, fl, fu, pilo, pihi, s2, s3, s23, CT, TM):
    """lower bound of L6_x - E_p1 Phi_x(vs) for one count state (Lemmas O2, O3, O6); TM = tables over the main-area
    box (TM[0] a2, TM[1] a3, TM[2] U)"""
    ccpl = 0.0
    if k0 <= 2:
        dq, _ = pois_pmf_iv(2 - k0, Alo, Ahi)
        if dq > 0.0:
            v10 = _vlo(0, m2e, m3e, TM[0], TM[1], TM[2])
            v01 = _vlo(1, m2e, m3e, TM[0], TM[1], TM[2])
            v11 = _vlo(2, m2e, m3e, TM[0], TM[1], TM[2])
            s = dnp(fl[1] * v10)
            s = dn(s + dnp(fl[2] * v01))
            s = dn(s + dnp(fl[3] * dn(dn(v10 + v01) + v11)))
            ccpl = dnp(dq * s) if s > 0.0 else 0.0
    psum = 0.0
    acc = 0.0
    mmin = np.inf
    for i in range(4):
        if not pihi[i] > 0.0:
            continue
        i2 = 1 if (i == 1 or i == 3) else 0
        i3 = 1 if (i == 2 or i == 3) else 0
        D0 = D_cov(2 - k0, m2e - i2, m3e - i3, s2, s3, s23, CT)
        D1 = 0.0
        if fu[i] > 0.0:
            D1 = D_cov(1 - k0, m2e - i2, m3e - i3, s2, s3, s23, CT)
        gl = dnp(fl[i] / pihi[i])
        if gl > 1.0:
            gl = 1.0
        if fu[i] <= 0.0:
            gh = 0.0
        elif pilo[i] > 0.0:
            gh = up(fu[i] / pilo[i])
            if gh > 1.0:
                gh = 1.0
        else:
            gh = 1.0
        m = np.inf
        for e in range(2):
            g = gl if e == 0 else gh
            v = dn(dnp(dnp(1.0 - g) * D0) + dnp(g * D1))
            if v < m:
                m = v
        if m < 0.0:
            m = 0.0
        psum = up(psum + pilo[i])
        acc = dn(acc + dnp(pilo[i] * m))
        if m < mmin:
            mmin = m
    if mmin == np.inf:
        mmin = 0.0
    rest = dnp(1.0 - psum)
    tot = dn(dn(ccpl + acc) + dnp(rest * mmin))
    return tot if tot > 0.0 else 0.0


# ============================================================================================ main areas and states
@njit(cache=True)
def main_box(t, r3lo, r3hi, slo, shi, phlo, phhi, nsplit, MA):
    """MA[0:6] = a2lo, a2hi, a3lo, a3hi, Ulo, Uhi; MA[6:10] pi_i lower, MA[10:14] pi_i upper (i = 00, 10, 01, 11);
    MA[14:18] the box statuses of o in B2, o in B3, p3 in B2, p2 in B3 (1 in, 0 out, -1 undecided).
    The area enclosures are the hull of vp_main.geom_box_jets (order 1, mean-value form) over nsplit^3 sub-boxes
    (edges r3lo + k (r3hi - r3lo)/nsplit etc. as doubles, the last edge the box edge, so the sub-boxes cover the box).
    Returns False if w2, w3 or r2 may reach 0 on the box or an enclosure is not finite or empty."""
    w20, _ = VM.w2_range(r3lo, r3hi, slo, shi, t)
    w30, _ = VM.w3_range(r3lo, r3hi, t)
    if not (w20 > 0.0 and w30 > 0.0 and dn(r3lo - shi) > 0.0):
        return False
    X = np.empty((VM.NQ, 7, 2))
    flags = np.zeros(3, np.int64)
    qs = (VM.Q_A2, VM.Q_A3, VM.Q_U, VM.Q_PI00, VM.Q_PI10, VM.Q_PI01, VM.Q_PI11)
    lo = np.full(7, np.inf)
    hi = np.full(7, -np.inf)
    ns = nsplit if nsplit > 0 else 1
    for i1 in range(ns):
        a0 = r3lo + i1 * ((r3hi - r3lo) / ns)
        a1 = r3hi if i1 == ns - 1 else r3lo + (i1 + 1) * ((r3hi - r3lo) / ns)
        for i2 in range(ns):
            b0 = slo + i2 * ((shi - slo) / ns)
            b1 = shi if i2 == ns - 1 else slo + (i2 + 1) * ((shi - slo) / ns)
            for i3 in range(ns):
                c0 = phlo + i3 * ((phhi - phlo) / ns)
                c1 = phhi if i3 == ns - 1 else phlo + (i3 + 1) * ((phhi - phlo) / ns)
                if not (a0 < a1 and b0 < b1 and c0 < c1):
                    return False
                VM.geom_box_jets(a0, a1, b0, b1, c0, c1, t, 1, X, flags)
                for k in range(7):
                    l = X[qs[k], 0, 0]
                    h = X[qs[k], 0, 1]
                    if not (np.isfinite(l) and np.isfinite(h) and l <= h):
                        return False
                    if l < lo[k]:
                        lo[k] = l
                    if h > hi[k]:
                        hi[k] = h
    for k in range(3):
        MA[2 * k] = lo[k] if lo[k] > 0.0 else 0.0
        MA[2 * k + 1] = hi[k]
    for i in range(4):
        MA[6 + i] = lo[3 + i] if lo[3 + i] > 0.0 else 0.0
        MA[10 + i] = hi[3 + i] if hi[3 + i] < 1.0 else 1.0
    f = np.empty((4, 2))
    VM.membership_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, f)
    for k in range(4):
        if not (np.isfinite(f[k, 0]) and np.isfinite(f[k, 1])):
            return False
        MA[14 + k] = 1.0 if f[k, 1] <= 0.0 else (0.0 if f[k, 0] > 0.0 else -1.0)
    return True


@njit(inline='always')
def _st(dmin, dmax, rlo, rhi):
    """membership d <= r: 1 sure, 0 surely not, -1 undecided"""
    if dmax <= rlo:
        return 1
    if dmin > rhi:
        return 0
    return -1


# ============================================================================================ table entry
@njit(cache=True)
def corr_box(t, r3lo, r3hi, slo, shi, phlo, phhi, ugrid, nth, nsub, nsplit, ANG, CS, info):
    """Corr-(Z; t) of Proposition O8 for u in [ugrid[0], ugrid[-1]] (ugrid ascending doubles, ugrid[0] >= 0), nth
    theta-pieces between -PI_LO and PI_LO, each cut into nsub sub-pieces; main areas over nsplit^3 sub-boxes;
    sectors ANG/CS (sector_table).
    info (NI): see I_*.  Returns the lower bound (0 for an invalid box)."""
    for k in range(NI):
        info[k] = 0.0
    D = np.empty((ND, 3))
    MA = np.empty(18)
    if not (r3lo < r3hi and slo < shi and phlo < phhi and slo >= 0.0 and phlo >= 0.0 and phhi <= PI_HI):
        info[I_FLAG] = 1.0
        return 0.0
    if not box_discs(t, r3lo, r3hi, slo, shi, phlo, phhi, D):
        info[I_FLAG] = 1.0
        return 0.0
    if not main_box(t, r3lo, r3hi, slo, shi, phlo, phhi, nsplit, MA):
        info[I_FLAG] = 1.0
        return 0.0
    ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h = VT.level_consts(t)
    w2lo, w2hi = VM.w2_range(r3lo, r3hi, slo, shi, t)
    w3lo, w3hi = VM.w3_range(r3lo, r3hi, t)
    r2lo = dn(r3lo - shi)
    r2hi = up(r3hi - slo)
    den_hi = up(PI_HI * up(r2hi * r2hi))
    den_lo = dn(PI_LO * dnp(r2lo * r2lo))
    pilo = MA[6:10].copy()
    pihi = MA[10:14].copy()
    a2lo = MA[0]
    a2hi = MA[1]
    a3lo = MA[2]
    a3hi = MA[3]
    Ulo = MA[4]
    Uhi = MA[5]
    TM = np.empty((3, NROW, KC))
    pois_tab_iv(a2lo, a2hi, KC - 1, 1, TM[0])
    pois_tab_iv(a3lo, a3hi, KC - 1, 1, TM[1])
    pois_tab_iv(Ulo, Uhi, KC - 1, 1, TM[2])
    m = ANG.shape[0] - 1
    BE = np.empty((ND, m + 1, 4))
    SP = np.empty((ND, 4))
    J = np.empty((4, 2))
    res = np.empty(11)
    CT = np.empty((11, NROW, KC))
    fl = np.empty(4)
    fu = np.empty(4)
    cache = np.empty(64)
    sv = np.empty(9, np.int64)
    sub_ok = np.zeros(nsub, np.int64)
    sub_k0 = np.zeros((nsub, 3), np.int64)       # per kept sub-piece: index range of its states in SL
    SL = np.empty((nsub * NSTMAX, 3), np.int64)
    dth = (2.0 * PI_LO) / nth
    total = 0.0
    nu = ugrid.shape[0] - 1
    for qu in range(nu):
        ua = ugrid[qu]
        ub = ugrid[qu + 1]
        Alo = VT.A_lo_pt(ua, r3lo, ctl, cth)
        Ahi = VT.A_hi_pt(ub, r3hi, ctl, cth)
        _, qhi = pois_cdf_iv(2, Alo, Alo)
        if qhi < QCUT:
            break
        info[I_NU] += 1.0
        glo, _ = VT.g_pt(ua, r3lo, ctl, cth)
        _, ghi = VT.g_pt(ub, r3hi, ctl, cth)
        ko0, _ = VT.ko_iv(ua, r3hi, ctl, cth)
        _, ko1 = VT.ko_iv(ub, r3lo, ctl, cth)
        sox = 1 if ko0 >= 0.0 else (0 if ko1 < 0.0 else -1)
        rho0 = dn(r3lo + ua)
        rho1 = up(r3hi + ub)
        r3x = up(ub * INVK_HI)
        r2x = up(up(shi + ub) * INVK_HI)
        area_u = dnp(dn(ub - ua) * dn(r3lo + dn(0.5 * dn(ua + ub))))
        for jt in range(nth):
            tha = -PI_LO + jt * dth
            thb = -PI_LO + (jt + 1) * dth
            if jt == nth - 1:
                thb = PI_LO
            # sub-piece states and R exclusion first (cheap); the sweep only if a sub-piece survives
            nkept = 0
            nsl = 0
            for sp in range(nsub):
                a0 = tha + sp * ((thb - tha) / nsub)
                a1 = tha + (sp + 1) * ((thb - tha) / nsub)
                if sp == nsub - 1:
                    a1 = thb
                sub_ok[sp] = 0
                d3min, d3max = dist_range_v(rho0, rho1, r3lo, r3hi, a0, a1)
                if not d3min > r3x:
                    info[I_NSUBR] += 1.0
                    continue
                d2min, d2max = dist_range_v(rho0, rho1, r2lo, r2hi, dn(a0 - phhi), up(a1 - phlo))
                if not d2min > r2x:
                    info[I_NSUBR] += 1.0
                    continue
                sv[0] = sox
                sv[1] = _st(d2min, d2max, glo, ghi)
                sv[2] = _st(d3min, d3max, glo, ghi)
                sv[3] = _st(d2min, d2max, w2lo, w2hi)
                sv[4] = _st(d3min, d3max, w3lo, w3hi)
                sv[5] = int(MA[14])          # o in B2
                sv[6] = int(MA[16])          # p3 in B2
                sv[7] = int(MA[15])          # o in B3
                sv[8] = int(MA[17])          # p2 in B3
                nst = 1
                for k in range(9):
                    if sv[k] < 0:
                        nst *= 2
                if nst > NSTMAX:
                    continue
                sub_ok[sp] = 1
                nkept += 1
                if nst > 1:
                    info[I_NSUBMULTI] += 1.0
                sub_k0[sp, 0] = nsl
                for z in range(nst):
                    zz = z
                    st0 = 0
                    st1 = 0
                    st2 = 0
                    st3 = 0
                    st4 = 0
                    st5 = 0
                    st6 = 0
                    st7 = 0
                    st8 = 0
                    for k in range(9):
                        if sv[k] < 0:
                            bit = zz & 1
                            zz >>= 1
                        else:
                            bit = sv[k]
                        if k == 0:
                            st0 = bit
                        elif k == 1:
                            st1 = bit
                        elif k == 2:
                            st2 = bit
                        elif k == 3:
                            st3 = bit
                        elif k == 4:
                            st4 = bit
                        elif k == 5:
                            st5 = bit
                        elif k == 6:
                            st6 = bit
                        elif k == 7:
                            st7 = bit
                        else:
                            st8 = bit
                    SL[nsl, 0] = st0 + st1 + st2              # k0
                    SL[nsl, 1] = 3 - st5 - st6 - st3          # m2e = 3 - k2' - e2
                    SL[nsl, 2] = 3 - st7 - st8 - st4          # m3e = 3 - k3' - e3
                    nsl += 1
                sub_k0[sp, 1] = nsl
            info[I_NSUBKEPT] += nkept
            if nkept == 0:
                continue
            x0, y0, gs, ge = x_discs(t, r3lo, r3hi, ua, ub, tha, thb)
            sweep_v(x0, y0, gs, ge, D, ANG, CS, BE, SP, J, res)
            s23 = res[0]
            s2 = res[1]
            s3 = res[2]
            for i in range(4):
                fl[i] = dnp(res[3 + i] / den_hi)
                fu[i] = up(res[7 + i] / den_lo) if den_lo > 0.0 else 1.0
                if fu[i] > 1.0:
                    fu[i] = 1.0
            if s2 + s3 + s23 <= 0.0 and fl[1] + fl[2] + fl[3] <= 0.0:
                continue
            info[I_NPIECE] += 1.0
            build_cov(Alo, Ahi, a2lo, a2hi, a3lo, a3hi, Ulo, Uhi, s2, s3, s23, CT)
            for z in range(64):
                cache[z] = -1.0
            ptot = 0.0
            for sp in range(nsub):
                if sub_ok[sp] == 0:
                    continue
                a0 = tha + sp * ((thb - tha) / nsub)
                a1 = tha + (sp + 1) * ((thb - tha) / nsub)
                if sp == nsub - 1:
                    a1 = thb
                cmin = np.inf
                for q in range(sub_k0[sp, 0], sub_k0[sp, 1]):
                    k0 = SL[q, 0]
                    m2e = SL[q, 1]
                    m3e = SL[q, 2]
                    key = k0 * 16 + m2e * 4 + m3e
                    if cache[key] < 0.0:
                        cache[key] = c_state(k0, m2e, m3e, Alo, Ahi, fl, fu, pilo, pihi, s2, s3, s23, CT, TM)
                    if cache[key] < cmin:
                        cmin = cache[key]
                if not (cmin < np.inf) or cmin <= 0.0:
                    continue
                ptot = dn(ptot + dnp(cmin * dn(a1 - a0)))
            if ptot > 0.0:
                total = dn(total + dnp(area_u * ptot))
    if not np.isfinite(total) or total < 0.0:
        total = 0.0
        info[I_FLAG] = 2.0
    info[I_VAL] = total
    return total


@njit(parallel=True, cache=True)
def corr_boxes(t, BOX, ugrid, nth, nsub, nsplit, ANG, CS, OUT):
    """corr_box for every row of BOX (n, 6) in parallel; OUT (n, NI)"""
    n = BOX.shape[0]
    for b in prange(n):
        info = np.zeros(NI)
        corr_box(t, BOX[b, 0], BOX[b, 1], BOX[b, 2], BOX[b, 3], BOX[b, 4], BOX[b, 5], ugrid, nth, nsub, nsplit, ANG,
                 CS, info)
        for k in range(NI):
            OUT[b, k] = info[k]


def default_ugrid_ovl(ucut=0.3, step=0.01):
    """u edges 0, step, 2 step, ... up to ucut (doubles from decimal rounding; any ascending grid is valid)"""
    n = int(round(ucut / step))
    return np.array([round(step * k, 10) for k in range(n + 1)])
