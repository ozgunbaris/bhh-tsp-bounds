"""
Lower bound, with directed rounding, for the integral T3 of the term of the triples {v_e, v_f, v_k} in which v_e
and v_f are closed and AT LEAST TWO outside points lie within m_k of the open vertex v_k.

Mathematics (draft_section_open2.tex, same conventions as verified_ext_u2.py).
  Notation of that text: the distance D of this file is t_k there, delta = D / r is tau_k, the bin edges delta_i
  are vartheta_i in the high part and eta_i in the low part, and the cell margin delta of the code is delta there.
  D = d_3(v_k) < m_k is the distance from v_k to its third nearest point, and y(v_k) = kappa D + c/2.
  Level x = 2 kappa r zeta + c, lengths in units of the longest side r, delta = D / r.  The term exceeds x when
      tau_e + tau_f > a = 2 zeta + lam_ef / kappa,
      tau_f > A_f(delta) = max(mu_f, 2 zeta + mu_k / kappa - delta),
      tau_e > A_e(delta) = max(mu_e, 2 zeta + nu_k / kappa - delta).
  Both thresholds decrease in delta.
  High part (routine T3j_lower_u): delta >= nu_k.  Bin 0 is nu_k <= delta <= delta_0, bin i >= 1 is
  delta_{i-1} < delta <= delta_i, with delta_n = mu_k.  In bin i the thresholds of the lower end are used.
      quadrant {tau_e > s0, tau_f > A_f}:  probability >= r^4 (1/2) R (2 L + R) exp(-r^2 U),
      strip {s < tau_e <= s_prev, tau_f > b}:  probability >= r^4 (1/2) R (2 L + R) exp(-r^2 U) (1 - exp(-r^2 dA)),
      L = area of B(v_k, delta_{i-1}) outside the two disks at v_e and v_f (0 in bin 0),
      R = area of the ring delta_{i-1} < |q - v_k| <= delta_i outside the two disks (of B(v_k, delta_0) in bin 0),
      U = area of the union of the two disks and B(v_k, delta_i),
      dA = area of the ring s < |q - v_e| <= s_prev outside B(v_f, b) u B(v_k, delta_i).
      The radii at (v_e, v_f) are (s0, A_f) for the quadrant; for a strip they are (s_prev, b) in L and R and
      (s, b) in U.
      Size integral: int 2 kappa r^4 r^4 exp(-r^2 U) dr = kappa I9(U),  I9(U) = U^(-9/2) Gamma(9/2, U rmin^2).
  Low part (routine T3j_low_lower_u): delta < nu_k, three or more outside points within n_k of v_k.
      quadrant only:  probability >= r^6 (1/6) R (3 L^2 + 3 L R + R^2) exp(-r^2 U),
      size integral kappa I11(U),  I11(U) = U^(-11/2) Gamma(11/2, U rmin^2).
  The two parts belong to disjoint events, so the sum of the two routines is a lower bound for T3.

Cells.  For z in a cell the bin edges are delta_i(z) = d_i + sigma(z) with doubles d_i and the shift
sigma(z) = mu_k(z) - mlo[k] >= 0 (low part: sigma(z) = nu_k(z) - Llo[k, e]).  The free angle of a circle around v_k
does not decrease with the radius, so the free area of the ring (d_{i-1}, d_i] is a lower bound for the free area of
the shifted ring.

Union modes.
  umode = 0 : strip bound for union areas, general incomplete-gamma routines, ring sums for L and R.
  umode = 1 : exact upper bounds for union areas, closed forms for rmin = 0, ring sums for L and R (Lemma lem:free).
  umode = 2 : as umode = 1, and L and R from exact areas: L = lower(U3) - upper(U2), R = lower(U3) - upper(U3),
              in the configuration with the third vertex at the cell centre and enlarged covering disks.
              When a union cannot be certified the ring sums are used.

New enclosures of this file: Gamma(9/2, z), Gamma(11/2, z), I9, I11 and their closed forms for rmin = 0,
ring_free_lo (ring version of free_area_lo) and union3_both_exact (lower and upper bound for a union of three disks).
"""
import math
import numpy as np
from numba import njit, prange
from verified import up, dn, PI_LO, PI_HI, SQRT2_HALF_HI, expneg, lens_bounds, cov_angle_hi, arcs_union_hi
from verified_ext import (cell_geometry, free_area_lo, cov_angle_lo, gamma72_lo, gamma72_hi)
from verified_union import (union_geometry, union2_hi, disk_hi, iadd, isub, imul, isqr, idiv_pos)
from verified_ext_u import U3_any

# ---------------------------------------------------------------- incomplete gamma functions
# Gamma(s + 1, z) = s Gamma(s, z) + z^s exp(-z).   Gamma(9/2) = (105/16) sqrt(pi),  Gamma(11/2) = (945/32) sqrt(pi).
@njit(cache=True)
def gamma92_lo(z):
    """lower bound for Gamma(9/2, z') for all z' <= z (z >= 0 exact double): (7/2) Gamma(7/2, z) + z^(7/2) e^(-z)"""
    sz_lo = dn(math.sqrt(z))
    if sz_lo < 0.0:
        sz_lo = 0.0
    e_lo, _ = expneg(z)
    p = dn(dn(dn(dn(z * z) * z) * sz_lo) * e_lo)
    if p < 0.0:
        p = 0.0
    return dn(dn(3.5 * gamma72_lo(z)) + p)

@njit(cache=True)
def gamma92_hi(z):
    """upper bound for Gamma(9/2, z') for all z' >= z (z >= 0 exact double)"""
    sz_hi = up(math.sqrt(z))
    _, e_hi = expneg(z)
    p = up(up(up(up(z * z) * z) * sz_hi) * e_hi)
    return up(up(3.5 * gamma72_hi(z)) + p)

@njit(cache=True)
def gamma112_lo(z):
    """lower bound for Gamma(11/2, z') for all z' <= z (z >= 0 exact double): (9/2) Gamma(9/2, z) + z^(9/2) e^(-z)"""
    sz_lo = dn(math.sqrt(z))
    if sz_lo < 0.0:
        sz_lo = 0.0
    e_lo, _ = expneg(z)
    z2 = dn(z * z)
    p = dn(dn(dn(z2 * z2) * sz_lo) * e_lo)
    if p < 0.0:
        p = 0.0
    return dn(dn(4.5 * gamma92_lo(z)) + p)

@njit(cache=True)
def gamma112_hi(z):
    """upper bound for Gamma(11/2, z') for all z' >= z (z >= 0 exact double)"""
    sz_hi = up(math.sqrt(z))
    _, e_hi = expneg(z)
    z2 = up(z * z)
    p = up(up(up(z2 * z2) * sz_hi) * e_hi)
    return up(up(4.5 * gamma92_hi(z)) + p)

@njit(cache=True)
def pow_m92_lo(U):
    """lower bound for U^(-9/2), U > 0"""
    u2 = up(U * U)
    return dn(1.0 / up(up(u2 * u2) * up(math.sqrt(U))))

@njit(cache=True)
def pow_m92_hi(U):
    """upper bound for U^(-9/2), U > 0 (the caller excludes U below U_TINY9)"""
    u2 = dn(U * U)
    return up(1.0 / dn(dn(u2 * u2) * dn(math.sqrt(U))))

@njit(cache=True)
def pow_m112_lo(U):
    """lower bound for U^(-11/2), U > 0"""
    u2 = up(U * U)
    return dn(1.0 / up(up(up(u2 * u2) * U) * up(math.sqrt(U))))

@njit(cache=True)
def pow_m112_hi(U):
    """upper bound for U^(-11/2), U > 0 (the caller excludes U below U_TINY9)"""
    u2 = dn(U * U)
    return up(1.0 / dn(dn(dn(u2 * u2) * U) * dn(math.sqrt(U))))

# The upper bounds divide by a rounded-down power of U.  For U >= 1e-40 the powers U^(9/2) and U^(11/2) are
# at least 1e-220, far above the underflow threshold, so the rounded-down values are positive.
# Below U_TINY9 the upper-bound routines return infinity (a valid upper bound).  The runs have U >= pi.
U_TINY9 = 1e-40

@njit(cache=True)
def I9_lo(U, r):
    """lower bound for U'^(-9/2) Gamma(9/2, U' r'^2) for all U' <= U, r' <= r"""
    return dn(pow_m92_lo(U) * gamma92_lo(up(up(U * r) * r)))

@njit(cache=True)
def I9_hi(U, r):
    """upper bound for U'^(-9/2) Gamma(9/2, U' r'^2) for all U' >= U, r' >= r"""
    if not (U >= U_TINY9):
        return np.inf
    z = dn(dn(U * r) * r)
    if z < 0.0:
        z = 0.0
    return up(pow_m92_hi(U) * gamma92_hi(z))

@njit(cache=True)
def I9c_lo(U):
    """lower bound for Gamma(9/2) U'^(-9/2) for all U' <= U;  105/16 = 6.5625 is an exact double"""
    return dn(dn(6.5625 * dn(math.sqrt(PI_LO))) * pow_m92_lo(U))

@njit(cache=True)
def I9c_hi(U):
    """upper bound for Gamma(9/2) U'^(-9/2) for all U' >= U"""
    if not (U >= U_TINY9):
        return np.inf
    return up(up(6.5625 * up(math.sqrt(PI_HI))) * pow_m92_hi(U))

@njit(cache=True)
def I11_lo(U, r):
    """lower bound for U'^(-11/2) Gamma(11/2, U' r'^2) for all U' <= U, r' <= r"""
    return dn(pow_m112_lo(U) * gamma112_lo(up(up(U * r) * r)))

@njit(cache=True)
def I11_hi(U, r):
    """upper bound for U'^(-11/2) Gamma(11/2, U' r'^2) for all U' >= U, r' >= r"""
    if not (U >= U_TINY9):
        return np.inf
    z = dn(dn(U * r) * r)
    if z < 0.0:
        z = 0.0
    return up(pow_m112_hi(U) * gamma112_hi(z))

@njit(cache=True)
def I11c_lo(U):
    """lower bound for Gamma(11/2) U'^(-11/2) for all U' <= U;  945/32 = 29.53125 is an exact double"""
    return dn(dn(29.53125 * dn(math.sqrt(PI_LO))) * pow_m112_lo(U))

@njit(cache=True)
def I11c_hi(U):
    """upper bound for Gamma(11/2) U'^(-11/2) for all U' >= U"""
    if not (U >= U_TINY9):
        return np.inf
    return up(up(29.53125 * up(math.sqrt(PI_HI))) * pow_m112_hi(U))

@njit(cache=True)
def I9lo_any(umode, U, rmin):
    if umode >= 1 and rmin == 0.0:
        return I9c_lo(U)
    return I9_lo(U, rmin)

@njit(cache=True)
def I9hi_any(umode, U, rmin):
    if umode >= 1 and rmin == 0.0:
        return I9c_hi(U)
    return I9_hi(U, rmin)

@njit(cache=True)
def I11lo_any(umode, U, rmin):
    if umode >= 1 and rmin == 0.0:
        return I11c_lo(U)
    return I11_lo(U, rmin)

# ---------------------------------------------------------------- ring version of the free-area bound
@njit(cache=True)
def ring_free_lo(l1_lo, l1_hi, x1, l2_lo, l2_hi, x2, om_hi, ra, rb, nsub):
    """
    Lower bound for the area of the ring {ra + sigma < |q - v_k| <= rb + sigma} outside B(v_1, x1) u B(v_2, x2),
    valid for every shift sigma >= 0.  The distances from v_k to v_1 and v_2 lie in [l1_lo, l1_hi] and
    [l2_lo, l2_hi], and the angle at v_k between the directions of v_1 and v_2 is at most om_hi.
    Requires x1 >= l1_hi, x2 >= l2_hi and 0 <= ra < rb.  Under these conditions the arcs of a circle around v_k
    that the two disks cover shrink when the radius grows, so the uncovered angle at the inner radius of a
    sub-ring is a lower bound on the sub-ring and on every outward shift of it.
    The ring is cut into nsub sub-rings; sub-ring (p, p'] contributes (1/2)(p'^2 - p^2) times the uncovered angle
    at radius p.  For sigma > 0 the shifted sub-ring has the larger area factor (1/2)((p'+sigma)^2 - (p+sigma)^2).
    """
    if not (rb > ra) or ra < 0.0 or nsub < 1:
        return 0.0
    start = max(dn(x1 - l1_hi), dn(x2 - l2_hi))
    if start >= rb:
        return 0.0
    step = dn(dn(rb - ra) / nsub)
    two_pi_lo = 2.0 * PI_LO
    tot = 0.0
    prev = ra
    for m in range(nsub):
        nxt = dn(ra + dn((m + 1) * step))
        if m == nsub - 1 or nxt > rb:
            nxt = rb
        if nxt <= prev:
            continue
        if prev > 0.0:
            f1 = cov_angle_hi(l1_lo, l1_hi, prev, x1)
            f2 = cov_angle_hi(l2_lo, l2_hi, prev, x2)
            th = dn(two_pi_lo - arcs_union_hi(f1, f2, om_hi))
            if th > 0.0:
                tot = dn(tot + dn(dn(0.5 * dn(dn(nxt * nxt) - up(prev * prev))) * th))
        prev = nxt
    return tot

# ---------------------------------------------------------------- lower and upper bound for a union of three disks
@njit(cache=True)
def disk_lo(r):
    """lower bound for pi r^2"""
    return dn(PI_LO * dn(r * r))

@njit(cache=True)
def union2_lo(ra, rb, l_lo):
    """lower bound for the area of the union of two disks whose centres are at distance at least l_lo"""
    _, hi = lens_bounds(ra, rb, l_lo)          # the lens area does not increase with the distance
    return dn(dn(disk_lo(ra) + disk_lo(rb)) - hi)

@njit(cache=True)
def union3_both_exact(r1, r2, r3, cx, cy, geo, out):
    """
    Lower bound out[0] and upper bound out[1] for the area of B((0,0),r1) u B((1,0),r2) u B((cx,cy),r3);
    geo from union_geometry(cx, cy).  The routine uses the certified case analysis and the exact formulas of
    verified_union.union3_upper_exact (cases N, C, L, G of Lemma lem:union).  The upper bound is computed by the same
    operations as in that routine, and the lower bound by the same formulas with every rounding reversed.
    Return value: 0 one disk, 1 two disks, 2 circle covered, 3 lens inside, 4 generic, 5 no case certified.
    In case 5 the routine sets out[0] = out[1] = -1 and the caller must use another bound.
    Requires r1, r2, r3 > 0 and cy > 0.
    """
    Llo = (1.0, geo[4], geo[6])
    Lhi = (1.0, geo[5], geo[7])
    # ---- case N: certified containment  B_b in B_a  iff  r_a >= r_b + l_ab
    alive0 = True; alive1 = True; alive2 = True
    if r1 >= up(r2 + Lhi[0]):
        alive1 = False
    elif r2 >= up(r1 + Lhi[0]):
        alive0 = False
    if alive0 and alive2:
        if r1 >= up(r3 + Lhi[1]):
            alive2 = False
        elif r3 >= up(r1 + Lhi[1]):
            alive0 = False
    if alive1 and alive2:
        if r2 >= up(r3 + Lhi[2]):
            alive2 = False
        elif r3 >= up(r2 + Lhi[2]):
            alive1 = False
    n_alive = (1 if alive0 else 0) + (1 if alive1 else 0) + (1 if alive2 else 0)
    if n_alive == 1:
        if alive0:
            out[0] = disk_lo(r1); out[1] = disk_hi(r1)
        elif alive1:
            out[0] = disk_lo(r2); out[1] = disk_hi(r2)
        else:
            out[0] = disk_lo(r3); out[1] = disk_hi(r3)
        return 0
    if n_alive == 2:
        if not alive2:
            out[0] = union2_lo(r1, r2, Llo[0]); out[1] = union2_hi(r1, r2, Lhi[0])
        elif not alive1:
            out[0] = union2_lo(r1, r3, Llo[1]); out[1] = union2_hi(r1, r3, Lhi[1])
        else:
            out[0] = union2_lo(r2, r3, Llo[2]); out[1] = union2_hi(r2, r3, Lhi[2])
        return 1
    # ---- three disks: every pair must intersect properly (certified)
    ok = True
    if not (up(abs(r1 - r2)) < Llo[0] and Lhi[0] < dn(r1 + r2)):
        ok = False
    if not (up(abs(r1 - r3)) < Llo[1] and Lhi[1] < dn(r1 + r3)):
        ok = False
    if not (up(abs(r2 - r3)) < Llo[2] and Lhi[2] < dn(r2 + r3)):
        ok = False
    if not ok:
        out[0] = -1.0; out[1] = -1.0
        return 5
    two_pi_hi = 2.0 * PI_HI
    two_pi_lo = 2.0 * PI_LO
    w1lo = geo[8]; w1hi = geo[9]; w2lo = geo[10]; w2hi = geo[11]; w3lo = geo[12]; w3hi = geo[13]
    r1lo, r1hi = isqr(r1, r1); r2lo, r2hi = isqr(r2, r2); r3lo, r3hi = isqr(r3, r3)
    # ---- case G, certified with the intersection points (same operations as union3_upper_exact)
    g = True
    Y12lo = 0.0; Y12hi = 0.0; X13lo = 0.0; X13hi = 0.0; Y13lo = 0.0; Y13hi = 0.0
    X23lo = 0.0; X23hi = 0.0; Y23lo = 0.0; Y23hi = 0.0
    dlo, dhi = isub(r1lo, r1hi, r2lo, r2hi)
    tlo, thi = iadd(1.0, 1.0, dlo, dhi)
    tlo = 0.5 * tlo; thi = 0.5 * thi
    qlo, qhi = isqr(tlo, thi)
    ulo, uhi = isub(r1lo, r1hi, qlo, qhi)
    if ulo <= 0.0:
        g = False
    else:
        ulo = dn(math.sqrt(ulo)); uhi = up(math.sqrt(uhi))
        Y12lo = -uhi; Y12hi = -ulo
        exlo, exhi = isub(tlo, thi, cx, cx)
        exlo, exhi = isqr(exlo, exhi)
        eylo, eyhi = isub(ulo, uhi, cy, cy)
        eylo, eyhi = isqr(eylo, eyhi)
        _, dist_hi = iadd(exlo, exhi, eylo, eyhi)
        fylo, fyhi = isub(Y12lo, Y12hi, cy, cy)
        fylo, fyhi = isqr(fylo, fyhi)
        dist_lo, _ = iadd(exlo, exhi, fylo, fyhi)
        if not (dist_hi < r3lo and dist_lo > r3hi):
            g = False
    if g:
        slo = geo[0]; shi = geo[1]
        dlo, dhi = isub(r1lo, r1hi, r3lo, r3hi)
        nlo, nhi = iadd(slo, shi, dlo, dhi)
        tlo, thi = idiv_pos(nlo, nhi, 2.0 * slo, 2.0 * shi)
        qlo, qhi = isqr(tlo, thi)
        flo, fhi = idiv_pos(r1lo, r1hi, slo, shi)
        ulo, uhi = isub(flo, fhi, qlo, qhi)
        if ulo <= 0.0:
            g = False
        else:
            ulo = dn(math.sqrt(ulo)); uhi = up(math.sqrt(uhi))
            txlo, txhi = imul(tlo, thi, cx, cx); uylo, uyhi = imul(ulo, uhi, cy, cy)
            tylo, tyhi = imul(tlo, thi, cy, cy); uxlo, uxhi = imul(ulo, uhi, cx, cx)
            X13lo, X13hi = isub(txlo, txhi, uylo, uyhi)
            Y13lo, Y13hi = iadd(tylo, tyhi, uxlo, uxhi)
            ixlo, ixhi = iadd(txlo, txhi, uylo, uyhi)
            iylo, iyhi = isub(tylo, tyhi, uxlo, uxhi)
            alo, ahi = isub(ixlo, ixhi, 1.0, 1.0); alo, ahi = isqr(alo, ahi); blo, bhi = isqr(iylo, iyhi)
            _, dist_hi = iadd(alo, ahi, blo, bhi)
            alo, ahi = isub(X13lo, X13hi, 1.0, 1.0); alo, ahi = isqr(alo, ahi); blo, bhi = isqr(Y13lo, Y13hi)
            dist_lo, _ = iadd(alo, ahi, blo, bhi)
            if not (dist_hi < r2lo and dist_lo > r2hi):
                g = False
    if g:
        slo = geo[2]; shi = geo[3]
        dxlo = geo[14]; dxhi = geo[15]
        dlo, dhi = isub(r2lo, r2hi, r3lo, r3hi)
        nlo, nhi = iadd(slo, shi, dlo, dhi)
        tlo, thi = idiv_pos(nlo, nhi, 2.0 * slo, 2.0 * shi)
        qlo, qhi = isqr(tlo, thi)
        flo, fhi = idiv_pos(r2lo, r2hi, slo, shi)
        ulo, uhi = isub(flo, fhi, qlo, qhi)
        if ulo <= 0.0:
            g = False
        else:
            ulo = dn(math.sqrt(ulo)); uhi = up(math.sqrt(uhi))
            txlo, txhi = imul(tlo, thi, dxlo, dxhi); uylo, uyhi = imul(ulo, uhi, cy, cy)
            tylo, tyhi = imul(tlo, thi, cy, cy); uxlo, uxhi = imul(ulo, uhi, dxlo, dxhi)
            alo, ahi = iadd(txlo, txhi, uylo, uyhi)
            X23lo, X23hi = iadd(1.0, 1.0, alo, ahi)
            Y23lo, Y23hi = isub(tylo, tyhi, uxlo, uxhi)
            alo, ahi = isub(txlo, txhi, uylo, uyhi)
            ixlo, ixhi = iadd(1.0, 1.0, alo, ahi)
            iylo, iyhi = iadd(tylo, tyhi, uxlo, uxhi)
            alo, ahi = isqr(ixlo, ixhi); blo, bhi = isqr(iylo, iyhi)
            _, dist_hi = iadd(alo, ahi, blo, bhi)
            alo, ahi = isqr(X23lo, X23hi); blo, bhi = isqr(Y23lo, Y23hi)
            dist_lo, _ = iadd(alo, ahi, blo, bhi)
            if not (dist_hi < r1lo and dist_lo > r1hi):
                g = False
    p12lo = cov_angle_lo(Llo[0], Lhi[0], r1, r2); p12hi = cov_angle_hi(Llo[0], Lhi[0], r1, r2)
    p21lo = cov_angle_lo(Llo[0], Lhi[0], r2, r1); p21hi = cov_angle_hi(Llo[0], Lhi[0], r2, r1)
    p13lo = cov_angle_lo(Llo[1], Lhi[1], r1, r3); p13hi = cov_angle_hi(Llo[1], Lhi[1], r1, r3)
    p31lo = cov_angle_lo(Llo[1], Lhi[1], r3, r1); p31hi = cov_angle_hi(Llo[1], Lhi[1], r3, r1)
    p23lo = cov_angle_lo(Llo[2], Lhi[2], r2, r3); p23hi = cov_angle_hi(Llo[2], Lhi[2], r2, r3)
    p32lo = cov_angle_lo(Llo[2], Lhi[2], r3, r2); p32hi = cov_angle_hi(Llo[2], Lhi[2], r3, r2)
    if g:
        # exposed angles E_a = 2 pi - omega_a - phi_ab - phi_ac, which are positive in case G
        E1 = up(two_pi_hi - dn(dn(w1lo + p12lo) + p13lo))
        E2 = up(two_pi_hi - dn(dn(w2lo + p21lo) + p23lo))
        E3 = up(two_pi_hi - dn(dn(w3lo + p31lo) + p32lo))
        arcs = up(up(up(r1hi * E1) + up(r2hi * E2)) + up(r3hi * E3))
        F1 = dn(two_pi_lo - up(up(w1hi + p12hi) + p13hi))
        F2 = dn(two_pi_lo - up(up(w2hi + p21hi) + p23hi))
        F3 = dn(two_pi_lo - up(up(w3hi + p31hi) + p32hi))
        arcs_lo = 0.0
        if F1 > 0.0:
            arcs_lo = dn(arcs_lo + dn(r1lo * F1))
        if F2 > 0.0:
            arcs_lo = dn(arcs_lo + dn(r2lo * F2))
        if F3 > 0.0:
            arcs_lo = dn(arcs_lo + dn(r3lo * F3))
        # Q = (Y23 - Y12) + cx (Y13 - Y23) - cy (X13 - X23)
        alo, ahi = isub(Y23lo, Y23hi, Y12lo, Y12hi)
        blo, bhi = isub(Y13lo, Y13hi, Y23lo, Y23hi)
        blo, bhi = imul(blo, bhi, cx, cx)
        clo, chi = isub(X13lo, X13hi, X23lo, X23hi)
        clo, chi = imul(clo, chi, cy, cy)
        qlo, qhi = iadd(alo, ahi, blo, bhi)
        qlo, qhi = isub(qlo, qhi, clo, chi)
        out[1] = up(0.5 * up(arcs + qhi))
        out[0] = dn(0.5 * dn(arcs_lo + qlo))
        return 4
    # ---- case C: circle k covered by the other two disks  iff  phi_ki + phi_kj >= 2 pi - omega_k
    if dn(p12lo + p13lo) >= up(two_pi_hi - w1lo):
        out[0] = union2_lo(r2, r3, Llo[2]); out[1] = union2_hi(r2, r3, Lhi[2])
        return 2
    if dn(p21lo + p23lo) >= up(two_pi_hi - w2lo):
        out[0] = union2_lo(r1, r3, Llo[1]); out[1] = union2_hi(r1, r3, Lhi[1])
        return 2
    if dn(p31lo + p32lo) >= up(two_pi_hi - w3lo):
        out[0] = union2_lo(r1, r2, Llo[0]); out[1] = union2_hi(r1, r2, Lhi[0])
        return 2
    # ---- case L: lens of (i,j) inside B_k  iff  omega_i + phi_ij <= phi_ik  and  omega_j + phi_ji <= phi_jk
    if up(w1hi + p12hi) <= p13lo and up(w2hi + p21hi) <= p23lo:          # lens(1,2) in B3
        l13, h13 = lens_bounds(r1, r3, Lhi[1]); l23, h23 = lens_bounds(r2, r3, Lhi[2])
        out[1] = up(up(up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3)) - l13) - l23)
        l13, h13 = lens_bounds(r1, r3, Llo[1]); l23, h23 = lens_bounds(r2, r3, Llo[2])
        out[0] = dn(dn(dn(dn(disk_lo(r1) + disk_lo(r2)) + disk_lo(r3)) - h13) - h23)
        return 3
    if up(w1hi + p13hi) <= p12lo and up(w3hi + p31hi) <= p32lo:          # lens(1,3) in B2
        l12, h12 = lens_bounds(r1, r2, Lhi[0]); l23, h23 = lens_bounds(r2, r3, Lhi[2])
        out[1] = up(up(up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3)) - l12) - l23)
        l12, h12 = lens_bounds(r1, r2, Llo[0]); l23, h23 = lens_bounds(r2, r3, Llo[2])
        out[0] = dn(dn(dn(dn(disk_lo(r1) + disk_lo(r2)) + disk_lo(r3)) - h12) - h23)
        return 3
    if up(w2hi + p23hi) <= p21lo and up(w3hi + p32hi) <= p31lo:          # lens(2,3) in B1
        l12, h12 = lens_bounds(r1, r2, Lhi[0]); l13, h13 = lens_bounds(r1, r3, Lhi[1])
        out[1] = up(up(up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3)) - l12) - l13)
        l12, h12 = lens_bounds(r1, r2, Llo[0]); l13, h13 = lens_bounds(r1, r3, Llo[1])
        out[0] = dn(dn(dn(dn(disk_lo(r1) + disk_lo(r2)) + disk_lo(r3)) - h12) - h13)
        return 3
    out[0] = -1.0; out[1] = -1.0
    return 5

# ---------------------------------------------------------------- free areas at the open vertex
@njit(cache=True)
def free_exact_LR(k, e, f, xe, xf, rho_in, rho_out, delta, xc, yc, geo, rad, wk, res):
    """
    Exact-area version of the two free areas at the open vertex v_k, for all z within delta of (xc, yc).
      res[0] = lower bound for the area of B(v_k, rho_in) outside B(v_e, xe) u B(v_f, xf)       (0 for rho_in <= 0)
      res[1] = lower bound for the area of the ring rho_in + sigma < |q - v_k| <= rho_out + sigma outside the two
               disks, for every shift sigma >= 0 (this uses xe >= |v_e - v_k| and xf >= |v_f - v_k|)
    The areas are computed for the triangle with third vertex (xc, yc) and enlarged covering disks:
      k = 0, 1 (then v_e = v_3 moves with z): radius xe + delta at v_3;
      k = 2 (the open vertex moves with z): radii xe + delta and xf + delta, by a translation that fixes v_3.
    A disk around the true centre is contained in the enlarged disk around the centre of the cell, so the free
    areas of the true configuration are at least those of this configuration.
      res[0] = lower(U3 at rho_in) - upper(U2),     res[1] = lower(U3 at rho_out) - upper(U3 at rho_in),
    where U3 is the union of the two enlarged disks and the disk at v_k, and U2 the union of the two enlarged disks.
    Returns False when a union of three disks cannot be certified; res is then not valid.
    Requires rho_out > 0 and rho_out > rho_in.
    """
    xe_m = up(xe + delta)
    xf_m = xf
    if k == 2:
        xf_m = up(xf + delta)
    if e + f == 1:
        lhi = 1.0
    elif e + f == 2:
        lhi = geo[5]
    else:
        lhi = geo[7]
    rad[e] = xe_m; rad[f] = xf_m; rad[k] = rho_out
    cs = union3_both_exact(rad[0], rad[1], rad[2], xc, yc, geo, wk)
    if cs == 5:
        return False
    uout_lo = wk[0]
    if rho_in > 0.0:
        rad[k] = rho_in
        cs = union3_both_exact(rad[0], rad[1], rad[2], xc, yc, geo, wk)
        if cs == 5:
            return False
        L = dn(wk[0] - union2_hi(xe_m, xf_m, lhi))
        R = dn(uout_lo - wk[1])
    else:
        L = 0.0
        R = dn(uout_lo - union2_hi(xe_m, xf_m, lhi))
    if L < 0.0:
        L = 0.0
    if R < 0.0:
        R = 0.0
    res[0] = L; res[1] = R
    return True

NSUB_RING = 4       # sub-rings of the ring sums for R

@njit(cache=True)
def free_LR(umode, k, e, f, xe, xf, rho_in, rho_out, delta, xc, yc, geo, Llo, Lhi, om_hi, nring, rad, wk, res):
    """
    res[0] = L, res[1] = R: lower bounds, for all z of the cell, for the area of B(v_k, rho_in) outside
    B(v_e, xe) u B(v_f, xf) and for the area of the ring (rho_in + sigma, rho_out + sigma] outside the two disks,
    for every shift sigma >= 0.  For rho_in <= 0 the routine sets L = 0 and R = bound for the disk B(v_k, rho_out).
    Requires xe >= Lhi[k, e] and xf >= Lhi[k, f].
    umode = 2: exact areas (free_exact_LR); otherwise, or when a union is not certified, the ring sums of
    Lemma lem:free (free_area_lo with nring rings for a disk, ring_free_lo with NSUB_RING sub-rings for a ring).
    """
    if umode == 2:
        if free_exact_LR(k, e, f, xe, xf, rho_in, rho_out, delta, xc, yc, geo, rad, wk, res):
            return
    if rho_in > 0.0:
        res[0] = free_area_lo(Llo[k, e], Lhi[k, e], xe, Llo[k, f], Lhi[k, f], xf, om_hi[k], rho_in, nring)
        res[1] = ring_free_lo(Llo[k, e], Lhi[k, e], xe, Llo[k, f], Lhi[k, f], xf, om_hi[k], rho_in, rho_out, NSUB_RING)
    else:
        res[0] = 0.0
        res[1] = free_area_lo(Llo[k, e], Lhi[k, e], xe, Llo[k, f], Lhi[k, f], xf, om_hi[k], rho_out, nring)

# ---------------------------------------------------------------- one bin of the high part
@njit(cache=True)
def bin_value(umode, kappa, k, e, f, Ae, Af, abar, d_in, d_out, d_union, rmin, dstep, delta, xc, yc, geo, nstrip, nring,
              Llo, Lhi, mm, om_hi, rad, wk, res, stats):
    """
    Lower bound for the contribution of one bin: the quadrant {tau_e > s0, tau_f > Af} and the strips
    {s < tau_e <= s_prev, tau_f > b}, each with exactly two Poisson points in the free part of B(v_k, delta_i), not
    both in the free part of B(v_k, delta_{i-1}).
      Ae, Af  : upper bounds of the thresholds of the bin;  abar: upper bound of a
      d_in    : lower bound of delta_{i-1} over the cell (0 in bin 0, where no inner disk is excluded)
      d_out   : lower bound of delta_i over the cell;   the true ring is (d_in + sigma, d_out + sigma], sigma >= 0
      d_union : upper bound of delta_i over the cell (radius at v_k in the union areas and in the ring bound at v_e);
                d_union >= Lhi[k, e] is required by the ring bound at v_e
    Returns the sum over the pieces of (1/2) R (2 L + R) [I9(U) - I9(U + dA)]; the caller applies kappa.
    """
    two_pi_lo = 2.0 * PI_LO
    val = 0.0
    s0 = up(abar - Af)
    if s0 < Ae:
        s0 = Ae
    # quadrant
    free_LR(umode, k, e, f, s0, Af, d_in, d_out, delta, xc, yc, geo, Llo, Lhi, om_hi, nring, rad, wk, res)
    w = dn(0.5 * dn(res[1] * dn(2.0 * res[0] + res[1])))
    if w > 0.0:
        rad[e] = s0; rad[f] = Af; rad[k] = d_union
        U0 = U3_any(umode if umode < 2 else 1, rad[0], rad[1], up(rad[2] + delta), xc, yc, geo, nstrip, stats)
        q0 = dn(w * I9lo_any(umode, U0, rmin))
        if q0 > 0.0:              # a term that is not positive is replaced by 0
            val = dn(val + q0)
    # strips
    s_prev = s0
    while s_prev > Ae:
        s = dn(s_prev - dstep)
        if s < Ae:
            s = Ae
        b = up(abar - s)
        if b < Af:
            b = Af
        pf = cov_angle_hi(Llo[e, f], Lhi[e, f], s, b)
        pk = cov_angle_hi(Llo[e, k], Lhi[e, k], s, d_union)
        th = dn(two_pi_lo - arcs_union_hi(pf, pk, om_hi[e]))
        if th > 0.0:
            dA = dn(dn(0.5 * dn(dn(s_prev * s_prev) - up(s * s))) * th)
            if dA > 0.0:
                free_LR(umode, k, e, f, s_prev, b, d_in, d_out, delta, xc, yc, geo, Llo, Lhi, om_hi, nring, rad, wk, res)
                w = dn(0.5 * dn(res[1] * dn(2.0 * res[0] + res[1])))
                if w > 0.0:
                    rad[e] = s; rad[f] = b; rad[k] = d_union
                    Un = U3_any(umode if umode < 2 else 1, rad[0], rad[1], up(rad[2] + delta), xc, yc, geo, nstrip, stats)
                    d = dn(I9lo_any(umode, Un, rmin) - I9hi_any(umode, dn(Un + dA), rmin))
                    if d > 0.0:
                        val = dn(val + dn(w * d))
        s_prev = s
    return val

# ---------------------------------------------------------------- cell routine of the high part
@njit(cache=True)
def psi3j_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad,
                 umode, geo, stats):
    """
    Value of one cell: a lower bound, valid for every z in D within delta of (xc, yc) and every zeta in [z0, z1], of
        sum over the open vertex k of  int_{rmin(zeta)}^inf 2 r^4 P_k(r, zeta) dr,
    where P_k is the probability that, for the triangle of size r, v_e and v_f are closed, at least two Poisson
    points lie within m_k of v_k, d_3(v_k) >= n_k, and the term exceeds x = 2 kappa r zeta + c.
    The caller applies the factor kappa.  The arrays Llo, Lhi, mm, mlo, om_hi, om_lo come from cell_geometry.
    Bin edges for a point z of the cell: delta_i(z) = d_i + mu_k(z) - mlo[k], with d_n = mlo[k], d_i = d_n - (n - i) dbin
    for 1 <= i < n and d_0 = Lhi[k, e] (the upper bound of nu_k).  If mlo[k] <= Lhi[k, e] there is only bin 0, with
    delta_0(z) = nu_k(z).
    """
    if not (umode == 0 or umode == 1 or umode == 2) or not (dbin > 0.0) or not (dstep > 0.0):
        return 0.0
    mc = -c
    if mc > 0.0:
        if z0 <= 0.0:
            return 0.0
        rmin = up(mc / dn((2.0 * kappa) * z0))
    else:
        rmin = 0.0
    ratio_hi = up(up(1.0 - kappa) / kappa)               # upper bound of (1 - kappa)/kappa
    wk = np.zeros(2)
    res = np.zeros(2)
    val = 0.0
    for k in range(3):
        # In the domain D the side v1 v2 is the longest and |z| <= |z - (1,0)|.
        # open vertex v1: far vertex v2, near vertex v3;  open v2: far v1, near v3;  open v3: far v2, near v1
        if k == 0:
            f = 1; e = 2
        elif k == 1:
            f = 0; e = 2
        else:
            f = 1; e = 0
        nu_hi = Lhi[k, e]                                # upper bound of the shorter side at v_k
        nu_lo = Llo[k, e]
        abar = up(2.0 * z1 + up(Lhi[e, f] / kappa))
        sig_hi = up(mm[k] - mlo[k])                      # upper bound of the shift mu_k(z) - mlo[k]
        if sig_hi < 0.0:
            sig_hi = 0.0
        # ---- bin 0: nu_k <= D/r <= delta_0(z); thresholds at D/r = nu_k
        Af = max(mm[f], up(up(2.0 * z1 + up(mm[k] / kappa)) - nu_lo))
        Ae = max(mm[e], up(2.0 * z1 + up(ratio_hi * nu_hi)))
        proper = mlo[k] > nu_hi
        if proper:
            d0_lo = nu_hi                                # delta_0(z) = nu_hi + sigma(z)
            d0_hi = up(nu_hi + sig_hi)
        else:
            d0_lo = nu_lo                                # delta_0(z) = nu_k(z)
            d0_hi = nu_hi
        if d0_lo > 0.0 and dn(Af - Lhi[k, f]) < d0_lo:
            val = dn(val + bin_value(umode, kappa, k, e, f, Ae, Af, abar, 0.0, d0_lo, d0_hi, rmin, dstep, delta, xc, yc,
                                     geo, nstrip, nring, Llo, Lhi, mm, om_hi, rad, wk, res, stats))
        if not proper:
            continue
        # ---- bins i = n, n-1, ..., 1 from the top; d_i = mlo[k] - (n - i) dbin, d_0 = nu_hi
        cf = up(up(2.0 * z1 + up(mlo[k] / kappa)) + up(ratio_hi * sig_hi))     # A_f = max(mu_f, cf - d_{i-1})
        ce = up(2.0 * z1 + up(nu_hi / kappa))                                  # A_e = max(mu_e, ce - d_{i-1})
        d_out = mlo[k]
        m = 0
        while d_out > nu_hi:
            m += 1
            d_in = mlo[k] - m * dbin                     # any double below d_out can serve as the edge
            if not (d_in < d_out):
                break
            if d_in < nu_hi:
                d_in = nu_hi
            Af = max(mm[f], up(cf - d_in))
            Ae = max(mm[e], up(ce - d_in))
            if dn(Af - Lhi[k, f]) >= d_out:
                break                                    # the disk B(v_k, d_out) is covered in this bin and in all lower bins
            d_union = up(d_out + sig_hi)
            val = dn(val + bin_value(umode, kappa, k, e, f, Ae, Af, abar, d_in, d_out, d_union, rmin, dstep, delta, xc, yc,
                                     geo, nstrip, nring, Llo, Lhi, mm, om_hi, rad, wk, res, stats))
            d_out = d_in
    return val

@njit(parallel=True, cache=True)
def T3j_lower_u(kappa, c, kxy, zeta_edges, dstep, dbin, nstrip, nring, umode):
    """
    Lower bound for the high part of T3: triples with two closed vertices, at least two outside points within m_q of
    the open vertex q, and d_3(q) >= n_q.  Cells of side h = 2^-(kxy+1) in z = (xi, eta) inside D, zeta cells from
    zeta_edges, strips of width dstep in tau_e, bins of width dbin in delta = d_3(q)/r, nstrip strips per union area
    in the strip bound, nring rings per free area in the ring sums.  umode as in the module docstring.
    Requires c <= 0 and 0 < kappa < 1.  For other values, and for another value of umode, the routine returns 0,
    a valid lower bound.
    """
    if not (umode == 0 or umode == 1 or umode == 2):
        return 0.0
    if not (kappa > 0.0 and kappa < 1.0 and c <= 0.0):
        return 0.0
    n_xy = 1 << kxy
    h = 0.5 / n_xy
    delta = up(h * SQRT2_HALF_HI)
    n_eta = int(0.8660254037844387 / h) + 1
    nz = zeta_edges.shape[0] - 1
    acc = np.zeros(n_eta)
    for ie in prange(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        tot = 0.0
        rad = np.zeros(3); geo = np.zeros(16); stats = np.zeros(6)
        mm = np.zeros(3); mlo = np.zeros(3); om_hi = np.zeros(3); om_lo = np.zeros(3)
        Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3))
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            xc = 0.5 * (x0 + x1)
            yc = 0.5 * (e0 + e1)
            cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om_hi, om_lo)
            if umode >= 1:
                union_geometry(xc, yc, geo)
            wcell = dn(h * h)
            for iz in range(nz):
                z0 = zeta_edges[iz]
                z1 = zeta_edges[iz + 1]
                wz = dn(wcell * dn(z1 - z0))
                v = psi3j_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo,
                                 rad, umode, geo, stats)
                tot = dn(tot + dn(wz * v))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)

# ---------------------------------------------------------------- low part: d_3(q) < n_q
@njit(cache=True)
def psi3j_low_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad,
                     umode, geo, stats):
    """
    Value of one cell for the low part: a lower bound, valid for every z in D within delta of (xc, yc) and every
    zeta in [z0, z1], of  sum over the open vertex k of  int_{rmin(zeta)}^inf 2 r^4 P_k(r, zeta) dr,  where P_k is the
    probability that, for the triangle of size r, v_e and v_f are closed, at least three Poisson points lie within
    n_k of v_k, and the term exceeds x = 2 kappa r zeta + c.  The caller applies the factor kappa.
    Bin edges for a point z of the cell: delta_i(z) = g_i + nu_k(z) - Llo[k, e] with g_m = Llo[k, e] and
    g_i = g_m - (m - i) dbin > 0; the range below the lowest edge is not used.  The thresholds of a bin are those of
    its lower edge delta_{i-1}(z).  In each bin only the quadrant {tau_e > s0, tau_f > A_f}
    is used, with exactly three Poisson points in the free part of B(v_k, delta_i), not all in the free part of
    B(v_k, delta_{i-1}):  probability >= r^6 (1/6) R (3 L^2 + 3 L R + R^2) exp(-r^2 U).  dstep is not used.
    """
    if not (umode == 0 or umode == 1 or umode == 2) or not (dbin > 0.0):
        return 0.0
    mc = -c
    if mc > 0.0:
        if z0 <= 0.0:
            return 0.0
        rmin = up(mc / dn((2.0 * kappa) * z0))
    else:
        rmin = 0.0
    ratio_hi = up(up(1.0 - kappa) / kappa)
    wk = np.zeros(2)
    res = np.zeros(2)
    val = 0.0
    for k in range(3):
        if k == 0:
            f = 1; e = 2
        elif k == 1:
            f = 0; e = 2
        else:
            f = 1; e = 0
        nu_hi = Lhi[k, e]
        nu_lo = Llo[k, e]
        if not (nu_lo > 0.0):
            continue
        abar = up(2.0 * z1 + up(Lhi[e, f] / kappa))
        sig_hi = up(nu_hi - nu_lo)                       # upper bound of the shift nu_k(z) - Llo[k, e]
        cf = up(2.0 * z1 + up(mm[k] / kappa))                                  # A_f = max(mu_f, cf - g_{i-1})
        ce = up(up(2.0 * z1 + up(nu_lo / kappa)) + up(ratio_hi * sig_hi))      # A_e = max(mu_e, ce - g_{i-1})
        g_out = nu_lo
        m = 0
        while g_out > 0.0:
            m += 1
            g_in = nu_lo - m * dbin
            if not (g_in < g_out) or not (g_in > 0.0):
                break                                    # the last partial bin above 0 is not used
            Af = max(mm[f], up(cf - g_in))
            Ae = max(mm[e], up(ce - g_in))
            if dn(Af - Lhi[k, f]) >= g_out:
                break                                    # B(v_k, g_out) is covered in this bin and in all lower bins
            s0 = up(abar - Af)
            if s0 < Ae:
                s0 = Ae
            free_LR(umode, k, e, f, s0, Af, g_in, g_out, delta, xc, yc, geo, Llo, Lhi, om_hi, nring, rad, wk, res)
            L = res[0]; R = res[1]
            poly = dn(dn(dn(3.0 * dn(L * L)) + dn(3.0 * dn(L * R))) + dn(R * R))
            w = dn(dn(R * poly) / 6.0)
            if w > 0.0:
                rad[e] = s0; rad[f] = Af; rad[k] = up(g_out + sig_hi)
                U0 = U3_any(umode if umode < 2 else 1, rad[0], rad[1], up(rad[2] + delta), xc, yc, geo, nstrip, stats)
                q0 = dn(w * I11lo_any(umode, U0, rmin))
                if q0 > 0.0:      # a term that is not positive is replaced by 0
                    val = dn(val + q0)
            g_out = g_in
    return val

@njit(parallel=True, cache=True)
def T3j_low_lower_u(kappa, c, kxy, zeta_edges, dstep, dbin, nstrip, nring, umode):
    """
    Lower bound for the low part of T3: triples with two closed vertices and at least three outside points within
    n_q of the open vertex q (then d_3(q) < n_q).  Same grids and arguments as T3j_lower_u; dstep is not used.
    The events of this routine and of T3j_lower_u are disjoint, so the sum of the two values, rounded downward, is
    a lower bound for T3.
    """
    if not (umode == 0 or umode == 1 or umode == 2):
        return 0.0
    if not (kappa > 0.0 and kappa < 1.0 and c <= 0.0):
        return 0.0
    n_xy = 1 << kxy
    h = 0.5 / n_xy
    delta = up(h * SQRT2_HALF_HI)
    n_eta = int(0.8660254037844387 / h) + 1
    nz = zeta_edges.shape[0] - 1
    acc = np.zeros(n_eta)
    for ie in prange(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        tot = 0.0
        rad = np.zeros(3); geo = np.zeros(16); stats = np.zeros(6)
        mm = np.zeros(3); mlo = np.zeros(3); om_hi = np.zeros(3); om_lo = np.zeros(3)
        Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3))
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            xc = 0.5 * (x0 + x1)
            yc = 0.5 * (e0 + e1)
            cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om_hi, om_lo)
            if umode >= 1:
                union_geometry(xc, yc, geo)
            wcell = dn(h * h)
            for iz in range(nz):
                z0 = zeta_edges[iz]
                z1 = zeta_edges[iz + 1]
                wz = dn(wcell * dn(z1 - z0))
                v = psi3j_low_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, nstrip, nring, Llo, Lhi, mm, mlo, om_hi,
                                     om_lo, rad, umode, geo, stats)
                tot = dn(tot + dn(wz * v))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)
