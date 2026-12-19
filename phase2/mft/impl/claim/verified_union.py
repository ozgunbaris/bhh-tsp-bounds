"""
Upper bound for the area of the union of three disks with exact formulas and outward rounding.

Disks: B1 = B((0,0), r1), B2 = B((1,0), r2), B3 = B((cx,cy), r3) with cy > 0.
The routine union3_upper_exact decides, by inequalities that are certified with interval arithmetic,
which of the following cases holds, and uses the exact area formula of that case:

  N  a disk contains another disk: the contained disk is removed (the union does not change);
     two disks: area = pi ra^2 + pi rb^2 - lens(a,b);  one disk: pi r^2.
  C  the circle of one disk k is covered by the other two disks: then B_k lies in their union and
     area = pi ri^2 + pi rj^2 - lens(i,j).
  L  the lens B_i n B_j lies in the third disk B_k: area = pi (ri^2 + rj^2 + rk^2) - lens(i,k) - lens(j,k).
  G  generic case: for every pair of circles, the intersection point on the side of the third centre lies in
     the open third disk and the other intersection point (the outer point P_ab) lies outside the closed third
     disk.  Then on each circle the two covered arcs overlap in one arc on the side of the triangle and neither
     contains the other, and the boundary of the union consists of three arcs that join the three outer points
     P12, P13, P23.  Green's formula gives
        area = (1/2) sum_a r_a^2 E_a + (1/2)(Y23 - Y12) + (1/2)[cx (Y13 - Y23) - cy (X13 - X23)],
        E_a = 2 pi - omega_a - phi_ab - phi_ac   (exposed angle of circle a),
     where omega_a is the angle of the triangle of centres at v_a and phi_ab is the half-angle of the arc of
     circle a inside B_b:  cos(phi_ab) = (l_ab^2 + r_a^2 - r_b^2) / (2 l_ab r_a).
If no case can be certified (configurations within rounding distance of a boundary between cases, a pair of
disjoint disks, or three disks without a common point), the routine falls back to union3_upper_any: the strip
bound verified.union3_upper_fast when its hypotheses hold (radii at most 8, third centre in the unit square, at
least one strip), and the sum of the three disk areas otherwise.  The fallback is therefore valid for all inputs.

Notation for arcs on circle a: the two covered arcs are centred at the directions of the other two centres,
which are omega_a apart.  They overlap on the near side iff phi_ab + phi_ac > omega_a, they cover the circle iff
phi_ab + phi_ac >= 2 pi - omega_a, and the arc of b lies in the arc of c iff omega_a + phi_ab <= phi_ac.
"""
import math
import numpy as np
from numba import njit
from verified import up, dn, PI_LO, PI_HI, acos_lo, acos_hi, lens_bounds, union3_upper_fast, cov_angle_hi, angle_hi
from verified_ext import cov_angle_lo, angle_lo

# ---------------------------------------------------------------- interval helpers (lo, hi) with outward rounding
@njit(inline='always')
def iadd(alo, ahi, blo, bhi):
    return dn(alo + blo), up(ahi + bhi)

@njit(inline='always')
def isub(alo, ahi, blo, bhi):
    return dn(alo - bhi), up(ahi - blo)

@njit(inline='always')
def imul(alo, ahi, blo, bhi):
    p1 = alo * blo; p2 = alo * bhi; p3 = ahi * blo; p4 = ahi * bhi
    return dn(min(min(p1, p2), min(p3, p4))), up(max(max(p1, p2), max(p3, p4)))

@njit(inline='always')
def isqr(alo, ahi):
    """interval of x^2 for x in [alo, ahi]"""
    if alo >= 0.0:
        return dn(alo * alo), up(ahi * ahi)
    if ahi <= 0.0:
        return dn(ahi * ahi), up(alo * alo)
    m = max(-alo, ahi)
    return 0.0, up(m * m)

@njit(inline='always')
def idiv_pos(alo, ahi, blo, bhi):
    """interval of a/b for b in [blo, bhi] with blo > 0"""
    q1 = alo / blo; q2 = alo / bhi; q3 = ahi / blo; q4 = ahi / bhi
    return dn(min(min(q1, q2), min(q3, q4))), up(max(max(q1, q2), max(q3, q4)))

# ---------------------------------------------------------------- geometry of the centres
@njit(cache=True)
def union_geometry(cx, cy, geo):
    """
    geo[0:2] = bounds of l13^2, geo[2:4] = bounds of l23^2, geo[4:6] = bounds of l13, geo[6:8] = bounds of l23,
    geo[8:10], geo[10:12], geo[12:14] = bounds of the angles of the triangle (0,0), (1,0), (cx,cy) at the three vertices,
    geo[14:16] = bounds of cx - 1.
    """
    x2lo, x2hi = isqr(cx, cx)
    y2lo, y2hi = isqr(cy, cy)
    dxlo, dxhi = isub(cx, cx, 1.0, 1.0)
    d2lo, d2hi = isqr(dxlo, dxhi)
    s13lo, s13hi = iadd(x2lo, x2hi, y2lo, y2hi)
    s23lo, s23hi = iadd(d2lo, d2hi, y2lo, y2hi)
    if s13lo < 0.0:
        s13lo = 0.0
    if s23lo < 0.0:
        s23lo = 0.0
    l13lo = dn(math.sqrt(s13lo)); l13hi = up(math.sqrt(s13hi))
    l23lo = dn(math.sqrt(s23lo)); l23hi = up(math.sqrt(s23hi))
    if l13lo < 0.0:
        l13lo = 0.0
    if l23lo < 0.0:
        l23lo = 0.0
    geo[0] = s13lo; geo[1] = s13hi; geo[2] = s23lo; geo[3] = s23hi
    geo[4] = l13lo; geo[5] = l13hi; geo[6] = l23lo; geo[7] = l23hi
    geo[8] = angle_lo(1.0, 1.0, l13lo, l13hi, l23lo, l23hi); geo[9] = angle_hi(1.0, 1.0, l13lo, l13hi, l23lo, l23hi)
    geo[10] = angle_lo(1.0, 1.0, l23lo, l23hi, l13lo, l13hi); geo[11] = angle_hi(1.0, 1.0, l23lo, l23hi, l13lo, l13hi)
    geo[12] = angle_lo(l13lo, l13hi, l23lo, l23hi, 1.0, 1.0); geo[13] = angle_hi(l13lo, l13hi, l23lo, l23hi, 1.0, 1.0)
    geo[14] = dxlo; geo[15] = dxhi

@njit(cache=True)
def disk_hi(r):
    """upper bound for pi r^2"""
    return up(PI_HI * up(r * r))

@njit(cache=True)
def union2_hi(ra, rb, l_hi):
    """upper bound for the area of the union of two disks whose centres are at distance at most l_hi"""
    lo, _ = lens_bounds(ra, rb, l_hi)          # the lens area does not increase with the distance
    return up(up(disk_hi(ra) + disk_hi(rb)) - lo)

@njit(cache=True)
def union3_upper_any(r1, r2, r3, cx, cy, nstrip):
    """
    Upper bound for the area of the union that needs no case analysis.
    The error analysis of verified.union3_upper_fast assumes radii of at most 8 and coordinates of the third
    centre between 0 and 1.  When these hypotheses hold and nstrip >= 1, the strip bound is returned.
    Otherwise the sum of upper bounds for the three disk areas is returned, which bounds the union in every case.
    """
    if (0.0 < r1 <= 8.0 and 0.0 < r2 <= 8.0 and 0.0 < r3 <= 8.0
            and 0.0 <= cx <= 1.0 and 0.0 <= cy <= 1.0 and nstrip >= 1):
        return union3_upper_fast(r1, r2, r3, cx, cy, nstrip)
    return up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3))

@njit(cache=True)
def union3_upper_exact(r1, r2, r3, cx, cy, geo, nstrip, stats):
    """
    Upper bound for the area of B((0,0),r1) u B((1,0),r2) u B((cx,cy),r3); geo from union_geometry(cx, cy).
    stats (length 6) counts the cases: 0 one disk, 1 two disks, 2 circle covered, 3 lens inside, 4 generic, 5 fallback.
    Requires r1, r2, r3 > 0 and cy > 0.
    """
    R = (r1, r2, r3)
    # distance bounds: pair index 0 = (1,2), 1 = (1,3), 2 = (2,3)
    Llo = (1.0, geo[4], geo[6])
    Lhi = (1.0, geo[5], geo[7])
    # ---- case N: certified containment  B_b in B_a  iff  r_a >= r_b + l_ab
    alive0 = True; alive1 = True; alive2 = True
    # pairs: (0,1) -> Lhi[0], (0,2) -> Lhi[1], (1,2) -> Lhi[2]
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
    # a removed disk lies in a disk that is itself alive or lies in an alive disk, so the union is unchanged
    n_alive = (1 if alive0 else 0) + (1 if alive1 else 0) + (1 if alive2 else 0)
    if n_alive == 1:
        stats[0] += 1
        if alive0:
            return disk_hi(r1)
        if alive1:
            return disk_hi(r2)
        return disk_hi(r3)
    if n_alive == 2:
        stats[1] += 1
        if not alive2:
            return union2_hi(r1, r2, Lhi[0])
        if not alive1:
            return union2_hi(r1, r3, Lhi[1])
        return union2_hi(r2, r3, Lhi[2])
    # ---- three disks: every pair must intersect properly (certified), otherwise fall back
    ok = True
    if not (up(abs(r1 - r2)) < Llo[0] and Lhi[0] < dn(r1 + r2)):
        ok = False
    if not (up(abs(r1 - r3)) < Llo[1] and Lhi[1] < dn(r1 + r3)):
        ok = False
    if not (up(abs(r2 - r3)) < Llo[2] and Lhi[2] < dn(r2 + r3)):
        ok = False
    if not ok:
        stats[5] += 1
        return union3_upper_any(r1, r2, r3, cx, cy, nstrip)
    two_pi_hi = 2.0 * PI_HI
    w1lo = geo[8]; w1hi = geo[9]; w2lo = geo[10]; w2hi = geo[11]; w3lo = geo[12]; w3hi = geo[13]
    r1lo, r1hi = isqr(r1, r1); r2lo, r2hi = isqr(r2, r2); r3lo, r3hi = isqr(r3, r3)
    # ---- case G, certified with the intersection points.
    # For each pair of circles the two intersection points are mirror images in the line of the two centres.
    # "inner" = the one on the side of the third centre, "outer" = the other one.  If for every pair the inner
    # point lies in the open third disk and the outer point outside the closed third disk, then on every circle
    # each of the two covered arcs has exactly one end point in the other arc.  The exposed part of the circle is
    # then one arc between the two outer points, of angle E_a = 2 pi - omega_a - phi_ab - phi_ac.
    g = True
    Y12lo = 0.0; Y12hi = 0.0; X13lo = 0.0; X13hi = 0.0; Y13lo = 0.0; Y13hi = 0.0
    X23lo = 0.0; X23hi = 0.0; Y23lo = 0.0; Y23hi = 0.0
    # pair (1,2): points (t, +-u),  t = (1 + r1^2 - r2^2)/2,  u = sqrt(r1^2 - t^2);  third centre (cx, cy), cy > 0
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
        # inner point (t, u): squared distance to (cx, cy) must be below r3^2
        eylo, eyhi = isub(ulo, uhi, cy, cy)
        eylo, eyhi = isqr(eylo, eyhi)
        _, dist_hi = iadd(exlo, exhi, eylo, eyhi)
        # outer point (t, -u): squared distance must be above r3^2
        fylo, fyhi = isub(Y12lo, Y12hi, cy, cy)
        fylo, fyhi = isqr(fylo, fyhi)
        dist_lo, _ = iadd(exlo, exhi, fylo, fyhi)
        if not (dist_hi < r3lo and dist_lo > r3hi):
            g = False
    if g:
        # pair (1,3): direction (cx, cy)/l;  t = (l^2 + r1^2 - r3^2)/(2 l^2),  u = sqrt(r1^2/l^2 - t^2)
        # outer point (t cx - u cy, t cy + u cx) (left of the line from v1 to v3), inner point (t cx + u cy, t cy - u cx)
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
            # third centre (1, 0), radius r2
            alo, ahi = isub(ixlo, ixhi, 1.0, 1.0); alo, ahi = isqr(alo, ahi); blo, bhi = isqr(iylo, iyhi)
            _, dist_hi = iadd(alo, ahi, blo, bhi)
            alo, ahi = isub(X13lo, X13hi, 1.0, 1.0); alo, ahi = isqr(alo, ahi); blo, bhi = isqr(Y13lo, Y13hi)
            dist_lo, _ = iadd(alo, ahi, blo, bhi)
            if not (dist_hi < r2lo and dist_lo > r2hi):
                g = False
    if g:
        # pair (2,3): direction (dx, cy)/l with dx = cx - 1;  t = (l^2 + r2^2 - r3^2)/(2 l^2),  u = sqrt(r2^2/l^2 - t^2)
        # outer point (1 + t dx + u cy, t cy - u dx) (right of the line from v2 to v3), inner point (1 + t dx - u cy, t cy + u dx)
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
            # third centre (0, 0), radius r1
            alo, ahi = isqr(ixlo, ixhi); blo, bhi = isqr(iylo, iyhi)
            _, dist_hi = iadd(alo, ahi, blo, bhi)
            alo, ahi = isqr(X23lo, X23hi); blo, bhi = isqr(Y23lo, Y23hi)
            dist_lo, _ = iadd(alo, ahi, blo, bhi)
            if not (dist_hi < r1lo and dist_lo > r1hi):
                g = False
    if g:
        stats[4] += 1
        p12lo = cov_angle_lo(Llo[0], Lhi[0], r1, r2); p21lo = cov_angle_lo(Llo[0], Lhi[0], r2, r1)
        p13lo = cov_angle_lo(Llo[1], Lhi[1], r1, r3); p31lo = cov_angle_lo(Llo[1], Lhi[1], r3, r1)
        p23lo = cov_angle_lo(Llo[2], Lhi[2], r2, r3); p32lo = cov_angle_lo(Llo[2], Lhi[2], r3, r2)
        E1 = up(two_pi_hi - dn(dn(w1lo + p12lo) + p13lo))
        E2 = up(two_pi_hi - dn(dn(w2lo + p21lo) + p23lo))
        E3 = up(two_pi_hi - dn(dn(w3lo + p31lo) + p32lo))
        arcs = up(up(up(r1hi * E1) + up(r2hi * E2)) + up(r3hi * E3))
        # Q = (Y23 - Y12) + cx (Y13 - Y23) - cy (X13 - X23)
        alo, ahi = isub(Y23lo, Y23hi, Y12lo, Y12hi)
        blo, bhi = isub(Y13lo, Y13hi, Y23lo, Y23hi)
        blo, bhi = imul(blo, bhi, cx, cx)
        clo, chi = isub(X13lo, X13hi, X23lo, X23hi)
        clo, chi = imul(clo, chi, cy, cy)
        qlo, qhi = iadd(alo, ahi, blo, bhi)
        qlo, qhi = isub(qlo, qhi, clo, chi)
        return up(0.5 * up(arcs + qhi))
    # ---- cases C and L, certified with angle bounds
    p12lo = cov_angle_lo(Llo[0], Lhi[0], r1, r2); p12hi = cov_angle_hi(Llo[0], Lhi[0], r1, r2)
    p21lo = cov_angle_lo(Llo[0], Lhi[0], r2, r1); p21hi = cov_angle_hi(Llo[0], Lhi[0], r2, r1)
    p13lo = cov_angle_lo(Llo[1], Lhi[1], r1, r3); p13hi = cov_angle_hi(Llo[1], Lhi[1], r1, r3)
    p31lo = cov_angle_lo(Llo[1], Lhi[1], r3, r1); p31hi = cov_angle_hi(Llo[1], Lhi[1], r3, r1)
    p23lo = cov_angle_lo(Llo[2], Lhi[2], r2, r3); p23hi = cov_angle_hi(Llo[2], Lhi[2], r2, r3)
    p32lo = cov_angle_lo(Llo[2], Lhi[2], r3, r2); p32hi = cov_angle_hi(Llo[2], Lhi[2], r3, r2)
    # case C: circle k covered by the other two disks  iff  phi_ki + phi_kj >= 2 pi - omega_k
    if dn(p12lo + p13lo) >= up(two_pi_hi - w1lo):
        stats[2] += 1
        return union2_hi(r2, r3, Lhi[2])
    if dn(p21lo + p23lo) >= up(two_pi_hi - w2lo):
        stats[2] += 1
        return union2_hi(r1, r3, Lhi[1])
    if dn(p31lo + p32lo) >= up(two_pi_hi - w3lo):
        stats[2] += 1
        return union2_hi(r1, r2, Lhi[0])
    # case L: lens of (i,j) inside B_k  iff  omega_i + phi_ij <= phi_ik  and  omega_j + phi_ji <= phi_jk
    if up(w1hi + p12hi) <= p13lo and up(w2hi + p21hi) <= p23lo:          # lens(1,2) in B3
        stats[3] += 1
        l13, _ = lens_bounds(r1, r3, Lhi[1]); l23, _ = lens_bounds(r2, r3, Lhi[2])
        return up(up(up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3)) - l13) - l23)
    if up(w1hi + p13hi) <= p12lo and up(w3hi + p31hi) <= p32lo:          # lens(1,3) in B2
        stats[3] += 1
        l12, _ = lens_bounds(r1, r2, Lhi[0]); l23, _ = lens_bounds(r2, r3, Lhi[2])
        return up(up(up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3)) - l12) - l23)
    if up(w2hi + p23hi) <= p21lo and up(w3hi + p32hi) <= p31lo:          # lens(2,3) in B1
        stats[3] += 1
        l12, _ = lens_bounds(r1, r2, Lhi[0]); l13, _ = lens_bounds(r1, r3, Lhi[1])
        return up(up(up(up(disk_hi(r1) + disk_hi(r2)) + disk_hi(r3)) - l12) - l13)
    stats[5] += 1
    return union3_upper_any(r1, r2, r3, cx, cy, nstrip)
