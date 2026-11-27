"""
Lower bound, with directed rounding, for the mean Mbar = E^o[M(o)] of the local degree term
    M(u) = (1/2) [ min over ordered pairs i != j of ( w(u,p_i) - w(p_i,p_j) ) ]_+ ,   N3(u) = {p1, p2, p3}.

Mathematics: explore/deg_impl/draft_section_degree.tex.  Conventions of cert/verified_ext_u3.py: every floating-point
operation is followed by a step to the neighbouring double in the safe direction, no fastmath flag is used, terms
that are not positive are dropped, and the routines return 0 for arguments outside their range.
The elementary enclosures come from the files verified.py, verified_ext.py and verified_union.py of this folder.

Production copy of explore/deg_impl/verified_deg.py (sha256 b64ee0654ca0e8cb6c5582cb63d15c3381a5789a476223fd7ff7fdb8556a53bf)
with the corrections F1 and F2 of explore/deg_rev_code/REPORT.md; neither changes a computed value:
  F1  every iteration of the parallel loop of M_lower sets a completion flag as its last statement, and M_lower
      returns the number of set flags in stats_out[3] (run_deg.py stops when it differs from the number of first
      squares of the range);
  F2  atan_hi returns 0 only for z == 0 and the upper bound pi/2 for every other argument that fails z > 0 (NaN,
      negative numbers).
The import path is this folder instead of cert_copy.

Formula.  u = o, p3 = (D, 0), p_j = D xi_j, level x = 2 kappa D eta, t = -c / (kappa D).  With
    sigma_j = 2 eta + |xi_j| / kappa - 1 + t,   sigmabar_j = 1 + beta_j / kappa - 2 eta,
    beta_j = min_{i != j} (|xi_i - xi_j| - |xi_i|),
the event {2M > x} is { sigma_j < d3(p_j)/D < sigmabar_j, j = 1,2,3 }, and
    Mbar = (pi kappa / 2) int_0^inf deta int int_{B x B} dxi1 dxi2 int_0^inf 2 D^6 P_D(event, B(o,D) empty) dD.

Cell of the sum.  Squares A1, A2 of side h with centres a1, a2 for xi1, xi2 (delta = h sqrt(2)/2), a level cell
[z0, z1] of eta and, for c < 0, a size bin [D0, D1], on which t <= -c / (kappa D0).  The cell event is
    E' = { N(B(a_j, rl_j) - B0) <= kl_j  and  N(B(a_j, ru_j) - B0) >= ku_j + 1,  j = 1, 2, 3 },   B0 = B(o,1),
with rl_j = sup sigma_j + delta_j, ru_j = inf sigmabar_j - delta_j (delta_3 = 0), kl_j = 2 - (largest possible number
of points of Q within the lower radius), ku_j = 2 - (number of points of Q that are within the upper radius for
every point of the cell).  E' is contained in the event of every point of the cell.  Its probability is a signed
sum of eight terms; each term is the probability that three disks contain at most k_1, k_2, k_3 points outside
B0, which is a polynomial in the areas of the seven atoms times a function of the union area.  A cell is dropped
(value 0) when ku_j > kl_j or ru_j < rl_j for some j, or when the lower bound of the signed sum is not positive.

Areas.  The union of at most four disks is enclosed from below and from above by the power-diagram formula
    area = sum_i (1/2) r_i^2 m_i + sum_{i<k} (1/2) d_ik L_ik
(Lemma "power" of the draft): m_i is the angular measure of circle i outside the other disks and L_ik the length
of the part of the common chord of the circles i, k on which no third disk has a smaller power.  All terms are
nonnegative, and each is monotone in quantities that the code encloses by intervals.

Routines.
  M_lower(kappa, c, k, zeta_edges, tstep, ia0, ia1, stats)   the cell sum (lower bound of Mbar when ia0 = 0 and ia1 = -1);
                                                        zeta_edges holds the edges of the level cells of eta;
                                                        stats needs at least 4 entries (stats[3]: completed squares)
  single_cell(...)                                     the value of one cell, for tests
  union_enclosure(cx, cy, r, n, out)                   lower and upper bound of the area of a union of n <= 4 disks
"""
import math
import os
import sys
import numpy as np
from numba import njit, prange

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))      # the files of cert/ next to this file
from verified import up, dn, PI_LO, PI_HI, SQRT2_HALF_HI, expneg
from verified_ext import pow_m72_lo, pow_m72_hi
from verified_union import iadd, isub, imul, isqr, idiv_pos

TWO_PI_LO = 2.0 * PI_LO          # exact doubling
TWO_PI_HI = 2.0 * PI_HI
HALF_PI_LO = 0.5 * PI_LO
HALF_PI_HI = 0.5 * PI_HI
BIG = 1e300                      # stands for an infinite upper end of a size bin


# =============================================================================== arctangent and arccosine
# The routines of cert/verified.py sum 24 terms of the series of the arctangent for arguments up to 0.3.  The
# routines below halve the angle until the argument is at most 1/16 and sum 8 or 7 terms; they are about twice as
# fast.  atan z = sum_{n >= 0} (-1)^n z^(2n+1) / (2n+1); the terms decrease in absolute value for 0 <= z < 1, so a
# partial sum that ends with a negative term is a lower bound and one that ends with a positive term an upper bound.
@njit(cache=True)
def atan_lo(z):
    """lower bound for atan(z), z >= 0 an exact double"""
    if not (z > 0.0):
        return 0.0
    if z > 1e100:
        r = dn(HALF_PI_LO - up(1.0 / z))             # atan z = pi/2 - atan(1/z) >= pi/2 - 1/z
        return r if r > 0.0 else 0.0
    k = 0
    while z > 0.0625 and k < 80:
        d = up(1.0 + up(math.sqrt(up(1.0 + up(z * z)))))
        z = dn(z / d)                                # lower bound of z / (1 + sqrt(1 + z^2)), increasing in z
        k += 1
    if not (z > 0.0) or z > 0.0625:
        return 0.0
    wlo = dn(z * z)
    if wlo < 0.0:
        wlo = 0.0
    whi = up(z * z)
    # S_7 = c0 - w (c1 - w (c2 - w (c3 - w (c4 - w (c5 - w (c6 - w c7)))))),  c_n = 1 / (2n + 1)
    b = up(1.0 / 15.0)                                  # upper bound of b7
    b = dn(dn(1.0 / 13.0) - up(whi * b))                # lower bound of b6
    b = up(up(1.0 / 11.0) - dn(wlo * b))                # upper bound of b5
    b = dn(dn(1.0 / 9.0) - up(whi * b))                 # lower bound of b4
    b = up(up(1.0 / 7.0) - dn(wlo * b))                 # upper bound of b3
    b = dn(dn(1.0 / 5.0) - up(whi * b))                 # lower bound of b2
    b = up(up(1.0 / 3.0) - dn(wlo * b))                 # upper bound of b1
    b = dn(1.0 - up(whi * b))                           # lower bound of b0
    r = dn(z * b)
    if not (r > 0.0):
        return 0.0
    for _ in range(k):
        r = r * 2.0                                     # exact
    return r


@njit(cache=True)
def atan_hi(z):
    """upper bound for atan(z), z >= 0 an exact double; pi/2 (rounded upward) for a NaN or negative argument"""
    if not (z > 0.0):
        # correction F2: 0 is the bound only for z = 0 (also -0.0); pi/2 bounds atan of every real number, and it is
        # returned for every other argument that fails z > 0, a NaN included
        return 0.0 if z == 0.0 else HALF_PI_HI
    if z > 1e100:
        return HALF_PI_HI
    k = 0
    while z > 0.0625 and k < 80:
        d = dn(1.0 + dn(math.sqrt(dn(1.0 + dn(z * z)))))
        z = up(z / d)
        k += 1
    if z > 0.0626:
        return HALF_PI_HI
    wlo = dn(z * z)
    if wlo < 0.0:
        wlo = 0.0
    whi = up(z * z)
    # S_6 = c0 - w (c1 - w (c2 - w (c3 - w (c4 - w (c5 - w c6)))))
    b = up(1.0 / 13.0)                                  # upper bound of b6
    b = dn(dn(1.0 / 11.0) - up(whi * b))                # lower bound of b5
    b = up(up(1.0 / 9.0) - dn(wlo * b))                 # upper bound of b4
    b = dn(dn(1.0 / 7.0) - up(whi * b))                 # lower bound of b3
    b = up(up(1.0 / 5.0) - dn(wlo * b))                 # upper bound of b2
    b = dn(dn(1.0 / 3.0) - up(whi * b))                 # lower bound of b1
    b = up(1.0 - dn(wlo * b))                           # upper bound of b0
    r = up(z * b)
    for _ in range(k):
        r = r * 2.0
    return r if r < HALF_PI_HI else HALF_PI_HI


@njit(cache=True)
def acos_lo(v):
    """lower bound for acos(v'), valid for every v' <= v;  acos v = 2 atan sqrt((1 - v) / (1 + v))"""
    if v >= 1.0:
        return 0.0
    if v <= -1.0:
        return PI_LO
    num = dn(1.0 - v)
    den = up(1.0 + v)
    q = dn(num / den)
    if not (q > 0.0):
        return 0.0
    z = dn(math.sqrt(q))
    r = 2.0 * atan_lo(z)
    return r if r < PI_LO else PI_LO


@njit(cache=True)
def acos_hi(v):
    """upper bound for acos(v'), valid for every v' >= v"""
    if v >= 1.0:
        return 0.0
    den = dn(1.0 + v)
    if not (den > 0.0):
        return PI_HI
    num = up(1.0 - v)
    q = up(num / den)
    z = up(math.sqrt(q))
    r = 2.0 * atan_hi(z)
    return r if r < PI_HI else PI_HI


# =============================================================================== incomplete gamma functions
# sup over z >= 0 of z^(M + 5/2) exp(-z) = ((M + 5/2) / e)^(M + 5/2), the largest slope of Gamma(M + 7/2, z) in z.
# The numbers below are upper bounds of these values (checked by test_elementary.py).
DMAX = np.array([0.82, 2.43, 9.7, 48.5, 290.0, 2030.0, 16300.0])
# Upper bound of Gamma(M + 9/2) 3^-(M + 9/2) for M = 0..6 (the largest value, at M = 6, is 11.09).
GDER = 12.0


@njit(cache=True)
def gamma_complete(lo, hi):
    """lo[M] <= Gamma(7/2 + M) <= hi[M];  Gamma(7/2) = (15/8) sqrt(pi)."""
    a = dn(1.875 * dn(math.sqrt(PI_LO)))
    b = up(1.875 * up(math.sqrt(PI_HI)))
    s = 3.5
    for M in range(7):
        lo[M] = a
        hi[M] = b
        a = dn(s * a)
        b = up(s * b)
        s += 1.0


@njit(cache=True)
def gamma_seq_both(z, lo, hi):
    """
    lo[M] <= Gamma(7/2 + M, z) <= hi[M] for M = 0..6;  z >= 0 is an exact double.
      Gamma(7/2, z) = (15/8) sqrt(pi) erfc(sqrt z) + exp(-z) sqrt(z) (z^2 + (5/2) z + 15/4),
      Gamma(s + 1, z) = s Gamma(s, z) + z^s exp(-z),
      erf(x) = (2 / sqrt(pi)) exp(-x^2) sum_{n >= 0} 2^n x^(2n+1) / (1 * 3 * ... * (2n+1)).
    The series is summed until the ratio 2 z / (2n + 3) of consecutive terms is at most 1/2 and the term is below
    1e-18 times the sum; the remaining terms are then at most twice the last term.  For z > 36 the routine uses
    0 <= erfc(sqrt z) <= exp(-z).
    """
    if not (z > 0.0):
        gamma_complete(lo, hi)
        return
    xlo = dn(math.sqrt(z))
    if xlo < 0.0:
        xlo = 0.0
    xhi = up(math.sqrt(z))
    elo, ehi = expneg(z)
    if z > 36.0:
        clo = 0.0
        chi = ehi
    else:
        tlo = xlo
        thi = xhi
        slo = 0.0
        shi = 0.0
        twoz = 2.0 * z                                   # exact
        n = 0
        while n < 2000:
            slo = dn(slo + tlo)
            shi = up(shi + thi)
            den = 2.0 * n + 3.0
            tlo = dn(dn(tlo * twoz) / den)
            if tlo < 0.0:
                tlo = 0.0
            thi = up(up(thi * twoz) / den)
            n += 1
            # the ratio of the terms n + 1 and n is 2 z / (2n + 3), which decreases in n
            if twoz <= 0.5 * (2.0 * n + 3.0) and (thi <= 1e-18 * shi or thi < 1e-280):
                break
        shi = up(shi + up(2.0 * thi))                    # the term n and all later terms
        c_lo = dn(2.0 / up(math.sqrt(PI_HI)))
        c_hi = up(2.0 / dn(math.sqrt(PI_LO)))
        flo = dn(dn(c_lo * elo) * slo)
        fhi = up(up(c_hi * ehi) * shi)
        if n >= 2000:
            flo = 0.0
            fhi = 1.0
        clo = dn(1.0 - fhi)
        if clo < 0.0:
            clo = 0.0
        chi = up(1.0 - flo)
        if chi > 1.0:
            chi = 1.0
    a_lo = dn(dn(1.875 * dn(math.sqrt(PI_LO))) * clo)
    a_hi = up(up(1.875 * up(math.sqrt(PI_HI))) * chi)
    z2lo = dn(z * z)
    z2hi = up(z * z)
    plo = dn(dn(z2lo + dn(2.5 * z)) + 3.75)
    phi = up(up(z2hi + up(2.5 * z)) + 3.75)
    b_lo = dn(dn(elo * xlo) * plo)
    if b_lo < 0.0:
        b_lo = 0.0
    b_hi = up(up(ehi * xhi) * phi)
    glo = dn(a_lo + b_lo)
    ghi = up(a_hi + b_hi)
    if glo < 0.0:
        glo = 0.0
    lo[0] = glo
    hi[0] = ghi
    qlo = dn(dn(dn(z2lo * z) * xlo) * elo)               # z^(7/2) exp(-z)
    if qlo < 0.0:
        qlo = 0.0
    qhi = up(up(up(z2hi * z) * xhi) * ehi)
    s = 3.5
    for M in range(1, 7):
        glo = dn(dn(s * glo) + qlo)
        ghi = up(up(s * ghi) + qhi)
        lo[M] = glo
        hi[M] = ghi
        qlo = dn(qlo * z)
        if qlo < 0.0:
            qlo = 0.0
        qhi = up(qhi * z)
        s += 1.0


@njit(cache=True)
def g_bounds(Ulo, Uhi, gmode, D0, D1, glo, ghi, ta, tb, tc, td):
    """
    Size integrals.  G_M(U) = U^-(M+7/2) [Gamma(M+7/2, U D0^2) - Gamma(M+7/2, U D1^2)] = 2 int_{D0}^{D1} D^(6+2M) exp(-D^2 U) dD.
    glo[M] <= G_M(U) <= ghi[M] for all U in [Ulo, Uhi].  Requires 3 <= Ulo <= Uhi.
    gmode 0: D0 = 0 and D1 = infinity (complete gamma functions).
    gmode 1: 0 < D0 < D1, and D1 >= BIG means infinity.  G_M decreases in U with slope -G_(M+1)(U), and
    G_(M+1)(U) <= Gamma(M + 9/2) U^-(M + 9/2) <= GDER for U >= 3.  The routine encloses G_M(Uhi) and adds
    GDER (Uhi - Ulo) to the upper bound.  The argument z = Uhi D^2 lies in an interval [zlo, zhi] of doubles; the
    gamma functions are enclosed at zlo, and the lower bound is reduced by (zhi - zlo) DMAX[M], because the slope
    of Gamma(M + 7/2, z) in z is at most DMAX[M] in absolute value.
    """
    if gmode == 0:
        gamma_complete(ta, tb)
        plo = pow_m72_lo(Uhi)
        phi = pow_m72_hi(Ulo)
        for M in range(7):
            glo[M] = dn(ta[M] * plo)
            ghi[M] = up(tb[M] * phi)
            plo = dn(plo / Uhi)
            phi = up(phi / Ulo)
        return
    a_lo, a_hi = isqr(D0, D0)
    z1lo = dn(Uhi * a_lo)
    if z1lo < 0.0:
        z1lo = 0.0
    z1hi = up(Uhi * a_hi)
    w1 = up(z1hi - z1lo)
    gamma_seq_both(z1lo, ta, tb)                      # Gamma(s, z1) in [ta - w1 DMAX, tb]
    inf2 = not (D1 < BIG)
    w2 = 0.0
    if not inf2:
        b_lo, b_hi = isqr(D1, D1)
        z2lo = dn(Uhi * b_lo)
        if z2lo < 0.0:
            z2lo = 0.0
        z2hi = up(Uhi * b_hi)
        w2 = up(z2hi - z2lo)
        gamma_seq_both(z2lo, tc, td)                  # Gamma(s, z2) in [tc - w2 DMAX, td]
    plo = pow_m72_lo(Uhi)
    phi = pow_m72_hi(Uhi)
    wU = up(Uhi - Ulo)
    if wU < 0.0:
        wU = 0.0
    slope = up(GDER * wU)
    for M in range(7):
        first_lo = dn(ta[M] - up(w1 * DMAX[M]))
        first_hi = tb[M]
        if inf2:
            d_lo = first_lo
            d_hi = first_hi
        else:
            d_lo = dn(first_lo - td[M])
            d_hi = up(first_hi - dn(tc[M] - up(w2 * DMAX[M])))
        if d_lo < 0.0:
            d_lo = 0.0
        if d_hi < 0.0:
            d_hi = 0.0
        glo[M] = dn(d_lo * plo)
        ghi[M] = up(up(d_hi * phi) + slope)
        plo = dn(plo / Uhi)
        phi = up(phi / Uhi)


# =============================================================================== sums over counts
@njit(cache=True)
def _pw_lo(a, m):
    if m == 0:
        return 1.0
    if m == 1:
        return a
    v = 0.5 * dn(a * a)
    return v if v > 0.0 else 0.0


@njit(cache=True)
def _pw_hi(a, m):
    if m == 0:
        return 1.0
    if m == 1:
        return a
    return 0.5 * up(a * a)


@njit(cache=True)
def phi_lo(alpha, k1, k2, k3, g):
    """Lower bound of sum_m prod_T alpha_T^m_T / m_T! g[|m|] over the counts within the limits; alpha, g >= 0."""
    if k1 < 0 or k2 < 0 or k3 < 0:
        return 0.0
    tot = 0.0
    for m123 in range(0, min(k1, min(k2, k3)) + 1):
        p0 = _pw_lo(alpha[6], m123)
        for m12 in range(0, min(k1, k2) - m123 + 1):
            p1 = dn(p0 * _pw_lo(alpha[3], m12))
            for m13 in range(0, min(k1 - m123 - m12, k3 - m123) + 1):
                p2 = dn(p1 * _pw_lo(alpha[4], m13))
                for m23 in range(0, min(k2 - m123 - m12, k3 - m123 - m13) + 1):
                    p3 = dn(p2 * _pw_lo(alpha[5], m23))
                    r1 = k1 - m123 - m12 - m13
                    r2 = k2 - m123 - m12 - m23
                    r3 = k3 - m123 - m13 - m23
                    base = m123 + m12 + m13 + m23
                    for m1 in range(0, r1 + 1):
                        q1 = dn(p3 * _pw_lo(alpha[0], m1))
                        for m2 in range(0, r2 + 1):
                            q2 = dn(q1 * _pw_lo(alpha[1], m2))
                            for m3 in range(0, r3 + 1):
                                t = dn(dn(q2 * _pw_lo(alpha[2], m3)) * g[base + m1 + m2 + m3])
                                if t > 0.0:
                                    tot = dn(tot + t)
    return tot


@njit(cache=True)
def phi_hi(alpha, k1, k2, k3, g):
    """Upper bound of the same sum."""
    if k1 < 0 or k2 < 0 or k3 < 0:
        return 0.0
    tot = 0.0
    for m123 in range(0, min(k1, min(k2, k3)) + 1):
        p0 = _pw_hi(alpha[6], m123)
        for m12 in range(0, min(k1, k2) - m123 + 1):
            p1 = up(p0 * _pw_hi(alpha[3], m12))
            for m13 in range(0, min(k1 - m123 - m12, k3 - m123) + 1):
                p2 = up(p1 * _pw_hi(alpha[4], m13))
                for m23 in range(0, min(k2 - m123 - m12, k3 - m123 - m13) + 1):
                    p3 = up(p2 * _pw_hi(alpha[5], m23))
                    r1 = k1 - m123 - m12 - m13
                    r2 = k2 - m123 - m12 - m23
                    r3 = k3 - m123 - m13 - m23
                    base = m123 + m12 + m13 + m23
                    for m1 in range(0, r1 + 1):
                        q1 = up(p3 * _pw_hi(alpha[0], m1))
                        for m2 in range(0, r2 + 1):
                            q2 = up(q1 * _pw_hi(alpha[1], m2))
                            for m3 in range(0, r3 + 1):
                                tot = up(tot + up(up(q2 * _pw_hi(alpha[2], m3)) * g[base + m1 + m2 + m3]))
    return tot


# =============================================================================== arcs on a circle
@njit(cache=True)
def _sort_pieces(ps, pe, cnt):
    for a in range(1, cnt):
        s0 = ps[a]
        e0 = pe[a]
        b = a - 1
        while b >= 0 and ps[b] > s0:
            ps[b + 1] = ps[b]
            pe[b + 1] = pe[b]
            b -= 1
        ps[b + 1] = s0
        pe[b + 1] = e0


@njit(cache=True)
def outer_piece(s, e, ps, pe, cnt):
    """
    The arc is contained in the image of the real interval [s, e].  Appends at most two intervals of [0, 2 pi]
    whose union contains the image.  Returns the new count, or -1 when the arc may cover the whole circle.
    """
    if not (up(e - s) < TWO_PI_LO):
        return -1
    it = 0
    while s < 0.0 and it < 8:
        s = dn(s + TWO_PI_LO)
        e = up(e + TWO_PI_HI)
        it += 1
    while s >= TWO_PI_HI and it < 16:
        s = dn(s - TWO_PI_HI)
        e = up(e - TWO_PI_LO)
        it += 1
    if s < 0.0 or s >= TWO_PI_HI:
        return -1
    if e <= TWO_PI_LO:
        ps[cnt] = s
        pe[cnt] = e
        return cnt + 1
    ps[cnt] = s
    pe[cnt] = TWO_PI_HI
    ps[cnt + 1] = 0.0
    pe[cnt + 1] = up(e - TWO_PI_LO)
    return cnt + 2


@njit(cache=True)
def inner_piece(s, e, ps, pe, cnt):
    """
    The image of the real interval [s, e] is contained in the arc.  Appends at most two intervals of [0, 2 pi]
    that are contained in the image.  Returns the new count.
    """
    if not (e > s):
        return cnt
    it = 0
    while s < 0.0 and it < 8:
        s = up(s + TWO_PI_HI)
        e = dn(e + TWO_PI_LO)
        it += 1
    while s > TWO_PI_LO and it < 16:
        s = up(s - TWO_PI_LO)
        e = dn(e - TWO_PI_HI)
        it += 1
    if s < 0.0 or s > TWO_PI_LO or not (e > s):
        return cnt
    if e <= TWO_PI_LO:
        ps[cnt] = s
        pe[cnt] = e
        return cnt + 1
    ps[cnt] = s
    pe[cnt] = TWO_PI_LO
    cnt += 1
    e2 = dn(e - TWO_PI_HI)
    if e2 > 0.0:
        ps[cnt] = 0.0
        pe[cnt] = e2 if e2 < TWO_PI_LO else TWO_PI_LO
        cnt += 1
    return cnt


@njit(cache=True)
def measure_hi(ps, pe, cnt):
    """Upper bound of the measure of the union of the intervals [ps[i], pe[i]] in [0, 2 pi]."""
    _sort_pieces(ps, pe, cnt)
    tot = 0.0
    cur = 0.0
    for a in range(cnt):
        lo = ps[a] if ps[a] > cur else cur
        if pe[a] > lo:
            tot = up(tot + up(pe[a] - lo))
            cur = pe[a]
    return tot if tot < TWO_PI_HI else TWO_PI_HI


@njit(cache=True)
def measure_lo(ps, pe, cnt):
    """Lower bound of the measure of the union of the intervals [ps[i], pe[i]]."""
    _sort_pieces(ps, pe, cnt)
    tot = 0.0
    cur = 0.0
    for a in range(cnt):
        lo = ps[a] if ps[a] > cur else cur
        if pe[a] > lo:
            v = dn(pe[a] - lo)
            if v > 0.0:
                tot = dn(tot + v)
            cur = pe[a]
    return tot if tot > 0.0 else 0.0


@njit(cache=True)
def direction(dxlo, dxhi, dylo, dyhi, sgnx, sgny, out):
    """
    Enclosure out[0] <= phi <= out[1] of the direction angle phi in [0, 2 pi] of a vector (dx, dy) != 0 with
    dx in [dxlo, dxhi], dy in [dylo, dyhi]; sgnx, sgny are the exact signs (-1, 0, 1) of dx and dy.
    Returns False when no enclosure is found.
    """
    if sgnx == 0 and sgny == 0:
        return False
    # absolute values
    if sgnx > 0:
        axlo = dxlo; axhi = dxhi
    elif sgnx < 0:
        axlo = -dxhi; axhi = -dxlo
    else:
        axlo = 0.0; axhi = 0.0
    if sgny > 0:
        aylo = dylo; ayhi = dyhi
    elif sgny < 0:
        aylo = -dyhi; ayhi = -dylo
    else:
        aylo = 0.0; ayhi = 0.0
    if axlo < 0.0 or aylo < 0.0:
        return False
    # theta0 = angle of (|dx|, |dy|) in [0, pi/2]
    if ayhi <= axlo:
        if not (axlo > 0.0):
            return False
        t0lo = atan_lo(dn(aylo / axhi)) if aylo > 0.0 else 0.0
        t0hi = atan_hi(up(ayhi / axlo)) if ayhi > 0.0 else 0.0
    else:
        if not (aylo > 0.0):
            return False
        v_hi = atan_hi(up(axhi / aylo)) if axhi > 0.0 else 0.0
        v_lo = atan_lo(dn(axlo / ayhi)) if axlo > 0.0 else 0.0
        t0lo = dn(HALF_PI_LO - v_hi)
        t0hi = up(HALF_PI_HI - v_lo)
    if t0lo < 0.0:
        t0lo = 0.0
    if sgnx >= 0 and sgny >= 0:
        out[0] = t0lo
        out[1] = t0hi
    elif sgnx < 0 and sgny >= 0:
        out[0] = dn(PI_LO - t0hi)
        out[1] = up(PI_HI - t0lo)
    elif sgnx < 0 and sgny < 0:
        out[0] = dn(PI_LO + t0lo)
        out[1] = up(PI_HI + t0hi)
    else:
        out[0] = dn(TWO_PI_LO - t0hi)
        out[1] = up(TWO_PI_HI - t0lo)
    return True


# =============================================================================== disks at four sites
# Sites: 0 = origin, 1 = a1, 2 = a2, 3 = (1, 0).
# Disks: 0 = B(o, 1); 1, 2, 3 = lower disks at the sites 1, 2, 3; 4, 5, 6 = upper disks at the sites 1, 2, 3.
@njit(cache=True)
def site_of(d):
    if d == 0:
        return 0
    return ((d - 1) % 3) + 1


@njit(cache=True)
def site_phi(A, B, sg):
    """Enclosure of the direction angle of the vector from site A to site B (any representative modulo 2 pi)."""
    if A < B:
        return sg[A, B, 6], sg[A, B, 7]
    return dn(sg[B, A, 6] + PI_LO), up(sg[B, A, 7] + PI_HI)


@njit(cache=True)
def shape_geometry(sx, sy, sg):
    """
    sx, sy: coordinates of the four sites (exact doubles).  For A < B:
      sg[A,B,0:2] distance, sg[A,B,2:4] and sg[A,B,4:6] the unit vector from A to B, sg[A,B,6:8] its direction
      angle, sg[A,B,8] = 1 when the two sites coincide, sg[A,B,9] = 1 when the data are valid.
    """
    tmp = np.zeros(2)
    for A in range(4):
        for B in range(A + 1, 4):
            sg[A, B, 8] = 0.0
            sg[A, B, 9] = 0.0
            if sx[A] == sx[B] and sy[A] == sy[B]:
                sg[A, B, 8] = 1.0
                sg[A, B, 0] = 0.0
                sg[A, B, 1] = 0.0
                continue
            if sx[B] == sx[A]:
                dxlo = 0.0; dxhi = 0.0; sgnx = 0
            else:
                dxlo = dn(sx[B] - sx[A]); dxhi = up(sx[B] - sx[A])
                sgnx = 1 if sx[B] > sx[A] else -1
            if sy[B] == sy[A]:
                dylo = 0.0; dyhi = 0.0; sgny = 0
            else:
                dylo = dn(sy[B] - sy[A]); dyhi = up(sy[B] - sy[A])
                sgny = 1 if sy[B] > sy[A] else -1
            alo, ahi = isqr(dxlo, dxhi)
            blo, bhi = isqr(dylo, dyhi)
            slo, shi = iadd(alo, ahi, blo, bhi)
            if slo <= 0.0:
                continue
            dlo = dn(math.sqrt(slo))
            dhi = up(math.sqrt(shi))
            if not (dlo > 0.0):
                continue
            ilo = dn(1.0 / dhi)
            ihi = up(1.0 / dlo)
            nxlo, nxhi = imul(dxlo, dxhi, ilo, ihi)
            nylo, nyhi = imul(dylo, dyhi, ilo, ihi)
            if not direction(dxlo, dxhi, dylo, dyhi, sgnx, sgny, tmp):
                continue
            sg[A, B, 0] = dlo; sg[A, B, 1] = dhi
            sg[A, B, 2] = nxlo; sg[A, B, 3] = nxhi
            sg[A, B, 4] = nylo; sg[A, B, 5] = nyhi
            sg[A, B, 6] = tmp[0]; sg[A, B, 7] = tmp[1]
            sg[A, B, 9] = 1.0


@njit(cache=True)
def pair_data(i, k, sx, sy, sg, rad, pd, cont):
    """
    Data of the disks i < k at different sites A < B (both radii positive).
      cont[i,k] = 1: B_i lies in B_k (certified);  cont[k,i] = 1: B_k lies in B_i (certified).
      pd[i,k,0] = 1 when the data below are valid,
      pd[i,k,1:3]  enclosure of the half-angle of the arc of circle i inside B_k,
      pd[i,k,3:5]  the same for circle k and B_i,
      pd[i,k,5:7]  enclosure of the half-length of the common chord (0 when the circles do not cross),
      pd[i,k,7:11] enclosure of the chord end z- = b + ell n_perp (x lo, x hi, y lo, y hi),
      pd[i,k,11:15] enclosure of the chord end z+ = b - ell n_perp,  b = c_i + t n,  n_perp = (n_y, -n_x).
    Returns False when the pair has no valid data and no certified containment.
    """
    A = site_of(i)
    B = site_of(k)
    P = A if A < B else B
    Q = B if A < B else A
    ri = rad[i]
    rk = rad[k]
    cont[i, k] = 0
    cont[k, i] = 0
    pd[i, k, 0] = 0.0
    if sg[P, Q, 8] == 1.0:
        # equal centres: the smaller disk lies in the larger one; of two equal disks the first lies in the second
        if ri <= rk:
            cont[i, k] = 1
        else:
            cont[k, i] = 1
        return True
    if sg[P, Q, 9] != 1.0:
        return False
    dlo = sg[P, Q, 0]
    dhi = sg[P, Q, 1]
    if rk >= up(ri + dhi):
        cont[i, k] = 1
        return True
    if ri >= up(rk + dhi):
        cont[k, i] = 1
        return True
    ri2lo, ri2hi = isqr(ri, ri)
    rk2lo, rk2hi = isqr(rk, rk)
    d2lo, d2hi = isqr(dlo, dhi)
    qlo, qhi = isub(ri2lo, ri2hi, rk2lo, rk2hi)
    # t = signed distance from c_i to the radical line, in the direction of c_k
    nlo, nhi = iadd(d2lo, d2hi, qlo, qhi)
    tlo, thi = idiv_pos(nlo, nhi, 2.0 * dlo, 2.0 * dhi)
    clo = dn(tlo / ri)
    chi = up(thi / ri)
    pd[i, k, 1] = acos_lo(chi)
    pd[i, k, 2] = acos_hi(clo)
    # the same from c_k: t' = (d^2 + rk^2 - ri^2) / (2 d)
    mlo, mhi = isub(d2lo, d2hi, qlo, qhi)
    ulo, uhi = idiv_pos(mlo, mhi, 2.0 * dlo, 2.0 * dhi)
    clo = dn(ulo / rk)
    chi = up(uhi / rk)
    pd[i, k, 3] = acos_lo(chi)
    pd[i, k, 4] = acos_hi(clo)
    # half chord
    t2lo, t2hi = isqr(tlo, thi)
    l2lo, l2hi = isub(ri2lo, ri2hi, t2lo, t2hi)
    elllo = dn(math.sqrt(l2lo)) if l2lo > 0.0 else 0.0
    ellhi = up(math.sqrt(l2hi)) if l2hi > 0.0 else 0.0
    if elllo < 0.0:
        elllo = 0.0
    pd[i, k, 5] = elllo
    pd[i, k, 6] = ellhi
    # unit vector from the site of i to the site of k
    if A < B:
        nxlo = sg[A, B, 2]; nxhi = sg[A, B, 3]; nylo = sg[A, B, 4]; nyhi = sg[A, B, 5]
    else:
        nxlo = -sg[B, A, 3]; nxhi = -sg[B, A, 2]; nylo = -sg[B, A, 5]; nyhi = -sg[B, A, 4]
    alo, ahi = imul(tlo, thi, nxlo, nxhi)
    bxlo, bxhi = iadd(sx[A], sx[A], alo, ahi)
    alo, ahi = imul(tlo, thi, nylo, nyhi)
    bylo, byhi = iadd(sy[A], sy[A], alo, ahi)
    exlo, exhi = imul(elllo, ellhi, nylo, nyhi)        # ell n_y
    eylo, eyhi = imul(elllo, ellhi, nxlo, nxhi)        # ell n_x
    pd[i, k, 7], pd[i, k, 8] = iadd(bxlo, bxhi, exlo, exhi)
    pd[i, k, 9], pd[i, k, 10] = isub(bylo, byhi, eylo, eyhi)
    pd[i, k, 11], pd[i, k, 12] = isub(bxlo, bxhi, exlo, exhi)
    pd[i, k, 13], pd[i, k, 14] = iadd(bylo, byhi, eylo, eyhi)
    pd[i, k, 0] = 1.0
    return True


@njit(cache=True)
def third_data(i, k, m, sx, sy, rad, pd, fd):
    """fd[i,k,m,0:2] and fd[i,k,m,2:4]: enclosures of |z - c_m|^2 - r_m^2 at the chord ends z- and z+ of (i, k)."""
    C = site_of(m)
    r2lo, r2hi = isqr(rad[m], rad[m])
    alo, ahi = isub(pd[i, k, 7], pd[i, k, 8], sx[C], sx[C])
    alo, ahi = isqr(alo, ahi)
    blo, bhi = isub(pd[i, k, 9], pd[i, k, 10], sy[C], sy[C])
    blo, bhi = isqr(blo, bhi)
    slo, shi = iadd(alo, ahi, blo, bhi)
    fd[i, k, m, 0], fd[i, k, m, 1] = isub(slo, shi, r2lo, r2hi)
    alo, ahi = isub(pd[i, k, 11], pd[i, k, 12], sx[C], sx[C])
    alo, ahi = isqr(alo, ahi)
    blo, bhi = isub(pd[i, k, 13], pd[i, k, 14], sy[C], sy[C])
    blo, bhi = isqr(blo, bhi)
    slo, shi = iadd(alo, ahi, blo, bhi)
    fd[i, k, m, 2], fd[i, k, m, 3] = isub(slo, shi, r2lo, r2hi)


@njit(cache=True)
def union_of(discs, n, rad, sg, pd, cont, fd, alive, ps, pe, out):
    """
    out[0] <= area of the union of the disks discs[0..n-1] <= out[1].  The disks lie at different sites,
    discs is increasing, and the pair data and third data of all pairs and triples among them are filled.
    Returns False on failure.
    """
    for a in range(1, n):
        if not (discs[a] > discs[a - 1]):
            return False
    for a in range(n):
        alive[a] = True
    for a in range(n):
        for b in range(a + 1, n):
            if not alive[a]:
                break
            if not alive[b]:
                continue
            i = discs[a]
            k = discs[b]
            if cont[i, k] == 1:
                alive[a] = False
            elif cont[k, i] == 1:
                alive[b] = False
    lo = 0.0
    hi = 0.0
    for a in range(n):
        if not alive[a]:
            continue
        i = discs[a]
        A = site_of(i)
        # ---- exposed angle of circle i
        cnt_o = 0
        cnt_i = 0
        full = False
        # first the outer pieces (upper bound of the covered measure)
        for b in range(n):
            if b == a or not alive[b]:
                continue
            k = discs[b]
            B = site_of(k)
            if i < k:
                if pd[i, k, 0] != 1.0:
                    return False
                alo = pd[i, k, 1]; ahi = pd[i, k, 2]
            else:
                if pd[k, i, 0] != 1.0:
                    return False
                alo = pd[k, i, 3]; ahi = pd[k, i, 4]
            phlo, phhi = site_phi(A, B, sg)
            if ahi > 0.0 and not full:
                cnt_o = outer_piece(dn(phlo - ahi), up(phhi + ahi), ps, pe, cnt_o)
                if cnt_o < 0:
                    full = True
                    cnt_o = 0
        if full:
            cov_hi = TWO_PI_HI
        else:
            cov_hi = measure_hi(ps, pe, cnt_o)
        for b in range(n):
            if b == a or not alive[b]:
                continue
            k = discs[b]
            B = site_of(k)
            if i < k:
                alo = pd[i, k, 1]
            else:
                alo = pd[k, i, 3]
            phlo, phhi = site_phi(A, B, sg)
            if alo > 0.0:
                cnt_i = inner_piece(up(phhi - alo), dn(phlo + alo), ps, pe, cnt_i)
        cov_lo = measure_lo(ps, pe, cnt_i)
        m_lo = dn(TWO_PI_LO - cov_hi)
        if m_lo < 0.0:
            m_lo = 0.0
        m_hi = up(TWO_PI_HI - cov_lo)
        if m_hi > TWO_PI_HI:
            m_hi = TWO_PI_HI
        r2lo, r2hi = isqr(rad[i], rad[i])
        v = 0.5 * dn(r2lo * m_lo)
        if v > 0.0:
            lo = dn(lo + v)
        hi = up(hi + 0.5 * up(r2hi * m_hi))
        # ---- chords with the disks of larger index
        for b in range(a + 1, n):
            if not alive[b]:
                continue
            k = discs[b]
            ellhi = pd[i, k, 6]
            if not (ellhi > 0.0):
                continue
            elllo = pd[i, k, 5]
            B = site_of(k)
            P = A if A < B else B
            Q = B if A < B else A
            # feasible part of the chord, parameter u in [0, 1] from z- to z+
            cut_lo_hi = 0.0     # hi version: largest lower cut
            cut_hi_hi = 1.0     # hi version: smallest upper cut
            cut_lo_lo = 0.0     # lo version
            cut_hi_lo = 1.0
            for e in range(n):
                if e == a or e == b or not alive[e]:
                    continue
                m = discs[e]
                fmlo = fd[i, k, m, 0]; fmhi = fd[i, k, m, 1]; fplo = fd[i, k, m, 2]; fphi = fd[i, k, m, 3]
                # hi version: superset of the feasible set, from the upper bounds of f
                if fmhi >= 0.0 and fphi >= 0.0:
                    pass
                elif fmhi < 0.0 and fphi < 0.0:
                    cut_lo_hi = 1.0
                    cut_hi_hi = 0.0
                elif fmhi >= 0.0:
                    den = dn(fmhi - fphi)
                    u = up(fmhi / den) if den > 0.0 else 1.0
                    if u < cut_hi_hi:
                        cut_hi_hi = u
                else:
                    den = up(-fmhi + fphi)
                    u = dn(-fmhi / den) if den > 0.0 else 0.0
                    if u > cut_lo_hi:
                        cut_lo_hi = u
                # lo version: subset of the feasible set, from the lower bounds of f
                if fmlo > 0.0 and fplo > 0.0:
                    pass
                elif fmlo <= 0.0 and fplo <= 0.0:
                    cut_lo_lo = 1.0
                    cut_hi_lo = 0.0
                elif fmlo > 0.0:
                    den = up(fmlo - fplo)
                    u = dn(fmlo / den) if den > 0.0 else 0.0
                    if u < cut_hi_lo:
                        cut_hi_lo = u
                else:
                    den = dn(-fmlo + fplo)
                    u = up(-fmlo / den) if den > 0.0 else 1.0
                    if u > cut_lo_lo:
                        cut_lo_lo = u
            fr_hi = up(cut_hi_hi - cut_lo_hi)
            if fr_hi > 1.0:
                fr_hi = 1.0
            if fr_hi > 0.0:
                hi = up(hi + up(up(sg[P, Q, 1] * ellhi) * fr_hi))
            fr_lo = dn(cut_hi_lo - cut_lo_lo)
            if fr_lo > 0.0 and elllo > 0.0:
                v = dn(dn(sg[P, Q, 0] * elllo) * fr_lo)
                if v > 0.0:
                    lo = dn(lo + v)
    out[0] = lo
    out[1] = hi
    return True


@njit(cache=True)
def union_enclosure(cx, cy, r, n, out):
    """
    Test interface: out[0] <= area of the union of the disks B((cx[i], cy[i]), r[i]), i < n <= 4 <= out[1].
    The centres must be pairwise different unless two disks are meant to be concentric.  Returns False on failure.
    The routine places the disks at the sites 0..n-1 as the disks 0, 1, 2, 3.
    """
    sx = np.zeros(4); sy = np.zeros(4)
    rad = np.zeros(7)
    sg = np.zeros((4, 4, 10))
    pd = np.zeros((7, 7, 15))
    fd = np.zeros((7, 7, 7, 4))
    cont = np.zeros((7, 7), np.int64)
    alive = np.zeros(4, np.bool_)
    ps = np.zeros(8); pe = np.zeros(8)
    discs = np.zeros(4, np.int64)
    if n < 1 or n > 4:
        return False
    for i in range(n):
        if not (r[i] > 0.0):
            return False
        sx[i] = cx[i]; sy[i] = cy[i]; rad[i] = r[i]
        discs[i] = i
    for i in range(n, 4):
        sx[i] = 1e6 * (i + 1); sy[i] = 0.0
    shape_geometry(sx, sy, sg)
    for i in range(n):
        for k in range(i + 1, n):
            if not pair_data(i, k, sx, sy, sg, rad, pd, cont):
                return False
    for i in range(n):
        for k in range(i + 1, n):
            if pd[i, k, 0] == 1.0:
                for m in range(n):
                    if m != i and m != k:
                        third_data(i, k, m, sx, sy, rad, pd, fd)
    return union_of(discs, n, rad, sg, pd, cont, fd, alive, ps, pe, out)


# =============================================================================== the cell event
@njit(cache=True)
def make_work():
    rad = np.zeros(7)
    pd = np.zeros((7, 7, 15))
    fd = np.zeros((7, 7, 7, 4))
    cont = np.zeros((7, 7), np.int64)
    alive = np.zeros(4, np.bool_)
    ps = np.zeros(8)
    pe = np.zeros(8)
    discs = np.zeros(4, np.int64)
    Ulo = np.zeros(27)
    Uhi = np.zeros(27)
    done = np.zeros(27, np.int64)
    alo = np.zeros(7)
    ahi = np.zeros(7)
    glo = np.zeros(7)
    ghi = np.zeros(7)
    ta = np.zeros(7)
    tb = np.zeros(7)
    tc = np.zeros(7)
    td = np.zeros(7)
    out = np.zeros(2)
    pres = np.zeros(7, np.int64)
    pstat = np.zeros((7, 7), np.int64)        # 0 not computed, 1 pair data computed, 2 failure
    tstat = np.zeros((7, 7, 7), np.int64)     # 1 third data computed
    return (rad, pd, fd, cont, alive, ps, pe, discs, Ulo, Uhi, done, alo, ahi, glo, ghi, ta, tb, tc, td, out, pres, pstat, tstat)


@njit(cache=True)
def _union_code(code, sx, sy, sg, work):
    """Fills Ulo[code], Uhi[code] for the union of B0 and the disks of the code (t_j = 0 absent, 1 lower, 2 upper)."""
    (rad, pd, fd, cont, alive, ps, pe, discs, Ulo, Uhi, done, alo, ahi, glo, ghi, ta, tb, tc, td, out, pres, pstat, tstat) = work
    if done[code] != 0:
        return done[code] == 1
    n = 1
    discs[0] = 0
    c_ = code
    canon = 0
    mult = 1
    for j in range(3):
        tj = c_ % 3
        c_ //= 3
        if tj != 0:
            d = 1 + j if tj == 1 else 4 + j
            if pres[d] == 1:
                discs[n] = d
                n += 1
                canon += tj * mult
        mult *= 3
    # the routine union_of needs the disks in increasing order of their index
    for a in range(2, n):
        d0 = discs[a]
        b = a - 1
        while b >= 1 and discs[b] > d0:
            discs[b + 1] = discs[b]
            b -= 1
        discs[b + 1] = d0
    if canon != code:
        # the same union without the disks that are absent or lie in B(o, 1)
        if not _union_code(canon, sx, sy, sg, work):
            done[code] = 2
            return False
        Ulo[code] = Ulo[canon]
        Uhi[code] = Uhi[canon]
        done[code] = 1
        return True
    if n == 1:
        Ulo[code] = PI_LO
        Uhi[code] = PI_HI
        done[code] = 1
        return True
    # pair data and third data of the disks of this union, computed at their first use
    for a in range(n):
        for b in range(a + 1, n):
            i = discs[a]
            k = discs[b]
            if pstat[i, k] == 0:
                pstat[i, k] = 1 if pair_data(i, k, sx, sy, sg, rad, pd, cont) else 2
            if pstat[i, k] == 2:
                done[code] = 2
                return False
    for a in range(n):
        for b in range(a + 1, n):
            i = discs[a]
            k = discs[b]
            if pd[i, k, 0] == 1.0 and pd[i, k, 6] > 0.0:
                for e in range(n):
                    if e != a and e != b:
                        m = discs[e]
                        if tstat[i, k, m] == 0:
                            third_data(i, k, m, sx, sy, rad, pd, fd)
                            tstat[i, k, m] = 1
    ok = union_of(discs, n, rad, sg, pd, cont, fd, alive, ps, pe, out)
    if not ok:
        done[code] = 2
        return False
    lo = out[0]
    hi = out[1]
    if lo < PI_LO:
        lo = PI_LO                 # the union contains B(o, 1)
    Ulo[code] = lo
    Uhi[code] = hi
    done[code] = 1
    return True


@njit(cache=True)
def cell_event(sx, sy, sg, rl, ru, kl, ku, gmode, D0, D1, work):
    """
    Lower bound (>= 0) of
        sum_eps (-1)^|eps| sum_m prod_T alpha_T^m_T / m_T!  G_|m|(U_eps)
    for the disks B(s_j, rl_j) (lower, absent when rl_j <= 0) and B(s_j, ru_j) (upper) at the sites j = 1, 2, 3,
    with the count limits kl_j, ku_j.  Requires kl_j >= 0, ku_j <= kl_j and ru_j >= rl_j, ru_j > 0 for all j
    (checked; the value is 0 otherwise).  This sum is 2 int D^6 P_D(E') exp(-pi D^2) dD over the size bin.
    """
    (rad, pd, fd, cont, alive, ps, pe, discs, Ulo, Uhi, done, alo, ahi, glo, ghi, ta, tb, tc, td, out, pres, pstat, tstat) = work
    for j in range(3):
        if not (ru[j] > 0.0 and ru[j] >= rl[j] and kl[j] >= 0 and ku[j] <= kl[j] and kl[j] <= 2):
            return 0.0
    rad[0] = 1.0
    pres[0] = 1
    for j in range(3):
        rad[1 + j] = rl[j] if rl[j] > 0.0 else 0.0
        pres[1 + j] = 1 if rl[j] > 0.0 else 0
        rad[4 + j] = ru[j]
        pres[4 + j] = 1 if ku[j] >= 0 else 0        # an upper disk with ku < 0 enters no term
    for i in range(7):
        for k in range(7):
            pstat[i, k] = 0
            for m in range(7):
                tstat[i, k, m] = 0
    # pairs with B(o, 1).  A disk inside B(o, 1) changes no union.  An upper disk inside B(o, 1) contains no
    # point of the process, so the event is empty when it needs one.
    for d in range(1, 7):
        if pres[d] == 0:
            continue
        pstat[0, d] = 1 if pair_data(0, d, sx, sy, sg, rad, pd, cont) else 2
        if pstat[0, d] == 2:
            return 0.0
        if cont[d, 0] == 1:
            if d >= 4:
                return 0.0
            pres[d] = 0
    for code in range(27):
        done[code] = 0
    pos = 0.0
    neg = 0.0
    for eps in range(8):
        e1 = eps & 1
        e2 = (eps >> 1) & 1
        e3 = (eps >> 2) & 1
        k1 = ku[0] if e1 else kl[0]
        k2 = ku[1] if e2 else kl[1]
        k3 = ku[2] if e3 else kl[2]
        if k1 < 0 or k2 < 0 or k3 < 0:
            continue
        c1 = 1 + e1
        c2 = 3 * (1 + e2)
        c3 = 9 * (1 + e3)
        C = c1 + c2 + c3
        if not _union_code(C, sx, sy, sg, work):
            return 0.0
        for T in range(7):
            alo[T] = 0.0
            ahi[T] = 0.0
        # single atoms: a_j = U_C - U_{C - c_j}
        if k1 >= 1:
            if not _union_code(C - c1, sx, sy, sg, work):
                return 0.0
            v = dn(Ulo[C] - Uhi[C - c1]); alo[0] = v if v > 0.0 else 0.0
            v = up(Uhi[C] - Ulo[C - c1]); ahi[0] = v if v > 0.0 else 0.0
        if k2 >= 1:
            if not _union_code(C - c2, sx, sy, sg, work):
                return 0.0
            v = dn(Ulo[C] - Uhi[C - c2]); alo[1] = v if v > 0.0 else 0.0
            v = up(Uhi[C] - Ulo[C - c2]); ahi[1] = v if v > 0.0 else 0.0
        if k3 >= 1:
            if not _union_code(C - c3, sx, sy, sg, work):
                return 0.0
            v = dn(Ulo[C] - Uhi[C - c3]); alo[2] = v if v > 0.0 else 0.0
            v = up(Uhi[C] - Ulo[C - c3]); ahi[2] = v if v > 0.0 else 0.0
        # double atoms: a_ij = U_{C - c_i} + U_{C - c_j} - U_C - U_{C - c_i - c_j}
        if k1 >= 1 and k2 >= 1:
            if not _union_code(C - c1 - c2, sx, sy, sg, work):
                return 0.0
            v = dn(dn(dn(Ulo[C - c1] + Ulo[C - c2]) - Uhi[C]) - Uhi[C - c1 - c2]); alo[3] = v if v > 0.0 else 0.0
            v = up(up(up(Uhi[C - c1] + Uhi[C - c2]) - Ulo[C]) - Ulo[C - c1 - c2]); ahi[3] = v if v > 0.0 else 0.0
        if k1 >= 1 and k3 >= 1:
            if not _union_code(C - c1 - c3, sx, sy, sg, work):
                return 0.0
            v = dn(dn(dn(Ulo[C - c1] + Ulo[C - c3]) - Uhi[C]) - Uhi[C - c1 - c3]); alo[4] = v if v > 0.0 else 0.0
            v = up(up(up(Uhi[C - c1] + Uhi[C - c3]) - Ulo[C]) - Ulo[C - c1 - c3]); ahi[4] = v if v > 0.0 else 0.0
        if k2 >= 1 and k3 >= 1:
            if not _union_code(C - c2 - c3, sx, sy, sg, work):
                return 0.0
            v = dn(dn(dn(Ulo[C - c2] + Ulo[C - c3]) - Uhi[C]) - Uhi[C - c2 - c3]); alo[5] = v if v > 0.0 else 0.0
            v = up(up(up(Uhi[C - c2] + Uhi[C - c3]) - Ulo[C]) - Ulo[C - c2 - c3]); ahi[5] = v if v > 0.0 else 0.0
        # triple atom: U_1 + U_2 + U_3 - U_12 - U_13 - U_23 + U_123 - pi
        if k1 >= 1 and k2 >= 1 and k3 >= 1:
            # all seven unions are present at this point
            s_lo = dn(dn(dn(Ulo[c1] + Ulo[c2]) + Ulo[c3]) + Ulo[C])
            s_hi = up(up(up(Uhi[c1] + Uhi[c2]) + Uhi[c3]) + Uhi[C])
            d_lo = dn(dn(dn(Ulo[c1 + c2] + Ulo[c1 + c3]) + Ulo[c2 + c3]) + PI_LO)
            d_hi = up(up(up(Uhi[c1 + c2] + Uhi[c1 + c3]) + Uhi[c2 + c3]) + PI_HI)
            v = dn(s_lo - d_hi); alo[6] = v if v > 0.0 else 0.0
            v = up(s_hi - d_lo); ahi[6] = v if v > 0.0 else 0.0
        g_bounds(Ulo[C], Uhi[C], gmode, D0, D1, glo, ghi, ta, tb, tc, td)
        if (e1 + e2 + e3) % 2 == 0:
            pos = dn(pos + phi_lo(alo, k1, k2, k3, glo))
        else:
            neg = up(neg + phi_hi(ahi, k1, k2, k3, ghi))
    v = dn(pos - neg)
    return v if v > 0.0 else 0.0


# =============================================================================== cells
@njit(cache=True)
def beta_gradient_bound(i, j, sg, dl):
    """
    Lower bound of g = |xi_i - xi_j| - |xi_i| for xi_i within dl[i] of the site i + 1 and xi_j within dl[j] of the
    site j + 1 (i = 0 or 1, j != i).  With the centres a_i, a_j:
        g >= |a_i - a_j| - |a_i| - dl[j] - dl[i] G,
    where G >= |e_1 - e_2| for the unit vectors e_1 of xi_i - xi_j and e_2 of xi_i at every point of the cell.
    G = |e_1(a) - e_2(a)| + sqrt(2) (dl[i] + dl[j]) / |a_i - a_j| + sqrt(2) dl[i] / |a_i|, at most 2.
    Returns -1e300 when the bound does not apply.
    """
    A = i + 1
    B = j + 1
    P = A if A < B else B
    Q = B if A < B else A
    if sg[P, Q, 9] != 1.0 or sg[0, A, 9] != 1.0:
        return -1e300
    lam_lo = sg[P, Q, 0]
    rho_lo = sg[0, A, 0]
    rho_hi = sg[0, A, 1]
    dsum = up(dl[i] + dl[j])
    if not (dsum < lam_lo and dl[i] < rho_lo):
        return -1e300
    # e_1 = unit vector from the site of j to the site of i
    if B < A:
        e1xlo = sg[B, A, 2]; e1xhi = sg[B, A, 3]; e1ylo = sg[B, A, 4]; e1yhi = sg[B, A, 5]
    else:
        e1xlo = -sg[A, B, 3]; e1xhi = -sg[A, B, 2]; e1ylo = -sg[A, B, 5]; e1yhi = -sg[A, B, 4]
    # e_2 = unit vector from the origin to the site of i
    dxlo, dxhi = isub(e1xlo, e1xhi, sg[0, A, 2], sg[0, A, 3])
    dylo, dyhi = isub(e1ylo, e1yhi, sg[0, A, 4], sg[0, A, 5])
    _, qx = isqr(dxlo, dxhi)
    _, qy = isqr(dylo, dyhi)
    nrm = up(math.sqrt(up(qx + qy)))
    sq2 = 2.0 * SQRT2_HALF_HI
    G = up(nrm + up(sq2 * up(up(dsum / lam_lo) + up(dl[i] / rho_lo))))
    if G > 2.0:
        G = 2.0
    return dn(dn(dn(lam_lo - rho_hi) - dl[j]) - up(dl[i] * G))


@njit(cache=True)
def cell_bounds(sx, sy, sg, delta, cb):
    """
    Bounds over the product cell (xi1 within delta of site 1, xi2 within delta of site 2, xi3 = site 3).
      cb[0, j] = upper bound of |xi_j|,  cb[1, j] = lower bound of |xi_j|        (j = 0, 1, 2 for the sites 1, 2, 3),
      cb[2, j] = lower bound of beta_j = min_{i != j} (|xi_i - xi_j| - |xi_i|),
      cb[3 + i, j] = lower bound of |xi_i - xi_j|,  cb[6 + i, j] = upper bound of |xi_i - xi_j|.
    Returns False when the geometry is not valid.
    """
    dl = np.zeros(3)
    dl[0] = delta
    dl[1] = delta
    dl[2] = 0.0
    for j in range(3):
        if sg[0, j + 1, 9] != 1.0:
            return False
        if j == 2:
            cb[0, j] = 1.0
            cb[1, j] = 1.0
        else:
            cb[0, j] = up(sg[0, j + 1, 1] + dl[j])
            v = dn(sg[0, j + 1, 0] - dl[j])
            cb[1, j] = v if v > 0.0 else 0.0
    for i in range(3):
        for j in range(3):
            if i == j:
                cb[3 + i, j] = 0.0
                cb[6 + i, j] = 0.0
                continue
            a = i + 1 if i < j else j + 1
            b = j + 1 if i < j else i + 1
            if sg[a, b, 8] == 1.0:
                dlo = 0.0
                dhi = 0.0
            elif sg[a, b, 9] == 1.0:
                dlo = sg[a, b, 0]
                dhi = sg[a, b, 1]
            else:
                return False
            v = dn(dn(dlo - dl[i]) - dl[j])
            cb[3 + i, j] = v if v > 0.0 else 0.0
            cb[6 + i, j] = up(up(dhi + dl[i]) + dl[j])
    for j in range(3):
        b = 1e300
        for i in range(3):
            if i != j:
                # lower bound of g = |xi_i - xi_j| - |xi_i| over the cell, from the bounds of the two lengths
                v = dn(cb[3 + i, j] - cb[0, i])
                if i < 2:
                    # second lower bound, from the value at the centre of the square of xi_i and the gradient of g
                    v2 = beta_gradient_bound(i, j, sg, dl)
                    if v2 > v:
                        v = v2
                if v < b:
                    b = v
        cb[2, j] = b
    return True


@njit(cache=True)
def level_radii(kappa, z1, tshift, delta, cb, rl, ru, kl, ku):
    """
    Radii and count limits of the cell event for the levels eta <= z1 and the sizes with -c/(kappa D) <= tshift.
      rl_j = sup sigma_j + delta_j  (0 when sup sigma_j <= 0: no lower condition),  sup sigma_j = 2 z1 + sup|xi_j|/kappa - 1 + tshift,
      ru_j = inf sigmabar_j - delta_j,  inf sigmabar_j = 1 + inf beta_j / kappa - 2 z1,
      kl_j = 2 - #{q : inf |q - xi_j| <= rl_j},   ku_j = 2 - #{q : sup |q - xi_j| <= ru_j},  q in {o, xi_i (i != j)}.
    Returns 0 when the event is empty for this and for every larger level and every larger shift
              (kl_j < 0, ru_j <= 0 or ru_j < rl_j for some j),
            1 when the cell is dropped for this level and shift only (ku_j > kl_j for some j),
            2 when the cell is usable.
    """
    two_z = 2.0 * z1
    status = 2
    for j in range(3):
        dj = delta if j < 2 else 0.0
        ss = up(up(up(two_z + up(cb[0, j] / kappa)) - 1.0) + tshift)          # sup sigma_j
        if ss > 0.0:
            rl[j] = up(ss + dj)
        else:
            rl[j] = 0.0
        ru[j] = dn(dn(dn(1.0 + dn(cb[2, j] / kappa)) - two_z) - dj)
        if not (ru[j] > 0.0 and ru[j] >= rl[j]):
            return 0
        nl = 0
        if rl[j] > 0.0:
            if cb[1, j] <= rl[j]:
                nl += 1
            for i in range(3):
                if i != j and cb[3 + i, j] <= rl[j]:
                    nl += 1
        kl[j] = 2 - nl
        if kl[j] < 0:
            return 0
        nu = 0
        if cb[0, j] <= ru[j]:
            nu += 1
        for i in range(3):
            if i != j and cb[6 + i, j] <= ru[j]:
                nu += 1
        ku[j] = 2 - nu
        if ku[j] > kl[j]:
            status = 1
    return status


@njit(cache=True)
def pair_cell_value(sx, sy, delta, kappa, c, zeta_edges, tstep, sg, cb, work, rl, ru, kl, ku, stats):
    """
    Lower bound of  int deta int_0^inf 2 D^6 P_D(2M >= 2 kappa D eta, B(o,D) empty) dD  over the level cells of
    zeta_edges that holds for every (xi1, xi2) with |xi1 - s1|, |xi2 - s2| <= delta.
    For c < 0 the sizes are divided into the bins [D_b, D_(b-1)], D_0 = infinity, D_b = -c / (2 kappa b tstep)
    rounded downward; in bin b the lower radii use the shift -c / (kappa D_b), rounded upward.
    stats[0] counts the evaluated cell events, stats[1] those with a positive value.
    """
    shape_geometry(sx, sy, sg)
    if not cell_bounds(sx, sy, sg, delta, cb):
        return 0.0
    nz = zeta_edges.shape[0] - 1
    acc = 0.0
    for l in range(nz):
        z0 = zeta_edges[l]
        z1 = zeta_edges[l + 1]
        wz = dn(z1 - z0)
        if not (wz > 0.0):
            continue
        if c == 0.0:
            st = level_radii(kappa, z1, 0.0, delta, cb, rl, ru, kl, ku)
            if st == 0:
                break                          # empty at this level and at all larger levels
            if st == 1:
                continue
            stats[0] += 1.0
            v = cell_event(sx, sy, sg, rl, ru, kl, ku, 0, 0.0, BIG, work)
            if v > 0.0:
                stats[1] += 1.0
                acc = dn(acc + dn(wz * v))
        else:
            b = 1
            Dup = BIG
            dead = False
            while b <= 100000:
                Dlo = dn(-c / up(up((2.0 * kappa) * b) * tstep))        # lower edge of bin b
                if not (Dlo > 0.0 and Dlo < Dup):
                    break
                tsh = up(-c / dn(kappa * Dlo))                           # upper bound of -c / (kappa D) on the bin
                st = level_radii(kappa, z1, tsh, delta, cb, rl, ru, kl, ku)
                if st == 0:
                    # empty in this bin and in all bins of smaller sizes; if b = 1, also at all larger levels
                    if b == 1:
                        dead = True
                    break
                if st == 2:
                    stats[0] += 1.0
                    v = cell_event(sx, sy, sg, rl, ru, kl, ku, 1, Dlo, Dup, work)
                    if v > 0.0:
                        stats[1] += 1.0
                        acc = dn(acc + dn(wz * v))
                Dup = Dlo
                b += 1
            if dead:
                break
    return acc


@njit(cache=True)
def disk_cells(k):
    """
    Squares of side h = 2^-k in the upper half of the unit disk.  Returns cx, cy (centres) and wa, a lower bound of
    the area of the square inside the unit disk.  A square that the circle cuts is divided into 8 x 8 squares, and
    the squares with all corners in the disk are counted.
    """
    n = 1 << k
    h = 1.0 / n
    cx = np.empty(2 * n * n)
    cy = np.empty(2 * n * n)
    wa = np.empty(2 * n * n)
    cnt = 0
    for iy in range(0, n):
        y0 = iy * h
        y1 = (iy + 1) * h
        for ix in range(-n, n):
            x0 = ix * h
            x1 = (ix + 1) * h
            xf = max(abs(x0), abs(x1))
            xn = 0.0 if (x0 <= 0.0 <= x1) else min(abs(x0), abs(x1))
            if dn(dn(xn * xn) + dn(y0 * y0)) >= 1.0:
                continue                                    # outside
            if up(up(xf * xf) + up(y1 * y1)) <= 1.0:
                w = h * h                                   # exact: h is a power of two
            else:
                hs = h / 8.0
                m = 0
                for a in range(8):
                    u0 = x0 + a * hs
                    u1 = u0 + hs
                    uf = max(abs(u0), abs(u1))
                    for b in range(8):
                        v1 = y0 + (b + 1) * hs
                        if up(up(uf * uf) + up(v1 * v1)) <= 1.0:
                            m += 1
                w = m * (hs * hs)                           # exact
            if w > 0.0:
                cx[cnt] = 0.5 * (x0 + x1)
                cy[cnt] = 0.5 * (y0 + y1)
                wa[cnt] = w
                cnt += 1
    return cx[:cnt].copy(), cy[:cnt].copy(), wa[:cnt].copy()


@njit(cache=True)
def args_ok(kappa, c, k, zeta_edges, tstep):
    if not (kappa > 0.0 and kappa < 1.0 and c <= 0.0):
        return False
    if not (k >= 1 and k <= 12):
        return False
    nz = zeta_edges.shape[0] - 1
    if nz < 1:
        return False
    if not (zeta_edges[0] >= 0.0):
        return False
    for l in range(nz):
        if not (zeta_edges[l + 1] > zeta_edges[l]):
            return False
    if not (zeta_edges[nz] <= 4.0):
        return False
    if c < 0.0 and not (tstep > 1e-6):
        return False
    return True


@njit(parallel=True, cache=True)
def M_lower(kappa, c, k, zeta_edges, tstep, ia0, ia1, stats_out):
    """
    Cell sum for Mbar = E^o[M(o)].  Squares of side h = 2^-k for xi1 and xi2, level cells of eta = x / (2 kappa D)
    from zeta_edges and, for c < 0, size bins with the edges -c / (2 kappa b tstep), b = 1, 2, ...
    The first square runs over the squares ia0 <= ia < ia1 of the upper half disk (ia1 = -1: all squares), the
    second over the squares ib >= ia of the upper half disk and their mirror images.  The sum over all ia is a
    lower bound of Mbar; sums over disjoint ranges of ia may be added.
    Requires 0 < kappa < 1, c <= 0, increasing zeta_edges in [0, 4], and tstep > 0 when c < 0.  For other
    arguments the routine returns 0, a valid lower bound.  stats_out[0], stats_out[1]: evaluated and positive
    cell events; stats_out[2]: number of first squares.
    stats_out[3] (correction F1): number of iterations of the parallel loop that reached their last statement.  An
    iteration that ends early (an error inside the loop) leaves its part 0, which lowers the sum; the caller detects
    it because stats_out[3] is then smaller than the number of first squares of the range.  stats_out must have at
    least 4 entries; for a shorter array the routine returns 0 and writes nothing.
    """
    if stats_out.shape[0] < 4:
        return 0.0
    stats_out[3] = 0.0
    if not args_ok(kappa, c, k, zeta_edges, tstep):
        return 0.0
    cxs, cys, was = disk_cells(k)
    nc = cxs.shape[0]
    stats_out[2] = nc
    h = 1.0 / (1 << k)
    delta = up(h * SQRT2_HALF_HI)
    a0 = ia0 if ia0 > 0 else 0
    a1 = nc if (ia1 < 0 or ia1 > nc) else ia1
    if a1 <= a0:
        return 0.0
    part = np.zeros(a1 - a0)
    st0 = np.zeros(a1 - a0)
    st1 = np.zeros(a1 - a0)
    fin = np.zeros(a1 - a0, np.int64)        # completion flags (correction F1)
    for t in prange(a1 - a0):
        ia = a0 + t
        work = make_work()
        sx = np.zeros(4); sy = np.zeros(4)
        sg = np.zeros((4, 4, 10))
        cb = np.zeros((9, 3))
        rl = np.zeros(3); ru = np.zeros(3)
        kl = np.zeros(3, np.int64); ku = np.zeros(3, np.int64)
        stats = np.zeros(2)
        sx[0] = 0.0; sy[0] = 0.0
        sx[3] = 1.0; sy[3] = 0.0
        sx[1] = cxs[ia]; sy[1] = cys[ia]
        acc = 0.0
        for ib in range(ia, nc):
            wprod = dn(was[ia] * was[ib])
            sym = 4.0 if ib > ia else 2.0
            for sgn in range(2):
                sx[2] = cxs[ib]
                sy[2] = cys[ib] if sgn == 0 else -cys[ib]
                v = pair_cell_value(sx, sy, delta, kappa, c, zeta_edges, tstep, sg, cb, work, rl, ru, kl, ku, stats)
                if v > 0.0:
                    acc = dn(acc + dn(dn(wprod * sym) * v))
        part[t] = acc
        st0[t] = stats[0]
        st1[t] = stats[1]
        fin[t] = 1                           # last statement of the iteration
    s = 0.0
    e0 = 0.0
    e1 = 0.0
    nfin = 0
    for t in range(a1 - a0):
        s = dn(s + part[t])
        e0 += st0[t]
        e1 += st1[t]
        nfin += fin[t]
    stats_out[0] = e0
    stats_out[1] = e1
    stats_out[3] = nfin
    # factor pi kappa / 2
    return dn(dn(0.5 * dn(PI_LO * kappa)) * s)


@njit(cache=True)
def single_cell(kappa, a1x, a1y, a2x, a2y, h, z1, tshift, gmode, D0, D1, info):
    """
    Test interface.  Value of the cell event of the squares of side h around (a1x, a1y) and (a2x, a2y) at the upper
    level edge z1 with the shift tshift of the lower radii: a lower bound of 2 int_{D0}^{D1} D^6 P_D(E', B(o,D) empty) dD
    (gmode 0: all sizes).  info[0:3] = rl, info[3:6] = ru, info[6:9] = kl, info[9:12] = ku, info[12] = status.
    """
    work = make_work()
    sx = np.zeros(4); sy = np.zeros(4)
    sg = np.zeros((4, 4, 10))
    cb = np.zeros((9, 3))
    rl = np.zeros(3); ru = np.zeros(3)
    kl = np.zeros(3, np.int64); ku = np.zeros(3, np.int64)
    sx[1] = a1x; sy[1] = a1y; sx[2] = a2x; sy[2] = a2y; sx[3] = 1.0; sy[3] = 0.0
    delta = up(h * SQRT2_HALF_HI) if h > 0.0 else 0.0
    shape_geometry(sx, sy, sg)
    info[12] = -1.0
    if not cell_bounds(sx, sy, sg, delta, cb):
        return 0.0
    st = level_radii(kappa, z1, tshift, delta, cb, rl, ru, kl, ku)
    for j in range(3):
        info[j] = rl[j]; info[3 + j] = ru[j]; info[6 + j] = kl[j]; info[9 + j] = ku[j]
    info[12] = st
    if st != 2:
        return 0.0
    return cell_event(sx, sy, sg, rl, ru, kl, ku, gmode, D0, D1, work)
