"""
Independent directed-rounding core for the check of the lower bound of T (paper/bhh_bounds.tex, Section 6).

Written from the paper only.  Every inexact double operation whose result enters a bound is followed by
np.nextafter in the safe direction (helpers up / dn).  Intervals are pairs (lo, hi) of doubles.

Contents
  constants        pi, sqrt(pi)*3/4, sqrt(pi)*15/8, 1/sqrt(2), ln 2 split (checked against mpmath in test_core.py)
  exp_neg          e^{-x}, Cody-Waite reduction with a two-part ln 2 and an alternating Taylor series
  atan, atan2, acos  arctangent series after two half-angle reductions, atan2 for u >= 0, acos = 2 atan(sqrt((1-x)/(1+x)))
  gamma_25_35      Gamma(5/2, x) and Gamma(7/2, x): Kummer series of gamma(5/2, x) for x <= 4, Laplace continued
                   fraction of erfc with a tail enclosure [y, inf) for x > 4
  I52, I72         I(U, r) = U^{-5/2} Gamma(5/2, U r^2) and I7(U, r) = U^{-7/2} Gamma(7/2, U r^2)
  union3           two-sided enclosure of the area of a union of three disks with centres (0,0), (1,0), (X,Y), Y > 0,
                   from Green's formula over the exposed arcs; every combinatorial decision that rounding cannot
                   settle is covered by the hull of all alternatives
"""
import math
import numpy as np
from numba import njit

INF = np.inf
_F = float.fromhex
PI_LO = _F('0x1.921fb54442d18p+1')
PI_HI = _F('0x1.921fb54442d19p+1')
PIH_LO = PI_LO * 0.5
PIH_HI = PI_HI * 0.5
TWOPI_LO = PI_LO * 2.0
TWOPI_HI = PI_HI * 2.0
G52_LO = _F('0x1.544fa6d47b38fp+0')      # Gamma(5/2) = 3 sqrt(pi) / 4
G52_HI = _F('0x1.544fa6d47b390p+0')
G72_LO = _F('0x1.a96390899a073p+1')      # Gamma(7/2) = 15 sqrt(pi) / 8
G72_HI = _F('0x1.a96390899a074p+1')
ISQ2_LO = _F('0x1.6a09e667f3bccp-1')     # 1 / sqrt(2)
ISQ2_HI = _F('0x1.6a09e667f3bcdp-1')
LN2A = _F('0x1.62e42feep-1')             # ln 2 truncated to 32 significant bits
LN2B_LO = _F('0x1.a39ef35793c76p-33')    # ln 2 - LN2A
LN2B_HI = _F('0x1.a39ef35793c77p-33')
INVLN2 = 1.4426950408889634              # only used to choose the reduction integer


@njit(cache=True)
def up(x):
    return np.nextafter(x, INF)


@njit(cache=True)
def dn(x):
    return np.nextafter(x, -INF)


# ----------------------------------------------------------------------------------------------- interval helpers
@njit(cache=True)
def imul(alo, ahi, blo, bhi):
    """product of two intervals of any signs"""
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo = min(min(p1, p2), min(p3, p4))
    hi = max(max(p1, p2), max(p3, p4))
    return dn(lo), up(hi)


@njit(cache=True)
def idiv_pos(alo, ahi, blo, bhi):
    """quotient of an interval of any sign by an interval 0 < blo <= bhi"""
    if alo >= 0.0:
        lo = dn(alo / bhi)
    else:
        lo = dn(alo / blo)
    if ahi >= 0.0:
        hi = up(ahi / blo)
    else:
        hi = up(ahi / bhi)
    return lo, hi


# ----------------------------------------------------------------------------------------------- exponential
@njit(cache=True)
def _expm_series(r):
    """bounds of e^{-r} for a double 0 <= r <= 0.75: alternating Taylor series, 23 terms, remainder <= next term"""
    tl = 1.0
    th = 1.0
    slo = 1.0
    shi = 1.0
    for n in range(1, 23):
        tl = dn(dn(tl * r) / n)
        th = up(up(th * r) / n)
        if n & 1:
            slo = dn(slo - th)
            shi = up(shi - tl)
        else:
            slo = dn(slo + tl)
            shi = up(shi + th)
    rem = up(up(th * r) / 23.0)
    return dn(slo - rem), up(shi + rem)


@njit(cache=True)
def _reduce(x):
    """x = k ln2 + r with r in an interval inside [0, 0.75]"""
    k = int(x * INVLN2)
    for _ in range(4):
        t = k * LN2A                      # exact: k < 2^11 and LN2A has 32 bits
        dlo = dn(x - t)
        dhi = up(x - t)
        rlo = dn(dlo - up(k * LN2B_HI))
        rhi = up(dhi - dn(k * LN2B_LO))
        if rlo < 0.0:
            k -= 1
            continue
        if rhi > 0.75:
            k += 1
            continue
        return k, rlo, rhi
    return -1, 0.0, 0.0


@njit(cache=True)
def exp_neg(xlo, xhi):
    """enclosure of e^{-x} over 0 <= xlo <= x <= xhi.  For x > 700: lower 0, upper 1e-304 > e^{-700}"""
    if xhi <= 700.0:
        k, rlo, rhi = _reduce(xhi)
        a, b = _expm_series(rhi)
        lo = math.ldexp(a, -k)
    else:
        lo = 0.0
    if xlo <= 700.0:
        k, rlo, rhi = _reduce(xlo)
        a, b = _expm_series(rlo)
        hi = math.ldexp(b, -k)
    else:
        hi = 1e-304
    return lo, hi


# ----------------------------------------------------------------------------------------------- arctangent
@njit(cache=True)
def _atan_small_iv(wlo, whi):
    """enclosure of atan over [wlo, whi] with 0 <= wlo <= whi <= 0.21: 14 terms, remainder <= w^29/29"""
    plo = dn(wlo * wlo)
    phi = up(whi * whi)
    tl = wlo
    th = whi
    slo = wlo
    shi = whi
    for n in range(1, 14):
        tl = dn(tl * plo)
        th = up(th * phi)
        d = 2.0 * n + 1.0
        ql = dn(tl / d)
        qh = up(th / d)
        if n & 1:
            slo = dn(slo - qh)
            shi = up(shi - ql)
        else:
            slo = dn(slo + ql)
            shi = up(shi + qh)
    th = up(th * phi)
    rem = up(th / 29.0)
    return dn(slo - rem), up(shi + rem)


@njit(cache=True)
def _half_iv(zlo, zhi):
    """enclosure of z / (1 + sqrt(1 + z^2)) (increasing in z) over [zlo, zhi], z >= 0"""
    den_at_lo = up(1.0 + up(math.sqrt(up(1.0 + up(zlo * zlo)))))
    den_at_hi = dn(1.0 + dn(math.sqrt(dn(1.0 + dn(zhi * zhi)))))
    return dn(zlo / den_at_lo), up(zhi / den_at_hi)


@njit(cache=True)
def _atan01_iv(zlo, zhi):
    """enclosure of atan over [zlo, zhi] with 0 <= zlo <= zhi <= 1, using atan z = 4 atan(w(w(z)))"""
    a, b = _half_iv(zlo, zhi)
    a, b = _half_iv(a, b)
    lo, hi = _atan_small_iv(max(a, 0.0), b)
    return 4.0 * lo, 4.0 * hi


@njit(cache=True)
def atan_iv(zlo, zhi):
    """enclosure of atan over [zlo, zhi], 0 <= zlo <= zhi <= inf"""
    if zhi <= 1.0:
        return _atan01_iv(zlo, zhi)
    # upper end through atan z = pi/2 - atan(1/z)
    qlo = 0.0 if zhi == INF else dn(1.0 / zhi)
    if zlo >= 1.0:
        qhi = min(up(1.0 / zlo), 1.0)
        a, b = _atan01_iv(max(qlo, 0.0), qhi)
        return dn(PIH_LO - b), up(PIH_HI - a)
    a, b = _atan01_iv(max(qlo, 0.0), max(qlo, 0.0))
    hi = up(PIH_HI - a)
    lo, b2 = _atan01_iv(zlo, zlo)
    return lo, hi


@njit(cache=True)
def atan_signed_iv(qlo, qhi):
    """enclosure of atan over [qlo, qhi] of any signs"""
    if qlo >= 0.0:
        return atan_iv(qlo, qhi)
    if qhi <= 0.0:
        a, b = atan_iv(-qhi, -qlo)
        return -b, -a
    a, b = atan_iv(0.0, -qlo)
    c, d = atan_iv(0.0, qhi)
    return -b, d


@njit(cache=True)
def atan2_iv(ulo, uhi, tlo, thi):
    """enclosure of the angle in [0, pi] of the points (t, u) with u in [ulo, uhi], ulo >= 0, t in [tlo, thi]"""
    if tlo > 0.0 and tlo >= uhi:
        a, b = atan_iv(max(dn(ulo / thi), 0.0), up(uhi / tlo))
        return max(a, 0.0), b
    if thi < 0.0 and -thi >= uhi:
        a, b = atan_iv(max(dn(ulo / (-tlo)), 0.0), up(uhi / (-thi)))
        return dn(PI_LO - b), min(up(PI_HI - a), PI_HI)
    if ulo > 0.0:
        # angle = pi/2 - atan(t/u)
        qlo, qhi = idiv_pos(tlo, thi, ulo, uhi)
        a, b = atan_signed_iv(qlo, qhi)
        return max(dn(PIH_LO - b), 0.0), min(up(PIH_HI - a), PI_HI)
    return 0.0, PI_HI


@njit(cache=True)
def _acos_pos(x):
    """bounds of acos(x) for a double 0 <= x < 1"""
    qlo = dn(dn(1.0 - x) / up(1.0 + x))
    qhi = up(up(1.0 - x) / dn(1.0 + x))
    slo = dn(math.sqrt(max(qlo, 0.0)))
    shi = up(math.sqrt(qhi))
    a, b = atan_iv(max(slo, 0.0), shi)
    return 2.0 * a, 2.0 * b


@njit(cache=True)
def acos_pt(x):
    """bounds of acos(x) for a double x, with x clamped to [-1, 1]"""
    if x >= 1.0:
        return 0.0, 0.0
    if x <= -1.0:
        return PI_LO, PI_HI
    if x >= 0.0:
        return _acos_pos(x)
    a, b = _acos_pos(-x)
    return dn(PI_LO - b), min(up(PI_HI - a), PI_HI)


@njit(cache=True)
def acos_lo(x):
    a, b = acos_pt(x)
    return a


@njit(cache=True)
def acos_hi(x):
    a, b = acos_pt(x)
    return b


# ----------------------------------------------------------------------------------------------- incomplete gamma
@njit(cache=True)
def gamma_25_35(xlo, xhi):
    """enclosures of Gamma(5/2, x) and Gamma(7/2, x) over 0 <= xlo <= x <= xhi.
    returns (g5lo, g5hi, g7lo, g7hi)"""
    if xhi == 0.0:
        return G52_LO, G52_HI, G72_LO, G72_HI
    elo, ehi = exp_neg(xlo, xhi)
    slo = dn(math.sqrt(xlo))
    shi = up(math.sqrt(xhi))
    p5lo = dn(dn(xlo * xlo) * slo)            # x^{5/2}
    p5hi = up(up(xhi * xhi) * shi)
    if xhi <= 4.0:
        # gamma(5/2, x) = x^{5/2} e^{-x} sum_n x^n / ((5/2)(7/2)...(5/2+n)); terms decrease for n >= 2 when x <= 4
        clo = dn(1.0 / 2.5)
        chi = up(1.0 / 2.5)
        Slo = clo
        Shi = chi
        for n in range(1, 41):
            den = 2.5 + n
            clo = dn(dn(clo * xlo) / den)
            chi = up(up(chi * xhi) / den)
            Slo = dn(Slo + clo)
            Shi = up(Shi + chi)
        q = up(xhi / 43.5)                      # ratio bound of the later terms
        rem = up(up(chi * q) / dn(1.0 - q))
        Shi = up(Shi + rem)
        glo = dn(dn(p5lo * elo) * Slo)
        ghi = up(up(p5hi * ehi) * Shi)
        g5lo = dn(G52_LO - ghi)
        g5hi = up(G52_HI - glo)
    else:
        # Gamma(5/2, x) = e^{-x} [ sqrt(x)(x + 3/2) + 3/(4K) ],  K = y + (1/2)/(y + 1/(y + (3/2)/(y + ...))), y = sqrt(x)
        if slo >= 6.0:
            N = 20
        elif slo >= 4.0:
            N = 28
        elif slo >= 3.0:
            N = 40
        else:
            N = 60
        tlo = slo
        thi = INF
        for n in range(N, 0, -1):
            a = 0.5 * n
            nlo = dn(slo + dn(a / thi)) if thi < INF else slo
            nhi = up(shi + up(a / tlo))
            tlo = nlo
            thi = nhi
        Blo = dn(dn(slo * dn(xlo + 1.5)) + dn(0.75 / thi))
        Bhi = up(up(shi * up(xhi + 1.5)) + up(0.75 / tlo))
        g5lo = dn(elo * Blo)
        g5hi = up(ehi * Bhi)
    # Gamma(7/2, x) = (5/2) Gamma(5/2, x) + x^{5/2} e^{-x}
    g7lo = dn(dn(2.5 * g5lo) + dn(p5lo * elo))
    g7hi = up(up(2.5 * g5hi) + up(p5hi * ehi))
    return max(g5lo, 0.0), g5hi, max(g7lo, 0.0), g7hi


@njit(cache=True)
def I52_72(Ulo, Uhi, rlo, rhi):
    """enclosures of I(U, r) = U^{-5/2} Gamma(5/2, U r^2) and I7(U, r) = U^{-7/2} Gamma(7/2, U r^2) over
    U in [Ulo, Uhi] (Ulo > 0) and r in [rlo, rhi] (rlo >= 0).  Both functions decrease in U and in r.
    returns (Ilo, Ihi, I7lo, I7hi)"""
    sUlo = dn(math.sqrt(Ulo))
    sUhi = up(math.sqrt(Uhi))
    d5lo = dn(dn(Ulo * Ulo) * sUlo)           # U^{5/2}
    d5hi = up(up(Uhi * Uhi) * sUhi)
    f5lo = dn(1.0 / d5hi)
    f5hi = up(1.0 / d5lo)
    f7lo = dn(f5lo / Uhi)
    f7hi = up(f5hi / Ulo)
    if rhi == 0.0:
        return dn(f5lo * G52_LO), up(f5hi * G52_HI), dn(f7lo * G72_LO), up(f7hi * G72_HI)
    xlo = dn(Ulo * dn(rlo * rlo))
    xhi = up(Uhi * up(rhi * rhi))
    if xlo > 690.0:
        # e^{-x} B(x) <= e^{-x/2} <= e^{-345} < 1e-149 for x >= 690, for both gamma functions
        return 0.0, up(f5hi * 1e-149), 0.0, up(f7hi * 1e-149)
    if xhi > 690.0:
        a, g5hi, b, g7hi = gamma_25_35(xlo, xlo)
        return 0.0, up(f5hi * g5hi), 0.0, up(f7hi * g7hi)
    g5lo, g5hi, g7lo, g7hi = gamma_25_35(xlo, xhi)
    return dn(f5lo * g5lo), up(f5hi * g5hi), dn(f7lo * g7lo), up(f7hi * g7hi)


@njit(cache=True)
def I52_lo(U, r):
    a, b, c, d = I52_72(U, U, r, r)
    return a


@njit(cache=True)
def I52_hi(U, r):
    a, b, c, d = I52_72(U, U, r, r)
    return b


@njit(cache=True)
def I72_hi(U, r):
    a, b, c, d = I52_72(U, U, r, r)
    return d


# ----------------------------------------------------------------------------------------------- union of three disks
# geometry array of a centre (X, Y), Y > 0, for the disks centred at v1 = (0,0), v2 = (1,0), v3 = (X, Y)
#  0-1 l13, 2-3 l23, 4-5 l13^2, 6-7 l23^2, 8-11 e13 (x lo, x hi, y lo, y hi), 12-15 e23, 16-21 omega_1..3 (lo, hi),
#  22 X, 23 Y.  e_ab is the unit vector from v_a to v_b; omega_i is the interior angle at v_i.
@njit(cache=True)
def make_geo(X, Y):
    g = np.empty(24)
    a2lo = dn(dn(X * X) + dn(Y * Y))
    a2hi = up(up(X * X) + up(Y * Y))
    l13lo = dn(math.sqrt(a2lo))
    l13hi = up(math.sqrt(a2hi))
    xmlo = dn(X - 1.0)
    xmhi = up(X - 1.0)
    m2lo = 0.0
    if xmhi < 0.0:
        m2lo = dn(xmhi * xmhi)
    elif xmlo > 0.0:
        m2lo = dn(xmlo * xmlo)
    m2hi = up(max(xmlo * xmlo, xmhi * xmhi))
    b2lo = dn(m2lo + dn(Y * Y))
    b2hi = up(m2hi + up(Y * Y))
    l23lo = dn(math.sqrt(b2lo))
    l23hi = up(math.sqrt(b2hi))
    g[0] = l13lo
    g[1] = l13hi
    g[2] = l23lo
    g[3] = l23hi
    g[4] = a2lo
    g[5] = a2hi
    g[6] = b2lo
    g[7] = b2hi
    a, b = idiv_pos(X, X, l13lo, l13hi)
    g[8] = a
    g[9] = b
    a, b = idiv_pos(Y, Y, l13lo, l13hi)
    g[10] = a
    g[11] = b
    a, b = idiv_pos(xmlo, xmhi, l23lo, l23hi)
    g[12] = a
    g[13] = b
    a, b = idiv_pos(Y, Y, l23lo, l23hi)
    g[14] = a
    g[15] = b
    # interior angles: omega_1 = atan2(Y, X), omega_2 = atan2(Y, 1 - X), omega_3 = pi - omega_1 - omega_2
    w1lo, w1hi = atan2_iv(Y, Y, X, X)
    w2lo, w2hi = atan2_iv(Y, Y, dn(1.0 - X), up(1.0 - X))
    g[16] = w1lo
    g[17] = w1hi
    g[18] = w2lo
    g[19] = w2hi
    g[20] = max(dn(dn(PI_LO - w1hi) - w2hi), 0.0)
    g[21] = min(up(up(PI_HI - w1lo) - w2lo), PI_HI)
    g[22] = X
    g[23] = Y
    return g


@njit(cache=True)
def _side(ri, rj, llo, lhi, l2lo, l2hi, exlo, exhi, eylo, eyhi):
    """circle of radius ri at c_i and the disk of radius rj at c_j = c_i + l e, e = (ex, ey).
    returns mask (1: circle i may lie inside disk j, 2: circle i may avoid the interior of disk j,
    4: the circles may cross), the half-width phi of the arc of circle i inside disk j, and the two
    intersection points relative to c_i, P+ = t e + u e_perp (angle +phi from e) and P- = t e - u e_perp,
    with e_perp the counterclockwise rotation of e."""
    F1lo = dn(dn(rj - ri) + llo)
    F1hi = up(up(rj - ri) + lhi)
    F2lo = dn(dn(ri + rj) - lhi)
    F2hi = up(up(ri + rj) - llo)
    F3lo = dn(dn(ri - rj) + llo)
    F3hi = up(up(ri - rj) + lhi)
    F4lo = dn(dn(ri + rj) + llo)
    F4hi = up(up(ri + rj) + lhi)
    mask = 0
    if F3lo <= 0.0:
        mask |= 1
    if F1lo <= 0.0 or F2lo <= 0.0:
        mask |= 2
    if F1hi > 0.0 and F2hi > 0.0 and F3hi > 0.0:
        mask |= 4
    phlo = 0.0
    phhi = 0.0
    ppxlo = 0.0
    ppxhi = 0.0
    ppylo = 0.0
    ppyhi = 0.0
    pmxlo = 0.0
    pmxhi = 0.0
    pmylo = 0.0
    pmyhi = 0.0
    if mask & 4:
        # t = ((ri - rj)(ri + rj) + l^2) / (2 l),  u = sqrt(F1 F2 F3 F4) / (2 l)
        alo, ahi = imul(dn(ri - rj), up(ri - rj), dn(ri + rj), up(ri + rj))
        nlo = dn(alo + l2lo)
        nhi = up(ahi + l2hi)
        tlo, thi = idiv_pos(nlo, nhi, 2.0 * llo, 2.0 * lhi)
        plo, phi = imul(F1lo, F1hi, F2lo, F2hi)
        qlo, qhi = imul(F3lo, F3hi, F4lo, F4hi)
        Plo, Phi = imul(plo, phi, qlo, qhi)
        ulo = dn(dn(math.sqrt(max(Plo, 0.0))) / up(2.0 * lhi))
        uhi = up(up(math.sqrt(max(Phi, 0.0))) / dn(2.0 * llo))
        ulo = max(ulo, 0.0)
        phlo, phhi = atan2_iv(ulo, uhi, tlo, thi)
        # e_perp = (-ey, ex)
        txlo, txhi = imul(tlo, thi, exlo, exhi)
        tylo, tyhi = imul(tlo, thi, eylo, eyhi)
        uxlo, uxhi = imul(ulo, uhi, -eyhi, -eylo)
        uylo, uyhi = imul(ulo, uhi, exlo, exhi)
        ppxlo = dn(txlo + uxlo)
        ppxhi = up(txhi + uxhi)
        ppylo = dn(tylo + uylo)
        ppyhi = up(tyhi + uyhi)
        pmxlo = dn(txlo - uxhi)
        pmxhi = up(txhi - uxlo)
        pmylo = dn(tylo - uyhi)
        pmyhi = up(tyhi - uylo)
    return mask, phlo, phhi, ppxlo, ppxhi, ppylo, ppyhi, pmxlo, pmxhi, pmylo, pmyhi


@njit(cache=True)
def _arc_term(kind, r2lo, r2hi, Llo, Lhi, sxlo, sxhi, sylo, syhi, exlo, exhi, eylo, eyhi, X, Y):
    """enclosure of r^2 L + p (E_y - S_y) - q (E_x - S_x) for the arc from S to E (offsets from the centre (p, q)):
    kind 0: centre (0,0); 1: centre (1,0); 2: centre (X, Y)"""
    alo, ahi = imul(r2lo, r2hi, Llo, Lhi)
    if kind == 0:
        return alo, ahi
    dylo = dn(eylo - syhi)
    dyhi = up(eyhi - sylo)
    if kind == 1:
        return dn(alo + dylo), up(ahi + dyhi)
    dxlo = dn(exlo - sxhi)
    dxhi = up(exhi - sxlo)
    blo, bhi = imul(X, X, dylo, dyhi)
    clo, chi = imul(Y, Y, dxlo, dxhi)
    return dn(dn(alo + blo) - chi), up(up(ahi + bhi) - clo)


@njit(cache=True)
def _circle(kind, r, wlo, whi, sj, sk, X, Y):
    """enclosure of the Green contribution of circle i (sum over its exposed arcs of r^2 E + p dy - q dx).
    sj, sk: _side data of the disks j and k, ordered so that a counterclockwise turn by the interior angle
    omega in [wlo, whi] takes the direction of v_j to that of v_k."""
    r2lo = dn(r * r)
    r2hi = up(r * r)
    mj = sj[0]
    mk = sk[0]
    reslo = INF
    reshi = -INF
    for aj in (1, 2, 4):
        if not (mj & aj):
            continue
        for ak in (1, 2, 4):
            if not (mk & ak):
                continue
            if aj == 1 or ak == 1:
                clo = 0.0
                chi = 0.0
                reslo = min(reslo, clo)
                reshi = max(reshi, chi)
                continue
            if aj == 2 and ak == 2:
                clo = dn(TWOPI_LO * r2lo)
                chi = up(TWOPI_HI * r2hi)
                reslo = min(reslo, clo)
                reshi = max(reshi, chi)
                continue
            if aj == 4 and ak == 2:
                s = sj
            elif aj == 2 and ak == 4:
                s = sk
            else:
                s = sj   # placeholder, both arcs handled below
            if not (aj == 4 and ak == 4):
                # one arc: exposed from P+ ccw to P-, angle 2 pi - 2 phi
                Llo = dn(TWOPI_LO - 2.0 * s[2])
                Lhi = up(TWOPI_HI - 2.0 * s[1])
                clo, chi = _arc_term(kind, r2lo, r2hi, Llo, Lhi, s[3], s[4], s[5], s[6], s[7], s[8], s[9], s[10], X, Y)
                reslo = min(reslo, clo)
                reshi = max(reshi, chi)
                continue
            # two arcs A_j = [-pj, pj], A_k = [w - pk, w + pk] (angles from the direction of v_j)
            pjlo = sj[1]
            pjhi = sj[2]
            pklo = sk[1]
            pkhi = sk[2]
            D1lo = dn(dn(wlo - pjhi) - pkhi)             # inner gap   w - pj - pk
            D1hi = up(up(whi - pjlo) - pklo)
            D2lo = dn(dn(wlo + pklo) - pjhi)             # w + pk - pj
            D2hi = up(up(whi + pkhi) - pjlo)
            D3lo = dn(dn(wlo + pjlo) - pkhi)             # w + pj - pk
            D3hi = up(up(whi + pjhi) - pklo)
            D4lo = dn(dn(dn(TWOPI_LO - whi) - pjhi) - pkhi)   # outer gap 2 pi - w - pj - pk
            D4hi = up(up(up(TWOPI_HI - wlo) - pjlo) - pklo)
            # piece P1 from L = P_j+ to A1 = P_k- (angle D1)
            p1lo, p1hi = _arc_term(kind, r2lo, r2hi, D1lo, D1hi, sj[3], sj[4], sj[5], sj[6],
                                   sk[7], sk[8], sk[9], sk[10], X, Y)
            p1_yes = D1hi > 0.0
            p1_no = D1lo <= 0.0
            st_b1 = D2hi >= 0.0
            st_l = D2lo < 0.0
            en_a2 = D3lo <= 0.0
            en_r = D3hi > 0.0
            # (B1, R): from P_k+ to P_j-, angle D4
            if st_b1 and en_r:
                brlo, brhi = _arc_term(kind, r2lo, r2hi, D4lo, D4hi, sk[3], sk[4], sk[5], sk[6],
                                       sj[7], sj[8], sj[9], sj[10], X, Y)
                for p2 in (0, 1):
                    if p2 == 1 and not (D4hi > 0.0):
                        continue
                    if p2 == 0 and not (D4lo <= 0.0):
                        continue
                    for p1 in (0, 1):
                        if p1 == 1 and not p1_yes:
                            continue
                        if p1 == 0 and not p1_no:
                            continue
                        if p1 == 1 and p2 == 0:
                            continue
                        clo = 0.0
                        chi = 0.0
                        if p1 == 1:
                            clo = p1lo
                            chi = p1hi
                        if p2 == 1:
                            clo = dn(clo + brlo)
                            chi = up(chi + brhi)
                        reslo = min(reslo, clo)
                        reshi = max(reshi, chi)
            if p1_no:
                # (B1, A2): from P_k+ to P_k-, angle 2 pi - 2 pk
                if st_b1 and en_a2:
                    Llo = dn(TWOPI_LO - 2.0 * pkhi)
                    Lhi = up(TWOPI_HI - 2.0 * pklo)
                    clo, chi = _arc_term(kind, r2lo, r2hi, Llo, Lhi, sk[3], sk[4], sk[5], sk[6],
                                         sk[7], sk[8], sk[9], sk[10], X, Y)
                    reslo = min(reslo, clo)
                    reshi = max(reshi, chi)
                # (L, R): from P_j+ to P_j-, angle 2 pi - 2 pj
                if st_l and en_r:
                    Llo = dn(TWOPI_LO - 2.0 * pjhi)
                    Lhi = up(TWOPI_HI - 2.0 * pjlo)
                    clo, chi = _arc_term(kind, r2lo, r2hi, Llo, Lhi, sj[3], sj[4], sj[5], sj[6],
                                         sj[7], sj[8], sj[9], sj[10], X, Y)
                    reslo = min(reslo, clo)
                    reshi = max(reshi, chi)
    return reslo, reshi


@njit(cache=True)
def _neg_side(s):
    """the data of _side seen with the opposite direction vector: only used through _side itself"""
    return s


@njit(cache=True)
def union3(r1, r2, r3, g):
    """enclosure (lo, hi) of the area of B((0,0), r1) u B((1,0), r2) u B((X,Y), r3), r_i > 0, geometry g = make_geo(X, Y)"""
    X = g[22]
    Y = g[23]
    # pair (1,2): l = 1, e = (1, 0)
    s12 = _side(r1, r2, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0)
    s21 = _side(r2, r1, 1.0, 1.0, 1.0, 1.0, -1.0, -1.0, 0.0, 0.0)
    # pair (1,3): e13
    s13 = _side(r1, r3, g[0], g[1], g[4], g[5], g[8], g[9], g[10], g[11])
    s31 = _side(r3, r1, g[0], g[1], g[4], g[5], -g[9], -g[8], -g[11], -g[10])
    # pair (2,3): e23
    s23 = _side(r2, r3, g[2], g[3], g[6], g[7], g[12], g[13], g[14], g[15])
    s32 = _side(r3, r2, g[2], g[3], g[6], g[7], -g[13], -g[12], -g[15], -g[14])
    # circle 1: (j, k) = (2, 3); circle 2: (3, 1); circle 3: (1, 2)
    c1lo, c1hi = _circle(0, r1, g[16], g[17], s12, s13, X, Y)
    c2lo, c2hi = _circle(1, r2, g[18], g[19], s23, s21, X, Y)
    c3lo, c3hi = _circle(2, r3, g[20], g[21], s31, s32, X, Y)
    lo = dn(dn(c1lo + c2lo) + c3lo) * 0.5
    hi = up(up(c1hi + c2hi) + c3hi) * 0.5
    # the union lies between the largest disk and the sum of the disk areas
    big = max(r1, max(r2, r3))
    blo = dn(PI_LO * dn(big * big))
    shi = up(PI_HI * up(up(up(r1 * r1) + up(r2 * r2)) + up(r3 * r3)))
    return max(lo, blo), min(hi, shi)


@njit(cache=True)
def union3_hi(r1, r2, r3, g):
    a, b = union3(r1, r2, r3, g)
    return b


@njit(cache=True)
def union3_lo(r1, r2, r3, g):
    a, b = union3(r1, r2, r3, g)
    return a
