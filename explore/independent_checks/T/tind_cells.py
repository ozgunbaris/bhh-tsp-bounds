"""
Cell bounds for T (paper/bhh_bounds.tex, Section 6), independent implementation.

Notation of the paper: vertices v1 = (0,0), v2 = (1,0), v3 = z (index 0, 1, 2 here); pairs (1,2), (1,3), (2,3)
(index 0, 1, 2).  For a square Z with centre zhat and a level cell [zeta_{l-1}, zeta_l]:

  psi_lower   the value Psi_{Z,l} of the data of Proposition 6.7 (Definition 6.4), rounded as in Remark 6.8:
              T >= 4 pi kappa sum_l sum_Z h^2 (zeta_l - zeta_{l-1}) Psi_{Z,l}.
              Square data in paper mode: sides zhat +- delta, angle bounds from the law of cosines at zhat plus
              the margins 1.05 delta / |zhat - p| (appendix "Angle bounds"), psi bound of the appendix.
              Square data in exact mode: sides from the corners of Z, angle bounds = exact maxima of the
              interior angles over Z (corners), psi bound = exact minimum of the cosine over the side range.
  psi_upper   an upper bound of F(z, zeta) / kappa over the cell, where
              F(z, zeta) = kappa [ I(U(tau+), r_min) + sum_i int_{mu_i}^{tau_i} I7(U_i(s), r_min) s theta_i(s) ds ]
              is the exact inner integral of (eq:rzeta) (decomposition of E_x into A and the sets F_i of Lemma 6.1
              with infinitely fine steps).  The exact cell integral of T/(4 pi) is the integral of F over the cell.

Square data rows (39 doubles): 0 xc, 1 yc, 2 delta, 3-5 side lower bounds, 6-8 side upper bounds,
9-11 mu (upper bounds for psi_lower, lower bounds for psi_upper), 12-14 angle bounds (upper for psi_lower,
lower for psi_upper), 15-38 make_geo(xc, yc).
"""
import math
import numpy as np
from numba import njit, prange
from tind_core import (up, dn, imul, atan_iv, acos_pt, acos_lo, acos_hi, I52_72, union3, make_geo,
                       PI_LO, PI_HI, PIH_LO, PIH_HI, TWOPI_LO, TWOPI_HI, ISQ2_HI)

NSQ = 39
# pairs of a vertex i: (pair to j, pair to k, j, k)
#   vertex 0: pairs (0,1)=0 and (0,2)=1, j=1, k=2 ; vertex 1: (0,1)=0, (1,2)=2, j=0, k=2 ; vertex 2: (0,2)=1, (1,2)=2
PAIR_J = (0, 0, 1)
PAIR_K = (1, 2, 2)
OPP = (2, 1, 0)
VJ = (1, 0, 0)
VK = (2, 2, 1)


# ----------------------------------------------------------------------------------------------- squares of D
def squares_inside(h):
    """integer corners (ix, ie) of the squares [ix h, (ix+1) h] x [ie h, (ie+1) h] contained in D"""
    n = int(round(1.0 / h))
    out = []
    for ix in range(0, n // 2):
        x0 = ix * h
        if x0 + h > 0.5:
            break
        for ie in range(0, n):
            y1 = (ie + 1) * h
            if (1.0 - x0) ** 2 + y1 * y1 <= 1.0:      # exact for dyadic h: farthest corner from (1,0)
                out.append((ix, ie))
            else:
                break
    return np.array(out, dtype=np.int64)


def squares_meeting(h):
    """integer corners of the squares that meet D (used for the upper bound of T)"""
    n = int(round(1.0 / h))
    out = []
    for ix in range(0, n // 2):
        x0 = ix * h
        if x0 >= 0.5:
            break
        for ie in range(0, n):
            y0 = ie * h
            if (1.0 - x0 - h) ** 2 + y0 * y0 < 1.0:   # nearest corner to (1,0) inside the unit disk
                out.append((ix, ie))
            else:
                break
    return np.array(out, dtype=np.int64)


# ----------------------------------------------------------------------------------------------- square data
@njit(cache=True)
def _hyp(x, y):
    """enclosure of sqrt(x^2 + y^2) for doubles x, y >= 0"""
    if x == 0.0 and y == 0.0:
        return 0.0, 0.0
    a = max(dn(dn(x * x) + dn(y * y)), 0.0)
    return max(dn(math.sqrt(a)), 0.0), up(math.sqrt(up(up(x * x) + up(y * y))))


@njit(cache=True)
def square_lower(ix, ie, h, mode):
    """square data for psi_lower; mode 0: paper, mode 1: exact"""
    row = np.empty(NSQ)
    x0 = ix * h
    y0 = ie * h
    xc = x0 + 0.5 * h
    yc = y0 + 0.5 * h
    delta = up(h * ISQ2_HI)
    g = make_geo(xc, yc)
    row[0] = xc
    row[1] = yc
    row[2] = delta
    row[3] = 1.0
    row[6] = 1.0
    if mode == 0:
        row[4] = dn(g[0] - delta)
        row[7] = up(g[1] + delta)
        row[5] = dn(g[2] - delta)
        row[8] = up(g[3] + delta)
    else:
        a, b = _hyp(x0, y0)
        c, d = _hyp(up(x0 + h), up(y0 + h))
        row[4] = a
        row[7] = d
        a, b = _hyp(dn(dn(1.0 - x0) - h), y0)      # nearest corner to (1,0): (x0+h, y0)
        c, d = _hyp(up(1.0 - x0), up(y0 + h))      # farthest corner: (x0, y0+h)
        row[5] = a
        row[8] = d
    row[9] = max(1.0, row[7])
    row[10] = max(1.0, row[8])
    row[11] = max(row[7], row[8])
    if mode == 0:
        # law of cosines at zhat plus the margins 1.05 delta / |zhat - p| (arcsin x <= 1.05 x on [0, 1/2])
        l13lo, l13hi, l23lo, l23hi = g[0], g[1], g[2], g[3]
        e1 = up(delta / l13lo)
        e2 = up(delta / l23lo)
        m1 = up(1.05 * e1)
        m2 = up(1.05 * e2)
        c1 = dn(xc / l13hi)
        w1 = acos_hi(c1)
        c2 = dn(dn(1.0 - xc) / l23hi)
        w2 = acos_hi(c2)
        n3lo = dn(dn(dn(xc * xc) + dn(yc * yc)) - xc)
        if n3lo >= 0.0:
            c3 = dn(n3lo / up(l13hi * l23hi))
        else:
            c3 = dn(n3lo / dn(l13lo * l23lo))
        w3 = acos_hi(c3)
        row[12] = PI_HI if e1 > 0.5 else min(up(w1 + m1), PI_HI)
        row[13] = PI_HI if e2 > 0.5 else min(up(w2 + m2), PI_HI)
        row[14] = PI_HI if (e1 > 0.5 or e2 > 0.5) else min(up(w3 + up(m1 + m2)), PI_HI)
    else:
        # exact maxima over Z: omega_1 at (x0, y0+h), omega_2 at (x0+h, y0+h), omega_3 at (x0+h, y0)
        if x0 == 0.0:
            row[12] = PIH_HI
        else:
            q = up(up(y0 + h) / x0)
            a, b = atan_iv(q, q)
            row[12] = min(b, PI_HI)
        q = up(up(y0 + h) / dn(dn(1.0 - x0) - h))
        a, b = atan_iv(q, q)
        row[13] = min(b, PI_HI)
        if y0 == 0.0:
            row[14] = PI_HI
        else:
            q1 = dn(y0 / up(x0 + h))
            q2 = dn(y0 / up(up(1.0 - x0) - h))
            a1, b1 = atan_iv(q1, q1)
            a2, b2 = atan_iv(q2, q2)
            row[14] = min(up(up(PI_HI - a1) - a2), PI_HI)
    for i in range(24):
        row[15 + i] = g[i]
    return row


@njit(cache=True)
def square_upper(x0, y0, h):
    """square data for psi_upper on the square [x0, x0+h] x [y0, y0+h] (0 <= x0, x0 + h <= 1/2, y0 >= 0)"""
    row = np.empty(NSQ)
    xc = x0 + 0.5 * h
    yc = y0 + 0.5 * h
    delta = up(h * ISQ2_HI)
    g = make_geo(xc, yc)
    row[0] = xc
    row[1] = yc
    row[2] = delta
    row[3] = 1.0
    row[6] = 1.0
    a, b = _hyp(x0, y0)
    c, d = _hyp(up(x0 + h), up(y0 + h))
    row[4] = a
    row[7] = d
    a, b = _hyp(dn(dn(1.0 - x0) - h), y0)
    c, d = _hyp(up(1.0 - x0), up(y0 + h))
    row[5] = a
    row[8] = d
    row[9] = max(1.0, row[4])
    row[10] = max(1.0, row[5])
    row[11] = max(row[4], row[5])
    # exact minima of the interior angles over the square
    if y0 == 0.0:
        row[12] = 0.0
        row[13] = 0.0
    else:
        q = dn(y0 / up(x0 + h))
        a, b = atan_iv(q, q)
        row[12] = max(a, 0.0)
        q = dn(y0 / up(1.0 - x0))
        a, b = atan_iv(q, q)
        row[13] = max(a, 0.0)
    if x0 == 0.0:
        b1 = PIH_HI
    else:
        q = up(up(y0 + h) / x0)
        a, b1 = atan_iv(q, q)
    q = up(up(y0 + h) / dn(1.0 - x0))
    a, b2 = atan_iv(q, q)
    row[14] = max(dn(dn(PI_LO - b1) - b2), 0.0)
    for i in range(24):
        row[15 + i] = g[i]
    return row


# ----------------------------------------------------------------------------------------------- angle bounds
@njit(cache=True)
def psibar_paper(s, llo, lhi, b):
    """upper bound of psi(s; l, b) over l in [llo, lhi] (appendix "Angle bounds")"""
    if llo <= 0.0:
        return PI_HI
    c1 = dn(llo / (2.0 * s))
    nlo, nhi = imul(dn(s - b), up(s - b), dn(s + b), up(s + b))
    if s >= b:
        if nlo >= 0.0:
            c2 = dn(nlo / up(2.0 * lhi * s))
        else:
            c2 = dn(nlo / dn(2.0 * lhi * s))
    else:
        c2 = dn(nlo / dn(2.0 * llo * s))
    return acos_hi(dn(c1 + c2))


@njit(cache=True)
def psibar_exact(s, llo, lhi, b):
    """upper bound of psi(s; l, b) over l in [llo, lhi]: exact minimum over l of l/(2s) + (s^2 - b^2)/(2 s l)"""
    if llo <= 0.0:
        return PI_HI
    nlo, nhi = imul(dn(s - b), up(s - b), dn(s + b), up(s + b))
    if nlo <= 0.0:
        f = dn(dn(llo / (2.0 * s)) + dn(nlo / dn(2.0 * s * llo)))
    else:
        rlo = dn(math.sqrt(nlo))
        rhi = up(math.sqrt(nlo))
        if rhi <= llo:
            f = dn(dn(llo / (2.0 * s)) + dn(nlo / up(2.0 * s * llo)))
        elif rlo >= lhi:
            f = dn(dn(lhi / (2.0 * s)) + dn(nlo / up(2.0 * s * lhi)))
        else:
            f = dn(rlo / s)
    return acos_hi(f)


@njit(cache=True)
def omega_hi(p1, p2, w):
    """upper bound of Omega(p1, p2, w) of Lemma 6.6 at upper bounds of its arguments"""
    a = up(2.0 * p1 + 2.0 * p2)
    bp = max(dn(dn(p1 + p2) - w), 0.0)
    first = up(a - bp)
    m = max(first, max(2.0 * p1, 2.0 * p2))
    return min(m, TWOPI_HI)


@njit(cache=True)
def omega_lo_max(p1, p2, w):
    """lower bound of max{2p1 + 2p2 - (p1 + p2 - w)_+, 2p1, 2p2} at lower bounds of its arguments"""
    bp = max(up(up(p1 + p2) - w), 0.0)
    first = dn(dn(2.0 * p1 + 2.0 * p2) - bp)
    return max(first, max(2.0 * p1, 2.0 * p2))


@njit(cache=True)
def psi_cos_lo(sig, sigp, llo, lhi, b):
    """lower bound of psi(x; l, b') over x in [sig, sigp], l in [llo, lhi], b' >= b"""
    if llo <= 0.0:
        return 0.0
    c = up(up(up(sigp / (2.0 * llo)) + up(lhi / (2.0 * sig))) - dn(dn(b * b) / up(2.0 * sigp * lhi)))
    if c >= 1.0:
        return 0.0
    return acos_lo(c)


# ----------------------------------------------------------------------------------------------- cell values
@njit(cache=True)
def psi_lower(kappa, c, sq, zprev, zl, d, psimode, cnt):
    """Psi of Definition 6.4 with the data of Proposition 6.7 for the square data sq and the cell [zprev, zl].
    cnt[0] += number of union evaluations, cnt[1] += number of steps that ended because theta <= 0"""
    delta = sq[2]
    g = sq[15:39]
    abar = np.empty(3)
    for p in range(3):
        abar[p] = up(2.0 * zl + up(sq[6 + p] / kappa))
    if c < 0.0:
        rbar = up(-c / dn(2.0 * kappa * zprev))
    else:
        rbar = 0.0
    tlo = np.empty(3)
    thi = np.empty(3)
    for i in range(3):
        a = abar[PAIR_J[i]]
        b = abar[PAIR_K[i]]
        o = abar[OPP[i]]
        tlo[i] = dn(dn(a + b) - o) * 0.5
        thi[i] = up(up(a + b) - o) * 0.5
    tp0 = max(thi[0], sq[9])
    tp1 = max(thi[1], sq[10])
    tp2 = max(thi[2], sq[11])
    Uplus = union3(tp0, tp1, up(tp2 + delta), g)[1]
    cnt[0] += 1
    psi = I52_72(Uplus, Uplus, rbar, rbar)[0]
    rad = np.empty(3)
    for i in range(3):
        mui = sq[9 + i]
        if not (tlo[i] > mui):
            continue
        pj = PAIR_J[i]
        pk = PAIR_K[i]
        vj = VJ[i]
        vk = VK[i]
        muj = sq[9 + vj]
        muk = sq[9 + vk]
        wi = sq[12 + i]
        sprev = tlo[i]
        while True:
            s = max(dn(sprev - d), mui)
            bj = max(up(abar[pj] - s), muj)
            bk = max(up(abar[pk] - s), muk)
            if psimode == 0:
                qj = psibar_paper(s, sq[3 + pj], sq[6 + pj], bj)
                qk = psibar_paper(s, sq[3 + pk], sq[6 + pk], bk)
            else:
                qj = psibar_exact(s, sq[3 + pj], sq[6 + pj], bj)
                qk = psibar_exact(s, sq[3 + pk], sq[6 + pk], bk)
            om = omega_hi(qj, qk, wi)
            theta = dn(TWOPI_LO - om)
            if theta <= 0.0:
                cnt[1] += 1
                break
            dl = dn(dn(dn(sprev - s) * dn(sprev + s)) * theta) * 0.5
            rad[i] = s
            rad[vj] = bj
            rad[vk] = bk
            Ub = union3(rad[0], rad[1], up(rad[2] + delta), g)[1]
            cnt[0] += 1
            t1 = I52_72(Ub, Ub, rbar, rbar)[0]
            u2 = dn(Ub + dl)
            t2 = I52_72(u2, u2, rbar, rbar)[1]
            term = dn(t1 - t2)
            if term > 0.0:
                psi = dn(psi + term)
            if s <= mui:
                break
            sprev = s
    return psi


@njit(cache=True)
def psi_upper(kappa, c, sq, za, zb, d, cnt):
    """upper bound of F(z, zeta) / kappa over z in the square of sq and zeta in [za, zb]"""
    delta = sq[2]
    g = sq[15:39]
    alo = np.empty(3)
    for p in range(3):
        alo[p] = dn(2.0 * za + dn(sq[3 + p] / kappa))
    ahi = np.empty(3)
    for p in range(3):
        ahi[p] = up(2.0 * zb + up(sq[6 + p] / kappa))
    if c < 0.0:
        rho = dn(-c / up(2.0 * kappa * zb))
    else:
        rho = 0.0
    tlo = np.empty(3)
    thi = np.empty(3)
    for i in range(3):
        tlo[i] = dn(dn(alo[PAIR_J[i]] + alo[PAIR_K[i]]) - ahi[OPP[i]]) * 0.5
        thi[i] = up(up(ahi[PAIR_J[i]] + ahi[PAIR_K[i]]) - alo[OPP[i]]) * 0.5
    t0 = max(tlo[0], sq[9])
    t1 = max(tlo[1], sq[10])
    t2 = max(dn(max(tlo[2], sq[11]) - delta), 0.0)
    UA = union3(t0, t1, t2, g)[0]
    cnt[0] += 1
    psi = I52_72(UA, UA, rho, rho)[1]
    rad = np.empty(3)
    for i in range(3):
        mui = sq[9 + i]
        if not (thi[i] > mui):
            continue
        pj = PAIR_J[i]
        pk = PAIR_K[i]
        vj = VJ[i]
        vk = VK[i]
        muj = sq[9 + vj]
        muk = sq[9 + vk]
        wi = sq[12 + i]
        sp = thi[i]
        while True:
            s = max(dn(sp - d), mui)
            bj = max(dn(alo[pj] - sp), muj)
            bk = max(dn(alo[pk] - sp), muk)
            qj = psi_cos_lo(s, sp, sq[3 + pj], sq[6 + pj], bj)
            qk = psi_cos_lo(s, sp, sq[3 + pk], sq[6 + pk], bk)
            m = omega_lo_max(qj, qk, wi)
            if m >= TWOPI_HI:
                cnt[1] += 1
                break
            th = up(TWOPI_HI - m)
            w = up(up(up(sp - s) * up(sp + s)) * 0.5)
            rad[i] = s
            rad[vj] = bj
            rad[vk] = bk
            Un = union3(rad[0], rad[1], max(dn(rad[2] - delta), 0.0), g)[0]
            cnt[0] += 1
            i7 = I52_72(Un, Un, rho, rho)[3]
            psi = up(psi + up(up(th * w) * i7))
            if s <= mui:
                break
            sp = s
    return psi


# ----------------------------------------------------------------------------------------------- grid sums
@njit(cache=True)
def build_lower(corners, h, mode):
    n = corners.shape[0]
    SQ = np.empty((n, NSQ))
    for q in range(n):
        SQ[q] = square_lower(corners[q, 0], corners[q, 1], h, mode)
    return SQ


@njit(cache=True)
def build_upper(corners, h):
    n = corners.shape[0]
    SQ = np.empty((n, NSQ))
    for q in range(n):
        SQ[q] = square_upper(corners[q, 0] * h, corners[q, 1] * h, h)
    return SQ


@njit(parallel=True, cache=True)
def grid_lower(kappa, c, SQ, q0, q1, zeta, l0, l1, d, psimode, h, nblocks):
    """partial sums over the squares q0 <= q < q1 and the cells [zeta[l], zeta[l+1]], l0 <= l < l1, of
    h^2 (zeta_{l+1} - zeta_l) Psi (rounded down); returns (sums per block and cell, counters per block)"""
    ncell = l1 - l0
    part = np.zeros((nblocks, ncell))
    cnts = np.zeros((nblocks, 2), dtype=np.int64)
    h2 = h * h
    for b in prange(nblocks):
        cnt = np.zeros(2, dtype=np.int64)
        for q in range(q0 + b, q1, nblocks):
            for l in range(l0, l1):
                zp = zeta[l]
                zc = zeta[l + 1]
                if c < 0.0 and zp <= 0.0:
                    continue
                v = psi_lower(kappa, c, SQ[q], zp, zc, d, psimode, cnt)
                w = dn(h2 * dn(zc - zp))
                part[b, l - l0] = dn(part[b, l - l0] + dn(w * v))
        cnts[b, 0] = cnt[0]
        cnts[b, 1] = cnt[1]
    return part, cnts


@njit(parallel=True, cache=True)
def grid_upper(kappa, c, SQ, q0, q1, zeta, l0, l1, d, h, nblocks):
    """as grid_lower for upper bounds: sums of h^2 (zeta_{l+1} - zeta_l) Psi_upper, rounded up"""
    ncell = l1 - l0
    part = np.zeros((nblocks, ncell))
    cnts = np.zeros((nblocks, 2), dtype=np.int64)
    h2 = h * h
    for b in prange(nblocks):
        cnt = np.zeros(2, dtype=np.int64)
        for q in range(q0 + b, q1, nblocks):
            for l in range(l0, l1):
                za = zeta[l]
                zb = zeta[l + 1]
                v = psi_upper(kappa, c, SQ[q], za, zb, d, cnt)
                w = up(h2 * up(zb - za))
                part[b, l - l0] = up(part[b, l - l0] + up(w * v))
        cnts[b, 0] = cnt[0]
        cnts[b, 1] = cnt[1]
    return part, cnts


def sum_dn(values):
    s = 0.0
    for v in values:
        s = float(np.nextafter(s + float(v), -np.inf))
    return s


def sum_up(values):
    s = 0.0
    for v in values:
        s = float(np.nextafter(s + float(v), np.inf))
    return s


def zeta_edges(first, growth, zmax):
    """edges 0 = zeta_0 < zeta_1 < ... with zeta_l = zeta_{l-1} + first growth^{l-1}, up to the first edge >= zmax
    (Section 8.7, "Grids"); the steps are formed by repeated multiplication in double precision"""
    e = [0.0]
    step = first
    while e[-1] < zmax:
        e.append(e[-1] + step)
        step *= growth
    return np.array(e)
