"""
Cell bounds of Proposition prop:cells3 (paper/bhh_bounds.tex, Section 8.5) for T3, high bins and low bins, with the
rounding of Remark rem:rounding3, written from the statements of the paper without production code.

Notation: vertices v1 = (0,0), v2 = (1,0), v3 = z (index 0, 1, 2).  For the open vertex k the near vertex e and the
far vertex f are fixed on D (Section 8.4): k = 0: (e, f) = (2, 1); k = 1: (2, 0); k = 2: (0, 1).

Square data (Proposition prop:Tcells (i) and (iii), Proposition prop:cells2, Appendix A "Angle bounds"):
  zhat the centre of Z, delta = h/sqrt2 rounded upward; side bounds |zhat| +- delta, |zhat - (1,0)| +- delta, side 1;
  mu bounds the larger side bounds at each vertex; angle bounds omega_hi/omega_lo = angle of the triangle
  (0,0), (1,0), zhat plus/minus the margins 1.05 delta/|zhat - p| (pi and 0 when delta/|zhat - p| > 1/2).
  For the free areas of choice (B) the exact triangle (0,0), (1,0), zhat is used: its sides, their squares (exact,
  because the coordinates of zhat are dyadic with few bits), its angles and their sines and cosines.

cell_high: the sum over k of Psi^hi_{Z,l,k}, numbers (i) to (viii) of the proposition:
  (i)   abar = 2 zeta_l + lam_hi_ef / kappa, rbar = -c / (2 kappa zeta_{l-1})
  (ii)  sig = mu_hi_k - mu_lo_k
  (iii) if mu_lo_k > lam_hi_ek: n = smallest integer with n dth >= mu_lo_k - lam_hi_ek (rounded quotient, then
        lowered while g_1 <= g_0), g_0 = lam_hi_ek, g_i = mu_lo_k - (n - i) dth (double operations), g_n = mu_lo_k;
        theta_lo_i = g_i, theta_hi_i = g_i + sig; otherwise n = 0, theta_lo_0 = lam_lo_ek, theta_hi_0 = lam_hi_ek
  (iv)  A^0_f = max(mu_hi_f, 2 zeta_l + mu_hi_k/kappa - lam_lo_ek), A^0_e = max(mu_hi_e, 2 zeta_l + (1-kappa) lam_hi_ek/kappa);
        A^i_f = max(mu_hi_f, 2 zeta_l + mu_lo_k/kappa + (1-kappa) sig/kappa - g_{i-1}),
        A^i_e = max(mu_hi_e, 2 zeta_l + lam_hi_ek/kappa - g_{i-1})
  (v)   s_0 = max(A_e, abar - A_f), s_j = max(s_{j-1} - d, A_e) (difference rounded downward) until s_j = A_e,
        b_0 = A_f, b_j = max(abar - s_j, A_f); pairs (x_0, y_0) = (s_0, A_f), (x_j, y_j) = (s_{j-1}, b_j)
  (vi)  U^i_j = union area of the radii s_j, b_j, theta_hi_i at v_e, v_f, v_k, triangle with vertex zhat, radius at
        v3 increased by delta (upper end of tind_core.union3)
  (vii) choice (B): with x_e+ = x + delta, x_f+ = y (k = 0, 1) or y + delta (k = 2), Lam(rho) = Uhat_3(rho) - Uhat_2 =
        area of B(v_k, rho) outside the two disks (t3_core.lam_hat); L = Lam(rho-)_+, R = (Lam(rho+) - Lam(rho-))_+,
        rho- = g_{i-1} (0 for i = 0), rho+ = theta_lo_i; for i = 0, L = 0 and R = Lam(rho+)_+
  (viii) Delta^i_j = Lemma lem:ring at v_e for s_j < s_{j-1}, disks B(v_f, b_j), B(v_k, theta_hi_i), omega_hi_e
  term: Upsilon I_9(U_0) for the quadrant, Upsilon (I_9(U_j) - I_9(U_j + Delta_j)) for a strip,
        Upsilon = R (2L + R)/2; terms that are not positive are 0
cell_low: the sum over k of Psi^lo_{Z,l,k}, number (ix): no low bins if lam_lo_ek <= 0; m = largest integer with
  lam_lo_ek - m dth > 0, g'_i = lam_lo_ek - (m - i) dth, g'_m = lam_lo_ek (lowered while g'_0 <= 0);
  A'_f = max(mu_hi_f, 2 zeta_l + mu_hi_k/kappa - g'_{i-1}),
  A'_e = max(mu_hi_e, 2 zeta_l + lam_lo_ek/kappa + (1-kappa) sig'/kappa - g'_{i-1}), sig' = lam_hi_ek - lam_lo_ek,
  s' = max(A'_e, abar - A'_f); U' = union area for the radii s', A'_f, g'_i + sig'; L', R' as in (vii) with
  rho- = g'_{i-1}, rho+ = g'_i; term Upsilon' I_11(U'), Upsilon' = R'(3L'^2 + 3L'R' + R'^2)/6.
Both loops over the bins run from the largest edge down and stop at the first bin with A_f - lam_hi_fk >= rho+
(Remark rem:rounding3); the terms of this bin and of all lower bins are 0.

The cell value is the sum over k before the weight h^2 (zeta_l - zeta_{l-1}) and the factor 4 pi kappa, the same
quantity that the production cell interface returns (used only by the tests).
"""
import math
import numpy as np
from numba import njit, prange
from t3_core import (up, dn, idiv_pos, union3, make_geo, PI_LO, PI_HI, TWOPI_LO, TWOPI_HI, ISQ2_HI, NKG,
                     atan2_iv, I9_lo, I9_hi, I11_lo, pair_geom, lam_hat, ring_lo)

ROLE_E = (2, 2, 0)
ROLE_F = (1, 0, 1)
NCNT = 8
# counters: 0 high-bin or low-bin terms with a positive weight, 1 free-area evaluations (lam_hat), 2 union areas,
#           3 bin loops stopped by the rule of Remark rem:rounding3, 4 bins visited, 5 strips visited,
#           6 strip terms with Delta = 0, 7 radius checks of lam_hat that failed (must stay 0)


def squares_inside(h):
    """integer corners (ix, ie) of the squares [ix h, (ix+1) h] x [ie h, (ie+1) h] contained in D: x0 >= 0,
    x0 + h <= 1/2, e0 >= 0 and (1 - x0)^2 + (e0 + h)^2 <= 1 (the corner farthest from (1,0)); exact for dyadic h"""
    from fractions import Fraction
    H = Fraction(h)
    n = int(round(1.0 / h))
    out = []
    for ix in range(0, n // 2):
        x0 = ix * H
        if x0 + H > Fraction(1, 2):
            break
        for ie in range(0, n):
            if (1 - x0) ** 2 + ((ie + 1) * H) ** 2 <= 1:
                out.append((ix, ie))
            else:
                break
    return np.array(out, dtype=np.int64).reshape(-1, 2)


@njit(cache=True)
def square_data(ix, ie, h, Llo, Lhi, muh, mul, omh, oml, kg):
    """fills the side, mu and angle bounds and the vertex geometry of the square with corner (ix h, ie h); returns
    (xc, yc, delta)"""
    X = (ix + 0.5) * h
    Y = (ie + 0.5) * h
    delta = up(h * ISQ2_HI)
    a2 = X * X + Y * Y                    # exact: X, Y are dyadic with at most 13 bits
    omx = 1.0 - X
    b2 = omx * omx + Y * Y
    n3 = a2 - X
    l13lo = dn(math.sqrt(a2))
    l13hi = up(math.sqrt(a2))
    l23lo = dn(math.sqrt(b2))
    l23hi = up(math.sqrt(b2))
    for i in range(3):
        for j in range(3):
            Llo[i, j] = 0.0
            Lhi[i, j] = 0.0
    Llo[0, 1] = 1.0
    Llo[1, 0] = 1.0
    Lhi[0, 1] = 1.0
    Lhi[1, 0] = 1.0
    Lhi[0, 2] = up(l13hi + delta)
    Lhi[2, 0] = Lhi[0, 2]
    Llo[0, 2] = dn(l13lo - delta)
    Llo[2, 0] = Llo[0, 2]
    Lhi[1, 2] = up(l23hi + delta)
    Lhi[2, 1] = Lhi[1, 2]
    Llo[1, 2] = dn(l23lo - delta)
    Llo[2, 1] = Llo[1, 2]
    muh[0] = max(Lhi[0, 1], Lhi[0, 2])
    muh[1] = max(Lhi[1, 0], Lhi[1, 2])
    muh[2] = max(Lhi[2, 0], Lhi[2, 1])
    mul[0] = max(Llo[0, 1], Llo[0, 2])
    mul[1] = max(Llo[1, 0], Llo[1, 2])
    mul[2] = max(Llo[2, 0], Llo[2, 1])
    # angles of the triangle (0,0), (1,0), zhat: atan2 of exact coordinates (sin, cos times |sides|)
    w1lo, w1hi = atan2_iv(Y, Y, X, X)
    w2lo, w2hi = atan2_iv(Y, Y, omx, omx)
    w3lo, w3hi = atan2_iv(Y, Y, n3, n3)
    # margins: the direction from p to z changes by at most arcsin(delta/|zhat - p|) <= 1.05 delta/|zhat - p| when
    # delta/|zhat - p| <= 1/2 (the double 1.05 exceeds 1.05)
    q1 = up(delta / l13lo)
    q2 = up(delta / l23lo)
    m1 = up(1.05 * q1)
    m2 = up(1.05 * q2)
    if q1 > 0.5:
        omh[0] = PI_HI
        oml[0] = 0.0
    else:
        omh[0] = min(up(w1hi + m1), PI_HI)
        oml[0] = max(dn(w1lo - m1), 0.0)
    if q2 > 0.5:
        omh[1] = PI_HI
        oml[1] = 0.0
    else:
        omh[1] = min(up(w2hi + m2), PI_HI)
        oml[1] = max(dn(w2lo - m2), 0.0)
    if q1 > 0.5 or q2 > 0.5:
        omh[2] = PI_HI
        oml[2] = 0.0
    else:
        m12 = up(m1 + m2)
        omh[2] = min(up(w3hi + m12), PI_HI)
        oml[2] = max(dn(w3lo - m12), 0.0)
    # sines and cosines of the angles at zhat
    c1lo, c1hi = idiv_pos(X, X, l13lo, l13hi)
    s1lo, s1hi = idiv_pos(Y, Y, l13lo, l13hi)
    c2lo, c2hi = idiv_pos(omx, omx, l23lo, l23hi)
    s2lo, s2hi = idiv_pos(Y, Y, l23lo, l23hi)
    dlo = dn(l13lo * l23lo)
    dhi = up(l13hi * l23hi)
    c3lo, c3hi = idiv_pos(n3, n3, dlo, dhi)
    s3lo, s3hi = idiv_pos(Y, Y, dlo, dhi)
    # distances of the triangle with vertex zhat: [lo, hi, sq_lo, sq_hi] for the pairs (0,1), (0,2), (1,2)
    D01 = (1.0, 1.0, 1.0, 1.0)
    D02 = (l13lo, l13hi, a2, a2)
    D12 = (l23lo, l23hi, b2, b2)
    W = ((w1lo, w1hi, max(s1lo, 0.0), min(s1hi, 1.0), max(c1lo, -1.0), min(c1hi, 1.0)),
         (w2lo, w2hi, max(s2lo, 0.0), min(s2hi, 1.0), max(c2lo, -1.0), min(c2hi, 1.0)),
         (w3lo, w3hi, max(s3lo, 0.0), min(s3hi, 1.0), max(c3lo, -1.0), min(c3hi, 1.0)))
    for k in range(3):
        e = ROLE_E[k]
        f = ROLE_F[k]
        if k == 0:
            dE = D02
            dF = D01
            dEF = D12
        elif k == 1:
            dE = D12
            dF = D01
            dEF = D02
        else:
            dE = D02
            dF = D12
            dEF = D01
        for q in range(4):
            kg[k, q] = dE[q]
            kg[k, 4 + q] = dF[q]
            kg[k, 8 + q] = dEF[q]
        kg[k, 12] = W[k][0]
        kg[k, 13] = W[k][1]
        kg[k, 14] = W[e][0]
        kg[k, 15] = W[e][1]
        kg[k, 16] = W[f][0]
        kg[k, 17] = W[f][1]
        kg[k, 18] = W[e][2]
        kg[k, 19] = W[e][3]
        kg[k, 20] = W[e][4]
        kg[k, 21] = W[e][5]
        kg[k, 22] = W[f][2]
        kg[k, 23] = W[f][3]
        kg[k, 24] = W[f][4]
        kg[k, 25] = W[f][5]
    return X, Y, delta


@njit(cache=True)
def free_LR(k, x, y, rho_m, rho_p, bin0, delta, kgk, cnt):
    """numbers L, R of Proposition prop:cells3(vii), choice (B), for the pair of radii (x, y) at (v_e, v_f)"""
    RE = up(x + delta)
    RF = up(y + delta) if k == 2 else y
    if RE < kgk[1] or RF < kgk[5]:
        cnt[7] += 1
        return 0.0, 0.0
    pg = pair_geom(RE, RF, kgk[8], kgk[9], kgk[10], kgk[11])
    if bin0:
        plo, phi = lam_hat(rho_p, RE, RF, kgk, pg)
        cnt[1] += 1
        return 0.0, max(plo, 0.0)
    mlo, mhi = lam_hat(rho_m, RE, RF, kgk, pg)
    plo, phi = lam_hat(rho_p, RE, RF, kgk, pg)
    cnt[1] += 2
    return max(mlo, 0.0), max(dn(plo - mhi), 0.0)


@njit(cache=True)
def union_hi(k, xe, xf, xk, delta, g, cnt):
    """upper bound of the union area of (vi): radii xe, xf, xk at v_e, v_f, v_k, the radius at v3 increased by delta"""
    cnt[2] += 1
    if k == 0:
        lo, hi = union3(xk, xf, up(xe + delta), g)
    elif k == 1:
        lo, hi = union3(xf, xk, up(xe + delta), g)
    else:
        lo, hi = union3(xe, xf, up(xk + delta), g)
    return hi


@njit(cache=True)
def cell_high(Llo, Lhi, muh, mul, omh, kg, g, delta, z0, z1, kappa, c, omk, dstep, dbin, gbuf, cnt):
    """sum over k of Psi^hi_{Z,l,k} (lower bound) for the level cell [z0, z1], z0 > 0, c < 0"""
    rbar = up(-c / (dn(kappa * z0) * 2.0))
    z2 = 2.0 * z1
    total = 0.0
    for k in range(3):
        e = ROLE_E[k]
        f = ROLE_F[k]
        kgk = kg[k]
        lek_h = Lhi[k, e]
        lek_l = Llo[k, e]
        lfk_h = Lhi[k, f]
        muk_h = muh[k]
        muk_l = mul[k]
        mue_h = muh[e]
        muf_h = muh[f]
        abar = up(z2 + up(Lhi[e, f] / kappa))
        sig = up(muk_h - muk_l)
        # (iii) edges of the high bins
        if muk_l > lek_h:
            n = int(math.ceil((muk_l - lek_h) / dbin))
            if n < 1:
                n = 1
            while n > 1 and not (muk_l - (n - 1) * dbin > lek_h):
                n -= 1
            gbuf[0] = lek_h
            for i in range(1, n):
                gbuf[i] = muk_l - (n - i) * dbin
            gbuf[n] = muk_l
            for i in range(1, n + 1):
                if not (gbuf[i] > gbuf[i - 1]):
                    raise ValueError("high bin edges not increasing")
            th0_lo = gbuf[0]
            th0_hi = up(gbuf[0] + sig)
        else:
            n = 0
            th0_lo = lek_l
            th0_hi = lek_h
        # thresholds that do not depend on the bin
        af0 = max(muf_h, up(up(z2 + up(muk_h / kappa)) - lek_l))
        ae0 = max(mue_h, up(z2 + up(up(omk * lek_h) / kappa)))
        cf = up(up(z2 + up(muk_l / kappa)) + up(up(omk * sig) / kappa))
        ce = up(z2 + up(lek_h / kappa))
        for i in range(n, -1, -1):
            if i == 0:
                Af = af0
                Ae = ae0
                rho_m = 0.0
                rho_p = th0_lo
                thb = th0_hi
            else:
                Af = max(muf_h, up(cf - gbuf[i - 1]))
                Ae = max(mue_h, up(ce - gbuf[i - 1]))
                rho_m = gbuf[i - 1]
                rho_p = gbuf[i]
                thb = up(gbuf[i] + sig)
            cnt[4] += 1
            if dn(Af - lfk_h) >= rho_p:
                cnt[3] += 1
                break
            s0 = max(Ae, up(abar - Af))
            # quadrant
            L, R = free_LR(k, s0, Af, rho_m, rho_p, i == 0, delta, kgk, cnt)
            ups = dn(dn(R * dn(2.0 * L + R)) * 0.5)
            if ups > 0.0:
                U = union_hi(k, s0, Af, thb, delta, g, cnt)
                t = dn(ups * I9_lo(U, rbar))
                if t > 0.0:
                    total = dn(total + t)
                    cnt[0] += 1
            # strips
            sp = s0
            while sp > Ae:
                s = max(Ae, dn(sp - dstep))
                b = max(Af, up(abar - s))
                cnt[5] += 1
                L, R = free_LR(k, sp, b, rho_m, rho_p, i == 0, delta, kgk, cnt)
                ups = dn(dn(R * dn(2.0 * L + R)) * 0.5)
                if ups > 0.0:
                    Dl = ring_lo(s, sp, Llo[e, f], Lhi[e, f], b, Llo[e, k], Lhi[e, k], thb, omh[e])
                    if Dl > 0.0:
                        U = union_hi(k, s, b, thb, delta, g, cnt)
                        i1 = I9_lo(U, rbar)
                        i2 = I9_hi(dn(U + Dl), rbar)
                        dd = dn(i1 - i2)
                        if dd > 0.0:
                            t = dn(ups * dd)
                            if t > 0.0:
                                total = dn(total + t)
                                cnt[0] += 1
                    else:
                        cnt[6] += 1
                sp = s
    return total


@njit(cache=True)
def cell_low(Llo, Lhi, muh, mul, omh, kg, g, delta, z0, z1, kappa, c, omk, dbin, gbuf, cnt):
    """sum over k of Psi^lo_{Z,l,k} (lower bound) for the level cell [z0, z1], z0 > 0, c < 0"""
    rbar = up(-c / (dn(kappa * z0) * 2.0))
    z2 = 2.0 * z1
    total = 0.0
    for k in range(3):
        e = ROLE_E[k]
        f = ROLE_F[k]
        kgk = kg[k]
        lek_h = Lhi[k, e]
        lek_l = Llo[k, e]
        if not (lek_l > 0.0):
            continue
        lfk_h = Lhi[k, f]
        muk_h = muh[k]
        mue_h = muh[e]
        muf_h = muh[f]
        abar = up(z2 + up(Lhi[e, f] / kappa))
        sigp = up(lek_h - lek_l)
        # (ix) edges of the low bins
        m = int(math.ceil(lek_l / dbin)) - 1
        if m < 0:
            m = 0
        while m > 0 and not (lek_l - m * dbin > 0.0):
            m -= 1
        for i in range(0, m):
            gbuf[i] = lek_l - (m - i) * dbin
        gbuf[m] = lek_l
        for i in range(1, m + 1):
            if not (gbuf[i] > gbuf[i - 1]):
                raise ValueError("low bin edges not increasing")
        if m >= 1 and not (gbuf[0] > 0.0):
            raise ValueError("first low bin edge not positive")
        cf = up(z2 + up(muk_h / kappa))
        ce = up(up(z2 + up(lek_l / kappa)) + up(up(omk * sigp) / kappa))
        for i in range(m, 0, -1):
            Af = max(muf_h, up(cf - gbuf[i - 1]))
            Ae = max(mue_h, up(ce - gbuf[i - 1]))
            rho_m = gbuf[i - 1]
            rho_p = gbuf[i]
            cnt[4] += 1
            if dn(Af - lfk_h) >= rho_p:
                cnt[3] += 1
                break
            sp = max(Ae, up(abar - Af))
            L, R = free_LR(k, sp, Af, rho_m, rho_p, False, delta, kgk, cnt)
            if R > 0.0:
                l2 = dn(L * L)
                q = dn(dn(dn(3.0 * l2) + dn(3.0 * dn(L * R))) + dn(R * R))
                ups = dn(dn(R * q) / 6.0)
                if ups > 0.0:
                    U = union_hi(k, sp, Af, up(rho_p + sigp), delta, g, cnt)
                    t = dn(ups * I11_lo(U, rbar))
                    if t > 0.0:
                        total = dn(total + t)
                        cnt[0] += 1
    return total


@njit(cache=True)
def one_cell(part, ix, ie, h, z0, z1, kappa, c, dstep, dbin):
    """cell value (sum over k) for the square with corner (ix h, ie h) and the level cell [z0, z1]; part 0 high, 1 low.
    Returns (value, counters)."""
    Llo = np.empty((3, 3))
    Lhi = np.empty((3, 3))
    muh = np.empty(3)
    mul = np.empty(3)
    omh = np.empty(3)
    oml = np.empty(3)
    kg = np.empty((3, NKG))
    cnt = np.zeros(NCNT, dtype=np.int64)
    X, Y, delta = square_data(ix, ie, h, Llo, Lhi, muh, mul, omh, oml, kg)
    g = make_geo(X, Y)
    gbuf = np.empty(int(2.0 / dbin) + 8)
    omk = 1.0 - kappa
    if not (z0 > 0.0):
        return 0.0, cnt
    if part == 0:
        v = cell_high(Llo, Lhi, muh, mul, omh, kg, g, delta, z0, z1, kappa, c, omk, dstep, dbin, gbuf, cnt)
    else:
        v = cell_low(Llo, Lhi, muh, mul, omh, kg, g, delta, z0, z1, kappa, c, omk, dbin, gbuf, cnt)
    return v, cnt


@njit(parallel=True, cache=True)
def grid_values(part, corners, q0, q1, h, zeta, l0, l1, kappa, c, dstep, dbin):
    """cell values V[q - q0, l - l0] for the squares q0 <= q < q1 of corners and the level cells
    [zeta[l], zeta[l+1]], l0 <= l < l1 (0 for a cell with zeta[l] <= 0), and counters per square"""
    nq = q1 - q0
    V = np.zeros((nq, l1 - l0))
    C = np.zeros((nq, NCNT), dtype=np.int64)
    omk = 1.0 - kappa
    nbuf = int(2.0 / dbin) + 8
    for qq in prange(nq):
        q = q0 + qq
        Llo = np.empty((3, 3))
        Lhi = np.empty((3, 3))
        muh = np.empty(3)
        mul = np.empty(3)
        omh = np.empty(3)
        oml = np.empty(3)
        kg = np.empty((3, NKG))
        cnt = np.zeros(NCNT, dtype=np.int64)
        gbuf = np.empty(nbuf)
        X, Y, delta = square_data(corners[q, 0], corners[q, 1], h, Llo, Lhi, muh, mul, omh, oml, kg)
        g = make_geo(X, Y)
        for l in range(l0, l1):
            z0 = zeta[l]
            z1 = zeta[l + 1]
            if not (z0 > 0.0):
                continue
            if part == 0:
                V[qq, l - l0] = cell_high(Llo, Lhi, muh, mul, omh, kg, g, delta, z0, z1, kappa, c, omk, dstep, dbin,
                                          gbuf, cnt)
            else:
                V[qq, l - l0] = cell_low(Llo, Lhi, muh, mul, omh, kg, g, delta, z0, z1, kappa, c, omk, dbin, gbuf,
                                         cnt)
        for i in range(NCNT):
            C[qq, i] = cnt[i]
    return V, C
