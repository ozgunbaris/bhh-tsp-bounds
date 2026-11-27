"""Independent verified routines for the gap term (1/2) E^o[A(o)].

Written from Section 8.6 of paper/bhh_bounds.tex: Lemma lem:levels, the cells
paragraph with eq. (corners), Lemma lem:Gform, Proposition prop:gapcells,
eq. (gapsum) and the grid paragraph.  No production code was used.

Arithmetic: IEEE doubles; every inexact operation whose result enters a bound
is followed by numpy.nextafter in the direction that keeps the bound valid.
Own enclosures (tested against mpmath at 40 digits in test_core.py):
  * exp(-x): reduction x = k ln2 - r with ln2 split in a 40-bit part and a
    tail, Taylor series of exp(r) on [0, ln2] with 22 terms plus remainder,
    exact scaling by 2^-k.
  * arctan: reduction by arctan(w) = arctan(c_j) + arctan((w-c_j)/(1+w c_j))
    with c_j = tan(j pi/16), or pi/2 - arctan(1/w); alternating series with
    10 terms and remainder bound on |v| <= tan(pi/32).
  * lens area Lambda(s,t,d) = s^2 alpha + t^2 beta - sqrt(F)/2 with
    tan(alpha/2) = sqrt(f1 f3/(f2 f4)), tan(beta/2) = sqrt(f1 f2/(f3 f4)),
    where f1..f4 are the four exact Heron factors.
Constants (pi, ln2 tail, arctan(c_j), 1/(2n+1)) come from mpmath at 50 digits
and are rounded outward.
"""
import math

import mpmath as mp
import numpy as np
from numba import njit, prange

mp.mp.dps = 50


def _dlo(x):
    x = mp.mpf(x)
    f = float(x)
    while mp.mpf(f) > x:
        f = float(np.nextafter(f, -np.inf))
    return f


def _dhi(x):
    x = mp.mpf(x)
    f = float(x)
    while mp.mpf(f) < x:
        f = float(np.nextafter(f, np.inf))
    return f


PI_LO = _dlo(mp.pi)
PI_HI = _dhi(mp.pi)
PI2_LO = _dlo(mp.pi / 2)
PI2_HI = _dhi(mp.pi / 2)
_LN2 = mp.log(2)
L1 = float(mp.floor(_LN2 * 2 ** 40)) / 2 ** 40          # exact double <= ln2
L2_LO = _dlo(_LN2 - mp.mpf(L1))
L2_HI = _dhi(_LN2 - mp.mpf(L1))
INV_LN2_F = float(1 / _LN2)                              # only to guess k
NEXP = 22
EXP_REM = 2e-22                                          # >= e/23!, r <= 1
NAT = 10
IOD_LO = np.array([_dlo(mp.mpf(1) / (2 * n + 1)) for n in range(NAT)])
IOD_HI = np.array([_dhi(mp.mpf(1) / (2 * n + 1)) for n in range(NAT)])
CT = np.array([0.0] + [float(mp.tan(j * mp.pi / 16)) for j in range(1, 8)])
ATC_LO = np.array([0.0] + [_dlo(mp.atan(mp.mpf(CT[j]))) for j in range(1, 8)])
ATC_HI = np.array([0.0] + [_dhi(mp.atan(mp.mpf(CT[j]))) for j in range(1, 8)])
BR = np.array([float(mp.tan((2 * j + 1) * mp.pi / 32)) for j in range(8)])
TWO_M30 = 2.0 ** -30


# ---------------------------------------------------------------- rounding
@njit(inline='always')
def dn(x):
    return np.nextafter(x, -np.inf)


@njit(inline='always')
def up(x):
    return np.nextafter(x, np.inf)


@njit(inline='always')
def dn0(x):
    """lower bound of a nonnegative exact value, clipped at 0"""
    y = np.nextafter(x, -np.inf)
    return y if y > 0.0 else 0.0


# ------------------------------------------------------------- exponential
@njit(cache=True)
def _reduce(x):
    k = int(x * INV_LN2_F)
    while True:
        kf = float(k)
        a = kf * L1 - x                      # kf*L1 exact
        rlo = dn(dn(a) + dn(kf * L2_LO))
        if rlo >= 0.0:
            rhi = up(up(a) + up(kf * L2_HI))
            return k, rlo, rhi
        k += 1


@njit(cache=True)
def expneg_lo(x):
    """lower bound of exp(-x) for an exact double x >= 0"""
    if x <= 0.0:
        return 1.0
    if x >= 700.0:
        return 0.0
    k, rlo, rhi = _reduce(x)
    p = 1.0
    for n in range(NEXP, 0, -1):
        p = dn(1.0 + dn(dn(rlo * p) / n))
    return math.ldexp(p, -k)


@njit(cache=True)
def expneg_hi(x):
    """upper bound of exp(-x) for an exact double x >= 0"""
    if x <= 0.0:
        return 1.0
    if x >= 700.0:
        return 1e-300
    k, rlo, rhi = _reduce(x)
    p = 1.0
    for n in range(NEXP, 0, -1):
        p = up(1.0 + up(up(rhi * p) / n))
    p = up(p + EXP_REM)
    return math.ldexp(p, -k)


# ---------------------------------------------------------------- arctan
@njit(cache=True)
def _atan_ser_lo(v):
    """lower bound of arctan(v), exact double 0 <= v < 1 (used for v <= 0.11)"""
    if v <= 0.0:
        return 0.0
    uu = v * v
    ulo = dn(uu)
    if ulo < 0.0:
        ulo = 0.0
    uhi = up(uu)
    # Q_n = c_n - u Q_{n+1}; lower bound of Q_0 needs hi of Q_1, lo of Q_2, ...
    need_lo = ((NAT - 1) % 2 == 0)
    q = IOD_LO[NAT - 1] if need_lo else IOD_HI[NAT - 1]
    for n in range(NAT - 2, -1, -1):
        need_lo = (n % 2 == 0)
        if need_lo:          # previous q is an upper bound of Q_{n+1}
            q = dn(IOD_LO[n] - up(uhi * q))
        else:                # previous q is a lower bound of Q_{n+1}
            qq = q if q > 0.0 else 0.0
            q = up(IOD_HI[n] - dn(ulo * qq))
    rr = uhi
    for i in range(NAT - 1):
        rr = up(rr * uhi)
    rr = up(rr / (2 * NAT + 1))
    r = dn(v * dn(q - rr))
    return r if r > 0.0 else 0.0


@njit(cache=True)
def _atan_ser_hi(v):
    """upper bound of arctan(v), exact double 0 <= v < 1"""
    if v <= 0.0:
        return 0.0
    uu = v * v
    ulo = dn(uu)
    if ulo < 0.0:
        ulo = 0.0
    uhi = up(uu)
    need_hi = ((NAT - 1) % 2 == 0)
    q = IOD_HI[NAT - 1] if need_hi else IOD_LO[NAT - 1]
    for n in range(NAT - 2, -1, -1):
        need_hi = (n % 2 == 0)
        if need_hi:          # previous q is a lower bound of Q_{n+1}
            qq = q if q > 0.0 else 0.0
            q = up(IOD_HI[n] - dn(ulo * qq))
        else:                # previous q is an upper bound of Q_{n+1}
            q = dn(IOD_LO[n] - up(uhi * q))
    rr = uhi
    for i in range(NAT - 1):
        rr = up(rr * uhi)
    rr = up(rr / (2 * NAT + 1))
    return up(v * up(q + rr))


@njit(cache=True)
def atan_lo(w):
    """lower bound of arctan(w) for an exact double w >= 0"""
    if w <= BR[0]:
        return _atan_ser_lo(w)
    if w > BR[7]:
        iw = up(1.0 / w)
        return dn(PI2_LO - _atan_ser_hi(iw))
    j = 1
    while w > BR[j]:
        j += 1
    c = CT[j]
    nlo = dn(w - c)
    if nlo >= 0.0:
        v = dn(nlo / up(1.0 + up(w * c)))
        a = _atan_ser_lo(v)
    else:
        v = dn(nlo / dn(1.0 + dn(w * c)))
        a = -_atan_ser_hi(-v)
    return dn(ATC_LO[j] + a)


@njit(cache=True)
def atan_hi(w):
    """upper bound of arctan(w) for an exact double w >= 0"""
    if w <= BR[0]:
        return _atan_ser_hi(w)
    if w > BR[7]:
        iw = dn(1.0 / w)
        return up(PI2_HI - _atan_ser_lo(iw))
    j = 1
    while w > BR[j]:
        j += 1
    c = CT[j]
    nhi = up(w - c)
    if nhi >= 0.0:
        v = up(nhi / dn(1.0 + dn(w * c)))
        a = _atan_ser_hi(v)
    else:
        v = up(nhi / up(1.0 + up(w * c)))
        a = -_atan_ser_lo(-v)
    return up(ATC_HI[j] + a)


# ------------------------------------------------------------------- lens
@njit(cache=True)
def lens(s, t, d, t2lo, t2hi):
    """bounds of the area of B(o,s) cap B(u,t), |u| = d.

    s, t, d are exact doubles that are multiples of 2^-30 below 16, so the
    sums s+t, |s-t| and the Heron factors are exact; [t2lo, t2hi] encloses t^2.
    """
    if s <= 0.0 or t <= 0.0:
        return 0.0, 0.0
    if d >= s + t:
        return 0.0, 0.0
    s2 = s * s                                   # exact (s multiple of 2^-12)
    if d <= abs(s - t):
        if s <= t:
            return dn(PI_LO * s2), up(PI_HI * s2)
        return dn(PI_LO * t2lo), up(PI_HI * t2hi)
    f1 = s + t - d
    f2 = d + s - t
    f3 = d - s + t
    f4 = d + s + t
    a = f1 * f3
    p13l = dn(a)
    p13h = up(a)
    a = f2 * f4
    p24l = dn(a)
    p24h = up(a)
    a = f1 * f2
    p12l = dn(a)
    p12h = up(a)
    a = f3 * f4
    p34l = dn(a)
    p34h = up(a)
    wal = dn(math.sqrt(dn(p13l / p24h)))
    wah = up(math.sqrt(up(p13h / p24l)))
    wbl = dn(math.sqrt(dn(p12l / p34h)))
    wbh = up(math.sqrt(up(p12h / p34l)))
    al = 2.0 * atan_lo(wal)
    ah = 2.0 * atan_hi(wah)
    bl = 2.0 * atan_lo(wbl)
    bh = 2.0 * atan_hi(wbh)
    sql = dn(math.sqrt(dn(p13l * p24l)))
    sqh = up(math.sqrt(up(p13h * p24h)))
    lo = dn(dn(dn(s2 * al) + dn(t2lo * bl)) - 0.5 * sqh)
    hi = up(up(up(s2 * ah) + up(t2hi * bh)) - 0.5 * sql)
    if s <= t:
        cap = up(PI_HI * s2)
    else:
        cap = up(PI_HI * t2hi)
    if lo < 0.0:
        lo = 0.0
    if hi > cap:
        hi = cap
    if lo > hi:
        lo = hi
    return lo, hi


# ------------------------------------------- polynomials of Lemma lem:Gform
def _make_poly(upward):
    if upward:
        @njit(inline='always')
        def R(x):
            return np.nextafter(x, np.inf)
    else:
        @njit(inline='always')
        def R(x):
            y = np.nextafter(x, -np.inf)
            return y if y > 0.0 else 0.0

    @njit(inline='always')
    def mul(a, b):
        if a == 1.0:
            return b
        if b == 1.0:
            return a
        if a == 0.0 or b == 0.0:
            return 0.0
        return R(a * b)

    @njit(inline='always')
    def add(a, b):
        if a == 0.0:
            return b
        if b == 0.0:
            return a
        return R(a + b)

    @njit(inline='always')
    def hsq(x):
        if x == 0.0:
            return 0.0
        return R(R(x * x) * 0.5)

    @njit(inline='always')
    def tp(x, xh, p):
        if p == 0:
            return 1.0
        if p == 1:
            return x
        return xh

    @njit(cache=True)
    def poly(x1, y1, x2, y2, x3, y3, x4, M1, M2, M3, K4):
        """sum of prod x_i^p_i/p_i! y_i^q_i/q_i! over cumulative counts
        n_1 <= M1, n_1+n_2 <= M2, n_1+n_2+n_3 <= M3 and p_1+p_2+p_3+p_4 <= K4
        (all inputs nonnegative bounds in the rounding direction)."""
        if M1 < 0 or K4 < 0:
            return 0.0
        x1h = hsq(x1) if M1 >= 2 else 0.0
        y1h = hsq(y1) if M1 >= 2 else 0.0
        x2h = hsq(x2) if M2 >= 2 else 0.0
        y2h = hsq(y2) if M2 >= 2 else 0.0
        x3h = hsq(x3) if M3 >= 2 else 0.0
        y3h = hsq(y3) if M3 >= 2 else 0.0
        e1 = add(1.0, x4)
        e2 = add(e1, hsq(x4))
        S = 0.0
        for n1 in range(M1 + 1):
            for p1 in range(n1 + 1):
                a1 = mul(tp(x1, x1h, p1), tp(y1, y1h, n1 - p1))
                if a1 == 0.0:
                    continue
                for n2 in range(M2 - n1 + 1):
                    for p2 in range(n2 + 1):
                        a2 = mul(a1, mul(tp(x2, x2h, p2), tp(y2, y2h, n2 - p2)))
                        if a2 == 0.0:
                            continue
                        for n3 in range(M3 - n1 - n2 + 1):
                            for p3 in range(n3 + 1):
                                P = p1 + p2 + p3
                                if P > K4:
                                    continue
                                a3 = mul(a2, mul(tp(x3, x3h, p3), tp(y3, y3h, n3 - p3)))
                                if a3 == 0.0:
                                    continue
                                kk = K4 - P
                                ee = 1.0 if kk == 0 else (e1 if kk == 1 else e2)
                                S = add(S, mul(a3, ee))
        return S

    @njit(cache=True)
    def s3(m, kk, x3, x3h, qy0, qy1, qy2, e0, e1, e2):
        """sum over p3+q3 <= m of x3^p3/p3! y3^q3/q3! E4(kk - p3), with
        qy_j = sum_{q<=j} y3^q/q! and E4(j) = sum_{p<=j} x4^p/p!"""
        if m < 0 or kk < 0:
            return 0.0
        qy = qy0 if m == 0 else (qy1 if m == 1 else qy2)
        ee = e0 if kk == 0 else (e1 if kk == 1 else e2)
        S = mul(qy, ee)
        if m >= 1 and kk >= 1:
            qy = qy0 if m == 1 else qy1
            ee = e0 if kk == 1 else e1
            S = add(S, mul(x3, mul(qy, ee)))
        if m >= 2 and kk >= 2:
            S = add(S, x3h)
        return S

    return mul, add, hsq, poly, s3


mul_lo, add_lo, hsq_lo, poly_lo, s3_lo = _make_poly(False)
mul_hi, add_hi, hsq_hi, poly_hi, s3_hi = _make_poly(True)


# ------------------------------------------------- corner probabilities P^o
@njit(cache=True)
def po_corner(v1, v2, v3):
    """bounds of P^o(d1(o) > v1, d2(o) > v2, d3(o) > v3), radii multiples of 2^-12"""
    av, ak = v1, 0
    bv, bk = v2, 1
    cv, ck = v3, 2
    if av > bv:
        av, bv = bv, av
        ak, bk = bk, ak
    if bv > cv:
        bv, cv = cv, bv
        bk, ck = ck, bk
    if av > bv:
        av, bv = bv, av
        ak, bk = bk, ak
    M3 = ck
    M2 = min(bk, M3)
    M1 = min(ak, M2)
    d1 = av * av
    d2 = bv * bv - av * av
    d3 = cv * cv - bv * bv                       # exact differences
    y1l = dn0(PI_LO * d1) if d1 > 0.0 else 0.0
    y1h = up(PI_HI * d1) if d1 > 0.0 else 0.0
    y2l = dn0(PI_LO * d2) if d2 > 0.0 else 0.0
    y2h = up(PI_HI * d2) if d2 > 0.0 else 0.0
    y3l = dn0(PI_LO * d3) if d3 > 0.0 else 0.0
    y3h = up(PI_HI * d3) if d3 > 0.0 else 0.0
    Sl = poly_lo(0.0, y1l, 0.0, y2l, 0.0, y3l, 0.0, M1, M2, M3, 2)
    Sh = poly_hi(0.0, y1h, 0.0, y2h, 0.0, y3h, 0.0, M1, M2, M3, 2)
    c2 = cv * cv
    El = expneg_lo(up(PI_HI * c2)) if c2 > 0.0 else 1.0
    Eh = expneg_hi(dn0(PI_LO * c2)) if c2 > 0.0 else 1.0
    lo = mul_lo(El, Sl)
    hi = mul_hi(Eh, Sh)
    if hi > 1.0:
        hi = 1.0
    return lo, hi


@njit(cache=True)
def cell_probs(ia, ib, isl, w):
    """bounds of P^o(C) for the cells (ia, ib, is) with edges at multiples of w"""
    n = ia.shape[0]
    plo = np.empty(n)
    phi = np.empty(n)
    for c in range(n):
        sp = 0.0      # sum of terms with sign +, as a lower bound
        sph = 0.0     # ... as an upper bound
        sm = 0.0
        smh = 0.0
        for e1 in range(2):
            for e2 in range(2):
                for e3 in range(2):
                    lo, hi = po_corner((ia[c] + e1) * w, (ib[c] + e2) * w, (isl[c] + e3) * w)
                    if (e1 + e2 + e3) % 2 == 0:
                        sp = dn(sp + lo)
                        sph = up(sph + hi)
                    else:
                        sm = dn(sm + lo)
                        smh = up(smh + hi)
        v = dn(sp - smh)
        plo[c] = v if v > 0.0 else 0.0
        phi[c] = up(sph - sm)
    return plo, phi


# -------------------------------------------- G of Lemma lem:Gform, generic
@njit(cache=True)
def g_generic(v1, v2, v3, i1, i2, i3, lam_lo, lam_hi, om_lo, om_hi,
              rho, tau, pit2lo, pit2hi, s0, s1, E0l, E0h, E1l, E1h, Esl, Esh):
    """bounds of G(v1, v2, v3, tau; rho) from the lens table (index i of each radius)."""
    av, ak, ai = v1, 0, i1
    bv, bk, bi = v2, 1, i2
    cv, ck, ci = v3, 2, i3
    if av > bv:
        av, bv = bv, av
        ak, bk = bk, ak
        ai, bi = bi, ai
    if bv > cv:
        bv, cv = cv, bv
        bk, ck = ck, bk
        bi, ci = ci, bi
    if av > bv:
        av, bv = bv, av
        ak, bk = bk, ak
        ai, bi = bi, ai
    K1 = ak - (1 if rho <= av else 0)
    K2 = bk - (1 if rho <= bv else 0)
    K3 = ck - (1 if rho <= cv else 0)
    K4 = 2 - (1 if rho <= tau else 0)
    M3 = K3
    M2 = min(K2, M3)
    M1 = min(K1, M2)
    if M1 < 0:
        return 0.0, 0.0
    if av > 0.0:
        x1l = lam_lo[ai]
        x1h = lam_hi[ai]
        y1l = om_lo[ai]
        y1h = om_hi[ai]
    else:
        x1l = 0.0
        x1h = 0.0
        y1l = 0.0
        y1h = 0.0
    if bv > av:
        x2l = dn0(lam_lo[bi] - lam_hi[ai])
        x2h = up(lam_hi[bi] - lam_lo[ai])
        y2l = dn0(om_lo[bi] - om_hi[ai])
        y2h = up(om_hi[bi] - om_lo[ai])
    else:
        x2l = 0.0
        x2h = 0.0
        y2l = 0.0
        y2h = 0.0
    if cv > bv:
        x3l = dn0(lam_lo[ci] - lam_hi[bi])
        x3h = up(lam_hi[ci] - lam_lo[bi])
        y3l = dn0(om_lo[ci] - om_hi[bi])
        y3h = up(om_hi[ci] - om_lo[bi])
    else:
        x3l = 0.0
        x3h = 0.0
        y3l = 0.0
        y3h = 0.0
    if tau > 0.0:
        x4l = dn0(pit2lo - lam_hi[ci])
        x4h = up(pit2hi - lam_lo[ci])
    else:
        x4l = 0.0
        x4h = 0.0
    Sl = poly_lo(x1l, y1l, x2l, y2l, x3l, y3l, x4l, M1, M2, M3, K4)
    Sh = poly_hi(x1h, y1h, x2h, y2h, x3h, y3h, x4h, M1, M2, M3, K4)
    if cv == s0:
        El = E0l
        Eh = E0h
    elif cv == s1:
        El = E1l
        Eh = E1h
    else:
        El = Esl
        Eh = Esh
    lo = mul_lo(El, Sl)
    hi = mul_hi(Eh, Sh)
    if hi > 1.0:
        hi = 1.0
    return lo, hi


@njit(cache=True)
def _lens_entry(r, tau, rho, t2lo, t2hi):
    """Lambda(r) and Omega(r) = pi r^2 - Lambda(r) bounds"""
    if r <= 0.0:
        return 0.0, 0.0, 0.0, 0.0
    if tau > 0.0:
        ll, lh = lens(r, tau, rho, t2lo, t2hi)
    else:
        ll = 0.0
        lh = 0.0
    r2 = r * r
    ol = dn0(dn(PI_LO * r2) - lh)
    oh = up(up(PI_HI * r2) - ll)
    return ll, lh, ol, oh


# ------------------------------------------------------ slab kernel (N-bar)
@njit(parallel=True, cache=True)
def slab_kernel(Q, w, sig, h, eps, Lmin, TLm, cell_cp, cell_minL,
                pq1, pq2, pair_minL, rad_minL, q2_minL):
    """First sum of (Nbar) for the cells of one slab s < d3(o) <= s'.

    Q: index of s' in the grid radii R[q] = q*w (w = 1/16), q = 0..Q.
    sig: bin edges sigma_0..sigma_m.  L runs over Lmin..Lmin+len(TLm)-1, l = L h,
    rho = l + eps; TLm[iL] = floor(2^30 (l-c-xi)/kappa) - 2^10, so that
    tau_{l,k} = max(0, TLm*2^-30 - sigma_k) exactly.
    cell_cp[c] = pair indices of the corners (a,b), (a',b), (a,b'), (a',b').
    Returns per cell and L lower/upper bounds of w_l * sum_k P(C_k, d3(u_l) > tau).
    """
    ncell = cell_cp.shape[0]
    npair = pq1.shape[0]
    nL = TLm.shape[0]
    m = sig.shape[0] - 1
    out_lo = np.zeros((ncell, nL))
    out_hi = np.zeros((ncell, nL))
    nneg = np.zeros(nL, dtype=np.int64)
    nr = Q + 3
    sp = Q * w
    for iL in prange(nL):
        L = Lmin + iL
        l = L * h
        rho = l + eps
        hh = h * h * (2 * L + 1)                     # (l+h)^2 - l^2, exact
        wl = dn(PI_LO * hh)
        wh = up(PI_HI * hh)
        T = TLm[iL] * TWO_M30
        lam_lo = np.zeros(nr)
        lam_hi = np.zeros(nr)
        om_lo = np.zeros(nr)
        om_hi = np.zeros(nr)
        Dl = np.zeros(npair)
        Dh = np.zeros(npair)
        Gl = np.zeros((npair, 2))
        Gh = np.zeros((npair, 2))
        Al = np.zeros((Q + 1, 2))
        Ah = np.zeros((Q + 1, 2))
        Bl = np.zeros((Q + 1, 2))
        Bh = np.zeros((Q + 1, 2))
        Cl = np.zeros((Q + 1, 2))
        Ch = np.zeros((Q + 1, 2))
        M2a = np.zeros((Q + 1, 2), dtype=np.int64)
        Er_l = np.zeros(2)
        Er_h = np.zeros(2)
        for k in range(1, m + 1):
            s0 = sig[k - 1]
            s1 = sig[k]
            tau = T - s1
            if tau < 0.0:
                tau = 0.0
            if tau > 0.0:
                tt = tau * tau
                t2lo = dn(tt)
                t2hi = up(tt)
                pit2lo = dn(PI_LO * t2lo)
                pit2hi = up(PI_HI * t2hi)
            else:
                t2lo = 0.0
                t2hi = 0.0
                pit2lo = 0.0
                pit2hi = 0.0
            for q in range(Q + 1):
                if rad_minL[q] <= L:
                    a0, a1, a2, a3 = _lens_entry(q * w, tau, rho, t2lo, t2hi)
                    lam_lo[q] = a0
                    lam_hi[q] = a1
                    om_lo[q] = a2
                    om_hi[q] = a3
            a0, a1, a2, a3 = _lens_entry(s0, tau, rho, t2lo, t2hi)
            lam_lo[Q + 1] = a0
            lam_hi[Q + 1] = a1
            om_lo[Q + 1] = a2
            om_hi[Q + 1] = a3
            a0, a1, a2, a3 = _lens_entry(s1, tau, rho, t2lo, t2hi)
            lam_lo[Q + 2] = a0
            lam_hi[Q + 2] = a1
            om_lo[Q + 2] = a2
            om_hi[Q + 2] = a3
            # exp(-U) for U = |B(o,r) cup B(u,tau)| = Omega(r) + pi tau^2
            for e3 in range(2):
                ii = Q + 1 + e3
                Er_l[e3] = expneg_lo(up(om_hi[ii] + pit2hi))
                Er_h[e3] = expneg_hi(dn0(om_lo[ii] + pit2lo))
            if rad_minL[Q] <= L and sp != s1:
                Esl = expneg_lo(up(om_hi[Q] + pit2hi))
                Esh = expneg_hi(dn0(om_lo[Q] + pit2lo))
            else:
                Esl = Er_l[1]
                Esh = Er_h[1]
            K4 = 2 - (1 if rho <= tau else 0)
            # fast path factors A, B, C for every b-corner q2 with q2*w <= r3
            for e3 in range(2):
                ii = Q + 1 + e3
                r3 = sig[k - 1 + e3]
                M3 = 2 - (1 if rho <= r3 else 0)
                if tau > 0.0:
                    x4l = dn0(pit2lo - lam_hi[ii])
                    x4h = up(pit2hi - lam_lo[ii])
                else:
                    x4l = 0.0
                    x4h = 0.0
                e1l = add_lo(1.0, x4l)
                e2l = add_lo(e1l, hsq_lo(x4l))
                e1h = add_hi(1.0, x4h)
                e2h = add_hi(e1h, hsq_hi(x4h))
                for q2 in range(Q + 1):
                    if q2_minL[q2] > L:
                        continue
                    r2 = q2 * w
                    if r2 > r3:
                        continue
                    K2 = 1 - (1 if rho <= r2 else 0)
                    M2 = min(K2, M3)
                    if r3 > r2:
                        x3l = dn0(lam_lo[ii] - lam_hi[q2])
                        x3h = up(lam_hi[ii] - lam_lo[q2])
                        y3l = dn0(om_lo[ii] - om_hi[q2])
                        y3h = up(om_hi[ii] - om_lo[q2])
                    else:
                        x3l = 0.0
                        x3h = 0.0
                        y3l = 0.0
                        y3h = 0.0
                    x3hl = hsq_lo(x3l)
                    x3hh = hsq_hi(x3h)
                    q1l = add_lo(1.0, y3l)
                    q2l_ = add_lo(q1l, hsq_lo(y3l))
                    q1h = add_hi(1.0, y3h)
                    q2h_ = add_hi(q1h, hsq_hi(y3h))
                    Al[q2, e3] = s3_lo(M3, K4, x3l, x3hl, 1.0, q1l, q2l_, 1.0, e1l, e2l)
                    Ah[q2, e3] = s3_hi(M3, K4, x3h, x3hh, 1.0, q1h, q2h_, 1.0, e1h, e2h)
                    M2a[q2, e3] = M2
                    if M2 >= 1:
                        Bl[q2, e3] = s3_lo(M3 - 1, K4 - 1, x3l, x3hl, 1.0, q1l, q2l_, 1.0, e1l, e2l)
                        Bh[q2, e3] = s3_hi(M3 - 1, K4 - 1, x3h, x3hh, 1.0, q1h, q2h_, 1.0, e1h, e2h)
                        Cl[q2, e3] = s3_lo(M3 - 1, K4, x3l, x3hl, 1.0, q1l, q2l_, 1.0, e1l, e2l)
                        Ch[q2, e3] = s3_hi(M3 - 1, K4, x3h, x3hh, 1.0, q1h, q2h_, 1.0, e1h, e2h)
            # corners of all needed pairs
            for p in range(npair):
                if pair_minL[p] > L:
                    continue
                q1 = pq1[p]
                q2 = pq2[p]
                r1 = q1 * w
                r2 = q2 * w
                for e3 in range(2):
                    r3 = sig[k - 1 + e3]
                    ii = Q + 1 + e3
                    if q1 <= q2 and r2 <= r3:
                        if rho <= r1:
                            glo = 0.0
                            ghi = 0.0
                        else:
                            if M2a[q2, e3] == 0 or q1 == q2:
                                Sl = Al[q2, e3]
                                Sh = Ah[q2, e3]
                            else:
                                if r1 > 0.0:
                                    x2l = dn0(lam_lo[q2] - lam_hi[q1])
                                    x2h = up(lam_hi[q2] - lam_lo[q1])
                                    y2l = dn0(om_lo[q2] - om_hi[q1])
                                    y2h = up(om_hi[q2] - om_lo[q1])
                                else:
                                    x2l = lam_lo[q2]
                                    x2h = lam_hi[q2]
                                    y2l = om_lo[q2]
                                    y2h = om_hi[q2]
                                Sl = add_lo(add_lo(Al[q2, e3], mul_lo(x2l, Bl[q2, e3])),
                                            mul_lo(y2l, Cl[q2, e3]))
                                Sh = add_hi(add_hi(Ah[q2, e3], mul_hi(x2h, Bh[q2, e3])),
                                            mul_hi(y2h, Ch[q2, e3]))
                            glo = mul_lo(Er_l[e3], Sl)
                            ghi = mul_hi(Er_h[e3], Sh)
                            if ghi > 1.0:
                                ghi = 1.0
                    else:
                        glo, ghi = g_generic(r1, r2, r3, q1, q2, ii, lam_lo, lam_hi,
                                             om_lo, om_hi, rho, tau, pit2lo, pit2hi,
                                             s0, s1, Er_l[0], Er_h[0], Er_l[1], Er_h[1],
                                             Esl, Esh)
                    Gl[p, e3] = glo
                    Gh[p, e3] = ghi
                # D_k(p) = G(.., s0) - G(.., s1) >= 0, accumulated over the bins k
                Dl[p] = add_lo(Dl[p], dn0(Gl[p, 0] - Gh[p, 1]))
                Dh[p] = up(Dh[p] + up(Gh[p, 0] - Gl[p, 1]))
        for c in range(ncell):
            if cell_minL[c] > L:
                continue
            p00 = cell_cp[c, 0]
            p10 = cell_cp[c, 1]
            p01 = cell_cp[c, 2]
            p11 = cell_cp[c, 3]
            Ph = up(up(Dh[p00] + Dh[p11]) - dn(Dl[p10] + Dl[p01]))
            Pl = dn(dn(Dl[p00] + Dl[p11]) - up(Dh[p10] + Dh[p01]))
            if Ph < 0.0:
                nneg[iL] += 1
                Ph = 0.0
            if Pl < 0.0:
                Pl = 0.0
            out_hi[c, iL] = up(Ph * wh)
            out_lo[c, iL] = dn0(Pl * wl)
    return out_lo, out_hi, nneg


@njit(cache=True)
def row_sums(out_lo, out_hi):
    """ordered sums over L with directed rounding"""
    n, nL = out_lo.shape
    lo = np.zeros(n)
    hi = np.zeros(n)
    for c in range(n):
        a = 0.0
        b = 0.0
        for j in range(nL):
            a = dn(a + out_lo[c, j])
            b = up(b + out_hi[c, j])
        lo[c] = a if a > 0.0 else 0.0
        hi[c] = b
    return lo, hi


@njit(cache=True)
def tail_bounds(rb, kappa, glo, ghi):
    """bounds of kappa max{kappa, rb/g} exp(-x)(x^2/2 + 2x + 3), x = pi g^2,
    for g in [glo, ghi], glo > 0 (the function decreases in g)."""
    # upper bound at glo
    xl = dn0(PI_LO * dn0(glo * glo))
    eh = expneg_hi(xl)
    ph = up(up(up(xl * xl) * 0.5 + 2.0 * xl) + 3.0)
    rh = up(rb / glo)
    if rh < kappa:
        rh = kappa
    th = up(kappa * up(rh * up(eh * ph)))
    # lower bound at ghi
    xh = up(PI_HI * up(ghi * ghi))
    el = expneg_lo(xh)
    pl = dn(dn(dn(xh * xh) * 0.5 + 2.0 * xh) + 3.0)
    rl = dn(rb / ghi)
    if rl < kappa:
        rl = kappa
    tl = dn0(kappa * dn0(rl * dn0(el * pl)))
    return tl, th
