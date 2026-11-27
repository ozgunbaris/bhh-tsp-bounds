"""
Float reference (no directed rounding) for the triples with two closed vertices and at least two outside points
within m_q of the open vertex q.  This file shares no code with the verified routines in cert_copy/.

Setting.  Triangle v_1 = (0,0), v_2 = (1,0), v_3 = z = (xi, eta), scaled by r.  Open vertex v_k, near vertex v_e,
far vertex v_f, nu = |v_k v_e| <= mu = |v_k v_f|, mu_e and mu_f the longer sides at v_e and v_f.
tau_e = t_e / r and tau_f = t_f / r are the scaled distances from v_e and v_f to the nearest Poisson point.
D = d_3(v_k) is the distance from v_k to its third nearest point, and delta = D / r.
Level x = 2 kappa r zeta + c.  The term exceeds x on the event
    tau_e > A_e(delta) = max(mu_e, 2 zeta + nu/kappa - delta),
    tau_f > A_f(delta) = max(mu_f, 2 zeta + mu/kappa - delta),
    tau_e + tau_f > a = 2 zeta + l_ef / kappa,            delta < mu.

Areas.  V = B(v_e, x_e) u B(v_f, x_f), U_delta = area of V u B(v_k, delta), Lam = U_delta - |V|.
All areas come from one routine for the union of n disks (Green's formula over the exposed arcs), which also
returns the exposed angle of each circle.  The exposed angle of the circle of B(v_k, delta) is theta_free, and
d Lam / d delta = delta * theta_free.

Size integral.  I_p(U) = U^(-p/2) Gamma(p/2, U rmin^2) = int_{rmin}^inf 2 r^(p-1) exp(-r^2 U) dr, rmin = -c/(2 kappa zeta).

Functions of (x_e, x_f) after the integration of 2 r^4 P over r >= rmin:
    S2(delta)  = I_5(|V|) - I_5(U) - Lam I_7(U)                         mass of {tau_e > x_e, tau_f > x_f, D/r <= delta},  nu <= delta < mu
    S3(delta)  = S2(delta) - Lam^2 I_9(U) / 2                           the same for delta < nu
    g2(delta)  = Lam Lam' I_9(U)                                        density of S2 in delta
    g3(delta)  = Lam^2 Lam' I_11(U) / 2                                 density of S3 in delta
    ga         = Lam(nu)^2 I_9(U_nu) / 2                                atom D = n_k (exactly two Poisson points within n_k of v_k)
The mass of the region {tau_e > A_e, tau_f > A_f, tau_e + tau_f > a} under a function G(x_e, x_f) of this kind is
    G(s0, A_f) + sum over strips [G(lo, b) - G(hi, b)],  s0 = max(A_e, a - A_f),  b = a - (lo + hi)/2,
with strips of width at most ds between A_e and s0 (midpoint rule in the strip variable).
"""
import math
import numpy as np
from numba import njit

PI = math.pi
SQPI = math.sqrt(PI)
TWO_PI = 2.0 * PI


# ---------------------------------------------------------------- union of n disks
@njit(cache=True)
def union_n(X, Y, R, n, expo):
    """
    Area of the union of the disks B((X[i], Y[i]), R[i]), i < n.  expo[i] receives the exposed angle of circle i
    (the angular measure of the part of circle i that lies in no other disk).
    Green's formula: an exposed arc of circle i from angle al to angle be contributes
        (1/2) [ R^2 (be - al) + X R (sin be - sin al) - Y R (cos be - cos al) ].
    """
    area = 0.0
    st = np.empty(2 * n + 2)
    en = np.empty(2 * n + 2)
    for i in range(n):
        expo[i] = 0.0
        ri = R[i]
        if ri <= 0.0:
            continue
        cnt = 0
        inside = False
        for j in range(n):
            if j == i or R[j] <= 0.0:
                continue
            dx = X[j] - X[i]
            dy = Y[j] - Y[i]
            d = math.sqrt(dx * dx + dy * dy)
            if d >= ri + R[j]:
                continue
            if d + ri <= R[j]:
                if d == 0.0 and ri == R[j] and i < j:
                    continue                    # identical disks: keep the first one
                inside = True
                break
            if d + R[j] <= ri:
                continue
            cs = (d * d + ri * ri - R[j] * R[j]) / (2.0 * d * ri)
            if cs > 1.0:
                cs = 1.0
            if cs < -1.0:
                cs = -1.0
            ph = math.acos(cs)
            mid = math.atan2(dy, dx)
            a0 = mid - ph
            a1 = mid + ph
            while a0 < 0.0:
                a0 += TWO_PI
                a1 += TWO_PI
            while a0 >= TWO_PI:
                a0 -= TWO_PI
                a1 -= TWO_PI
            if a1 <= TWO_PI:
                st[cnt] = a0; en[cnt] = a1; cnt += 1
            else:
                st[cnt] = a0; en[cnt] = TWO_PI; cnt += 1
                st[cnt] = 0.0; en[cnt] = a1 - TWO_PI; cnt += 1
        if inside:
            continue
        for p in range(cnt):
            for q in range(p + 1, cnt):
                if st[q] < st[p]:
                    t = st[p]; st[p] = st[q]; st[q] = t
                    t = en[p]; en[p] = en[q]; en[q] = t
        cur = 0.0
        ex = 0.0
        for p in range(cnt + 1):
            hi = st[p] if p < cnt else TWO_PI
            if hi > cur:
                al = cur
                be = hi
                ex += be - al
                area += 0.5 * (ri * ri * (be - al) + X[i] * ri * (math.sin(be) - math.sin(al))
                               - Y[i] * ri * (math.cos(be) - math.cos(al)))
            if p < cnt and en[p] > cur:
                cur = en[p]
        expo[i] = ex
    return area


# ---------------------------------------------------------------- incomplete gamma functions
@njit(cache=True)
def gam_half(p, z):
    """Gamma(p/2, z) for p = 5, 7, 9, 11"""
    ez = math.exp(-z)
    sz = math.sqrt(z)
    g = 0.75 * SQPI * math.erfc(sz) + ez * sz * (z + 1.5)
    if p == 5:
        return g
    g = 2.5 * g + sz ** 5 * ez
    if p == 7:
        return g
    g = 3.5 * g + sz ** 7 * ez
    if p == 9:
        return g
    g = 4.5 * g + sz ** 9 * ez
    return g


@njit(cache=True)
def Ip(p, U, rmin):
    return U ** (-0.5 * p) * gam_half(p, U * rmin * rmin)


# ---------------------------------------------------------------- triangle
@njit(cache=True)
def triangle(xi, eta, k, T):
    """
    Fills T for the open vertex k (0, 1, 2):
      T[0:2], T[2:4], T[4:6] = coordinates of v_e, v_f, v_k;  T[6] = nu, T[7] = mu, T[8] = l_ef, T[9] = mu_e, T[10] = mu_f
    The near vertex e is the one of the other two that is nearer to v_k.
    """
    PX = np.array([0.0, 1.0, xi])
    PY = np.array([0.0, 0.0, eta])
    i = (k + 1) % 3
    j = (k + 2) % 3
    di = math.hypot(PX[i] - PX[k], PY[i] - PY[k])
    dj = math.hypot(PX[j] - PX[k], PY[j] - PY[k])
    if di <= dj:
        e = i; f = j
    else:
        e = j; f = i
    T[0] = PX[e]; T[1] = PY[e]; T[2] = PX[f]; T[3] = PY[f]; T[4] = PX[k]; T[5] = PY[k]
    T[6] = min(di, dj); T[7] = max(di, dj)
    T[8] = math.hypot(PX[e] - PX[f], PY[e] - PY[f])
    T[9] = max(T[8], T[6]); T[10] = max(T[8], T[7])


@njit(cache=True)
def areas(T, xe, xf, dl, out):
    """
    out[0] = |V|, out[1] = U_delta, out[2] = Lam, out[3] = theta_free (exposed angle of the circle at v_k),
    out[4] = theta_out (exposed angle of the circle at v_e in the union of three),
    out[5] = theta_V (exposed angle of the circle at v_e in the union of the two disks at v_e and v_f)
    """
    X = np.empty(3); Y = np.empty(3); R = np.empty(3); ex = np.empty(3)
    X[0] = T[0]; Y[0] = T[1]; R[0] = xe
    X[1] = T[2]; Y[1] = T[3]; R[1] = xf
    X[2] = T[4]; Y[2] = T[5]; R[2] = dl
    V = union_n(X, Y, R, 2, ex)
    out[5] = ex[0]
    U = union_n(X, Y, R, 3, ex)
    out[0] = V; out[1] = U
    lam = U - V
    if lam < 0.0:
        lam = 0.0
    out[2] = lam
    out[3] = ex[2]; out[4] = ex[0]


# ---------------------------------------------------------------- functions of (x_e, x_f)
# mode 0: S2 (cumulative, nu <= delta < mu)      mode 1: S3 (cumulative, delta < nu)
# mode 2: g2 (density in delta, delta > nu)      mode 3: g3 (density in delta, delta < nu)
# mode 4: ga (atom, the argument dl must be nu)
@njit(cache=True)
def Gfun(mode, T, xe, xf, dl, rmin):
    out = np.empty(6)
    areas(T, xe, xf, dl, out)
    V = out[0]; U = out[1]; lam = out[2]
    if mode == 0:
        return Ip(5, V, rmin) - Ip(5, U, rmin) - lam * Ip(7, U, rmin)
    if mode == 1:
        return Ip(5, V, rmin) - Ip(5, U, rmin) - lam * Ip(7, U, rmin) - 0.5 * lam * lam * Ip(9, U, rmin)
    if lam <= 0.0:
        return 0.0
    if mode == 2:
        return lam * dl * out[3] * Ip(9, U, rmin)
    if mode == 3:
        return 0.5 * lam * lam * dl * out[3] * Ip(11, U, rmin)
    return 0.5 * lam * lam * Ip(9, U, rmin)


@njit(cache=True)
def thresholds(T, zeta, kappa, dl, th):
    """th[0] = A_e, th[1] = A_f, th[2] = a for the radius delta = dl of the open vertex"""
    th[0] = max(T[9], 2.0 * zeta + T[6] / kappa - dl)
    th[1] = max(T[10], 2.0 * zeta + T[7] / kappa - dl)
    th[2] = 2.0 * zeta + T[8] / kappa


@njit(cache=True)
def region_mass(mode, T, Ae, Af, a, dl, rmin, ds, res):
    """
    res[0] = G(s0, A_f) (quadrant), res[1] = sum over the strips of G(lo, b) - G(hi, b) with b = a - (lo + hi)/2.
    """
    s0 = max(Ae, a - Af)
    res[0] = Gfun(mode, T, s0, Af, dl, rmin)
    res[1] = 0.0
    if s0 > Ae:
        ns = int(math.ceil((s0 - Ae) / ds))
        step = (s0 - Ae) / ns
        acc = 0.0
        for j in range(ns):
            hi = s0 - j * step
            lo = hi - step
            b = a - 0.5 * (hi + lo)
            if b < Af:
                b = Af
            acc += Gfun(mode, T, lo, b, dl, rmin) - Gfun(mode, T, hi, b, dl, rmin)
        res[1] = acc


@njit(cache=True)
def strip_design(atom, T, Ae, Af, a, dl, rmin, gx, gw):
    """
    The part of the strips that the sub-event of the rigorous bound covers, in the limit of thin strips and bins:
        int_{A_e}^{s0} s theta_out(s) W(s) ds,
    theta_out = exposed angle of the circle of radius s at v_e in the union with B(v_f, a - s) and B(v_k, delta),
    W = Lam Lam' I_11(U)  (density in delta)   or, for the atom,   W = Lam^2 I_11(U) / 2.
    Gauss-Legendre in s on panels of length at most 0.05.
    """
    s0 = max(Ae, a - Af)
    if s0 <= Ae:
        return 0.0
    out = np.empty(6)
    npan = int(math.ceil((s0 - Ae) / 0.05))
    hp = (s0 - Ae) / npan
    tot = 0.0
    for q in range(npan):
        lo = Ae + q * hp
        for g in range(gx.shape[0]):
            s = lo + 0.5 * hp * (gx[g] + 1.0)
            b = a - s
            if b < Af:
                b = Af
            areas(T, s, b, dl, out)
            lam = out[2]
            if lam <= 0.0:
                continue
            if atom:
                w = 0.5 * lam * lam * Ip(11, out[1], rmin)
            else:
                w = lam * dl * out[3] * Ip(11, out[1], rmin)
            tot += 0.5 * hp * gw[g] * s * out[4] * w
    return tot


@njit(cache=True)
def kinks(T, zeta, kappa, lo, hi, brk):
    """
    Break points of the thresholds as functions of delta on [lo, hi]: the kinks of A_e and A_f and the points where
    A_e = a - A_f.  Returns the number n of points; brk[0] = lo < ... < brk[n-1] = hi.
    """
    cand = np.empty(8)
    nc = 0
    cand[nc] = 2.0 * zeta + T[6] / kappa - T[9]; nc += 1       # A_e kink
    cand[nc] = 2.0 * zeta + T[7] / kappa - T[10]; nc += 1      # A_f kink
    pts = np.empty(12)
    n = 0
    pts[n] = lo; n += 1
    for q in range(nc):
        if lo < cand[q] < hi:
            pts[n] = cand[q]; n += 1
    pts[n] = hi; n += 1
    for p in range(n):
        for q in range(p + 1, n):
            if pts[q] < pts[p]:
                t = pts[p]; pts[p] = pts[q]; pts[q] = t
    # roots of h(delta) = A_e - (a - A_f), which is linear between consecutive points
    th = np.empty(3)
    m = 0
    for p in range(n - 1):
        brk[m] = pts[p]; m += 1
        thresholds(T, zeta, kappa, pts[p], th)
        h0 = th[0] - (th[2] - th[1])
        thresholds(T, zeta, kappa, pts[p + 1], th)
        h1 = th[0] - (th[2] - th[1])
        if h0 * h1 < 0.0:
            r = pts[p] + (pts[p + 1] - pts[p]) * h0 / (h0 - h1)
            if pts[p] < r < pts[p + 1]:
                brk[m] = r; m += 1
    brk[m] = pts[n - 1]; m += 1
    return m


@njit(cache=True)
def phi_parts(xi, eta, zeta, kappa, c, k, npan, gx, gw, ds, with_design, res):
    """
    Exact inner integrand for the open vertex k at the shape (xi, eta) and the level zeta:
        int_{rmin}^inf 2 r^4 P(term > 2 kappa r zeta + c, v_e and v_f closed, at least two outside points within m_k) dr.
    res[0], res[1] : quadrant and strips of the part nu < delta < mu          (D = rho_2)
    res[2], res[3] : quadrant and strips of the atom delta = nu               (exactly two outside points within n_k)
    res[4], res[5] : quadrant and strips of the part delta < nu               (three or more outside points within n_k)
    res[6], res[7] : the strips of the first two parts restricted to the sub-event of the rigorous bound
    Gauss-Legendre in delta with npan panels between consecutive break points of the thresholds.
    """
    T = np.empty(11)
    triangle(xi, eta, k, T)
    nu = T[6]; mu = T[7]
    rmin = 0.0
    if c < 0.0:
        rmin = (-c) / (2.0 * kappa * zeta)
    th = np.empty(3)
    rm = np.empty(2)
    brk = np.empty(12)
    for q in range(8):
        res[q] = 0.0
    # part nu < delta < mu
    if mu > nu:
        nb = kinks(T, zeta, kappa, nu, mu, brk)
        for p in range(nb - 1):
            lo = brk[p]; hi = brk[p + 1]
            hp = (hi - lo) / npan
            for q in range(npan):
                l0 = lo + q * hp
                for g in range(gx.shape[0]):
                    dl = l0 + 0.5 * hp * (gx[g] + 1.0)
                    w = 0.5 * hp * gw[g]
                    thresholds(T, zeta, kappa, dl, th)
                    region_mass(2, T, th[0], th[1], th[2], dl, rmin, ds, rm)
                    res[0] += w * rm[0]
                    res[1] += w * rm[1]
                    if with_design:
                        res[6] += w * strip_design(False, T, th[0], th[1], th[2], dl, rmin, gx, gw)
    # atom delta = nu
    thresholds(T, zeta, kappa, nu, th)
    region_mass(4, T, th[0], th[1], th[2], nu, rmin, ds, rm)
    res[2] = rm[0]; res[3] = rm[1]
    if with_design:
        res[7] = strip_design(True, T, th[0], th[1], th[2], nu, rmin, gx, gw)
    # part delta < nu
    nb = kinks(T, zeta, kappa, 0.0, nu, brk)
    for p in range(nb - 1):
        lo = brk[p]; hi = brk[p + 1]
        hp = (hi - lo) / npan
        for q in range(npan):
            l0 = lo + q * hp
            for g in range(gx.shape[0]):
                dl = l0 + 0.5 * hp * (gx[g] + 1.0)
                w = 0.5 * hp * gw[g]
                thresholds(T, zeta, kappa, dl, th)
                region_mass(3, T, th[0], th[1], th[2], dl, rmin, ds, rm)
                res[4] += w * rm[0]
                res[5] += w * rm[1]


@njit(cache=True)
def phi_covered(xi, eta, zeta, kappa, c, npan, gx, gw, ds):
    """
    Sum over the three open vertices of the exact inner integrand of the parts delta >= nu (the atom and the part
    nu < delta < mu).  This is the quantity that the rigorous cell value must not exceed.
    """
    res = np.empty(8)
    tot = 0.0
    for k in range(3):
        phi_parts(xi, eta, zeta, kappa, c, k, npan, gx, gw, ds, False, res)
        tot += res[0] + res[1] + res[2] + res[3]
    return tot


# ---------------------------------------------------------------- brute-force version (cumulative functions only)
@njit(cache=True)
def phi_brute(xi, eta, zeta, kappa, c, k, nbin, ds):
    """
    The part nu < delta < mu and the atom, from the cumulative function S2 only: nbin bins in delta with the
    thresholds of the middle of each bin, strips of width at most ds with the middle value of b.
    No density and no derivative formula is used.  Slow; for cross-checks of phi_parts.
    """
    T = np.empty(11)
    triangle(xi, eta, k, T)
    nu = T[6]; mu = T[7]
    rmin = 0.0
    if c < 0.0:
        rmin = (-c) / (2.0 * kappa * zeta)
    th = np.empty(3)
    ra = np.empty(2); rb = np.empty(2)
    tot = 0.0
    if mu > nu:
        w = (mu - nu) / nbin
        for i in range(nbin):
            d0 = nu + i * w
            d1 = d0 + w
            if i == nbin - 1:
                d1 = mu * (1.0 - 1e-15)
            thresholds(T, zeta, kappa, 0.5 * (d0 + d1), th)
            region_mass(0, T, th[0], th[1], th[2], d1, rmin, ds, rb)
            region_mass(0, T, th[0], th[1], th[2], d0, rmin, ds, ra)
            tot += (rb[0] + rb[1]) - (ra[0] + ra[1])
    thresholds(T, zeta, kappa, nu, th)
    region_mass(4, T, th[0], th[1], th[2], nu, rmin, ds, ra)
    return tot + ra[0] + ra[1]


# ---------------------------------------------------------------- adaptive version for pointwise reference values
@njit(cache=True)
def f_delta(mode, T, zeta, kappa, dl, rmin, nstr, out2):
    """
    out2[0] = quadrant value, out2[1] = strip sum of the region for the radius delta = dl of the open vertex, with a
    fixed number nstr of strips between A_e and s0 (so that the value is a continuous function of delta).
    """
    th = np.empty(3)
    thresholds(T, zeta, kappa, dl, th)
    Ae = th[0]; Af = th[1]; a = th[2]
    s0 = max(Ae, a - Af)
    out2[0] = Gfun(mode, T, s0, Af, dl, rmin)
    out2[1] = 0.0
    if s0 > Ae:
        step = (s0 - Ae) / nstr
        acc = 0.0
        for j in range(nstr):
            hi = s0 - j * step
            lo = hi - step
            b = a - 0.5 * (hi + lo)
            if b < Af:
                b = Af
            acc += Gfun(mode, T, lo, b, dl, rmin) - Gfun(mode, T, hi, b, dl, rmin)
        out2[1] = acc


@njit(cache=True)
def simpson_adaptive(mode, T, zeta, kappa, rmin, lo, hi, nstr, tol, ninit, res2):
    """
    Adaptive Simpson rule for the integral over delta in [lo, hi] of f_delta.  The interval is first cut into
    ninit equal parts; each part is refined until the difference between one and two Simpson steps is below its
    share of the absolute tolerance tol.  res2[0] and res2[1] receive the two components.  Returns the number of
    function evaluations.
    """
    res2[0] = 0.0; res2[1] = 0.0
    if not (hi > lo):
        return 0
    MAXS = 200
    sa = np.empty(MAXS); sb = np.empty(MAXS); sd = np.empty(MAXS, np.int64)
    sfa = np.empty((MAXS, 2)); sfm = np.empty((MAXS, 2)); sfb = np.empty((MAXS, 2))
    f1 = np.empty(2); f2 = np.empty(2)
    nev = 0
    w = (hi - lo) / ninit
    for q in range(ninit):
        a0 = lo + q * w
        b0 = a0 + w
        top = 0
        sa[0] = a0; sb[0] = b0; sd[0] = 0
        f_delta(mode, T, zeta, kappa, a0, rmin, nstr, f1); sfa[0, 0] = f1[0]; sfa[0, 1] = f1[1]
        f_delta(mode, T, zeta, kappa, 0.5 * (a0 + b0), rmin, nstr, f1); sfm[0, 0] = f1[0]; sfm[0, 1] = f1[1]
        f_delta(mode, T, zeta, kappa, b0, rmin, nstr, f1); sfb[0, 0] = f1[0]; sfb[0, 1] = f1[1]
        nev += 3
        top = 1
        while top > 0:
            top -= 1
            a = sa[top]; b = sb[top]; d = sd[top]
            fa0 = sfa[top, 0]; fa1 = sfa[top, 1]; fm0 = sfm[top, 0]; fm1 = sfm[top, 1]; fb0 = sfb[top, 0]; fb1 = sfb[top, 1]
            m = 0.5 * (a + b)
            f_delta(mode, T, zeta, kappa, 0.5 * (a + m), rmin, nstr, f1)
            f_delta(mode, T, zeta, kappa, 0.5 * (m + b), rmin, nstr, f2)
            nev += 2
            S0 = (b - a) / 6.0 * (fa0 + 4.0 * fm0 + fb0); S1 = (b - a) / 6.0 * (fa1 + 4.0 * fm1 + fb1)
            L0 = (m - a) / 6.0 * (fa0 + 4.0 * f1[0] + fm0); L1 = (m - a) / 6.0 * (fa1 + 4.0 * f1[1] + fm1)
            R0 = (b - m) / 6.0 * (fm0 + 4.0 * f2[0] + fb0); R1 = (b - m) / 6.0 * (fm1 + 4.0 * f2[1] + fb1)
            err = abs(L0 + R0 - S0) + abs(L1 + R1 - S1)
            if (err <= 15.0 * tol * (b - a) / (hi - lo) and d >= 1) or d >= 26 or top + 2 >= MAXS:
                res2[0] += L0 + R0 + (L0 + R0 - S0) / 15.0
                res2[1] += L1 + R1 + (L1 + R1 - S1) / 15.0
            else:
                sa[top] = a; sb[top] = m; sd[top] = d + 1
                sfa[top, 0] = fa0; sfa[top, 1] = fa1; sfm[top, 0] = f1[0]; sfm[top, 1] = f1[1]; sfb[top, 0] = fm0; sfb[top, 1] = fm1
                top += 1
                sa[top] = m; sb[top] = b; sd[top] = d + 1
                sfa[top, 0] = fm0; sfa[top, 1] = fm1; sfm[top, 0] = f2[0]; sfm[top, 1] = f2[1]; sfb[top, 0] = fb0; sfb[top, 1] = fb1
                top += 1
    return nev


@njit(cache=True)
def strip_count(T, zeta, kappa, lo, hi, ds):
    """number of strips for the range [lo, hi] of delta: the largest value of s0 - A_e at the break points, divided by ds"""
    brk = np.empty(12)
    th = np.empty(3)
    nb = kinks(T, zeta, kappa, lo, hi, brk)
    mx = 0.0
    for p in range(nb):
        thresholds(T, zeta, kappa, brk[p], th)
        w = max(th[0], th[2] - th[1]) - th[0]
        if w > mx:
            mx = w
    n = int(math.ceil(mx / ds))
    if n < 1:
        n = 1
    return n


@njit(cache=True)
def phi_point(xi, eta, zeta, kappa, c, k, ds, tol_rel, res):
    """
    Pointwise reference value with error control.  Same quantities as phi_parts:
    res[0], res[1] : quadrant and strips of the part nu < delta < mu
    res[2], res[3] : quadrant and strips of the atom delta = nu
    res[4], res[5] : quadrant and strips of the part delta < nu
    The integrals over delta use the adaptive Simpson rule on each interval between break points of the
    thresholds, with an absolute tolerance of tol_rel times a first estimate of the integral.
    Strips: fixed number per range of delta, of width at most ds, with the middle value of b.
    """
    T = np.empty(11)
    triangle(xi, eta, k, T)
    nu = T[6]; mu = T[7]
    rmin = 0.0
    if c < 0.0:
        rmin = (-c) / (2.0 * kappa * zeta)
    th = np.empty(3)
    r2 = np.empty(2)
    brk = np.empty(12)
    for q in range(6):
        res[q] = 0.0
    # atom
    thresholds(T, zeta, kappa, nu, th)
    rm = np.empty(2)
    region_mass(4, T, th[0], th[1], th[2], nu, rmin, ds, rm)
    res[2] = rm[0]; res[3] = rm[1]
    # the two ranges of delta
    for part in range(2):
        if part == 0:
            lo = nu; hi = mu; mode = 2
        else:
            lo = 0.0; hi = nu; mode = 3
        if not (hi > lo):
            continue
        nstr = strip_count(T, zeta, kappa, lo, hi, ds)
        nb = kinks(T, zeta, kappa, lo, hi, brk)
        # first estimate: 24 Simpson panels per interval
        est = 0.0
        for p in range(nb - 1):
            a0 = brk[p]; b0 = brk[p + 1]
            m = 24
            h = (b0 - a0) / (2 * m)
            s = 0.0
            for i in range(2 * m + 1):
                f_delta(mode, T, zeta, kappa, a0 + i * h, rmin, nstr, r2)
                wgt = 1.0 if (i == 0 or i == 2 * m) else (4.0 if i % 2 == 1 else 2.0)
                s += wgt * (r2[0] + r2[1])
            est += s * h / 3.0
        tol = tol_rel * abs(est) + 1e-300
        for p in range(nb - 1):
            simpson_adaptive(mode, T, zeta, kappa, rmin, brk[p], brk[p + 1], nstr, tol, 16, r2)
            res[4 * part] += r2[0]
            res[4 * part + 1] += r2[1]
