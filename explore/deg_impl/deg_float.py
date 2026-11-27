"""
Exact formula for the mean of the local degree term M, in ordinary floating-point arithmetic (explore/deg_impl).

Setting (draft_section_degree.tex).  Under the Palm measure the point u is the origin o, its three nearest points
are p1, p2, p3 with |p1|, |p2| < |p3| = D, and no further point lies in B(o, D).  Lengths are divided by D:
p_j = D xi_j with xi_3 = (1, 0);  rho_j = |xi_j|,  lam_ij = |xi_i - xi_j|,  d_j = d3(p_j) / D.
    2 M(o) = [ min_j min( w(o,p_j), min_{i != j} ( w(o,p_i) - (y(p_i) + y(p_j) - |p_i - p_j|) ) ) ]_+ .
Level x = 2 kappa D eta.  The event {2 M > x} is  { sigma_j < d_j < sigmabar_j  for j = 1, 2, 3 }  with
    sigma_j    = 2 eta + rho_j / kappa - 1 + t,       t = -c / (kappa D),
    sigmabar_j = 1 + beta_j / kappa - 2 eta,          beta_j = min_{i != j} (lam_ij - rho_i).
In the code zlow = eta + t/2 = (x - c) / (2 kappa D) and zup = eta, so sigma_j = 2 zlow + rho_j/kappa - 1 and
sigmabar_j = 1 + beta_j/kappa - 2 zup.
{d_j > r} says that B(xi_j, r) minus B(o, 1) contains at most 2 - n_j(r) points of the process, where n_j(r) is the
number of points of {o, xi_1, xi_2, xi_3} other than xi_j within r of xi_j.  Inclusion and exclusion over the three
upper conditions gives eight terms; each is the probability that three disks contain at most k_1, k_2, k_3 points
outside B(o, 1).  With the areas alpha_T of the seven atoms of the three disks outside B(o,1) and the area U of
the union of the four disks, this probability is, for intensity D^2,
    exp(-D^2 (U - pi)) * sum over counts m of prod_T (D^2 alpha_T)^m_T / m_T! .

Union areas.  The area of a union of disks is computed from the power diagram:
    area = sum_i (1/2) r_i^2 m_i + sum_{i<k} (1/2) d_ik L_ik,
m_i = angular measure of the part of circle i outside all other disks, d_ik = distance of the centres, L_ik =
length of the part of the common chord of the circles i and k on which no third disk has a smaller power.
"""
import math
import numpy as np
import numba as nb

PI = math.pi
TWO_PI = 2.0 * math.pi


# ---------------------------------------------------------------------------------------------- union of disks
@nb.njit(cache=True)
def arcs_measure(s, e, cnt):
    """Measure of the union of the intervals [s[i], e[i]] (i < cnt) inside [0, 2 pi]; s is sorted in place."""
    for a in range(1, cnt):
        s0 = s[a]
        e0 = e[a]
        b = a - 1
        while b >= 0 and s[b] > s0:
            s[b + 1] = s[b]
            e[b + 1] = e[b]
            b -= 1
        s[b + 1] = s0
        e[b + 1] = e0
    tot = 0.0
    cur = 0.0
    for a in range(cnt):
        lo = s[a] if s[a] > cur else cur
        if e[a] > lo:
            tot += e[a] - lo
            cur = e[a]
    return tot


@nb.njit(cache=True)
def union_pd(cx, cy, r, n, alive, st, en):
    """
    Area of the union of the disks i < n with r[i] > 0, by the power-diagram formula.
    alive: work array (n,), st, en: work arrays of length 2 n.
    """
    for i in range(n):
        alive[i] = r[i] > 0.0
    for i in range(n):
        if not alive[i]:
            continue
        for k in range(i + 1, n):
            if not alive[k] or not alive[i]:
                continue
            d = math.hypot(cx[k] - cx[i], cy[k] - cy[i])
            if d + r[i] <= r[k]:
                alive[i] = False
            elif d + r[k] <= r[i]:
                alive[k] = False
    area = 0.0
    for i in range(n):
        if not alive[i]:
            continue
        ri = r[i]
        cnt = 0
        full = False
        for k in range(n):
            if k == i or not alive[k]:
                continue
            dx = cx[k] - cx[i]
            dy = cy[k] - cy[i]
            d = math.sqrt(dx * dx + dy * dy)
            co = (d * d + ri * ri - r[k] * r[k]) / (2.0 * d * ri)
            if co >= 1.0:
                continue
            if co <= -1.0:
                full = True
                break
            a = math.acos(co)
            ph = math.atan2(dy, dx)
            s = (ph - a) % TWO_PI
            e = s + 2.0 * a
            if e > TWO_PI:
                st[cnt] = s
                en[cnt] = TWO_PI
                cnt += 1
                st[cnt] = 0.0
                en[cnt] = e - TWO_PI
                cnt += 1
            else:
                st[cnt] = s
                en[cnt] = e
                cnt += 1
        if not full:
            m = TWO_PI - arcs_measure(st, en, cnt)
            if m > 0.0:
                area += 0.5 * ri * ri * m
        # chords with the disks k > i
        for k in range(i + 1, n):
            if not alive[k]:
                continue
            rk = r[k]
            dx = cx[k] - cx[i]
            dy = cy[k] - cy[i]
            d = math.sqrt(dx * dx + dy * dy)
            if not (abs(ri - rk) < d < ri + rk):
                continue
            t = (d * d + ri * ri - rk * rk) / (2.0 * d)
            l2 = ri * ri - t * t
            if l2 <= 0.0:
                continue
            ell = math.sqrt(l2)
            nx = dx / d
            ny = dy / d
            bx = cx[i] + t * nx
            by = cy[i] + t * ny
            zmx = bx + ell * ny
            zmy = by - ell * nx
            zpx = bx - ell * ny
            zpy = by + ell * nx
            lo = 0.0
            hi = 1.0
            for m_ in range(n):
                if m_ == i or m_ == k or not alive[m_]:
                    continue
                fm = (zmx - cx[m_]) ** 2 + (zmy - cy[m_]) ** 2 - r[m_] * r[m_]
                fp = (zpx - cx[m_]) ** 2 + (zpy - cy[m_]) ** 2 - r[m_] * r[m_]
                if fm >= 0.0 and fp >= 0.0:
                    continue
                if fm < 0.0 and fp < 0.0:
                    hi = 0.0
                    lo = 1.0
                    break
                u = fm / (fm - fp)
                if fm >= 0.0:
                    if u < hi:
                        hi = u
                else:
                    if u > lo:
                        lo = u
            if hi > lo:
                area += d * ell * (hi - lo)
    return area


# ---------------------------------------------------------------------------------------------- counts and sums
@nb.njit(cache=True)
def _pw(a, m):
    if m == 0:
        return 1.0
    if m == 1:
        return a
    return 0.5 * a * a


@nb.njit(cache=True)
def phi_sum(alpha, k1, k2, k3, g):
    """
    sum over the counts m = (m1, m2, m3, m12, m13, m23, m123), each at most 2, with
        m1 + m12 + m13 + m123 <= k1,  m2 + m12 + m23 + m123 <= k2,  m3 + m13 + m23 + m123 <= k3,
    of prod_T alpha_T^m_T / m_T! * g[|m|].   alpha = (a1, a2, a3, a12, a13, a23, a123).
    """
    if k1 < 0 or k2 < 0 or k3 < 0:
        return 0.0
    tot = 0.0
    for m123 in range(0, min(k1, min(k2, k3)) + 1):
        p0 = _pw(alpha[6], m123)
        for m12 in range(0, min(k1, k2) - m123 + 1):
            p1 = p0 * _pw(alpha[3], m12)
            for m13 in range(0, min(k1 - m123 - m12, k3 - m123) + 1):
                p2 = p1 * _pw(alpha[4], m13)
                for m23 in range(0, min(k2 - m123 - m12, k3 - m123 - m13) + 1):
                    p3 = p2 * _pw(alpha[5], m23)
                    r1 = k1 - m123 - m12 - m13
                    r2 = k2 - m123 - m12 - m23
                    r3 = k3 - m123 - m13 - m23
                    base = m123 + m12 + m13 + m23
                    for m1 in range(0, r1 + 1):
                        q1 = p3 * _pw(alpha[0], m1)
                        for m2 in range(0, r2 + 1):
                            q2 = q1 * _pw(alpha[1], m2)
                            for m3 in range(0, r3 + 1):
                                tot += q2 * _pw(alpha[2], m3) * g[base + m1 + m2 + m3]
    return tot


@nb.njit(cache=True)
def gamma_half(n, z, out):
    """out[j] = Gamma(7/2 + j, z) for j = 0..n-1 (upper incomplete gamma function), z >= 0."""
    if z <= 0.0:
        ga = math.sqrt(PI)
        a = 0.5
        for _ in range(3):
            ga *= a
            a += 1.0
        for j in range(n):
            out[j] = ga
            ga *= a
            a += 1.0
        return
    ga = math.sqrt(PI) * math.erfc(math.sqrt(z))
    ex = math.exp(-z)
    a = 0.5
    for _ in range(3):
        ga = a * ga + z ** a * ex
        a += 1.0
    for j in range(n):
        out[j] = ga
        ga = a * ga + z ** a * ex
        a += 1.0


@nb.njit(cache=True)
def g_fill(U, gmode, p0, p1, g, tmp):
    """
    g[M], M = 0..6, the weight of a count pattern with |m| = M:
      gmode 0: Gamma(M + 7/2) U^-(M + 7/2)                                  (size integrated over (0, inf))
      gmode 1: U^-(M + 7/2) [Gamma(M + 7/2, U p0^2) - Gamma(M + 7/2, U p1^2)]  (size integrated over (p0, p1))
      gmode 2: p0^(2M) exp(-p0^2 (U - pi))                                    (fixed size D = p0)
    """
    if gmode == 2:
        D2 = p0 * p0
        e = math.exp(-D2 * (U - PI))
        pw = 1.0
        for M in range(7):
            g[M] = pw * e
            pw *= D2
        return
    if gmode == 0:
        gamma_half(7, 0.0, g)
    else:
        gamma_half(7, U * p0 * p0, g)
        if p1 < 1e300:
            gamma_half(7, U * p1 * p1, tmp)
            for M in range(7):
                g[M] -= tmp[M]
    pw = U ** (-3.5)
    for M in range(7):
        g[M] *= pw
        pw /= U


@nb.njit(cache=True)
def make_work():
    cx = np.zeros(4)
    cy = np.zeros(4)
    r = np.zeros(4)
    alive = np.zeros(4, np.bool_)
    st = np.zeros(8)
    en = np.zeros(8)
    Utab = np.zeros(27)
    alpha = np.zeros(7)
    g = np.zeros(7)
    tmp = np.zeros(7)
    return (cx, cy, r, alive, st, en, Utab, alpha, g, tmp)


@nb.njit(cache=True)
def window_sum(px, py, rl, ru, kl, ku, gmode, p0, p1, work):
    """
    Signed sum of the eight terms for the event
        { N(B(p_j, rl_j) - B0) <= kl_j  and  N(B(p_j, ru_j) - B0) >= ku_j + 1,  j = 1, 2, 3 },
    B0 = B(o, 1), N = number of points of the process.  A lower disk with rl_j <= 0 is absent.
    Requires ru_j > max(rl_j, 0) and ku_j <= kl_j for all j (the caller checks this).
    px, py: centres p_1, p_2, p_3.  Returns sum_eps (-1)^|eps| sum_m prod alpha^m/m! g[|m|].
    """
    (cx, cy, r, alive, st, en, Utab, alpha, g, tmp) = work
    cx[0] = 0.0
    cy[0] = 0.0
    r[0] = 1.0
    # table of union areas: code t = t1 + 3 t2 + 9 t3, t_j = 0 absent, 1 lower disk, 2 upper disk
    for code in range(27):
        t1 = code % 3
        t2 = (code // 3) % 3
        t3 = code // 9
        n = 1
        for j in range(3):
            tj = t1 if j == 0 else (t2 if j == 1 else t3)
            if tj == 0:
                continue
            rad = rl[j] if tj == 1 else ru[j]
            if rad <= 0.0:
                continue
            cx[n] = px[j]
            cy[n] = py[j]
            r[n] = rad
            n += 1
        if n == 1:
            Utab[code] = PI
        else:
            Utab[code] = union_pd(cx, cy, r, n, alive, st, en)
    total = 0.0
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
        u7 = Utab[c1 + c2 + c3] - PI
        u6 = Utab[c2 + c3] - PI
        u5 = Utab[c1 + c3] - PI
        u3 = Utab[c1 + c2] - PI
        u4 = Utab[c3] - PI
        u2 = Utab[c2] - PI
        u1 = Utab[c1] - PI
        a1 = u7 - u6
        a2 = u7 - u5
        a3 = u7 - u3
        a12 = u7 - u4 - a1 - a2
        a13 = u7 - u2 - a1 - a3
        a23 = u7 - u1 - a2 - a3
        a123 = u7 - (a1 + a2 + a3 + a12 + a13 + a23)
        alpha[0] = a1 if a1 > 0.0 else 0.0
        alpha[1] = a2 if a2 > 0.0 else 0.0
        alpha[2] = a3 if a3 > 0.0 else 0.0
        alpha[3] = a12 if a12 > 0.0 else 0.0
        alpha[4] = a13 if a13 > 0.0 else 0.0
        alpha[5] = a23 if a23 > 0.0 else 0.0
        alpha[6] = a123 if a123 > 0.0 else 0.0
        g_fill(u7 + PI, gmode, p0, p1, g, tmp)
        val = phi_sum(alpha, k1, k2, k3, g)
        if (e1 + e2 + e3) % 2 == 0:
            total += val
        else:
            total -= val
    return total


# ---------------------------------------------------------------------------------------------- exact integrand
@nb.njit(cache=True)
def point_setup(x1x, x1y, x2x, x2y, kappa, zlow, zup, px, py, rl, ru, kl, ku):
    """
    Radii and count limits of the event {2M > x} at one point of the domain (no cell margins).
    Returns False when the event is empty.
    """
    px[0] = x1x; py[0] = x1y
    px[1] = x2x; py[1] = x2y
    px[2] = 1.0; py[2] = 0.0
    rho = np.empty(3)
    rho[0] = math.hypot(x1x, x1y)
    rho[1] = math.hypot(x2x, x2y)
    rho[2] = 1.0
    lam = np.empty((3, 3))
    for i in range(3):
        for j in range(3):
            lam[i, j] = math.hypot(px[i] - px[j], py[i] - py[j])
    for j in range(3):
        rl[j] = 2.0 * zlow + rho[j] / kappa - 1.0
        b = 1e300
        for i in range(3):
            if i != j:
                v = lam[i, j] - rho[i]
                if v < b:
                    b = v
        ru[j] = 1.0 + b / kappa - 2.0 * zup
        if not (ru[j] > rl[j] and ru[j] > 0.0):
            return False
        nl = 0
        nu = 0
        if rl[j] > 0.0:
            if rho[j] <= rl[j]:
                nl += 1
            for i in range(3):
                if i != j and lam[i, j] <= rl[j]:
                    nl += 1
        if rho[j] <= ru[j]:
            nu += 1
        for i in range(3):
            if i != j and lam[i, j] <= ru[j]:
                nu += 1
        kl[j] = 2 - nl
        ku[j] = 2 - nu
        if kl[j] < 0:
            return False
    return True


@nb.njit(parallel=True)
def form_a_batch(kappa, xi, zeta, res):
    """
    c = 0.  xi (n,4): xi1, xi2 in the unit disk; zeta (n,).  res[s] = signed sum W with the size integrated out.
    E[M] = (pi kappa / 2) * int dzeta int int_{B x B} W dxi1 dxi2.
    """
    n = xi.shape[0]
    nt = nb.get_num_threads()
    for th in nb.prange(nt):
        work = make_work()
        px = np.zeros(3); py = np.zeros(3); rl = np.zeros(3); ru = np.zeros(3)
        kl = np.zeros(3, np.int64); ku = np.zeros(3, np.int64)
        for s in range(th * n // nt, (th + 1) * n // nt):
            if point_setup(xi[s, 0], xi[s, 1], xi[s, 2], xi[s, 3], kappa, zeta[s], zeta[s], px, py, rl, ru, kl, ku):
                res[s] = window_sum(px, py, rl, ru, kl, ku, 0, 0.0, 0.0, work)
            else:
                res[s] = 0.0


@nb.njit(parallel=True)
def form_b_batch(kappa, c, xi, Dv, tu, res):
    """
    General c <= 0.  Dv (n,): size D; tu (n,): uniform numbers for the level x = tu * xmax,
    xmax = min(kappa D + c/2, (3 kappa - 1) D + c).  res[s] = (1/2) xmax P(2M > x | Q, B(o,D) empty).
    E[M] = mean of res when D has the density pi^3 D^5 exp(-pi D^2) and xi1, xi2 are uniform in the unit disk.
    """
    n = xi.shape[0]
    nt = nb.get_num_threads()
    for th in nb.prange(nt):
        work = make_work()
        px = np.zeros(3); py = np.zeros(3); rl = np.zeros(3); ru = np.zeros(3)
        kl = np.zeros(3, np.int64); ku = np.zeros(3, np.int64)
        for s in range(th * n // nt, (th + 1) * n // nt):
            D = Dv[s]
            xmax = min(kappa * D + 0.5 * c, (3.0 * kappa - 1.0) * D + c)
            res[s] = 0.0
            if xmax <= 0.0:
                continue
            x = tu[s] * xmax
            zlow = (x - c) / (2.0 * kappa * D)
            zup = x / (2.0 * kappa * D)
            if point_setup(xi[s, 0], xi[s, 1], xi[s, 2], xi[s, 3], kappa, zlow, zup, px, py, rl, ru, kl, ku):
                res[s] = 0.5 * xmax * window_sum(px, py, rl, ru, kl, ku, 2, D, 0.0, work)


def disk_points(u1, u2):
    r = np.sqrt(u1)
    t = TWO_PI * u2
    return r * np.cos(t), r * np.sin(t)
