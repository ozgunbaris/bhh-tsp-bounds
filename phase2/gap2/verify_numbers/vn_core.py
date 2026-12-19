"""Independent floating-point evaluation of the integrands of Options 1, 2 and 3 of gap2/design/DESIGN.md
(verification of the design numbers; estimates only, not a certificate).  Written from the statements of
DESIGN.md Sections 2 and 2.1 (Lemmas 2 to 8, Proposition 9); no code of the explorers or of the designer is used.

Coordinates: o = origin, p3 = (r3, 0), p2 = r2 (cos phi, sin phi), 0 < r2 < r3, 0 < phi < pi; given (p2, p3) the
point p1 is uniform on B(o, r2) and the process outside O = B(o, r3) is Poisson of intensity 1.  Level t >= 0,
kappa = 0.54, c = -0.08:
  w_i = (r_i - c - t)/kappa - r3,  B_i = B(p_i, w_i),  E_i = {B_i holds >= 3 points other than p_i}.
Per configuration and level (all exact up to quadrature in one radial variable; angles are integrated exactly
by arcs):
  G  = P(E2 E3 | p2, p3) = sum_i pi_i J(00, i)                                      (main term integrand)
  F  = int_{|x| > r3, x not in R2 u R3} [ Q(k0_x, A_x) Ebar J(e(x)) - dQ_{k0_x}(A_x) fc(|x|) J(e(x), 00) ] dx
       (far term of Lemma 6 with the region coupling; equals sum_ab (Ebar v_ab IQ_ab - v_ab(00) K_ab))
  Bk = E_p1[ P(E1 | F) J(00, i(p1)) ]  with k1 counting o, p2, p3                    (FKG bonus, Lemma 8; Option 1)
  B1 = E_p1[ e1(r1, r3, t) J(00, i(p1)) ], e1 = P(Poisson(A1) >= 3 - 1{r1 <= w1})    (radial bonus; Option 2)
  L1 = (G - F + Bk)/2 (Option 1),  L2 = (G - F + B1)/2 (Option 2),  L3 = (G - F)/2 (Option 3).
With p1 at its position (mode "pos"): Gp = J(00, i(p1)), Fp = int 1{x not in R2 u R3} Q(k_x, A_x) J(e(x), i(p1)) dx,
Bp = P(E1 | F) J(00, i(p1)), Lp = (Gp - Fp + Bp)/2 (the e1 harris_check form "near2+Bk, p1 at its position").
"""
import math

import numpy as np
from numba import njit, prange

KAPPA = 0.54
C = -0.08
PI = math.pi
TWO_PI = 2.0 * math.pi
FULL = 10.0       # half-angle marker: the whole circle
EMPTY = -1.0      # half-angle marker: no point of the circle
ACUT = 34.0       # far integration stops where |X minus O| > ACUT (Q(0, 34) < 2e-12)

_x, _w = np.polynomial.legendre.leggauss(6)
GLX = 0.5 * (_x + 1.0)
GLW = 0.5 * _w

# base panel edges in u = |x| - r3 for the far integral (refined by nsub)
U_EDGES = np.concatenate([np.arange(0.0, 0.1, 0.01), np.arange(0.1, 0.4, 0.025), np.arange(0.4, 1.0, 0.05),
                          np.arange(1.0, 4.0001, 0.1)])


# ----------------------------------------------------------------------------------------- geometry
@njit(cache=True)
def lens(d, a, b):
    """area of B(0, a) n B(z, b) with |z| = d"""
    if a <= 0.0 or b <= 0.0:
        return 0.0
    if d >= a + b:
        return 0.0
    if d <= abs(a - b):
        m = a if a < b else b
        return PI * m * m
    ca = (d * d + a * a - b * b) / (2.0 * d * a)
    cb = (d * d + b * b - a * a) / (2.0 * d * b)
    ca = min(1.0, max(-1.0, ca))
    cb = min(1.0, max(-1.0, cb))
    al = math.acos(ca)
    be = math.acos(cb)
    return a * a * al + b * b * be - a * math.sin(al) * d


@njit(cache=True)
def inter_area(cx, cy, rr, n):
    """area of the intersection of n closed discs (boundary-arc form of Green's theorem)"""
    for i in range(n):
        if rr[i] <= 0.0:
            return 0.0
    tot = 0.0
    br = np.empty(2 * n + 2)
    for i in range(n):
        nb = 1
        br[0] = 0.0
        for j in range(n):
            if j == i:
                continue
            dx = cx[j] - cx[i]
            dy = cy[j] - cy[i]
            D = math.sqrt(dx * dx + dy * dy)
            if D == 0.0:
                continue
            gam = (rr[i] * rr[i] + D * D - rr[j] * rr[j]) / (2.0 * rr[i] * D)
            if gam > -1.0 and gam < 1.0:
                al = math.atan2(dy, dx)
                de = math.acos(gam)
                br[nb] = (al - de) % TWO_PI
                nb += 1
                br[nb] = (al + de) % TWO_PI
                nb += 1
        for a in range(1, nb):
            v = br[a]
            b = a - 1
            while b >= 0 and br[b] > v:
                br[b + 1] = br[b]
                b -= 1
            br[b + 1] = v
        for k in range(nb):
            a0 = br[k]
            a1 = br[k + 1] if k + 1 < nb else br[0] + TWO_PI
            if a1 - a0 <= 0.0:
                continue
            m = 0.5 * (a0 + a1)
            px = cx[i] + rr[i] * math.cos(m)
            py = cy[i] + rr[i] * math.sin(m)
            ok = True
            for j in range(n):
                if j != i and (px - cx[j]) ** 2 + (py - cy[j]) ** 2 > rr[j] * rr[j]:
                    ok = False
                    break
            if ok:
                tot += 0.5 * (rr[i] * rr[i] * (a1 - a0)
                              + rr[i] * (cx[i] * (math.sin(a1) - math.sin(a0)) - cy[i] * (math.cos(a1) - math.cos(a0))))
    return tot


@njit(cache=True)
def half_angle(rho, r, R):
    """half-angle of the arc of the circle |x| = rho inside the closed disc B(p, R), |p| = r"""
    if R <= 0.0:
        return EMPTY
    if r == 0.0:
        return FULL if rho <= R else EMPTY
    cs = (rho * rho + r * r - R * R) / (2.0 * rho * r)
    if cs >= 1.0:
        return EMPTY
    if cs <= -1.0:
        return FULL
    return math.acos(cs)


@njit(cache=True)
def in_arc(theta, cen, a):
    if a < 0.0:
        return 0
    if a >= PI:
        return 1
    d = abs(((theta - cen + PI) % TWO_PI) - PI)
    return 1 if d <= a else 0


@njit(cache=True)
def sorted_ends(cen, alp, nar, ends):
    """endpoints in [0, 2 pi) of the partial arcs, sorted; returns their number"""
    n = 0
    for k in range(nar):
        a = alp[k]
        if a > 0.0 and a < PI:
            ends[n] = (cen[k] - a) % TWO_PI
            ends[n + 1] = (cen[k] + a) % TWO_PI
            n += 2
    for i in range(1, n):
        v = ends[i]
        j = i - 1
        while j >= 0 and ends[j] > v:
            ends[j + 1] = ends[j]
            j -= 1
        ends[j + 1] = v
    return n


# ----------------------------------------------------------------------------------------- Poisson
@njit(cache=True)
def pge(m, lam):
    """P(Poisson(lam) >= m)"""
    if m <= 0:
        return 1.0
    if lam <= 0.0:
        return 0.0
    if lam < 1.0:
        term = 1.0
        for k in range(1, m + 1):
            term *= lam / k
        s = 0.0
        k = m
        while True:
            s += term
            k += 1
            term *= lam / k
            if term < 1e-18 * s:
                break
        return math.exp(-lam) * s
    s = 0.0
    term = 1.0
    for k in range(m):
        s += term
        term *= lam / (k + 1)
    v = 1.0 - math.exp(-lam) * s
    return v if v > 0.0 else 0.0


@njit(cache=True)
def Jfun(m2, m3, a, b, s):
    """P(Ya + Ys >= m2, Yb + Ys >= m3) for independent Poisson Ya, Yb, Ys of means a, b, s"""
    if m2 < 0:
        m2 = 0
    if m3 < 0:
        m3 = 0
    M = m2 if m2 > m3 else m3
    tot = pge(M, s)
    ps = math.exp(-s)
    for y in range(M):
        tot += ps * pge(m2 - y, a) * pge(m3 - y, b)
        ps *= s / (y + 1)
    return tot


# ----------------------------------------------------------------------------------------- configuration
@njit(cache=True)
def setup(r2, r3, phi, t, par, Jt):
    """par: w2 w3 a2 a3 U k2 k3 pi00 pi10 pi01 pi11 G d23 p2x p2y; Jt[e2, e3, i2, i3]; False if w2 <= 0 or w3 <= 0"""
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    if w2 <= 0.0 or w3 <= 0.0:
        return False
    p2x = r2 * math.cos(phi)
    p2y = r2 * math.sin(phi)
    d23 = math.sqrt((p2x - r3) ** 2 + p2y ** 2)
    cx = np.empty(3)
    cy = np.empty(3)
    rr = np.empty(3)
    cx[0] = p2x; cy[0] = p2y; rr[0] = w2
    cx[1] = r3; cy[1] = 0.0; rr[1] = w3
    cx[2] = 0.0; cy[2] = 0.0; rr[2] = r3
    b2o = lens(r2, r3, w2)            # |B2 n O|
    b3o = lens(r3, r3, w3)            # |B3 n O|
    b23 = lens(d23, w2, w3)           # |B2 n B3|
    b23o = inter_area(cx, cy, rr, 3)  # |B2 n B3 n O|
    U = max(b23 - b23o, 0.0)
    a2 = max(PI * w2 * w2 - b2o - U, 0.0)
    a3 = max(PI * w3 * w3 - b3o - U, 0.0)
    rr[2] = r2
    d1 = PI * r2 * r2
    q2 = lens(r2, r2, w2)             # |B(o, r2) n B2|
    q3 = lens(r3, r2, w3)             # |B(o, r2) n B3|
    q23 = inter_area(cx, cy, rr, 3)   # |B(o, r2) n B2 n B3|
    pi11 = max(q23, 0.0) / d1
    pi10 = max(q2 - q23, 0.0) / d1
    pi01 = max(q3 - q23, 0.0) / d1
    pi00 = max(1.0 - pi10 - pi01 - pi11, 0.0)
    k2 = (1 if r2 <= w2 else 0) + (1 if d23 <= w2 else 0)
    k3 = (1 if r3 <= w3 else 0) + (1 if d23 <= w3 else 0)
    for e2 in range(2):
        for e3 in range(2):
            for i2 in range(2):
                for i3 in range(2):
                    Jt[e2, e3, i2, i3] = Jfun(3 - k2 - e2 - i2, 3 - k3 - e3 - i3, a2, a3, U)
    G = pi00 * Jt[0, 0, 0, 0] + pi10 * Jt[0, 0, 1, 0] + pi01 * Jt[0, 0, 0, 1] + pi11 * Jt[0, 0, 1, 1]
    par[0] = w2; par[1] = w3; par[2] = a2; par[3] = a3; par[4] = U; par[5] = k2; par[6] = k3
    par[7] = pi00; par[8] = pi10; par[9] = pi01; par[10] = pi11; par[11] = G; par[12] = d23
    par[13] = p2x; par[14] = p2y
    return True


@njit(cache=True)
def add_edge(edges, ne, v, lo, hi):
    if v > lo and v < hi:
        edges[ne] = v
        return ne + 1
    return ne


@njit(cache=True)
def sort_inplace(a, n):
    for i in range(1, n):
        v = a[i]
        j = i - 1
        while j >= 0 and a[j] > v:
            a[j + 1] = a[j]
            j -= 1
        a[j + 1] = v


@njit(cache=True)
def far_angular(rho, r2, r3, phi, t, w2, w3, EJ, J00, mode_pos, r1, th1, Jpos, cen, alp, ends, Qk, dQk):
    """angular integral over the circle |x| = rho of the far integrand (exact arcs); scratch arrays cen, alp (7),
    ends (14), Qk, dQk (5)"""
    g = (rho - C - t) / KAPPA - r3
    if g <= 0.0:
        Aa = 0.0
        fc = 0.0
        oin = 0
    else:
        Aa = max(PI * g * g - lens(rho, g, r3), 0.0)
        fc = lens(rho, g, r2) / (PI * r2 * r2)
        oin = 1 if rho <= g else 0
    eA = math.exp(-Aa)
    p0 = eA
    p1 = Aa * eA
    p2 = 0.5 * Aa * Aa * eA
    Qk[0] = p0 + p1 + p2; Qk[1] = p0 + p1; Qk[2] = p0; Qk[3] = 0.0; Qk[4] = 0.0
    dQk[0] = p2; dQk[1] = p1; dQk[2] = p0; dQk[3] = 0.0; dQk[4] = 0.0
    cen[0] = phi; cen[1] = phi; cen[2] = phi; cen[3] = 0.0; cen[4] = 0.0; cen[5] = 0.0; cen[6] = th1
    nar = 7 if mode_pos == 1 else 6
    alp[0] = half_angle(rho, r2, g)                     # G2: p2 in X
    alp[1] = half_angle(rho, r2, w2)                    # B2: x in B2
    alp[2] = half_angle(rho, r2, (rho - r2) / KAPPA)    # R2
    alp[3] = half_angle(rho, r3, g)                     # G3
    alp[4] = half_angle(rho, r3, w3)                    # B3
    alp[5] = half_angle(rho, r3, (rho - r3) / KAPPA)    # R3
    if mode_pos == 1:
        alp[6] = half_angle(rho, r1, g)                 # G1: p1 in X
    n = sorted_ends(cen, alp, nar, ends)
    ang = 0.0
    npc = n if n > 0 else 1
    for k in range(npc):
        if n == 0:
            th0 = 0.0
            ln = TWO_PI
        else:
            th0 = ends[k]
            th1e = ends[k + 1] if k + 1 < n else ends[0] + TWO_PI
            ln = th1e - th0
            if ln <= 0.0:
                continue
        thm = th0 + 0.5 * ln
        if in_arc(thm, phi, alp[2]) == 1 or in_arc(thm, 0.0, alp[5]) == 1:
            continue
        e2 = in_arc(thm, phi, alp[1])
        e3 = in_arc(thm, 0.0, alp[4])
        k0 = oin + in_arc(thm, phi, alp[0]) + in_arc(thm, 0.0, alp[3])
        if mode_pos == 0:
            hval = Qk[k0] * EJ[e2, e3] - dQk[k0] * fc * J00[e2, e3]
        else:
            k0 += in_arc(thm, th1, alp[6])
            hval = Qk[k0] * Jpos[e2, e3]
        ang += ln * hval
    return ang


@njit(cache=True)
def far_integral(r2, r3, phi, t, w2, w3, EJ, J00, nsub, mode_pos, r1, th1, Jpos):
    """mode_pos = 0: far term of Lemma 6 (EJ[e2,e3] = Ebar J(e), J00[e2,e3] = J(e, 00));
    mode_pos = 1: p1 at (r1, th1), integrand Q(k_x, A_x) Jpos[e2, e3] (Harris with R2 u R3 removed)."""
    nb = U_EDGES.shape[0]
    edges = np.empty(nb * nsub + 16)
    ne = 0
    for k in range(nb - 1):
        h = (U_EDGES[k + 1] - U_EDGES[k]) / nsub
        for j in range(nsub):
            edges[ne] = U_EDGES[k] + j * h
            ne += 1
    umax = U_EDGES[nb - 1]
    edges[ne] = umax
    ne += 1
    a = (C + t) / KAPPA
    ik = 1.0 / KAPPA - 1.0
    ne = add_edge(edges, ne, (KAPPA * r3 + C + t) / (1.0 - KAPPA) - r3, 0.0, umax)     # o enters X
    ne = add_edge(edges, ne, r2 + w2 - r3, 0.0, umax)                                     # B2 arc ends
    ne = add_edge(edges, ne, w3, 0.0, umax)                                               # B3 arc ends (r3 + w3)
    ne = add_edge(edges, ne, w2 - r2 - r3, 0.0, umax)                                     # B2 arc full until
    ne = add_edge(edges, ne, w3 - 2.0 * r3, 0.0, umax)
    ne = add_edge(edges, ne, (r2 + r3 + a) / ik - r3, 0.0, umax)                          # G2 full, B(o,r2) in X
    ne = add_edge(edges, ne, (2.0 * r3 + a) / ik - r3, 0.0, umax)                         # G3 full, O in X
    ne = add_edge(edges, ne, r2 * (1.0 + KAPPA) / (1.0 - KAPPA) - r3, 0.0, umax)          # R2 full
    ne = add_edge(edges, ne, r3 * (1.0 + KAPPA) / (1.0 - KAPPA) - r3, 0.0, umax)          # R3 full
    if mode_pos == 1:
        ne = add_edge(edges, ne, (r1 + r3 + a) / ik - r3, 0.0, umax)                      # G1 full
    sort_inplace(edges, ne)
    cen = np.empty(7)
    alp = np.empty(7)
    ends = np.empty(14)
    Qk = np.zeros(5)
    dQk = np.zeros(5)
    tot = 0.0
    for p in range(ne - 1):
        u0 = edges[p]
        u1 = edges[p + 1]
        if u1 <= u0:
            continue
        rho0 = r3 + u0
        g0 = (rho0 - C - t) / KAPPA - r3
        if PI * g0 * g0 - lens(rho0, g0, r3) > ACUT:
            break
        for q in range(GLX.shape[0]):
            rho = r3 + u0 + (u1 - u0) * GLX[q]
            ang = far_angular(rho, r2, r3, phi, t, w2, w3, EJ, J00, mode_pos, r1, th1, Jpos, cen, alp, ends, Qk, dQk)
            tot += (u1 - u0) * GLW[q] * rho * ang
    return tot


@njit(cache=True)
def bonus_integrals(r2, r3, phi, t, w2, w3, Jt, nsub, out):
    """out[0] = Bk = E_p1[P(E1|F) J(00, i)], out[1] = B1 = E_p1[e1 J(00, i)], out[2..5] = pattern fractions pi_i by
    the same radial quadrature (check of the exact areas)"""
    out[0] = 0.0; out[1] = 0.0; out[2] = 0.0; out[3] = 0.0; out[4] = 0.0; out[5] = 0.0
    a = (C + t) / KAPPA
    r1min = KAPPA * r3 + C + t          # w1 > 0 iff r1 > r1min
    lo = r1min if r1min > 0.0 else 0.0
    nbase = 12 * nsub
    edges = np.empty(nbase + 16)
    ne = 0
    # pattern fractions need the whole disc (0, r2); the bonus needs (lo, r2)
    for j in range(nbase + 1):
        edges[ne] = r2 * j / nbase
        ne += 1
    ne = add_edge(edges, ne, lo, 0.0, r2)
    ne = add_edge(edges, ne, (KAPPA * r3 + C + t) / (1.0 - KAPPA), 0.0, r2)   # o in B(p1, w1)
    ne = add_edge(edges, ne, (2.0 * r3 + a) / (1.0 + 1.0 / KAPPA), 0.0, r2)   # p3 reachable, B(p1,w1) leaves O
    ne = add_edge(edges, ne, (r2 + r3 + a) / (1.0 + 1.0 / KAPPA), 0.0, r2)    # p2 reachable
    ne = add_edge(edges, ne, (2.0 * r3 + a) / (1.0 / KAPPA - 1.0), 0.0, r2)
    ne = add_edge(edges, ne, (r2 + r3 + a) / (1.0 / KAPPA - 1.0), 0.0, r2)
    ne = add_edge(edges, ne, r2 - w2, 0.0, r2)
    ne = add_edge(edges, ne, w2 - r2, 0.0, r2)
    ne = add_edge(edges, ne, r3 - w3, 0.0, r2)
    ne = add_edge(edges, ne, w3 - r3, 0.0, r2)
    sort_inplace(edges, ne)
    cen = np.empty(4)
    alp = np.empty(4)
    ends = np.empty(8)
    cen[0] = phi; cen[1] = phi; cen[2] = 0.0; cen[3] = 0.0
    d1 = PI * r2 * r2
    for p in range(ne - 1):
        x0 = edges[p]
        x1 = edges[p + 1]
        if x1 <= x0:
            continue
        for q in range(GLX.shape[0]):
            r1 = x0 + (x1 - x0) * GLX[q]
            wq = (x1 - x0) * GLW[q] * r1 / d1
            w1 = (r1 - C - t) / KAPPA - r3
            alp[0] = half_angle(r1, r2, w2)   # p1 in B2
            alp[2] = half_angle(r1, r3, w3)   # p1 in B3
            if w1 > 0.0:
                A1 = max(PI * w1 * w1 - lens(r1, w1, r3), 0.0)
                o1 = 1 if r1 <= w1 else 0
                alp[1] = half_angle(r1, r2, w1)   # p2 in B(p1, w1)
                alp[3] = half_angle(r1, r3, w1)   # p3 in B(p1, w1)
            else:
                A1 = 0.0
                o1 = 0
                alp[1] = EMPTY
                alp[3] = EMPTY
            n = sorted_ends(cen, alp, 4, ends)
            npc = n if n > 0 else 1
            for k in range(npc):
                if n == 0:
                    th0 = 0.0
                    ln = TWO_PI
                else:
                    th0 = ends[k]
                    th1e = ends[k + 1] if k + 1 < n else ends[0] + TWO_PI
                    ln = th1e - th0
                    if ln <= 0.0:
                        continue
                thm = th0 + 0.5 * ln
                i2 = in_arc(thm, phi, alp[0])
                i3 = in_arc(thm, 0.0, alp[2])
                out[2 + 2 * i2 + i3] += wq * ln
                if w1 > 0.0:
                    k1 = o1 + in_arc(thm, phi, alp[1]) + in_arc(thm, 0.0, alp[3])
                    j00 = Jt[0, 0, i2, i3]
                    out[0] += wq * ln * pge(3 - k1, A1) * j00
                    out[1] += wq * ln * pge(3 - o1, A1) * j00


@njit(cache=True)
def eval_config(r2, r3, phi, t, nsub_far, nsub_b, res):
    """res: G F Bk B1 pi00q pi10q pi01q pi11q (q = by radial quadrature); returns False when w2 <= 0 or w3 <= 0"""
    par = np.empty(15)
    Jt = np.empty((2, 2, 2, 2))
    for k in range(8):
        res[k] = 0.0
    if not setup(r2, r3, phi, t, par, Jt):
        return False
    w2 = par[0]; w3 = par[1]
    pis = par[7:11]
    EJ = np.empty((2, 2))
    J00 = np.empty((2, 2))
    for e2 in range(2):
        for e3 in range(2):
            EJ[e2, e3] = (pis[0] * Jt[e2, e3, 0, 0] + pis[1] * Jt[e2, e3, 1, 0] + pis[2] * Jt[e2, e3, 0, 1]
                          + pis[3] * Jt[e2, e3, 1, 1])
            J00[e2, e3] = Jt[e2, e3, 0, 0]
    res[0] = par[11]
    res[1] = far_integral(r2, r3, phi, t, w2, w3, EJ, J00, nsub_far, 0, 0.0, 0.0, J00)
    out = np.empty(6)
    bonus_integrals(r2, r3, phi, t, w2, w3, Jt, nsub_b, out)
    res[2] = out[0]
    res[3] = out[1]
    res[4] = out[2]; res[5] = out[4]; res[6] = out[3]; res[7] = out[5]   # pi00, pi10, pi01, pi11
    return True


@njit(cache=True)
def eval_pos(r1, th1, r2, r3, phi, t, nsub_far, res):
    """p1 at (r1, th1): res = Gp, Fp, Bp (see module docstring)"""
    par = np.empty(15)
    Jt = np.empty((2, 2, 2, 2))
    res[0] = 0.0; res[1] = 0.0; res[2] = 0.0
    if not setup(r2, r3, phi, t, par, Jt):
        return False
    w2 = par[0]; w3 = par[1]
    p1x = r1 * math.cos(th1)
    p1y = r1 * math.sin(th1)
    p2x = par[13]; p2y = par[14]
    i2 = 1 if (p1x - p2x) ** 2 + (p1y - p2y) ** 2 <= w2 * w2 else 0
    i3 = 1 if (p1x - r3) ** 2 + p1y ** 2 <= w3 * w3 else 0
    Jpos = np.empty((2, 2))
    for e2 in range(2):
        for e3 in range(2):
            Jpos[e2, e3] = Jt[e2, e3, i2, i3]
    res[0] = Jt[0, 0, i2, i3]
    res[1] = far_integral(r2, r3, phi, t, w2, w3, Jpos, Jpos, nsub_far, 1, r1, th1, Jpos)
    w1 = (r1 - C - t) / KAPPA - r3
    if w1 > 0.0:
        A1 = max(PI * w1 * w1 - lens(r1, w1, r3), 0.0)
        k1 = (1 if r1 <= w1 else 0) + (1 if (p1x - p2x) ** 2 + (p1y - p2y) ** 2 <= w1 * w1 else 0) \
            + (1 if (p1x - r3) ** 2 + p1y ** 2 <= w1 * w1 else 0)
        res[2] = pge(3 - k1, A1) * res[0]
    return True


@njit(parallel=True, cache=True)
def eval_many(R2, R3, PHI, T, nsub_far, nsub_b, out):
    """out[n, 0:8] = eval_config results for each row"""
    n = R2.shape[0]
    for k in prange(n):
        res = np.empty(8)
        eval_config(R2[k], R3[k], PHI[k], T[k], nsub_far, nsub_b, res)
        for j in range(8):
            out[k, j] = res[j]


@njit(parallel=True, cache=True)
def eval_many_pos(R1, TH1, R2, R3, PHI, T, nsub_far, out):
    n = R2.shape[0]
    for k in prange(n):
        res = np.empty(3)
        eval_pos(R1[k], TH1[k], R2[k], R3[k], PHI[k], T[k], nsub_far, res)
        for j in range(3):
            out[k, j] = res[j]


@njit(parallel=True, cache=True)
def eval_levels(R2, R3, PHI, TL, nsub_far, nsub_b, out):
    """out[k, j, 0:4] = G, F, Bk, B1 of configuration k at level TL[j] (levels where w2 <= 0 or w3 <= 0 stay 0)"""
    n = R2.shape[0]
    nl = TL.shape[0]
    for k in prange(n):
        res = np.empty(8)
        for j in range(nl):
            ok = eval_config(R2[k], R3[k], PHI[k], TL[j], nsub_far, nsub_b, res)
            for m in range(4):
                out[k, j, m] = res[m] if ok else 0.0


@njit(parallel=True, cache=True)
def main_levels(R2, R3, PHI, TL, out):
    """out[k, j] = G of configuration k at level TL[j] (0 where w2 <= 0 or w3 <= 0)"""
    n = R2.shape[0]
    nl = TL.shape[0]
    for k in prange(n):
        par = np.empty(15)
        Jt = np.empty((2, 2, 2, 2))
        for j in range(nl):
            if setup(R2[k], R3[k], PHI[k], TL[j], par, Jt):
                out[k, j] = par[11]
            else:
                out[k, j] = 0.0


@njit(cache=True)
def eval_T00(r2, r3, phi, t):
    """T00 = int_{|x| > r3, x not in R2 u R3} Q(k0_x, A_x) dx (the class-00 table of Lemma 6)"""
    par = np.empty(15)
    Jt = np.empty((2, 2, 2, 2))
    if not setup(r2, r3, phi, t, par, Jt):
        return 0.0
    ones = np.ones((2, 2))
    zeros = np.zeros((2, 2))
    return far_integral(r2, r3, phi, t, par[0], par[1], ones, zeros, 1, 0, 0.0, 0.0, zeros)


@njit(parallel=True, cache=True)
def T00_many(R2, R3, PHI, T, out):
    for k in prange(R2.shape[0]):
        out[k] = eval_T00(R2[k], R3[k], PHI[k], T[k])
