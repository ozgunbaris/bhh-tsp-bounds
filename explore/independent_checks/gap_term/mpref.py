"""mpmath reference values for Lemma lem:Gform and the first sum of (Nbar) (same formulas as test_core.py)."""
import itertools
import math
from fractions import Fraction as F

import mpmath as mp

import run_gap as rg


def lens_mp(s, t, d):
    s, t, d = mp.mpf(s), mp.mpf(t), mp.mpf(d)
    if s == 0 or t == 0 or d >= s + t:
        return mp.mpf(0)
    if d <= abs(s - t):
        return mp.pi * min(s, t) ** 2
    A = (d * d + s * s - t * t) / (2 * d * s)
    B = (d * d + t * t - s * s) / (2 * d * t)
    Fh = (s + t - d) * (d + s - t) * (d - s + t) * (d + s + t)
    return s * s * mp.acos(A) + t * t * mp.acos(B) - mp.sqrt(Fh) / 2


def poly_mp(x, y, x4, M, K4):
    S = mp.mpf(0)
    fac = [mp.mpf(1), mp.mpf(1), mp.mpf(2)]
    R = range(3)
    for p1 in R:
        for q1 in R:
            n1 = p1 + q1
            if n1 > M[0]:
                continue
            t1 = x[0] ** p1 / fac[p1] * y[0] ** q1 / fac[q1]
            for p2 in R:
                for q2 in R:
                    n2 = n1 + p2 + q2
                    if n2 > M[1]:
                        continue
                    t2 = t1 * x[1] ** p2 / fac[p2] * y[1] ** q2 / fac[q2]
                    for p3 in R:
                        for q3 in R:
                            n3 = n2 + p3 + q3
                            if n3 > M[2]:
                                continue
                            t3 = t2 * x[2] ** p3 / fac[p3] * y[2] ** q3 / fac[q3]
                            for p4 in R:
                                if p1 + p2 + p3 + p4 > K4:
                                    continue
                                S += t3 * x4 ** p4 / fac[p4]
    return S


def G_mp(r1, r2, r3, tau, rho):
    rs = sorted([(mp.mpf(r1), 0), (mp.mpf(r2), 1), (mp.mpf(r3), 2)], key=lambda z: z[0])
    tau = mp.mpf(tau)
    rho = mp.mpf(rho)
    Lam = [mp.mpf(0)]
    Om = [mp.mpf(0)]
    for r, _ in rs:
        lv = lens_mp(r, tau, rho)
        Lam.append(lv)
        Om.append(mp.pi * r * r - lv)
    x = [Lam[i] - Lam[i - 1] for i in (1, 2, 3)]
    y = [Om[i] - Om[i - 1] for i in (1, 2, 3)]
    x4 = mp.pi * tau * tau - Lam[3]
    U = sum(x) + sum(y) + x4
    K = [rs[i][1] - (1 if rho <= rs[i][0] else 0) for i in range(3)]
    K4 = 2 - (1 if rho <= tau else 0)
    M = (min(K), min(K[1:]), K[2])
    if M[0] < 0:
        return mp.mpf(0)
    return mp.exp(-U) * poly_mp(x, y, x4, M, K4)


def Po_mp(r1, r2, r3):
    rs = sorted([(mp.mpf(r1), 0), (mp.mpf(r2), 1), (mp.mpf(r3), 2)], key=lambda z: z[0])
    y = [mp.pi * (rs[0][0] ** 2)] + [mp.pi * (rs[i][0] ** 2 - rs[i - 1][0] ** 2) for i in (1, 2)]
    K = [rs[i][1] for i in range(3)]
    M = (min(K), min(K[1:]), K[2])
    return mp.exp(-mp.pi * rs[2][0] ** 2) * poly_mp([0, 0, 0], y, 0, M, 2)


def cell_P_mp(cell):
    ia, ib, js = (int(v) for v in cell)
    tot = mp.mpf(0)
    for e1, e2, e3 in itertools.product((0, 1), repeat=3):
        tot += (-1) ** (e1 + e2 + e3) * Po_mp((ia + e1) / 16, (ib + e2) / 16, (js + e3) / 16)
    return tot


def nbar_first_sum_mp(cell, xi, hexp, rb):
    ia, ib, js = (int(v) for v in cell)
    h = F(1, 2 ** hexp)
    m = 2 ** (hexp - 4)
    a, a1 = F(ia, 16), F(ia + 1, 16)
    b, b1 = F(ib, 16), F(ib + 1, 16)
    s = F(js, 16)
    tot = mp.mpf(0)
    for L in range(int(a / h), int(F(rb) / h)):
        l = L * h
        rho = l + F(1, 2 ** 20)
        wgt = mp.pi * ((l + h) ** 2 - l ** 2)
        inner = mp.mpf(0)
        for k in range(1, m + 1):
            sk0 = s + (k - 1) * h
            sk1 = s + k * h
            X = (l - rg.CF - xi) / rg.KF - F(1, 2 ** 20) - sk1
            tau = F(math.floor(X * 2 ** 30), 2 ** 30)
            if tau < 0:
                tau = F(0)
            for e1, e2, e3 in itertools.product((0, 1), repeat=3):
                inner += (-1) ** (e1 + e2 + e3) * G_mp(float((a, a1)[e1]), float((b, b1)[e2]),
                                                       float((sk0, sk1)[e3]), float(tau), float(rho))
        tot += wgt * inner
    return tot
