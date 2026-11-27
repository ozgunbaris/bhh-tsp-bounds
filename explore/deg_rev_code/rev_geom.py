"""
Reviewer's own geometry and cell summand (independent of verified_deg.py and of the author's tests).

Areas: the area of an INTERSECTION of disks from its boundary arcs (Green's formula on a convex set); the union and
the atoms alpha_T follow by inclusion and exclusion over intersections.  The verified code uses the power-diagram
formula for unions, and the author's test uses boundary arcs of unions; this file uses neither.

Backends: MP (mpmath, 40 digits) and FL (Python floats).
"""
import math
import itertools
import mpmath as mp

mp.mp.dps = 40


class MP:
    name = 'mp'
    pi = mp.pi
    @staticmethod
    def num(x): return mp.mpf(x)
    sqrt = staticmethod(mp.sqrt)
    acos = staticmethod(mp.acos)
    atan2 = staticmethod(mp.atan2)
    sin = staticmethod(mp.sin)
    cos = staticmethod(mp.cos)
    @staticmethod
    def gamma_upper(s, z): return mp.gammainc(s, z)
    @staticmethod
    def gamma(s): return mp.gamma(s)


class FL:
    name = 'float'
    pi = math.pi
    @staticmethod
    def num(x): return float(x)
    sqrt = staticmethod(math.sqrt)
    acos = staticmethod(math.acos)
    atan2 = staticmethod(math.atan2)
    sin = staticmethod(math.sin)
    cos = staticmethod(math.cos)
    @staticmethod
    def gamma_upper(s, z):
        from scipy.special import gammaincc, gamma
        return float(gammaincc(s, z) * gamma(s))
    @staticmethod
    def gamma(s): return math.gamma(s)


def inter_area(discs, F):
    """Area of the intersection of the closed disks (x, y, r), r > 0."""
    ds = []
    for d in discs:
        if not any(d[0] == e[0] and d[1] == e[1] and d[2] == e[2] for e in ds):
            ds.append(d)
    n = len(ds)
    if n == 1:
        return F.pi * ds[0][2] ** 2
    two_pi = 2 * F.pi
    area = F.num(0)
    for i in range(n):
        xi, yi, ri = ds[i]
        comp = []           # complements of the arcs of circle i inside the other disks
        empty = False
        for k in range(n):
            if k == i:
                continue
            xk, yk, rk = ds[k]
            d = F.sqrt((xi - xk) ** 2 + (yi - yk) ** 2)
            if d >= ri + rk:
                return F.num(0)                      # two disks do not overlap
            if d + ri <= rk:
                continue                             # B_i inside B_k: whole circle allowed
            if d + rk <= ri:
                empty = True                         # B_k inside B_i: circle i outside B_k
                break
            co = (d * d + ri * ri - rk * rk) / (2 * d * ri)
            a = F.acos(max(-1, min(1, co)))
            ph = F.atan2(yk - yi, xk - xi)
            s = (ph + a) % two_pi                    # the complement arc runs from ph + a over 2 pi - 2 a
            e = s + (two_pi - 2 * a)
            if e > two_pi:
                comp.append((s, two_pi)); comp.append((F.num(0), e - two_pi))
            else:
                comp.append((s, e))
        if empty:
            continue
        comp.sort()
        cur = F.num(0)
        gaps = []
        for s, e in comp:
            if s > cur:
                gaps.append((cur, s))
            if e > cur:
                cur = e
        if cur < two_pi:
            gaps.append((cur, two_pi))
        for t1, t2 in gaps:
            area += (ri * ri * (t2 - t1) + xi * ri * (F.sin(t2) - F.sin(t1)) - yi * ri * (F.cos(t2) - F.cos(t1))) / 2
    return area


def union_area(discs, F):
    """Area of the union, by inclusion and exclusion over intersections."""
    n = len(discs)
    tot = F.num(0)
    for m in range(1, n + 1):
        for S in itertools.combinations(range(n), m):
            a = inter_area([discs[i] for i in S], F)
            tot += a if m % 2 == 1 else -a
    return tot


def atoms(B0, D3, F):
    """
    D3: list of three entries, a disk (x, y, r) or None (empty set).  A_j = D3[j] minus B0.
    Returns (alpha, U): alpha in the order (1, 2, 3, 12, 13, 23, 123) and U = area of B0 union A_1 union A_2 union A_3.
    I(S) = area of the intersection of the A_j, j in S = |cap B_j| - |cap B_j cap B0|.
    """
    I = {}
    for m in range(1, 4):
        for S in itertools.combinations(range(3), m):
            if any(D3[j] is None for j in S):
                I[S] = F.num(0)
            else:
                ds = [D3[j] for j in S]
                I[S] = inter_area(ds, F) - inter_area(ds + [B0], F)
    a123 = I[(0, 1, 2)]
    a12 = I[(0, 1)] - a123
    a13 = I[(0, 2)] - a123
    a23 = I[(1, 2)] - a123
    a1 = I[(0,)] - I[(0, 1)] - I[(0, 2)] + a123
    a2 = I[(1,)] - I[(0, 1)] - I[(1, 2)] + a123
    a3 = I[(2,)] - I[(0, 2)] - I[(1, 2)] + a123
    U = F.pi + I[(0,)] + I[(1,)] + I[(2,)] - I[(0, 1)] - I[(0, 2)] - I[(1, 2)] + a123
    return [a1, a2, a3, a12, a13, a23, a123], U


_MS = None


def count_families():
    global _MS
    if _MS is None:
        _MS = [ms for ms in itertools.product(range(3), repeat=7)]
    return _MS


def count_sum(alpha, k, g, F):
    """sum over m_T >= 0 with sum_{T contains j} m_T <= k_j of prod alpha_T^m_T / m_T! * g[|m|]; order (1,2,3,12,13,23,123)."""
    if min(k) < 0:
        return F.num(0)
    tot = F.num(0)
    for (m1, m2, m3, m12, m13, m23, m123) in count_families():
        if m1 + m12 + m13 + m123 > k[0] or m2 + m12 + m23 + m123 > k[1] or m3 + m13 + m23 + m123 > k[2]:
            continue
        p = F.num(1)
        for a, m in zip(alpha, (m1, m2, m3, m12, m13, m23, m123)):
            if m == 1:
                p = p * a
            elif m == 2:
                p = p * a * a / 2
        tot += p * g[m1 + m2 + m3 + m12 + m13 + m23 + m123]
    return tot


def cell_params(kappa, a1, a2, h, eta1, tbar, F):
    """Items (i) to (v) of Proposition "cells" of the draft.  Returns dict with r, rbar, k, kbar, usable."""
    kap = F.num(kappa)
    delta = F.num(h) * F.sqrt(F.num(2)) / 2
    dl = [delta, delta, F.num(0)]
    a = [(F.num(a1[0]), F.num(a1[1])), (F.num(a2[0]), F.num(a2[1])), (F.num(1), F.num(0))]
    nrm = [F.sqrt(p[0] ** 2 + p[1] ** 2) for p in a]
    nrm[2] = F.num(1)
    dist = [[F.sqrt((a[i][0] - a[j][0]) ** 2 + (a[i][1] - a[j][1]) ** 2) for j in range(3)] for i in range(3)]
    rho_up = [nrm[j] + dl[j] for j in range(3)]
    rho_lo = [max(nrm[j] - dl[j], F.num(0)) for j in range(3)]
    lam_lo = [[max(dist[i][j] - dl[i] - dl[j], F.num(0)) for j in range(3)] for i in range(3)]
    lam_up = [[dist[i][j] + dl[i] + dl[j] for j in range(3)] for i in range(3)]
    beta = []
    for j in range(3):
        bs = []
        for i in range(3):
            if i == j:
                continue
            b = lam_lo[i][j] - rho_up[i]
            if i < 2:
                hyp = (nrm[i] > 0) and (dist[i][j] > 0) and (dl[i] < nrm[i]) and (dl[i] + dl[j] < dist[i][j])
                if hyp:
                    eij = ((a[i][0] - a[j][0]) / dist[i][j], (a[i][1] - a[j][1]) / dist[i][j])
                    ei = (a[i][0] / nrm[i], a[i][1] / nrm[i])
                    G = F.sqrt((eij[0] - ei[0]) ** 2 + (eij[1] - ei[1]) ** 2) + F.sqrt(F.num(2)) * ((dl[i] + dl[j]) / dist[i][j] + dl[i] / nrm[i])
                    b2 = dist[i][j] - nrm[i] - dl[j] - dl[i] * min(G, F.num(2))
                    b = max(b, b2)
            bs.append(b)
        beta.append(min(bs))
    r = []; rbar = []; k = []; kbar = []
    for j in range(3):
        s = 2 * F.num(eta1) + rho_up[j] / kap - 1 + F.num(tbar)
        r.append(s + dl[j] if s > 0 else None)
        rbar.append(1 + beta[j] / kap - 2 * F.num(eta1) - dl[j])
    for j in range(3):
        three_lo = [rho_lo[j]] + [lam_lo[i][j] for i in range(3) if i != j]
        three_up = [rho_up[j]] + [lam_up[i][j] for i in range(3) if i != j]
        k.append(2 - sum(1 for v in three_lo if v <= r[j]) if r[j] is not None else 2)
        kbar.append(2 - sum(1 for v in three_up if v <= rbar[j]))
    usable = all(rbar[j] > 0 and (r[j] is None or rbar[j] >= r[j]) and k[j] >= 0 and kbar[j] <= k[j] for j in range(3))
    return dict(a=a, r=r, rbar=rbar, k=k, kbar=kbar, usable=usable, delta=delta)


def signed_sum(a, r, rbar, k, kbar, gfun, F):
    """sum_eps (-1)^|eps| sum_m prod alpha^m/m! g_|m|(U_eps); gfun(U) returns the list g[0..6]."""
    B0 = (F.num(0), F.num(0), F.num(1))
    total = F.num(0)
    for eps in itertools.product((0, 1), repeat=3):
        kk = [kbar[j] if eps[j] else k[j] for j in range(3)]
        if min(kk) < 0:
            continue
        D3 = []
        for j in range(3):
            rr = rbar[j] if eps[j] else r[j]
            D3.append(None if (rr is None or rr <= 0) else (a[j][0], a[j][1], rr))
        alpha, U = atoms(B0, D3, F)
        alpha = [x if x > 0 else F.num(0) for x in alpha]
        g = gfun(U)
        t = count_sum(alpha, kk, g, F)
        total += -t if sum(eps) % 2 else t
    return total


def psi(kappa, a1, a2, h, eta1, tbar, Dlow, Dhigh, F=MP):
    """
    The cell summand Psi of Proposition "cells": squares of side h with centres a1, a2, upper level edge eta1,
    shift tbar, size bin [Dlow, Dhigh] (Dlow = 0 and Dhigh = None: all sizes).  Returns (value, params).
    """
    P = cell_params(kappa, a1, a2, h, eta1, tbar, F)
    if not P['usable']:
        return F.num(0), P

    def gfun(U):
        out = []
        for n in range(7):
            s = F.num(n) + F.num(7) / 2
            v = F.gamma(s) if Dlow == 0 else F.gamma_upper(s, U * F.num(Dlow) ** 2)
            if Dhigh is not None:
                v = v - F.gamma_upper(s, U * F.num(Dhigh) ** 2)
            out.append(v * U ** (-s))
        return out

    v = signed_sum(P['a'], P['r'], P['rbar'], P['k'], P['kbar'], gfun, F)
    return (v if v > 0 else F.num(0)), P
