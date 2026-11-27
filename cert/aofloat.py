"""Floating-point (round to nearest) evaluation of the cell bounds of method (b); the same cells, thresholds and
corner recursion as aoverified.py, without directed rounding and with library acos/exp.  Used to choose cells
and grids and as a reference for aoverified.py.  Not a certificate.

Cells C = {a0 <= r1 < a1, b0 <= r2 < b1, s0 < D_o <= s1}; r1 <= r2 <= r3 = D_o are the distances from o to its
three nearest points.  With N(rho) = number of points of the process plus the inserted partner x in B(o, rho):
    r1 >= a <=> N(a) <= 0,   r2 >= b <=> N(b) <= 1,   D_o > s <=> N(s) <= 2   (up to null sets),
so the probability of a (sub)cell is an alternating sum of 8 corner probabilities
    phi(a, b, s) = P(N(a) <= 0, N(b) <= 1, N(s) <= 2 [, D_x > v]).
"""
import math
import numpy as np
from numba import njit, prange

PI = math.pi
S12 = 2.0 ** -12
S30 = 2.0 ** -30
SH = 262144
EPS30 = 1024
INFK = 1 << 40


@njit(cache=True)
def lens_f(d, r, v):
    """area of B(o, r) n B(x, v), |ox| = d"""
    if r <= 0.0 or v <= 0.0:
        return 0.0
    if d >= r + v:
        return 0.0
    if d <= abs(r - v):
        m = min(r, v)
        return PI * m * m
    c1 = (d * d + r * r - v * v) / (2.0 * d * r)
    c2 = (d * d + v * v - r * r) / (2.0 * d * v)
    c1 = min(1.0, max(-1.0, c1))
    c2 = min(1.0, max(-1.0, c2))
    q = (-d + r + v) * (d + r - v) * (d - r + v) * (d + r + v)
    q = max(q, 0.0)
    return r * r * math.acos(c1) + v * v * math.acos(c2) - 0.5 * math.sqrt(q)


@njit(cache=True)
def poly_f(key1, k1, q1, L1, x1, key2, k2, q2, L2, x2, key3, k3, q3, L3, x3, nmax, gam, with_x, wb):
    """polynomial factor of P(N(r_i) <= k_i [, #background in B(x,v) <= nmax]); see aoverified.poly_corner"""
    if key1 >= INFK or key2 >= INFK or key3 >= INFK:
        return 0.0
    c1 = (key1, k1, q1, L1, x1)
    c2 = (key2, k2, q2, L2, x2)
    c3 = (key3, k3, q3, L3, x3)
    if c2[0] < c1[0]:
        c1, c2 = c2, c1
    if c3[0] < c2[0]:
        c2, c3 = c3, c2
        if c2[0] < c1[0]:
            c1, c2 = c2, c1
    for c in range(3):
        for cv in range(3):
            wb[0, c, cv] = 0.0
    wb[0, 0, 0] = 1.0
    cur = 0
    pq = 0.0; pL = 0.0; pkey = 0
    for step in range(3):
        cc = c1 if step == 0 else (c2 if step == 1 else c3)
        key = cc[0]
        if key <= 0:
            continue
        cap = cc[1] - cc[4]
        if cap < 0:
            return 0.0
        if key == pkey:
            for c in range(cap + 1, 3):
                for cv in range(3):
                    wb[cur, c, cv] = 0.0
            continue
        A = PI * (cc[2] - pq)
        al = 0.0
        if with_x:
            al = cc[3] - pL
            if al < 0.0:
                al = 0.0
            if al > A:
                al = A
        be = A - al
        if be < 0.0:
            be = 0.0
        nx = 1 - cur
        for c in range(3):
            for cv in range(3):
                wb[nx, c, cv] = 0.0
        for c in range(cap + 1):
            for cv in range(nmax + 1):
                p = wb[cur, c, cv]
                if p == 0.0:
                    continue
                fu = 1.0
                for u in range(cap - c + 1):
                    if u > 0:
                        fu *= al / u
                    if cv + u > nmax:
                        break
                    fw = 1.0
                    for w in range(cap - c - u + 1):
                        if w > 0:
                            fw *= be / w
                        wb[nx, c + u + w, cv + u] += p * fu * fw
        cur = nx
        pq = cc[2]; pL = cc[3]; pkey = key
    res = 0.0
    if with_x:
        for c in range(3):
            for cv in range(nmax + 1):
                p = wb[cur, c, cv]
                if p == 0.0:
                    continue
                m = nmax - cv
                qq = 1.0
                if m >= 1:
                    qq += gam
                if m >= 2:
                    qq += 0.5 * gam * gam
                res += p * qq
    else:
        for c in range(3):
            for cv in range(3):
                res += wb[cur, c, cv]
    return res


@njit(parallel=True, cache=True)
def cell_probs_f(A, B, S, mask):
    """P(C) for every cell with mask[i, j, k] (no partner)"""
    na = len(A) - 1; nb = len(B) - 1; ns = len(S) - 1
    P = np.zeros((na, nb, ns))
    for k in prange(ns):
        wb = np.zeros((2, 3, 3))
        for i in range(na):
            for j in range(nb):
                if not mask[i, j, k]:
                    continue
                tot = 0.0
                for ia in range(2):
                    ka = A[i + ia]
                    for ib in range(2):
                        kb = B[j + ib]
                        for js in range(2):
                            kc = S[k + js]
                            if ka >= INFK or kb >= INFK or kc >= INFK:
                                continue
                            km = max(ka, kb, kc)
                            xa = ka * S12; xb = kb * S12; xc = kc * S12; xm = km * S12
                            p = poly_f(ka, 0, xa * xa, 0.0, 0, kb, 1, xb * xb, 0.0, 0, kc, 2, xc * xc, 0.0, 0,
                                       2, 0.0, False, wb) * math.exp(-PI * xm * xm)
                            if (ia + ib + js) % 2 == 0:
                                tot += p
                            else:
                                tot -= p
                P[i, j, k] = tot
    return P


@njit(parallel=True, cache=True)
def level_E_f(Fv, h_u, ks_u, A, B, S, cand, dcut_u):
    """float version of aoverified.level_E_v (same cells, partner position, thresholds)"""
    na = len(A) - 1; nb = len(B) - 1; ns = len(S) - 1
    E = np.zeros((na, nb, ns))
    for k in prange(ns):
        cnt = 0
        for i in range(na):
            for j in range(nb):
                if cand[i, j, k]:
                    cnt += 1
        if cnt == 0:
            continue
        ci = np.empty(cnt, np.int64); cj = np.empty(cnt, np.int64)
        acc = np.zeros(cnt)
        cnt = 0
        amin = INFK
        for i in range(na):
            for j in range(nb):
                if cand[i, j, k]:
                    ci[cnt] = i; cj[cnt] = j; cnt += 1
                    if A[i] < amin:
                        amin = A[i]
        wb = np.zeros((2, 3, 3))
        T = np.zeros((na + 1, nb + 1, 2))
        stT = np.full((na + 1, nb + 1), -1, np.int64)
        s0 = S[k]; s1 = S[k + 1]
        nbins = (s1 - s0) // ks_u
        il0 = amin // h_u
        il1 = dcut_u[k] // h_u
        it = 0
        hh = h_u * S12
        for ibin in range(nbins):
            sa = s0 + ibin * ks_u
            sb = sa + ks_u
            for il in range(il0, il1):
                it += 1
                l_u = il * h_u
                d30 = l_u * SH + EPS30
                d = d30 * S30
                v30 = Fv[il] - EPS30 - sb * SH
                if v30 < 0:
                    v30 = 0
                v = v30 * S30
                nmax = 1 if d30 <= v30 else 2
                lo_ = l_u * S12
                w = PI * hh * (2.0 * lo_ + hh)
                for q in range(cnt):
                    i = ci[q]; j = cj[q]
                    if A[i] > l_u:
                        continue
                    for di in range(2):
                        for dj in range(2):
                            ii = i + di; jj = j + dj
                            if stT[ii, jj] == it:
                                continue
                            stT[ii, jj] = it
                            ka = A[ii]; kb = B[jj]
                            for js in range(2):
                                kc = sa if js == 0 else sb
                                if ka >= INFK or kb >= INFK:
                                    T[ii, jj, js] = 0.0
                                    continue
                                ra = ka * S12; rb = kb * S12; rc = kc * S12
                                La = lens_f(d, ra, v); Lb = lens_f(d, rb, v); Lc = lens_f(d, rc, v)
                                km = kc; Lm = Lc
                                if kb > km:
                                    km = kb; Lm = Lb
                                if ka > km:
                                    km = ka; Lm = La
                                rm = km * S12
                                gam = PI * v * v - Lm
                                if gam < 0.0:
                                    gam = 0.0
                                X = PI * rm * rm + gam
                                xa = 1 if d30 <= ka * SH else 0
                                xb = 1 if d30 <= kb * SH else 0
                                xc = 1 if d30 <= kc * SH else 0
                                T[ii, jj, js] = poly_f(ka, 0, ra * ra, La, xa, kb, 1, rb * rb, Lb, xb, kc, 2, rc * rc, Lc, xc,
                                                       nmax, gam, True, wb) * math.exp(-X)
                    U = (T[i, j, 0] + T[i + 1, j + 1, 0] + T[i + 1, j, 1] + T[i, j + 1, 1]
                         - T[i + 1, j, 0] - T[i, j + 1, 0] - T[i, j, 1] - T[i + 1, j + 1, 1])
                    if U > 0.0:
                        acc[q] += w * U
        for q in range(cnt):
            E[ci[q], cj[q], k] = acc[q]
    return E


def tail_f(dcut, t, s1, kappa=0.54, c=-0.08):
    """float value of the tail bound for d >= dcut (see aoverified.tail_hi)"""
    g = (dcut - c - t) / kappa - s1
    if g <= 0:
        return math.inf
    u = PI * g * g
    fac = max(kappa, dcut / g)
    return kappa * fac * math.exp(-u) * (u * u / 2 + 2 * u + 3)
