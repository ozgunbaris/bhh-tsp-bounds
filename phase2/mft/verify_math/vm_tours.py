r"""vm_tours.py (task verify_math, 7 December 2026): independent brute-force tour tests of the claims of
mft/design/DESIGN_MFT.md Lemma 1 and mft/d1_statement/STATEMENT.md Theorem 2, together with the triple terms
(T, T2, T3 = sum of gamma_S over F+), the closed groups of four and the gap term (1/2) sum A_X.  Floating point.

Written from the definitions in the phase-1 paper (def:open2, def:deg, def:group4, lem:paths4, eq:four) and in
DESIGN_MFT.md / STATEMENT.md; no code of d1, d2, e1, e2, e3 or design is imported or copied.

For a window X (5 to 9 points) of a point set cX:
  N3, N2, d3, ranks, closedness, F+ and closed groups refer to cX; claims count on V_X = {u in X : N3(u) in X}.
  C(u) = min_i s_i (w_i - tau_i),  tau_i = max_{j in P(i)} min(w_i, w_ij)  (0 if P(i) is empty).
  RHS(C) = sum_{S in F+, S in X} gamma_S + sum_{G closed group in X} (Delta'(G) - Cg(G)) + sum_{u in V_X} C(u),
  Cg = C (own group term) or M (phase-1 group term W).
  check 1 (every tour):   RHS(C) <= sum_{pairs of X} w - max_H sum_{e in H} w           (Held-Karp)
  check 2 (whole bound):  L(X) >= 2 sum y - sum w + RHS(C) + (1/2) sum_x A_X(x)            (Held-Karp, shortest tour)
  check 3 (groups):       Delta'(G) - C(G) >= 0 for every closed group in X
Claims (share rule, partner rule):
  0 M (1/2 on every pair; all partners)        1 MfT.3 (rank 0.3; F+)        2 Mfc.4 (coarse 0.4; F+)
  3 Mfc.5 (coarse 0.5; F+)                     4 Mfc.5t (coarse 0.5; F+ and {p1,p2})  [DESIGN Option 1]
  5 Mft (1/2 everywhere; F+ and {p1,p2})       6 Mfc.4t (coarse 0.4; F+ and {p1,p2})
  7 Mf (1/2 everywhere; F+)                    8 Mfc.5t with M at points of closed groups and the phase-1 W
                                                 (DESIGN Lemma 1(d) / STATEMENT Option 2)
Controls (expected to fail): 9 Mfc.5t with the phase-1 W; 10 Mft with the phase-1 W; 11 share 1 on every pair
  (F+ and {p1,p2}); 12 bad shares (mutual clip(1/2 + 0.5[k=3]), sums up to 1.5); 13 coarse 0.5 with closed-triple
  partners only; 14 coarse 0.5 without partners.
coarse lam: one-sided pair -> 1; mutual -> clip(1/2 + lam([k=3] - [r=3])), k = rank of p at u, r = rank of u at p.
rank lam: one-sided -> 1; mutual -> clip(1/2 + lam(k - r)).

usage: nice -n 15 env NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2 NUMBA_CACHE_DIR=numba_cache python3 vm_tours.py MODE NSETS SEED
  MODE B (cX = X), C (cX = X plus a frame of 16 points), A (windows of a Poisson sample), D (B/C geometry, arbitrary w),
  H (near-tie geometries: jittered hexagonal lattice, centre plus points near a circle; half with the frame)
"""
import math
import sys
import time

import numpy as np
from numba import njit
from scipy.spatial import cKDTree

NCL = 15
NVALID = 9
NAMES = ['M', 'MfT.3', 'Mfc.4', 'Mfc.5', 'Mfc.5t', 'Mft', 'Mfc.4t', 'Mf', 'Mfc.5t(M on groups)+W1',
         'ctrl Mfc.5t+W1', 'ctrl Mft+W1', 'ctrl share1', 'ctrl badshare', 'ctrl closed-only', 'ctrl no-partner']
# share rule: 0 half, 2 rank, 3 coarse, 4 one everywhere, 5 bad
SR = np.array([0, 2, 3, 3, 3, 0, 3, 0, 3, 3, 0, 4, 5, 3, 3])
LAMS = np.array([0.0, 0.3, 0.4, 0.5, 0.5, 0.0, 0.4, 0.0, 0.5, 0.5, 0.0, 0.0, 0.5, 0.5, 0.5])
# partner rule: 0 all, 1 F+, 2 F+ and {p1,p2}, 3 closed triples only, 4 none
PR = np.array([0, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 3, 4])
# group term: 0 own claim, 1 phase-1 M; claim 8 uses M at group points and the phase-1 W (mode 2)
GM = np.array([0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0])
TOL = 1e-9


@njit(cache=True)
def held_karp(C, n):
    """smallest sum of C over the edges of a closed tour through 0..n-1"""
    m = n - 1
    full = 1 << m
    dp = np.full((full, m), np.inf)
    for j in range(m):
        dp[1 << j, j] = C[0, j + 1]
    for S in range(1, full):
        for j in range(m):
            if not (S >> j) & 1:
                continue
            v = dp[S, j]
            if v == np.inf:
                continue
            for k in range(m):
                if (S >> k) & 1:
                    continue
                S2 = S | (1 << k)
                nv = v + C[j + 1, k + 1]
                if nv < dp[S2, k]:
                    dp[S2, k] = nv
    best = np.inf
    for j in range(m):
        v = dp[full - 1, j] + C[j + 1, 0]
        if v < best:
            best = v
    return best


@njit(cache=True)
def closed_in(NB, v, a, b):
    """v closed in {v, a, b}: N2(v) = {a, b} (NB local indices, -1 outside X)"""
    n0 = NB[v, 0]
    n1 = NB[v, 1]
    return (n0 == a and n1 == b) or (n0 == b and n1 == a)


@njit(cache=True)
def ncl(NB, a, b, c):
    return int(closed_in(NB, a, b, c)) + int(closed_in(NB, b, a, c)) + int(closed_in(NB, c, a, b))


@njit(cache=True)
def rank_at(NB, p, u):
    """rank of u at p (1..3), 4 if u is not in N3(p)"""
    for r in range(3):
        if NB[p, r] == u:
            return r + 1
    return 4


@njit(cache=True)
def clip01(v):
    if v < 0.0:
        return 0.0
    if v > 1.0:
        return 1.0
    return v


@njit(cache=True)
def share(sr, lam, k, r):
    if sr == 0:
        return 0.5
    if sr == 4:
        return 1.0
    if r == 4:
        return 1.0
    if sr == 2:
        return clip01(0.5 + lam * (k - r))
    if sr == 3:
        return clip01(0.5 + lam * ((1.0 if k == 3 else 0.0) - (1.0 if r == 3 else 0.0)))
    # sr == 5 bad shares
    return clip01(0.5 + lam * (1.0 if k == 3 else 0.0))


@njit(cache=True)
def claim(u, NB, W, sr, lam, pr):
    p0 = NB[u, 0]
    p1 = NB[u, 1]
    p2 = NB[u, 2]
    ps = (p0, p1, p2)
    best = 1e300
    for i in range(3):
        pi = ps[i]
        s = share(sr, lam, i + 1, rank_at(NB, pi, u))
        wi = W[u, pi]
        tau = 0.0
        for j in range(3):
            if j == i:
                continue
            pj = ps[j]
            if pr == 0:
                isp = True
            elif pr == 4:
                isp = False
            else:
                nc = ncl(NB, u, pi, pj)
                if pr == 3:
                    isp = nc == 3
                else:
                    isp = nc >= 2
                    if pr == 2 and ((i == 0 and j == 1) or (i == 1 and j == 0)):
                        isp = True
            if isp:
                t = min(wi, W[pi, pj])
                if t > tau:
                    tau = t
        v = s * (wi - tau)
        if v < best:
            best = v
    return best


@njit(cache=True)
def is_group_of(NB, x):
    """closed group containing x, as a sorted array of 4 local indices, or -1 in entry 0"""
    g = np.empty(4, np.int64)
    g[0] = x
    for r in range(3):
        if NB[x, r] < 0:
            g[0] = -1
            return g
        g[r + 1] = NB[x, r]
    for a in range(4):
        v = g[a]
        for r in range(3):
            q = NB[v, r]
            found = False
            for b in range(4):
                if b != a and g[b] == q:
                    found = True
            if not found:
                g[0] = -1
                return g
    return np.sort(g)


@njit(cache=True)
def delta_paths(W, g):
    best = 1e300
    # 12 paths: permutations of 4 with first index < last index
    for a in range(4):
        for b in range(4):
            if b == a:
                continue
            for c in range(4):
                if c == a or c == b:
                    continue
                d = 6 - a - b - c
                if a < d:
                    v = W[g[a], g[b]] + W[g[b], g[c]] + W[g[c], g[d]]
                    if v < best:
                        best = v
    return best


@njit(cache=True)
def analyze(n, P, NB, y, W, geom, out):
    """out[k, 0] = RHS_k - (sum w - max_H sum_H w); out[k, 1] = check-2 difference (geom only);
    out[k, 2] = min over groups of Delta'(G) - Cg(G) (1e300 without groups); out[k, 3] = sum of C over V_X.
    Returns (nV, ngroups, nFplus)."""
    sw = 0.0
    for a in range(n):
        for b in range(a + 1, n):
            sw += W[a, b]
    lhs1 = sw + held_karp(-W, n)
    # F+ triples in X
    fp = 0.0
    nfp = 0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if ncl(NB, a, b, c) >= 2:
                    fp += min(W[a, b], min(W[a, c], W[b, c]))
                    nfp += 1
    # V_X and claims
    inV = np.zeros(n, np.bool_)
    nV = 0
    for u in range(n):
        if NB[u, 0] >= 0 and NB[u, 1] >= 0 and NB[u, 2] >= 0:
            inV[u] = True
            nV += 1
    Cv = np.zeros((NCL, n))
    Mv = np.zeros(n)
    for u in range(n):
        if not inV[u]:
            continue
        Mv[u] = claim(u, NB, W, 0, 0.0, 0)
        for k in range(NCL):
            Cv[k, u] = claim(u, NB, W, SR[k], LAMS[k], PR[k])
    # closed groups in X
    ingrp = np.zeros(n, np.bool_)
    groups = np.zeros((n, 4), np.int64)
    ng = 0
    for x in range(n):
        g = is_group_of(NB, x)
        if g[0] < 0 or g[0] != x:
            continue
        for a in range(4):
            groups[ng, a] = g[a]
            ingrp[g[a]] = True
        ng += 1
    # claim 8: M at group points
    for u in range(n):
        if inV[u] and ingrp[u]:
            Cv[8, u] = Mv[u]
    # base and gap term for check 2
    sy = 0.0
    for a in range(n):
        sy += y[a]
    gap = 0.0
    Lmin = 0.0
    if geom:
        D = np.zeros((n, n))
        for a in range(n):
            for b in range(n):
                D[a, b] = math.sqrt((P[a, 0] - P[b, 0]) ** 2 + (P[a, 1] - P[b, 1]) ** 2)
        Lmin = held_karp(D, n)
        for x in range(n):
            z1 = 1e300
            z2 = 1e300
            for v in range(n):
                if v == x:
                    continue
                zz = D[x, v] - y[x] - y[v]
                if zz < 0.0:
                    zz = 0.0
                if zz < z1:
                    z2 = z1
                    z1 = zz
                elif zz < z2:
                    z2 = zz
            gap += 0.5 * (z1 + z2)
    for k in range(NCL):
        rhs = fp
        gmin = 1e300
        for gi in range(ng):
            g = groups[gi]
            dl = delta_paths(W, g)
            for t in range(4):
                a = g[(t + 1) % 4]
                b = g[(t + 2) % 4]
                c = g[(t + 3) % 4]
                if ncl(NB, a, b, c) >= 2:
                    dl -= min(W[a, b], min(W[a, c], W[b, c]))
            sub = 0.0
            for t in range(4):
                if GM[k] == 0:
                    sub += Cv[k, g[t]]
                else:
                    sub += Mv[g[t]]
            term = dl - sub
            rhs += term
            if term < gmin:
                gmin = term
        cs = 0.0
        for u in range(n):
            if inV[u]:
                cs += Cv[k, u]
        rhs += cs
        out[k, 0] = rhs - lhs1
        out[k, 2] = gmin
        out[k, 3] = cs
        if geom:
            out[k, 1] = (2.0 * sy - sw + rhs + gap) - Lmin
        else:
            out[k, 1] = -1e300
    return nV, ng, nfp


@njit(cache=True)
def knn_local(Pall, nX):
    """N3 of the first nX points in the set Pall; local index if inside the window (first nX), else -1;
    also d3"""
    N = Pall.shape[0]
    NB = np.full((nX, 3), -1, np.int64)
    d3 = np.zeros(nX)
    for x in range(nX):
        best = np.full(3, 1e300)
        bi = np.full(3, -1, np.int64)
        for v in range(N):
            if v == x:
                continue
            d = math.sqrt((Pall[x, 0] - Pall[v, 0]) ** 2 + (Pall[x, 1] - Pall[v, 1]) ** 2)
            if d < best[2]:
                if d < best[1]:
                    best[2] = best[1]; bi[2] = bi[1]
                    if d < best[0]:
                        best[1] = best[0]; bi[1] = bi[0]
                        best[0] = d; bi[0] = v
                    else:
                        best[1] = d; bi[1] = v
                else:
                    best[2] = d; bi[2] = v
        for r in range(3):
            NB[x, r] = bi[r] if bi[r] < nX else -1
        d3[x] = best[2]
    return NB, d3


@njit(cache=True)
def gen_points(n, kind):
    side = math.sqrt(n)
    P = np.zeros((n, 2))
    if kind == 0:  # uniform
        for i in range(n):
            P[i, 0] = side * np.random.random(); P[i, 1] = side * np.random.random()
    elif kind == 1:  # clusters
        nc = 1 + np.random.randint(3)
        C = np.random.random((nc, 2)) * side
        sc = 0.15 + 0.6 * np.random.random()
        for i in range(n):
            k = np.random.randint(nc)
            P[i, 0] = C[k, 0] + sc * np.random.standard_normal(); P[i, 1] = C[k, 1] + sc * np.random.standard_normal()
    elif kind == 2:  # one or two planted tight quadruples plus spread points
        ng = 1 if n < 8 else 1 + np.random.randint(2)
        i = 0
        for g in range(ng):
            cx = side * np.random.random(); cy = side * np.random.random()
            r = 0.2 + 0.5 * np.random.random()
            for t in range(4):
                P[i, 0] = cx + r * np.random.standard_normal(); P[i, 1] = cy + r * np.random.standard_normal()
                i += 1
        while i < n:
            P[i, 0] = side * (2.0 * np.random.random() - 0.5); P[i, 1] = side * (2.0 * np.random.random() - 0.5)
            i += 1
    elif kind == 4:  # hexagonal lattice with small jitter (near ties of ranks)
        j = 10.0 ** (-3.0 + 2.0 * np.random.random())
        m = 3
        for i in range(n):
            r = i // m; q = i % m
            P[i, 0] = q + 0.5 * (r % 2) + j * np.random.standard_normal()
            P[i, 1] = r * 0.8660254 + j * np.random.standard_normal()
    elif kind == 5:  # centre plus points near a circle (near ties of distances)
        j = 10.0 ** (-3.0 + 2.0 * np.random.random())
        rr = 0.5 + np.random.random()
        P[0, 0] = j * np.random.standard_normal(); P[0, 1] = j * np.random.standard_normal()
        for i in range(1, n):
            ph = 2.0 * math.pi * (i + 0.3 * np.random.random()) / (n - 1)
            P[i, 0] = rr * (1.0 + j * np.random.standard_normal()) * math.cos(ph)
            P[i, 1] = rr * (1.0 + j * np.random.standard_normal()) * math.sin(ph)
    else:  # jittered grid
        m = int(math.ceil(math.sqrt(n)))
        j = 0.05 + 0.4 * np.random.random()
        for i in range(n):
            P[i, 0] = (i % m) + j * np.random.standard_normal(); P[i, 1] = (i // m) + j * np.random.standard_normal()
    return P


@njit(cache=True)
def make_yw(n, P, d3, pot, wmode):
    """potential y and w; pot 0: (0.54, -0.08); 1: random (kappa, c); 2: a d3 + b; 3: free random y.
    wmode 1: arbitrary w >= 0 (claims only)"""
    y = np.zeros(n)
    if pot == 0:
        kap = 0.54; cc = -0.08
        for i in range(n):
            y[i] = kap * d3[i] + cc / 2
    elif pot == 1:
        kap = 0.3 + 0.65 * np.random.random(); cc = -0.4 * np.random.random()
        for i in range(n):
            y[i] = kap * d3[i] + cc / 2
    elif pot == 2:
        aa = 0.2 + 0.9 * np.random.random(); bb = 0.3 * (np.random.random() - 0.7)
        for i in range(n):
            y[i] = aa * d3[i] + bb
    else:
        mx = 0.0
        for i in range(n):
            mx = max(mx, d3[i])
        for i in range(n):
            y[i] = 1.2 * mx * np.random.random()
    W = np.zeros((n, n))
    if wmode == 0:
        for a in range(n):
            for b in range(a + 1, n):
                d = math.sqrt((P[a, 0] - P[b, 0]) ** 2 + (P[a, 1] - P[b, 1]) ** 2)
                v = y[a] + y[b] - d
                if v < 0.0:
                    v = 0.0
                W[a, b] = v; W[b, a] = v
    else:
        dens = 0.3 + 0.7 * np.random.random()
        for a in range(n):
            for b in range(a + 1, n):
                v = 0.0
                if np.random.random() < dens:
                    v = np.random.exponential(1.0)
                    if np.random.random() < 0.3:
                        v = np.floor(v * 4.0) / 4.0   # ties
                W[a, b] = v; W[b, a] = v
    return y, W


@njit(cache=True)
def run_BCD(nsets, seed, frame, wmode, viol, eq, worst, cnt, kinds=0):
    """viol[k, c] violations of check c (0: claims every tour, 1: whole bound, 2: group term < 0);
    eq[k] equalities of check 1 with sum of C > 0; worst[k, c] largest excess; cnt: instances, with group, with V"""
    np.random.seed(seed)
    out = np.zeros((NCL, 4))
    F = np.zeros((16, 2))
    for i in range(16):
        s = i // 4
        f = ((i % 4) + 0.5) / 4.0
        if s == 0:
            F[i, 0] = -0.35 + 1.7 * f; F[i, 1] = -0.35
        elif s == 1:
            F[i, 0] = 1.35; F[i, 1] = -0.35 + 1.7 * f
        elif s == 2:
            F[i, 0] = 1.35 - 1.7 * f; F[i, 1] = 1.35
        else:
            F[i, 0] = -0.35; F[i, 1] = 1.35 - 1.7 * f
    for it in range(nsets):
        n = 5 + np.random.randint(5)
        kind = np.random.randint(4) if kinds == 0 else 4 + np.random.randint(2)
        P = gen_points(n, kind)
        if frame == 1:
            side = math.sqrt(n)
            Pall = np.zeros((n + 16, 2))
            Pall[:n] = P
            sc = side * (0.6 + 0.8 * np.random.random())
            for i in range(16):
                Pall[n + i, 0] = sc * F[i, 0] + 0.01 * np.random.standard_normal()
                Pall[n + i, 1] = sc * F[i, 1] + 0.01 * np.random.standard_normal()
        else:
            Pall = P
        NB, d3 = knn_local(Pall, n)
        pot = np.random.randint(4)
        y, W = make_yw(n, P, d3, pot, wmode)
        nV, ng, nfp = analyze(n, P, NB, y, W, wmode == 0, out)
        cnt[0] += 1
        if ng > 0:
            cnt[1] += 1
        if nV > 0:
            cnt[2] += 1
        for k in range(NCL):
            for c in range(2):
                e = out[k, c]
                if e > worst[k, c]:
                    worst[k, c] = e
                if e > TOL:
                    viol[k, c] += 1
            if out[k, 2] < 1e299:
                if -out[k, 2] > worst[k, 2]:
                    worst[k, 2] = -out[k, 2]
                if out[k, 2] < -TOL:
                    viol[k, 2] += 1
            if abs(out[k, 0]) <= TOL and out[k, 3] > TOL:
                eq[k] += 1


def run_A(nsets, seed, viol, eq, worst, cnt):
    rng = np.random.default_rng(seed)
    out = np.zeros((NCL, 4))
    done = 0
    while done < nsets:
        L = 40.0
        N = rng.poisson(L * L)
        Pall = rng.random((N, 2)) * L
        tree = cKDTree(Pall)
        dd, ii = tree.query(Pall, k=4)
        nb3 = ii[:, 1:4]
        d3all = dd[:, 3]
        inner = np.where((Pall[:, 0] > 4) & (Pall[:, 0] < L - 4) & (Pall[:, 1] > 4) & (Pall[:, 1] < L - 4))[0]
        # closed groups of the sample
        grp = []
        for x in inner:
            g = {x, *nb3[x]}
            if all(set(nb3[v]) == g - {v} for v in g):
                grp.append(x)
        grp = np.array(grp, dtype=np.int64)
        for rep in range(2000):
            if done >= nsets:
                break
            n = int(rng.integers(5, 10))
            if len(grp) and rng.random() < 0.4:
                s = int(rng.choice(grp))
            else:
                s = int(rng.choice(inner))
            if rng.random() < 0.5:
                _, idx = tree.query(Pall[s], k=n)
                win = list(idx)
            else:
                win = [s]
                frontier = [s]
                while len(win) < n and frontier:
                    v = frontier.pop(0)
                    for q in nb3[v]:
                        if q not in win and len(win) < n:
                            win.append(int(q))
                            frontier.append(int(q))
                if len(win) < n:
                    _, idx = tree.query(Pall[s], k=n + 6)
                    for q in idx:
                        if q not in win and len(win) < n:
                            win.append(int(q))
            win = np.array(win[:n], dtype=np.int64)
            loc = {int(g): t for t, g in enumerate(win)}
            NB = np.array([[loc.get(int(q), -1) for q in nb3[g]] for g in win], dtype=np.int64)
            P = Pall[win]
            d3 = d3all[win]
            pot = int(rng.integers(4))
            np_seed = int(rng.integers(2 ** 31))
            y, W = make_yw_py(n, P, d3, pot, np_seed)
            nV, ng, nfp = analyze(n, P, NB, y, W, True, out)
            cnt[0] += 1
            cnt[1] += ng > 0
            cnt[2] += nV > 0
            for k in range(NCL):
                for c in range(2):
                    e = out[k, c]
                    worst[k, c] = max(worst[k, c], e)
                    if e > TOL:
                        viol[k, c] += 1
                if out[k, 2] < 1e299:
                    worst[k, 2] = max(worst[k, 2], -out[k, 2])
                    if out[k, 2] < -TOL:
                        viol[k, 2] += 1
                if abs(out[k, 0]) <= TOL and out[k, 3] > TOL:
                    eq[k] += 1
            done += 1


@njit(cache=True)
def make_yw_py(n, P, d3, pot, s):
    np.random.seed(s)
    return make_yw(n, P, d3, pot, 0)


def report(mode, nsets, seed, viol, eq, worst, cnt, t):
    print(f'mode {mode}, {nsets} sets, seed {seed}: {cnt[0]} instances, {cnt[1]} with a closed group, {cnt[2]} with '
          f'V_X nonempty; {t:.0f} s')
    print(f'{"claim":28s} {"viol1":>8s} {"viol2":>8s} {"viol3":>8s} {"eq1(C>0)":>9s} {"worst1":>10s} {"worst2":>10s} '
          f'{"worst3":>10s}')
    for k in range(NCL):
        tag = '' if k < NVALID else '  (control)'
        w2 = f'{worst[k, 1]:10.2e}' if worst[k, 1] > -1e299 else '       n/a'
        print(f'{NAMES[k]:28s} {viol[k, 0]:8d} {viol[k, 1]:8d} {viol[k, 2]:8d} {eq[k]:9d} {worst[k, 0]:10.2e} {w2} '
              f'{worst[k, 2]:10.2e}{tag}')


if __name__ == '__main__':
    mode = sys.argv[1]
    nsets = int(sys.argv[2])
    seed = int(sys.argv[3])
    viol = np.zeros((NCL, 3), np.int64)
    eq = np.zeros(NCL, np.int64)
    worst = np.full((NCL, 3), -1e300)
    cnt = np.zeros(3, np.int64)
    t0 = time.time()
    if mode == 'B':
        run_BCD(nsets, seed, 0, 0, viol, eq, worst, cnt)
    elif mode == 'C':
        run_BCD(nsets, seed, 1, 0, viol, eq, worst, cnt)
    elif mode == 'H':
        run_BCD(nsets // 2, seed, 0, 0, viol, eq, worst, cnt, 1)
        run_BCD(nsets - nsets // 2, seed + 1, 1, 0, viol, eq, worst, cnt, 1)
    elif mode == 'D':
        run_BCD(nsets // 2, seed, 0, 1, viol, eq, worst, cnt)
        run_BCD(nsets - nsets // 2, seed + 1, 1, 1, viol, eq, worst, cnt)
    else:
        run_A(nsets, seed, viol, eq, worst, cnt)
    report(mode, nsets, seed, viol, eq, worst, cnt, time.time() - t0)
