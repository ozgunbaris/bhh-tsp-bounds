# Referee code for Lemma "deg" of explore/deg_impl/draft_section_degree.tex.
# Written from the definitions of paper/bhh_lower_bound.tex (Definitions main, open2) and of the draft
# (Definition deg).  It imports nothing from explore/deg_impl.
import numpy as np
from numba import njit

NEG = -1e300


@njit(cache=True)
def max_tour(W):
    """Largest total weight of a closed tour through all n points (Held-Karp), 3 <= n <= 12."""
    n = W.shape[0]
    full = 1 << (n - 1)
    dp = np.full((full, n - 1), NEG)
    for j in range(n - 1):
        dp[1 << j, j] = W[0, j + 1]
    for mask in range(1, full):
        for j in range(n - 1):
            if not ((mask >> j) & 1):
                continue
            v = dp[mask, j]
            if v == NEG:
                continue
            for k in range(n - 1):
                if (mask >> k) & 1:
                    continue
                nv = v + W[j + 1, k + 1]
                nm = mask | (1 << k)
                if nv > dp[nm, k]:
                    dp[nm, k] = nv
    best = NEG
    for j in range(n - 1):
        v = dp[full - 1, j] + W[j + 1, 0]
        if v > best:
            best = v
    return best


@njit(cache=True)
def rhs_eval(W, tri, Vu, Vn3):
    """Returns (sum gamma_S, sum Lambda, sum M, sum Lambda without tau).
    tri: (m,3) local indices of the triples of F+ inside X.
    Vu: (k,) points u of X with Q(u) inside X;  Vn3: (k,3) their three nearest points."""
    m = tri.shape[0]
    k = Vu.shape[0]
    gam = np.empty(m)
    sumg = 0.0
    for s in range(m):
        a = tri[s, 0]
        b = tri[s, 1]
        c = tri[s, 2]
        g = W[a, b]
        if W[a, c] < g:
            g = W[a, c]
        if W[b, c] < g:
            g = W[b, c]
        gam[s] = g
        sumg += g
    sumL = 0.0
    sumM = 0.0
    sumN = 0.0
    for i in range(k):
        u = Vu[i]
        bestL = 1e300
        bestM = 1e300
        bestN = 1e300
        for a in range(3):
            p = Vn3[i, a]
            tau = 0.0
            for s in range(m):
                has_u = False
                has_p = False
                inq = 0
                for t in range(3):
                    x = tri[s, t]
                    if x == u:
                        has_u = True
                    if x == p:
                        has_p = True
                    if x == u or x == Vn3[i, 0] or x == Vn3[i, 1] or x == Vn3[i, 2]:
                        inq += 1
                if has_u and has_p and inq == 3 and gam[s] > tau:
                    tau = gam[s]
            v = W[u, p] - tau
            if v < bestL:
                bestL = v
            if W[u, p] < bestN:
                bestN = W[u, p]
            for b in range(3):
                if b != a:
                    v2 = W[u, p] - W[p, Vn3[i, b]]
                    if v2 < bestM:
                        bestM = v2
        sumL += 0.5 * bestL
        sumN += 0.5 * bestN
        if bestM > 0:
            sumM += 0.5 * bestM
    return sumg, sumL, sumM, sumN


def ranks_from_dist(Dm):
    """rank[v] = indices of the other points ordered by increasing Dm[v, .]."""
    n = Dm.shape[0]
    R = np.argsort(Dm + np.diag(np.full(n, np.inf)), axis=1, kind="stable")[:, : n - 1]
    return R


def structure(R, X):
    """R: array (N, >=3) of neighbour ranks in the whole set.  X: list of indices of the whole set.
    Returns tri (m,3), Vu (k,), Vn3 (k,3) in local indices of X."""
    X = list(X)
    loc = {x: i for i, x in enumerate(X)}
    N2 = lambda v: frozenset((int(R[v, 0]), int(R[v, 1])))
    seen = set()
    tri = []
    for v in X:
        S = frozenset((v,)) | N2(v)
        if S in seen:
            continue
        seen.add(S)
        if not all(x in loc for x in S):
            continue
        nclosed = sum(1 for x in S if N2(x) == S - {x})
        if nclosed >= 2:
            tri.append(sorted(loc[x] for x in S))
    Vu = []
    Vn3 = []
    for v in X:
        n3 = [int(R[v, 0]), int(R[v, 1]), int(R[v, 2])]
        if all(x in loc for x in n3):
            Vu.append(loc[v])
            Vn3.append([loc[x] for x in n3])
    tri = np.array(tri, dtype=np.int64).reshape(-1, 3)
    Vu = np.array(Vu, dtype=np.int64)
    Vn3 = np.array(Vn3, dtype=np.int64).reshape(-1, 3)
    return tri, Vu, Vn3


def excess(P, y):
    """w(u,v) = (y_u + y_v - |u-v|)_+ for points P (n,2) and potentials y (n,)."""
    d = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))
    W = np.maximum(y[:, None] + y[None, :] - d, 0.0)
    np.fill_diagonal(W, 0.0)
    return W, d
