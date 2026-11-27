"""
Neighbour structure and terms for the degree term (explore/deg_impl), ordinary floating point.

Point set: n points on a torus of side sqrt(n) (stand-in for a Poisson process of intensity 1), or a small
planar set that is taken as the whole point set.
  N2(x), N3(x)  the two and the three nearest points of x,  Q(x) = {x} u N3(x).
  A vertex v of a triple S is closed in S when N2(v) = S - {v}.
  F+            all triples with at least two closed vertices (closed triples, triples with one open vertex and
                one outside point, triples with two or more outside points near the open vertex).
Terms for numbers w >= 0 on the pairs:
  gamma_S   = smallest w on the three pairs of S,
  tau_u(p)  = largest gamma_S over the triples S of F+ with {u,p} in S and S inside Q(u)   (p in N3(u)),
  Lr(u)     = (1/2) min over p in N3(u) of [ w(u,p) - tau_u(p) ],
  M(u)      = (1/2) [ min over ordered pairs i != j of ( w(u,p_i) - w(p_i,p_j) ) ]_+ .
"""
import numpy as np
from scipy.spatial import cKDTree


def torus_sample(n, seed):
    rng = np.random.default_rng(seed)
    side = float(np.sqrt(n))
    return rng.random((n, 2)) * side, side


def neighbours(pts, side=None, K=3):
    """dist (n, K+1) and idx (n, K+1); column 0 is the point itself."""
    tree = cKDTree(pts, boxsize=side) if side is not None else cKDTree(pts)
    d, idx = tree.query(pts, k=K + 1)
    assert np.all(idx[:, 0] == np.arange(len(pts)))
    return d, idx.astype(np.int64), tree


def family_plus(idx):
    """
    All triples with at least two closed vertices.  Returns a dict {frozenset S: number of closed vertices}.
    A closed vertex v determines its triple {v} u N2(v), so every triple of F+ appears as {v} u N2(v).
    """
    n = idx.shape[0]
    fam = {}
    for v in range(n):
        S = frozenset((v, int(idx[v, 1]), int(idx[v, 2])))
        if S in fam:
            continue
        ncl = 0
        for x in S:
            if frozenset((x, int(idx[x, 1]), int(idx[x, 2]))) == S:
                ncl += 1
        if ncl >= 2:
            fam[S] = ncl
    return fam


def triples_by_point(fam):
    by = {}
    for S in fam:
        for x in S:
            by.setdefault(x, []).append(S)
    return by


def terms_on_subset(X, loc, W, idx, by_point):
    """
    X: global indices of the subset; loc: dict global -> local; W: symmetric local matrix of w >= 0.
    Returns (sum of gamma over the triples of F+ inside X, sum of Lr, sum of M, sum of (1/2) min w without tau,
             number of points with Q inside X, list of local triples).
    """
    tri = set()
    for g in X:
        for S in by_point.get(int(g), ()):
            if all(v in loc for v in S):
                tri.add(S)
    gam = {}
    gsum = 0.0
    for S in tri:
        a, b, q = (loc[v] for v in S)
        g_ = min(W[a, b], W[a, q], W[b, q])
        gam[S] = g_
        gsum += g_
    lr_sum = 0.0
    m_sum = 0.0
    raw_sum = 0.0
    nfull = 0
    for g in X:
        g = int(g)
        nb = [int(v) for v in idx[g, 1:4]]
        if not all(v in loc for v in nb):
            continue
        nfull += 1
        u = loc[g]
        Qset = set(nb) | {g}
        vals = []
        for p in nb:
            tau = 0.0
            for S in by_point.get(g, ()):
                if p in S and S <= Qset:
                    tau = max(tau, gam[S])
            vals.append(W[u, loc[p]] - tau)
        lr_sum += 0.5 * min(vals)
        raw_sum += 0.5 * min(W[u, loc[p]] for p in nb)
        mm = 1e300
        for i in range(3):
            for j in range(3):
                if i != j:
                    mm = min(mm, W[u, loc[nb[i]]] - W[loc[nb[i]], loc[nb[j]]])
        m_sum += 0.5 * max(mm, 0.0)
    return gsum, lr_sum, m_sum, raw_sum, nfull, [tuple(loc[v] for v in S) for S in tri]
