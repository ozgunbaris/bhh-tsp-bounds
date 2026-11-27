# (1) Inequality (degtour) for the shortest tour: len >= 2 sum y - sum w + sum gamma + sum M (and with Lambda).
# (2) Lemma "gradbeta": random test of the lower bound of |xi_i - xi_j| - |xi_i|.
import numpy as np
from scipy.spatial import cKDTree
from revlib import max_tour, rhs_eval, ranks_from_dist, structure, excess
rng = np.random.default_rng(77)
cnt = viol = violL = 0
minslack = 1e300
for rep in range(60):
    N = 3000
    big = rng.random((N, 2)) * np.sqrt(N)
    dd, ii = cKDTree(big).query(big, k=12)
    R = ii[:, 1:]; d3 = dd[:, 3]
    for _ in range(500):
        n = int(rng.integers(5, 10)); u = int(rng.integers(0, N))
        X = [u] + [int(x) for x in R[u, : n - 1]]
        P = big[X]
        tri, Vu, Vn3 = structure(R, X)
        for kap, c in ((0.5, 0.0), (0.54, -0.08), (0.9, 0.0), (2.0, -0.5)):
            y = kap * d3[X] + c / 2
            W, d = excess(P, y)
            L = -max_tour(-d)
            sg, sL, sM, sN = rhs_eval(W, tri, Vu, Vn3)
            base = 2 * y.sum() - np.triu(W, 1).sum() + sg
            cnt += 1
            if L < base + sM - 1e-9: viol += 1
            if L < base + sL - 1e-9: violL += 1
            minslack = min(minslack, L - base - sL)
print("(degtour): %d sets, violations with M: %d, with Lambda: %d, smallest slack %.3e" % (cnt, viol, violL, minslack))
# whole sets, where every point has its three nearest points in the set
cnt = viol = 0; minslack = 1e300
for rep in range(40000):
    n = int(rng.integers(5, 10)); P = rng.random((n, 2))
    _, d = excess(P, np.zeros(n)); R = ranks_from_dist(d); d3 = d[np.arange(n), R[:, 2]]
    tri, Vu, Vn3 = structure(R, range(n))
    kap = rng.choice([0.5, 0.54, 0.8, 1.5]); c = rng.choice([0.0, -0.08, -0.02])
    y = kap * d3 + c / 2
    W, d = excess(P, y)
    L = -max_tour(-d); sg, sL, sM, sN = rhs_eval(W, tri, Vu, Vn3)
    cnt += 1; s = L - (2 * y.sum() - np.triu(W, 1).sum() + sg + sL); minslack = min(minslack, s)
    if s < -1e-9: viol += 1
print("(degtour), whole sets: %d sets, violations with Lambda: %d, smallest slack %.3e" % (cnt, viol, minslack))
# Lemma gradbeta
bad = 0; tot = 0; tight = 1e300
for rep in range(400000):
    ai = rng.standard_normal(2) * rng.choice([0.05, 0.3, 1.0]); aj = rng.standard_normal(2) * rng.choice([0.05, 0.3, 1.0])
    di = rng.random() * 0.999 * np.hypot(*ai) * rng.choice([0.05, 0.5, 1.0]); dj = rng.random() * rng.choice([0.01, 0.2])
    if not (di + dj < np.hypot(*(ai - aj))): continue
    eij = (ai - aj) / np.hypot(*(ai - aj)); ei = ai / np.hypot(*ai)
    G = np.hypot(*(eij - ei)) + np.sqrt(2) * ((di + dj) / np.hypot(*(ai - aj)) + di / np.hypot(*ai))
    bound = np.hypot(*(ai - aj)) - np.hypot(*ai) - dj - di * min(G, 2.0)
    for _ in range(6):
        th = rng.random(2) * 2 * np.pi; rr = np.sqrt(rng.random(2)) if rng.random() < 0.5 else np.ones(2)
        xi = ai + di * rr[0] * np.array([np.cos(th[0]), np.sin(th[0])]); xj = aj + dj * rr[1] * np.array([np.cos(th[1]), np.sin(th[1])])
        v = np.hypot(*(xi - xj)) - np.hypot(*xi)
        tot += 1; tight = min(tight, v - bound)
        if v < bound - 1e-12: bad += 1
print("Lemma gradbeta: %d points, violations %d, smallest margin %.3e" % (tot, bad, tight))
