"""
Simulation of the mean of the local degree term M from its definition.

n uniform points on a torus of side sqrt(n) stand for a Poisson process of intensity 1.
y(x) = kappa d3(x) + c/2,  w(u,v) = (y(u) + y(v) - |u-v|)_+ ,  N3(u) = {p1, p2, p3},
    M(u) = (1/2) [ min over ordered pairs i != j of ( w(u,p_i) - w(p_i,p_j) ) ]_+ .
The script prints the mean of M over all points with its standard error over the samples, and the share of the
points with M > 0.  It also prints the mean of Lr (with the family F+ of all triples with two closed vertices),
which must be at least the mean of M in every sample.

Usage: python3 sim_M.py n nsamples seed0
"""
import sys
import time
import numpy as np
import numba as nb
from scipy.spatial import cKDTree

CONSTS = ((0.5, 0.0), (0.54, -0.08))


@nb.njit(cache=True)
def terms(n, side, kappa, c, pts, dist, idx):
    d3 = dist[:, 3]
    sM = 0.0
    sL = 0.0
    npos = 0
    w = np.zeros(3)
    wr = np.zeros((3, 3))
    for u in range(n):
        for i in range(3):
            p = idx[u, i + 1]
            w[i] = max(kappa * (d3[u] + d3[p]) + c - dist[u, i + 1], 0.0)
        for i in range(3):
            for j in range(i + 1, 3):
                a = idx[u, i + 1]
                b = idx[u, j + 1]
                dx = pts[a, 0] - pts[b, 0]
                dy = pts[a, 1] - pts[b, 1]
                dx -= side * np.round(dx / side)
                dy -= side * np.round(dy / side)
                v = max(kappa * (d3[a] + d3[b]) + c - np.sqrt(dx * dx + dy * dy), 0.0)
                wr[i, j] = v
                wr[j, i] = v
        m = 1e300
        for i in range(3):
            for j in range(3):
                if i != j:
                    m = min(m, w[i] - wr[i, j])
        if m > 0.0:
            sM += 0.5 * m
            npos += 1
        # Lr: tau_u(p_i) = largest gamma of a triple {u, p_i, p_j} with at least two closed vertices
        lr = 1e300
        for i in range(3):
            tau = 0.0
            for j in range(3):
                if j == i:
                    continue
                a = idx[u, i + 1]
                b = idx[u, j + 1]
                # closed vertices of S = {u, a, b}
                ncl = 0
                if (idx[u, 1] == a and idx[u, 2] == b) or (idx[u, 1] == b and idx[u, 2] == a):
                    ncl += 1
                if (idx[a, 1] == u and idx[a, 2] == b) or (idx[a, 1] == b and idx[a, 2] == u):
                    ncl += 1
                if (idx[b, 1] == u and idx[b, 2] == a) or (idx[b, 1] == a and idx[b, 2] == u):
                    ncl += 1
                if ncl >= 2:
                    gam = min(w[i], min(w[j], wr[i, j]))
                    if gam > tau:
                        tau = gam
            lr = min(lr, w[i] - tau)
        sL += 0.5 * lr
    return sM / n, sL / n, npos / n


def main():
    n = int(sys.argv[1]); ns = int(sys.argv[2]); seed0 = int(sys.argv[3])
    res = {kc: [] for kc in CONSTS}
    t0 = time.time()
    for s in range(ns):
        rng = np.random.default_rng(seed0 + s)
        side = float(np.sqrt(n))
        pts = rng.random((n, 2)) * side
        tree = cKDTree(pts, boxsize=side)
        dist, idx = tree.query(pts, k=4, workers=3)
        idx = idx.astype(np.int64)
        for kc in CONSTS:
            m, l, p = terms(n, side, kc[0], kc[1], pts, dist, idx)
            assert l >= m - 1e-15
            res[kc].append((m, l, p))
        if (s + 1) % 10 == 0:
            print('sample %d of %d, %.0f s' % (s + 1, ns, time.time() - t0), flush=True)
    for kc in CONSTS:
        a = np.array(res[kc])
        mean = a.mean(axis=0)
        se = a.std(axis=0, ddof=1) / np.sqrt(ns)
        print('kappa = %.2f, c = %+.2f: %d samples of %d points, seeds %d..%d' % (kc[0], kc[1], ns, n, seed0, seed0 + ns - 1))
        print('   E[M]  = %.7f +- %.7f' % (mean[0], se[0]))
        print('   E[Lr] = %.7f +- %.7f' % (mean[1], se[1]))
        print('   P(M > 0) = %.5f +- %.5f' % (mean[2], se[2]))


if __name__ == '__main__':
    main()
