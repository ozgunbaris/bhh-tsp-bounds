"""
Reviewer's simulation of Mbar = E^o[M(o)] from Definition "deg"(c) of the draft (numpy and scipy only).
n uniform points on a torus of area n; y = kappa d3 + c/2; w(u,v) = (y(u) + y(v) - |u-v|)_+;
M(u) = (1/2) (min over ordered pairs p != p' of N3(u) of [w(u,p) - w(p,p')])_+.
Also prints the share of Mbar that comes from levels eta = x/(2 kappa D) above 0.3, where x runs over (0, 2M).
Usage: python3 rev_sim.py n batches seed
"""
import sys, time
import numpy as np
from scipy.spatial import cKDTree
n = int(sys.argv[1]); nb = int(sys.argv[2]); seed = int(sys.argv[3])
CONSTS = ((0.5, 0.0), (0.54, -0.08))
rng = np.random.default_rng(seed)
side = np.sqrt(n)
means = {cst: [] for cst in CONSTS}
above = {cst: [] for cst in CONSTS}
pos = {cst: [] for cst in CONSTS}
t0 = time.time()
for b in range(nb):
    pts = rng.random((n, 2)) * side
    tree = cKDTree(pts, boxsize=side)
    dist, idx = tree.query(pts, k=4, workers=2)
    d3 = dist[:, 3]
    nbr = idx[:, 1:4]
    dn_ = dist[:, 1:4]
    P = pts[nbr]                                    # (n, 3, 2)
    lam = np.zeros((n, 3, 3))
    for i in range(3):
        for j in range(i + 1, 3):
            d = P[:, i, :] - P[:, j, :]
            d -= side * np.round(d / side)
            lam[:, i, j] = lam[:, j, i] = np.hypot(d[:, 0], d[:, 1])
    d3n = d3[nbr]                                   # (n, 3)
    for (kappa, c) in CONSTS:
        w_u = np.maximum(kappa * (d3[:, None] + d3n) + c - dn_, 0.0)
        m = np.full(n, np.inf)
        for i in range(3):
            for j in range(3):
                if i != j:
                    w_ij = np.maximum(kappa * (d3n[:, i] + d3n[:, j]) + c - lam[:, i, j], 0.0)
                    m = np.minimum(m, w_u[:, i] - w_ij)
        twoM = np.maximum(m, 0.0)
        means[(kappa, c)].append(0.5 * twoM.mean())
        pos[(kappa, c)].append((twoM > 0).mean())
        # part of M above the level eta = 0.3: (1/2) (2M - 2 kappa D 0.3)_+
        above[(kappa, c)].append(0.5 * np.maximum(twoM - 0.6 * kappa * d3, 0.0).mean())
    print('batch %d done, %.0f s' % (b + 1, time.time() - t0), flush=True)
for cst in CONSTS:
    a = np.array(means[cst])
    print('kappa=%r c=%r: Mbar = %.7f +- %.7f (standard error over %d batches of %d points); share of points with M > 0: %.4f; '
          'part above eta = 0.3: %.3e (%.2e of the mean)'
          % (cst[0], cst[1], a.mean(), a.std(ddof=1) / np.sqrt(nb), nb, n, np.mean(pos[cst]), np.mean(above[cst]), np.mean(above[cst]) / a.mean()))
