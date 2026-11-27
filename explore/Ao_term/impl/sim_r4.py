"""Simulation estimate (not a bound) of the gain from adding the fourth-neighbour distance r4 to the cells of
method (b).  Palm sample as in explore/Ao_term/design/sim_store.py (tori of N points, intensity 1, kappa and c
the doubles of 0.54, -0.08, z to the 40 nearest points), plus r4.  For levels t = j/128 the Jensen partition
value sum over selected cells of [P(C) - E[N_t; C]/2] is estimated with cells chosen on half of the tori and
evaluated on the other half (cross-fitting, both ways), for cells in (r1, r2, r3) and in (r1, r2, r3, r4) of
width w; 'oracle' chooses and evaluates on the same points (biased upwards).

usage: python3 sim_r4.py N ntori seed width
"""
import sys
import math
import numpy as np
from scipy.spatial import cKDTree

KAPPA = 0.54
C = -0.08
K = 40
N = int(sys.argv[1]); ntori = int(sys.argv[2]); seed = int(sys.argv[3]); w = float(sys.argv[4])
rng = np.random.default_rng(seed)
R, Z, T = [], [], []
for tor in range(ntori):
    L = math.sqrt(N)
    P = rng.uniform(0.0, L, size=(N, 2))
    tree = cKDTree(P, boxsize=L)
    d, idx = tree.query(P, k=K + 1, workers=2)
    d = d[:, 1:]; idx = idx[:, 1:]
    y = KAPPA * d[:, 2] + C / 2.0
    z = np.clip(d - y[:, None] - y[idx], 0.0, None)
    ok = d[:, -1] - y - y.max() >= 0.5           # exact counts N_t for t <= 0.5
    nbad = int((~ok).sum())
    if nbad:
        print(f'torus {tor}: {nbad} points without exact N_t up to t = 0.5 (kept; estimate only)', flush=True)
    R.append(d[:, :4].copy()); Z.append(z.astype(np.float32)); T.append(np.full(N, tor))
r = np.concatenate(R); z = np.concatenate(Z); tor = np.concatenate(T)
n = len(r)
half = tor < ntori // 2


def key(cols):
    k = np.zeros(n, np.int64)
    for c in cols:
        k = k * 1000 + np.minimum((c / w).astype(np.int64), 999)
    return np.unique(k, return_inverse=True)[1]


parts = {'r1 r2 r3': key([r[:, 0], r[:, 1], r[:, 2]]), 'r1 r2 r3 r4': key([r[:, 0], r[:, 1], r[:, 2], r[:, 3]])}
res = {p: [0.0, 0.0] for p in parts}
dt = 1 / 128
for j in range(1, 65):
    t = j * dt
    g = 1.0 - (z < t).sum(1) / 2.0
    for p, cl in parts.items():
        m = cl.max() + 1
        sA = np.bincount(cl[half], g[half], m); sB = np.bincount(cl[~half], g[~half], m)
        res[p][0] += dt * ((sB * (sA > 0)).sum() + (sA * (sB > 0)).sum()) / n
        res[p][1] += dt * np.clip(sA + sB, 0, None).sum() / n
print(f'{n} points, width {w}: cross-fitted / oracle right-endpoint sums with dt = 1/128')
for p, (cf, orc) in res.items():
    print(f'   {p:14s} cross-fitted {cf:.6f}   oracle {orc:.6f}')
