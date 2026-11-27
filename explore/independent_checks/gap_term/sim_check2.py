"""Second simulation check of E^o[N_xi; C] <= Nbar_xi(C) on the cells with the most samples.

Same estimator as Part 2 of sim_check.py, with more samples, per-cell output and Nbar on the
grids 2^-6 and 2^-8.  Not verified; no bound uses it.
Usage: python3 sim_check2.py NSAMPLES SEED MINHITS
"""
import math
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.spatial import cKDTree

import gapcore as gc
import run_gap as rg

N2 = int(sys.argv[1])
rng = np.random.default_rng(int(sys.argv[2]))
minhits = int(sys.argv[3])
levels = [F(1, 1024), F(13, 128), F(39, 128)]
R = 11.5
cells = rg.enumerate_cells()
index = {tuple(int(v) for v in c): i for i, c in enumerate(cells)}
ncell = len(cells)
hits = np.zeros(ncell)
Nsum = np.zeros((len(levels), ncell))
Nsq = np.zeros((len(levels), ncell))
t0 = time.time()
batch = 50000
done = 0
while done < N2:
    nb = min(batch, N2 - done)
    cnt = rng.poisson(math.pi * R * R, size=nb)
    for s in range(nb):
        k = cnt[s]
        rr = R * np.sqrt(rng.random(k))
        th = 2 * math.pi * rng.random(k)
        pts = np.column_stack([rr * np.cos(th), rr * np.sin(th)])
        d = rr
        part = np.partition(d, 2)[:3]
        part.sort()
        d1, d2, d3 = part
        if d1 > 2.5 or d2 > 2.75 or d3 > 3.0:
            continue
        c = index.get((math.ceil(16 * d1) - 1, math.ceil(16 * d2) - 1, math.ceil(16 * d3) - 1))
        if c is None:
            continue
        hits[c] += 1
        rc = (float(levels[-1]) + rg.CC + 2 * rg.KAPPA * d3) / (1 - rg.KAPPA)
        cand = np.nonzero(d < rc)[0]
        tree = cKDTree(np.vstack([pts, [[0.0, 0.0]]]))
        dd, _ = tree.query(pts[cand], k=4)
        z = d[cand] - rg.KAPPA * (d3 + dd[:, 3]) - rg.CC
        for li, xi in enumerate(levels):
            nxi = int(np.sum(z < float(xi)))
            Nsum[li, c] += nxi
            Nsq[li, c] += nxi * nxi
    done += nb
    print(f'  {done} samples [{time.time() - t0:.0f}s]', flush=True)

sel = np.nonzero(hits >= minhits)[0]
print(f'{len(sel)} cells with at least {minhits} samples')
for li, xi in enumerate(levels):
    est = Nsum[li, sel] / N2
    se = np.sqrt(np.maximum(Nsq[li, sel] / N2 - est ** 2, 1e-30) / N2)
    out = {}
    for hexp in (6, 8):
        Nl, Nh, _, _ = rg.eval_cells(sel, cells, xi, hexp)
        out[hexp] = Nh
    z6 = (est - out[6]) / se
    z8 = (est - out[8]) / se
    print(f'xi = {xi}: mean z against Nbar(2^-6) {np.mean(z6):+.2f}, against Nbar(2^-8) {np.mean(z8):+.2f}; '
          f'max z {np.max(z6):+.2f} / {np.max(z8):+.2f}; mean estimate/Nbar {np.mean(est / out[6]):.4f} / '
          f'{np.mean(est / out[8]):.4f}; pooled (sum est - sum Nbar)/se {np.sum(est - out[8]) / math.sqrt(np.sum(se ** 2)):+.2f}')
    for i in np.argsort(-hits[sel])[:8]:
        c = sel[i]
        print(f'   cell {tuple(int(v) for v in cells[c])} hits {int(hits[c])}: estimate {est[i]:.6e} +- '
              f'{se[i]:.1e}, Nbar(2^-6) {out[6][i]:.6e}, Nbar(2^-8) {out[8][i]:.6e}')
print(f'done [{time.time() - t0:.0f}s]')
