"""Simulation checks of the formulas used by gapcore.py (not verified, no bound uses them).

Part 1: G(r1,r2,r3,tau;rho) of Lemma lem:Gform and the corners of P^o against a
        direct simulation of the defining events: counts of P + {u} in B(o,r)
        and of P + {o} in B(u,tau), u = (rho, 0).
Part 2: E^o[N_xi; C] <= Nbar_xi(C) (Proposition prop:gapcells) and P^o(C):
        simulated points P + {o}, d_k computed by sorting, gaps
        z(o,x) = (|x| - kappa (d3(o) + d3(x)) - c)_+ with d3(x) from a k-d tree.
Usage: python3 sim_check.py N1 N2 SEED
"""
import math
import sys
import time

import numpy as np
from scipy.spatial import cKDTree

import gapcore as gc
import run_gap as rg

N1 = int(sys.argv[1])
N2 = int(sys.argv[2])
rng = np.random.default_rng(int(sys.argv[3]))


def disk_points(n, R):
    """Poisson process of intensity 1 in B(o,R) for n samples: (xy, start offsets)"""
    cnt = rng.poisson(math.pi * R * R, size=n)
    tot = int(cnt.sum())
    rr = R * np.sqrt(rng.random(tot))
    th = 2 * math.pi * rng.random(tot)
    xy = np.column_stack([rr * np.cos(th), rr * np.sin(th)])
    off = np.concatenate([[0], np.cumsum(cnt)])
    return xy, off, cnt


def G_bounds(r1, r2, r3, tau, rho):
    tt = tau * tau
    t2lo = float(np.nextafter(tt, -np.inf)) if tau > 0 else 0.0
    t2hi = float(np.nextafter(tt, np.inf)) if tau > 0 else 0.0
    tab = [r1, r2, r3]
    ll = np.zeros(3)
    lh = np.zeros(3)
    ol = np.zeros(3)
    oh = np.zeros(3)
    for i, r in enumerate(tab):
        ll[i], lh[i], ol[i], oh[i] = gc._lens_entry(r, tau, rho, t2lo, t2hi)
    p2l = float(np.nextafter(gc.PI_LO * t2lo, -np.inf)) if tau > 0 else 0.0
    p2h = float(np.nextafter(gc.PI_HI * t2hi, np.inf)) if tau > 0 else 0.0
    # E for the largest radius
    i3 = int(np.argmax(tab))
    El = gc.expneg_lo(float(np.nextafter(oh[i3] + p2h, np.inf)))
    Eh = gc.expneg_hi(max(0.0, float(np.nextafter(ol[i3] + p2l, -np.inf))))
    big = max(tab)
    return gc.g_generic(r1, r2, r3, 0, 1, 2, ll, lh, ol, oh, rho, tau, p2l, p2h,
                        big, big, El, Eh, El, Eh, El, Eh)


t0 = time.time()
print('Part 1: G against the defining events')
cases = [(0.25, 0.5, 0.75, 0.6, 1.0), (0.0, 0.3125, 0.625, 1.1, 0.7), (0.5, 0.5, 1.0, 0.0, 1.2),
         (0.1875, 0.4375, 0.9375, 0.4, 0.3), (0.3125, 0.25, 0.8125, 0.9, 1.6),
         (0.25, 0.625, 0.5, 1.3, 0.9), (0.125, 0.375, 0.6875, 0.75, 0.75),
         (0.0625, 0.6875, 1.25, 1.8, 2.2), (0.4375, 0.5625, 1.0625, 0.2, 0.55),
         (0.375, 0.375, 0.375, 1.0, 0.5)]
worst1 = 0.0
for r1, r2, r3, tau, rho in cases:
    R = max(r3, rho + tau) + 0.05
    xy, off, cnt = disk_points(N1, R)
    d_o = np.hypot(xy[:, 0], xy[:, 1])
    d_u = np.hypot(xy[:, 0] - rho, xy[:, 1])
    seg = np.repeat(np.arange(N1), cnt)

    def count(mask):
        return np.bincount(seg[mask], minlength=N1)
    co1 = count(d_o <= r1) + (rho <= r1)
    co2 = count(d_o <= r2) + (rho <= r2)
    co3 = count(d_o <= r3) + (rho <= r3)
    cu = count(d_u <= tau) + (rho <= tau)
    ev = (co1 <= 0) & (co2 <= 1) & (co3 <= 2) & (cu <= 2)
    p = ev.mean()
    se = math.sqrt(max(p * (1 - p), 1e-12) / N1)
    lo, hi = G_bounds(r1, r2, r3, tau, rho)
    z = (p - 0.5 * (lo + hi)) / se
    worst1 = max(worst1, abs(z))
    print(f'  G{(r1, r2, r3, tau, rho)}: simulation {p:.5f} +- {se:.5f}, formula [{lo:.6f}, {hi:.6f}], '
          f'z = {z:+.2f}')
print(f'  largest |z| {worst1:.2f}')

print('Part 2: P^o(C) and E^o[N_xi; C] against Nbar_xi(C)')
levels = [rg.F(1, 1024), rg.F(13, 128), rg.F(39, 128)]
hexp = 6
R = 11.5
cells = rg.enumerate_cells()
index = {tuple(int(v) for v in c): i for i, c in enumerate(cells)}
ncell = len(cells)
hits = np.zeros(ncell)
Nsum = np.zeros((len(levels), ncell))
Nsq = np.zeros((len(levels), ncell))
batch = 20000
done = 0
while done < N2:
    nb = min(batch, N2 - done)
    xy, off, cnt = disk_points(nb, R)
    for s in range(nb):
        pts = xy[off[s]:off[s + 1]]
        d = np.hypot(pts[:, 0], pts[:, 1])
        order = np.argsort(d)
        d1, d2, d3 = d[order[0]], d[order[1]], d[order[2]]
        if d1 > 2.5 or d2 > 2.75 or d3 > 3.0:
            continue
        key = (math.ceil(16 * d1) - 1, math.ceil(16 * d2) - 1, math.ceil(16 * d3) - 1)
        c = index.get(key)
        if c is None:
            continue
        hits[c] += 1
        allp = np.vstack([pts, [[0.0, 0.0]]])
        rc = (float(levels[-1]) + rg.CC + 2 * rg.KAPPA * d3) / (1 - rg.KAPPA)
        cand = np.nonzero(d < rc)[0]
        tree = cKDTree(allp)
        dd, _ = tree.query(pts[cand], k=4)
        d3x = dd[:, 3]
        z = d[cand] - rg.KAPPA * (d3 + d3x) - rg.CC
        for li, xi in enumerate(levels):
            nxi = int(np.sum(z < float(xi)))
            Nsum[li, c] += nxi
            Nsq[li, c] += nxi * nxi
    done += nb
    print(f'  {done} samples [{time.time() - t0:.0f}s]', flush=True)

Pl, Ph = gc.cell_probs(cells[:, 0], cells[:, 1], cells[:, 2], rg.WID)
sel = np.nonzero(hits >= 400)[0]
zP = (hits[sel] / N2 - 0.5 * (Pl[sel] + Ph[sel])) / np.sqrt(0.5 * (Pl[sel] + Ph[sel]) / N2)
print(f'  P(C): {len(sel)} cells with >= 400 hits, largest |z| {np.max(np.abs(zP)):.2f}')
for li, xi in enumerate(levels):
    Nl, Nh, th, st = rg.eval_cells(sel, cells, xi, hexp)
    est = Nsum[li, sel] / N2
    var = Nsq[li, sel] / N2 - est ** 2
    se = np.sqrt(np.maximum(var, 1e-30) / N2)
    zz = (est - Nh) / se
    ratio = est / np.maximum(Nh, 1e-300)
    good = Nh > 1e-6
    print(f'  xi = {xi}: {len(sel)} cells, largest (estimate - Nbar_hi)/se {np.max(zz):+.2f}, '
          f'median estimate/Nbar {np.median(ratio[good]):.4f}, '
          f'cells with estimate above Nbar by more than 4 se: {int(np.sum(zz > 4))}')
print(f'done [{time.time() - t0:.0f}s]')
