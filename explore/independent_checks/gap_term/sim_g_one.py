"""Repeat of one case of Part 1 of sim_check.py with more samples (not verified).
Usage: python3 sim_g_one.py N SEED r1 r2 r3 tau rho"""
import math
import sys

import numpy as np

import gapcore as gc

N = int(sys.argv[1])
rng = np.random.default_rng(int(sys.argv[2]))
r1, r2, r3, tau, rho = (float(x) for x in sys.argv[3:8])
R = max(r3, rho + tau) + 0.05
tot = 0
hit = 0
while tot < N:
    nb = min(500000, N - tot)
    cnt = rng.poisson(math.pi * R * R, size=nb)
    m = int(cnt.sum())
    rr = R * np.sqrt(rng.random(m))
    th = 2 * math.pi * rng.random(m)
    x = rr * np.cos(th)
    y = rr * np.sin(th)
    du = np.hypot(x - rho, y)
    seg = np.repeat(np.arange(nb), cnt)
    def count(mask):
        return np.bincount(seg[mask], minlength=nb)
    ev = ((count(rr <= r1) + (rho <= r1) <= 0) & (count(rr <= r2) + (rho <= r2) <= 1) &
          (count(rr <= r3) + (rho <= r3) <= 2) & (count(du <= tau) + (rho <= tau) <= 2))
    hit += int(ev.sum())
    tot += nb
p = hit / tot
se = math.sqrt(p * (1 - p) / tot)
tt = tau * tau
t2lo, t2hi = float(np.nextafter(tt, -np.inf)), float(np.nextafter(tt, np.inf))
tab = [r1, r2, r3]
ll = np.zeros(3); lh = np.zeros(3); ol = np.zeros(3); oh = np.zeros(3)
for i, r in enumerate(tab):
    ll[i], lh[i], ol[i], oh[i] = gc._lens_entry(r, tau, rho, t2lo, t2hi)
p2l = float(np.nextafter(gc.PI_LO * t2lo, -np.inf))
p2h = float(np.nextafter(gc.PI_HI * t2hi, np.inf))
i3 = int(np.argmax(tab))
El = gc.expneg_lo(float(np.nextafter(oh[i3] + p2h, np.inf)))
Eh = gc.expneg_hi(max(0.0, float(np.nextafter(ol[i3] + p2l, -np.inf))))
big = max(tab)
lo, hi = gc.g_generic(r1, r2, r3, 0, 1, 2, ll, lh, ol, oh, rho, tau, p2l, p2h, big, big, El, Eh, El, Eh, El, Eh)
print(f'G{(r1, r2, r3, tau, rho)}: simulation {p:.6f} +- {se:.6f} ({tot} samples), formula [{lo:.7f}, {hi:.7f}], z = {(p - 0.5 * (lo + hi)) / se:+.2f}')
