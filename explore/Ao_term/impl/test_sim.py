"""Simulation test of the verified cell quantities (estimates only; the reference is a Monte Carlo mean).

Palm sample: explore/Ao_term/design/sim_store.py (tori of 250,000 points, kappa, c the doubles of 0.54, -0.08;
z to the 40 nearest points, exact up to z = 0.6).  For selected cells C of the partition with widths 1/16:
  P(C):          verified [P_lo, P_hi] against the sample frequency;
  E[N_t ; C]:    verified upper sums (finite part + tail) at h = ks = 2^-6, 2^-7, 2^-8 against the sample mean
                 of N_t 1_C (must lie above it up to 3.5 standard errors and approach it as h decreases);
  level value:   for the cells selected by the verified level computation at t = 1/128 (h = 2^-7), the sample
                 value of sum_C [P(C) - E[N_t;C]/2] must be at least the verified b_j (up to 3.5 SE), and the
                 sample mean of (1 - N_t/2)_+ must be at least that sample sum (pointwise inequality).
Standard errors from the means of the separate tori (batch means).

usage: python3 test_sim.py sample.npz
"""
import os
import sys
import math
from fractions import Fraction as Fr
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aogrid import vtable  # noqa: E402
from aoverified import cell_probs_v, level_E_v, level_value_v  # noqa: E402
from aofloat import cell_probs_f, level_E_f  # noqa: E402
from run_ao import partition, dcut_and_tail  # noqa: E402

Sm = np.load(sys.argv[1])
r = Sm['r']; z = Sm['z']
n = len(r); ntor = 8; per = n // ntor
assert Sm['ok'].all()
print(f'sample: {n} points in {ntor} tori', flush=True)
tor = np.arange(n) // per


def est(x):
    """mean over all points and batch-means standard error"""
    m = np.bincount(tor, weights=x, minlength=ntor) / per
    return m.mean(), m.std(ddof=1) / math.sqrt(ntor)


W = 256
A, B, S, mask = partition(W, W, W)
P = cell_probs_f(A, B, S, mask)
Plo, Phi = cell_probs_v(A, B, S, mask)
# cells: largest float values at t = 1/128 (h = 2^-6) and random cells with P > 1e-3
t = Fr(1, 128)
dcut, Tk = dcut_and_tail(t, S, 64)
Fv = vtable(t, 64, int(dcut.max() // 64) + 2)
Ef = level_E_f(Fv, 64, 64, A, B, S, mask & (P > 1e-12), dcut)
val = P - (Ef + Tk[None, None, :]) / 2
idx = np.argsort(-val.ravel())[:6]
rng = np.random.default_rng(3)
big = np.flatnonzero((P.ravel() > 1e-3))
idx = list(idx) + list(rng.choice(big, 6, replace=False))
cells = [np.unravel_index(q, P.shape) for q in idx]
worst = 0.0; worstc = 0.0; nfail = 0
for (i, j, k) in cells:
    a0, a1, b0, b1, s0, s1 = (x / 4096 for x in (A[i], A[i + 1], B[j], B[j + 1], S[k], S[k + 1]))
    inC = (r[:, 0] >= a0) & (r[:, 0] < a1) & (r[:, 1] >= b0) & (r[:, 1] < b1) & (r[:, 2] > s0) & (r[:, 2] <= s1)
    pm, pse = est(inC.astype(float))
    zp = (pm - Phi[i, j, k]) / pse if pm > Phi[i, j, k] else ((Plo[i, j, k] - pm) / pse if pm < Plo[i, j, k] else 0.0)
    ok = zp < 3.5
    nfail += not ok
    print(f'cell r1 [{a0:.4f},{a1:.4f}) r2 [{b0:.4f},{b1:.4f}) D_o ({s0:.4f},{s1:.4f}]: P verified [{Plo[i,j,k]:.6f},'
          f' {Phi[i,j,k]:.6f}], sample {pm:.6f} +- {pse:.6f} {"ok" if ok else "FAIL"}', flush=True)
    one = np.zeros_like(mask); one[i, j, k] = True
    for tt in (Fr(1, 128), Fr(1, 16), Fr(1, 8)):
        Nt = (z[inC] < float(tt)).sum(1)
        x = np.zeros(n); x[inC] = Nt
        em, ese = est(x)
        ups = []
        for h in (64, 32, 16):
            dc, T = dcut_and_tail(tt, S, h)
            Fv = vtable(tt, h, int(dc.max() // h) + 2)
            E = level_E_v(Fv, h, h, A, B, S, one, dc)
            ups.append(E[i, j, k] + T[k])
        zz = (em - ups[-1]) / ese
        worst = max(worst, zz)
        # conditional mean E[N_t | C]: sample ratio (batch means of the per-torus ratios) against E_hi / P(C)
        num = np.bincount(tor, weights=x, minlength=ntor); den = np.bincount(tor, weights=inC.astype(float), minlength=ntor)
        rat = num / den
        cm, cse = rat.mean(), rat.std(ddof=1) / math.sqrt(ntor)
        cz = (cm - ups[-1] / Plo[i, j, k]) / cse
        worstc = max(worstc, cz)
        ok = zz < 3.5 and cz < 3.5 and ups[0] >= ups[1] >= ups[2]
        nfail += not ok
        print(f'    t {float(tt):.5f}: E sample {em:.6f} +- {ese:.6f}; upper sums h=2^-6 {ups[0]:.6f}, 2^-7 '
              f'{ups[1]:.6f}, 2^-8 {ups[2]:.6f}  excess at 2^-8 {(ups[2]-em)/ese:+.1f} SE; E[N|C] sample {cm:.4f} +- '
              f'{cse:.4f}, bound {ups[-1] / Plo[i, j, k]:.4f} ({-cz:+.1f} SE) {"ok" if ok else "FAIL"}', flush=True)
# P(C) against a direct simulation of (r1, r2, r3): pi r_i^2 are the first three points of a unit Poisson
# process on (0, inf), i.e. partial sums of three standard exponentials
rng2 = np.random.default_rng(11)
cnt = np.zeros(len(cells)); NN = 0
for rep in range(20):
    Ex = rng2.exponential(size=(5_000_000, 3)).cumsum(1)
    rr = np.sqrt(Ex / math.pi)
    for q, (i, j, k) in enumerate(cells):
        cnt[q] += ((rr[:, 0] >= A[i] / 4096) & (rr[:, 0] < A[i + 1] / 4096) & (rr[:, 1] >= B[j] / 4096)
                   & (rr[:, 1] < B[j + 1] / 4096) & (rr[:, 2] > S[k] / 4096) & (rr[:, 2] <= S[k + 1] / 4096)).sum()
    NN += 5_000_000
zmax = 0.0
for q, (i, j, k) in enumerate(cells):
    p = cnt[q] / NN; se = math.sqrt(p / NN)
    zq = max(0.0, (p - Phi[i, j, k]) / se, (Plo[i, j, k] - p) / se)
    zmax = max(zmax, zq)
nfail += zmax >= 3.5
print(f'P(C) of the {len(cells)} cells against {NN} direct samples of (r1, r2, r3): largest deviation {zmax:.2f} SE',
      flush=True)
# level value at t = 1/128, h = 2^-7, all cells with positive float value as candidates
t = Fr(1, 128); h = 32
dc, T = dcut_and_tail(t, S, h)
Fv = vtable(t, h, int(dc.max() // h) + 2)
cand = mask & (P > 1e-12) & (val > -1e-9)
E = level_E_v(Fv, h, h, A, B, S, cand, dc)
bj, npos, pos = level_value_v(Plo, E, T, cand)
key = np.full(n, -1, np.int64)
ia = np.searchsorted(A, r[:, 0] * 4096, side='right') - 1
jb = np.searchsorted(B, r[:, 1] * 4096, side='right') - 1
ks_ = np.searchsorted(S, r[:, 2] * 4096, side='left') - 1
inside = (ia >= 0) & (ia < len(A) - 1) & (jb >= 0) & (jb < len(B) - 1) & (ks_ >= 0) & (ks_ < len(S) - 1)
sel = np.zeros(n, bool)
sel[inside] = pos[ia[inside], jb[inside], ks_[inside]]
Nt = (z < float(t)).sum(1)
lin = np.where(sel, 1.0 - Nt / 2.0, 0.0)
lm, lse = est(lin)
fm, fse = est(np.clip(1.0 - Nt / 2.0, 0, None))
ok1 = (bj - lm) / lse < 3.5
ok2 = fm >= lm and np.all(np.clip(1.0 - Nt / 2.0, 0, None) >= lin)
nfail += (not ok1) + (not ok2)
print(f'level t = 1/128, h = 2^-7: verified b_j = {bj:.7f} over {npos} cells; sample value of the same cells '
      f'{lm:.7f} +- {lse:.7f} ({"ok" if ok1 else "FAIL"}); sample f(t) = {fm:.7f} +- {fse:.7f}, pointwise '
      f'(1-N/2)_+ >= (1-N/2) 1_S: {"ok" if ok2 else "FAIL"}', flush=True)
print(f'RESULT: {nfail} failures; largest excess of a sample mean over its verified upper sum {worst:+.2f} SE; '
      f'of a sample conditional mean over the bound for E[N_t | C] {worstc:+.2f} SE')
