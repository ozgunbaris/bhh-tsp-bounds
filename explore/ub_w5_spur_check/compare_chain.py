"""
compare_chain.py  Ng Ny ke  engine_table.npy  engine_g_verified  [sub tail]

1. own area formula against numerical quadrature;
2. own kappa-bar for span 1 against direct numerical integration of E|P_i - P_j| bound (Jensen form) -- no: kappa
   is compared with a Monte-Carlo-free recomputation by a second route (sum over sub-classes in a loop);
3. r(s) of the engine's table with own code: max, min, against the engine's g_verified;
4. exact minimisation over J against the threshold count rule;
5. own value iteration from V = 0: chain value.
Fixed: late family, w = 5, h^2 = 5, d = 2, E = 1, c0 = 0.1, step = 0.01, K = 256.
"""
import math
import sys
import time

import numpy as np
from scipy import integrate

import my_chain as mc

Ng, Ny, ke = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Vfile = sys.argv[4]
g_eng = float(sys.argv[5])
m = int(sys.argv[6]) if len(sys.argv) > 6 else 3
T = int(sys.argv[7]) if len(sys.argv) > 7 else 12
w, d, E = 5, 2, 1
h = math.sqrt(5.0)

# 1. area
rng = np.random.default_rng(7)
worst = 0.0
for _ in range(400):
    x1 = rng.random() * 1.5
    x2 = x1 + rng.random() * 1.5
    y1 = rng.random() * 1.2
    y2 = y1 + rng.random() * 2.5
    r2 = rng.random() * 9
    a = mc.area_rect_disc(x1, x2, y1, y2, r2)
    f = lambda u: min(max(math.sqrt(max(r2 - u * u, 0.0)) - y1, 0.0), y2 - y1)
    pts = [p for p in (math.sqrt(max(r2 - y2 * y2, 0)), math.sqrt(max(r2 - y1 * y1, 0))) if x1 < p < x2]
    b = integrate.quad(f, x1, x2, points=pts or None, epsabs=1e-13, epsrel=1e-13, limit=200)[0]
    worst = max(worst, abs(a - b))
print('area formula vs quadrature, 400 cases: largest difference %.2e' % worst)

t0 = time.time()
C = mc.classes(h, Ng, Ny, m, T)
ch = mc.Chain(C, w, d, E, ke, 0.1, 0.01, 256)
print('my automaton: %d live states, %d with a spur; tables built in %.1fs' %
      (ch.F, sum(1 for x in ch.ch1 if x), time.time() - t0), flush=True)

# 2. kappa-bar check by a second route for a few entries (loop over sub-classes and height sub-intervals)
worstk = 0.0
for k in (1, 3, 5):
    for _ in range(4):
        gaps = tuple(int(x) for x in rng.integers(0, Ng, size=k))
        b, bb = int(rng.integers(0, Ny)), int(rng.integers(0, Ny))
        tot = 0.0
        import itertools
        for combo in itertools.product(*[range(len(C['sub'][a])) for a in gaps]):
            wt = 1.0
            M = 0.0
            Vv = 0.0
            for a, i in zip(gaps, combo):
                om, mu, va = C['sub'][a][i]
                wt *= om
                M += mu
                Vv += va
            for u in range(m):
                for v in range(m):
                    Q = M * M + Vv + (C['ymid'][b][u] - C['ymid'][bb][v]) ** 2 + C['ytau2'][b] + C['ytau2'][bb]
                    tot += wt / (m * m) * math.sqrt(Q)
        worstk = max(worstk, abs(tot - ch.kap[k][gaps + (b, bb)]) / tot)
print('kappa-bar, second route, 12 entries: largest relative difference %.2e' % worstk)

# 3. engine table
Ve = np.load(Vfile)
Vm = mc.engine_to_mine(Ve, w, Ng, Ny, ch.F)
t0 = time.time()
r = ch.r(Vm)
print('own r(s) for the engine table: max %.15f min %.15f  (%.1fs)' % (r.max(), r.min(), time.time() - t0))
print('engine g_verified %.16f ; g_verified - own max r = %.3e' % (g_eng, g_eng - r.max()))
# 4. exact J
r2 = ch.r(Vm, exact_J=True)
print('exact minimisation over J: max %.15f ; largest |difference| to the threshold-count rule %.2e'
      % (r2.max(), np.abs(r2 - r).max()))
# without spurs, same table: shows the size of the spur gain on this grid
ch_ns = mc.Chain(C, w, d, E, ke, 0.1, 0.01, 256, spur=False)
rns = ch_ns.r(Vm)
print('same table without spur choices: max r %.12f' % rns.max())
# 5. own value iteration
t0 = time.time()
V, lo, hi, it = ch.value_iteration(tol=1e-11, maxsweeps=300)
print('own value iteration: %d sweeps, r in [%.15f, %.15f]  (%.1fs)' % (it, lo, hi, time.time() - t0))
print('engine g_verified - own chain value (upper end) = %.3e' % (g_eng - hi))
V2, lo2, hi2, it2 = ch_ns.value_iteration(tol=1e-11, maxsweeps=300)
print('own value iteration without spurs: %d sweeps, r in [%.15f, %.15f]' % (it2, lo2, hi2))
np.save(Vfile.replace('.npy', '_mine.npy'), V)
