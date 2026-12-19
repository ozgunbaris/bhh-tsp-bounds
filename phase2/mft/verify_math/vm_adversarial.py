r"""vm_adversarial.py (task verify_math): hill climbing against the inequalities tested by vm_tours.py.

For each start, a set X of n = 5, 6 or 7 points (cX = X) with a potential (P0 (0.54, -0.08) or free random y) or with
free w >= 0 is moved by random steps (positions, y values, or w entries); a step is kept when the objective does not
decrease.  Objective for a claim k: check 1 excess RHS_k - (sum w - max_H sum_H w), or check 2 excess (whole bound with
(1/2) sum A_X, potentials only).  A positive objective is a counterexample.  The controls of vm_tours.py are climbed
the same way to show that the search finds failures when they exist.
usage: nice -n 15 env NUMBA_NUM_THREADS=2 OMP_NUM_THREADS=2 NUMBA_CACHE_DIR=numba_cache python3 vm_adversarial.py NSTART NSTEP SEED
"""
import math
import sys
import time

import numpy as np
from numba import njit

from vm_tours import NCL, NVALID, NAMES, analyze, knn_local, gen_points


@njit(cache=True)
def build(P, n, ymode, yfree, Wfree, wfree):
    NB, d3 = knn_local(P, n)
    y = np.zeros(n)
    W = np.zeros((n, n))
    if wfree:
        for a in range(n):
            for b in range(n):
                W[a, b] = Wfree[a, b]
        return NB, y, W
    for i in range(n):
        y[i] = yfree[i] if ymode == 1 else 0.54 * d3[i] - 0.04
    for a in range(n):
        for b in range(a + 1, n):
            d = math.sqrt((P[a, 0] - P[b, 0]) ** 2 + (P[a, 1] - P[b, 1]) ** 2)
            v = y[a] + y[b] - d
            if v < 0.0:
                v = 0.0
            W[a, b] = v
            W[b, a] = v
    return NB, y, W


@njit(cache=True)
def objective(P, n, ymode, yfree, Wfree, wfree, k, chk, out):
    NB, y, W = build(P, n, ymode, yfree, Wfree, wfree)
    analyze(n, P, NB, y, W, not wfree, out)
    return out[k, chk], out[k, 3]


@njit(cache=True)
def climb(nstart, nstep, seed, k, chk, wfree, best, nposc):
    """best[0] largest objective found; best[1] largest objective among final states with sum C > 0;
    nposc[0] starts ending with sum C > 1e-6 and objective > -1e-9 (equality with a positive claim);
    nposc[1] starts with an objective > 1e-9 (failures)"""
    np.random.seed(seed)
    out = np.zeros((NCL, 4))
    for st in range(nstart):
        n = 5 + np.random.randint(3)
        P = gen_points(n, 2 if np.random.random() < 0.6 else np.random.randint(4))
        ymode = np.random.randint(2)
        side = math.sqrt(n)
        yfree = np.random.random(n) * 0.8
        Wfree = np.zeros((n, n))
        for a in range(n):
            for b in range(a + 1, n):
                v = np.random.exponential(0.5) if np.random.random() < 0.6 else 0.0
                Wfree[a, b] = v
                Wfree[b, a] = v
        f, cs = objective(P, n, ymode, yfree, Wfree, wfree, k, chk, out)
        for it in range(nstep):
            sc = side * 10.0 ** (-0.5 - 2.0 * np.random.random())
            P2 = P.copy()
            y2 = yfree.copy()
            W2 = Wfree.copy()
            r = np.random.random()
            if wfree:
                a = np.random.randint(n)
                b = np.random.randint(n)
                if a != b:
                    v = W2[a, b] + sc * np.random.standard_normal()
                    if v < 0.0:
                        v = 0.0
                    W2[a, b] = v
                    W2[b, a] = v
                if r < 0.3:
                    i = np.random.randint(n)
                    P2[i, 0] += sc * np.random.standard_normal()
                    P2[i, 1] += sc * np.random.standard_normal()
            else:
                if r < 0.5:
                    i = np.random.randint(n)
                    P2[i, 0] += sc * np.random.standard_normal()
                    P2[i, 1] += sc * np.random.standard_normal()
                elif r < 0.75 or ymode == 0:
                    for i in range(n):
                        P2[i, 0] += 0.3 * sc * np.random.standard_normal()
                        P2[i, 1] += 0.3 * sc * np.random.standard_normal()
                else:
                    i = np.random.randint(n)
                    y2[i] = max(0.0, y2[i] + sc * np.random.standard_normal())
            f2, cs2 = objective(P2, n, ymode, y2, W2, wfree, k, chk, out)
            # keep the step if the objective does not decrease; among ties prefer a larger claim sum
            if f2 > f + 1e-15 or (f2 >= f - 1e-15 and cs2 >= cs):
                P = P2
                yfree = y2
                Wfree = W2
                f = f2
                cs = cs2
        if f > best[0]:
            best[0] = f
        if cs > 1e-6 and f > best[1]:
            best[1] = f
        if cs > 1e-6 and f > -1e-9:
            nposc[0] += 1
        if f > 1e-9:
            nposc[1] += 1


if __name__ == '__main__':
    nstart = int(sys.argv[1])
    nstep = int(sys.argv[2])
    seed = int(sys.argv[3])
    t0 = time.time()
    print(f'hill climbing: {nstart} starts x {nstep} steps per claim and check, seed {seed}')
    print(f'{"claim":28s} {"check":>14s} {"max objective":>14s} {"max with C>0":>13s} {"tight, C>0":>10s} '
          f'{"failures":>9s}')
    for k in [4, 5, 1, 2, 8, 0, 9, 10, 11, 12, 13]:
        for chk, wfree, lab in [(0, False, 'claims (y)'), (1, False, 'whole bound'), (0, True, 'claims (w)')]:
            best = np.full(2, -1e300)
            nposc = np.zeros(2, np.int64)
            climb(nstart, nstep, seed + 1000 * k + 10 * chk + int(wfree), k, chk, wfree, best, nposc)
            tag = '' if k < NVALID else '  (control)'
            print(f'{NAMES[k]:28s} {lab:>14s} {best[0]:14.3e} {best[1]:13.3e} {nposc[0]:10d} {nposc[1]:9d}{tag}',
                  flush=True)
    print(f'total {time.time() - t0:.0f} s')
