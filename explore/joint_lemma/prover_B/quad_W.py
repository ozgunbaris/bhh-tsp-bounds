"""
quad_W.py: Monte Carlo quadrature of the shape integrals (ordinary floating point, not verified)
    V4'  = (pi/2) int_D4 int_0^inf r^6 Delta*(-c/r; v,z)            exp(-r^2 U4(v,z)) dr dv dz
    MG   = (pi/2) int_D4 int_0^inf r^6 sum_x M*_x(-c/r; v,z)         exp(-r^2 U4(v,z)) dr dv dz
    W    = V4' - MG
MG is the mean of M(o) over the points o that lie in a closed group, E^o[M(o) 1{Q(o) closed group}].
Shapes: o = (0,0), e1 = (1,0), v, z with all six distances <= 1 (the set D4 of the groups draft).
Excesses of the group of size r: r (a_e - s)_+ with s = -c/r and
    a_01 = 2 kappa - 1, a_vz = kappa (mu_v + mu_z) - l_vz, a_iv = kappa (1 + mu_v) - l_iv, a_iz = kappa (1 + mu_z) - l_iz.
Delta* = min over the 12 paths of the sum - the smallest excess of T_0 = {e1,v,z} if o is the farthest point of v
or z - the smallest excess of T_1 = {o,v,z} if e1 is the farthest point of v or z.
M*_x = (1/2) [ min over p != p' of ( w(x,p) - w(p,p') ) ]_+ .
U4 = area of B(o,1) u B(e1,1) u B(v,mu_v) u B(z,mu_z), from the arcs of the boundary (Green's formula).
v and z are uniform in the box [0,1] x [-sqrt3/2, sqrt3/2] (area sqrt3, so the volume factor is 3).
The r-integral uses Gauss-Legendre nodes on [0, RMAX] for c < 0 and the closed form for c = 0.
Usage: python3 quad_W.py KAPPA C NSAMPLES NBATCH SEED [NODES]
"""
import itertools
import json
import math
import sys
import time

import numpy as np
from numba import njit, prange

PID = np.array([[-1, 0, 1, 2], [0, -1, 3, 4], [1, 3, -1, 5], [2, 4, 5, -1]], dtype=np.int64)
_paths = []
for perm in itertools.permutations(range(4)):
    if perm[0] < perm[-1]:
        _paths.append([PID[perm[0], perm[1]], PID[perm[1], perm[2]], PID[perm[2], perm[3]]])
PATHS = np.array(_paths, dtype=np.int64)
# ordered pairs (p, p') for M*_x: near pair (x,p), opposite pair (p,p')
_mp = np.zeros((4, 6, 2), dtype=np.int64)
for x in range(4):
    k = 0
    others = [p for p in range(4) if p != x]
    for p in others:
        for q in others:
            if p != q:
                _mp[x, k, 0] = PID[x, p]
                _mp[x, k, 1] = PID[p, q]
                k += 1
MP = _mp


@njit(cache=True)
def union_area(cx, cy, r):
    n = cx.shape[0]
    total = 0.0
    angs = np.empty(2 * n)
    for i in range(n):
        inside = False
        for j in range(n):
            if j == i:
                continue
            d = math.hypot(cx[j] - cx[i], cy[j] - cy[i])
            if d + r[i] <= r[j]:
                if d + r[i] < r[j] or j < i:
                    inside = True
                    break
        if inside:
            continue
        m = 0
        for j in range(n):
            if j == i:
                continue
            dx = cx[j] - cx[i]
            dy = cy[j] - cy[i]
            d = math.hypot(dx, dy)
            if d >= r[i] + r[j] or d + r[j] <= r[i]:
                continue
            phi = math.atan2(dy, dx)
            ca = (d * d + r[i] * r[i] - r[j] * r[j]) / (2.0 * d * r[i])
            if ca > 1.0:
                ca = 1.0
            if ca < -1.0:
                ca = -1.0
            a = math.acos(ca)
            t1 = phi - a
            t2 = phi + a
            t1 = t1 % (2 * math.pi)
            t2 = t2 % (2 * math.pi)
            angs[m] = t1
            angs[m + 1] = t2
            m += 2
        if m == 0:
            total += math.pi * r[i] * r[i]
            continue
        a_s = np.sort(angs[:m])
        for k in range(m):
            th1 = a_s[k]
            th2 = a_s[k + 1] if k + 1 < m else a_s[0] + 2 * math.pi
            if th2 - th1 <= 0.0:
                continue
            tm = 0.5 * (th1 + th2)
            px = cx[i] + r[i] * math.cos(tm)
            py = cy[i] + r[i] * math.sin(tm)
            cov = False
            for j in range(n):
                if j == i:
                    continue
                if math.hypot(px - cx[j], py - cy[j]) < r[j]:
                    cov = True
                    break
            if not cov:
                total += 0.5 * (r[i] * r[i] * (th2 - th1)
                                + r[i] * (cx[i] * (math.sin(th2) - math.sin(th1))
                                          - cy[i] * (math.cos(th2) - math.cos(th1))))
    return total


@njit(cache=True)
def shape_terms(kappa, s, a, hasT0, hasT1, out):
    """out[0] = Delta*(s), out[1] = sum_x M*_x(s) for the excesses (a_e - s)_+."""
    w = np.empty(6)
    for e in range(6):
        t = a[e] - s
        w[e] = t if t > 0.0 else 0.0
    g = 1e300
    for p in range(12):
        t = w[PATHS[p, 0]] + w[PATHS[p, 1]] + w[PATHS[p, 2]]
        if t < g:
            g = t
    sub = 0.0
    if hasT0:
        sub += min(w[3], min(w[4], w[5]))
    if hasT1:
        sub += min(w[1], min(w[2], w[5]))
    msum = 0.0
    for x in range(4):
        mn = 1e300
        for k in range(6):
            t = w[MP[x, k, 0]] - w[MP[x, k, 1]]
            if t < mn:
                mn = t
        if mn > 0.0:
            msum += 0.5 * mn
    out[0] = g - sub
    out[1] = msum


@njit(parallel=True, cache=True)
def run(kappa, c, V, Z, nodes, weights, res):
    N = V.shape[0]
    h = math.sqrt(3.0) / 2.0
    for k in prange(N):
        vx = V[k, 0]; vy = V[k, 1]; zx = Z[k, 0]; zy = Z[k, 1]
        l0v = math.hypot(vx, vy); l1v = math.hypot(vx - 1.0, vy)
        l0z = math.hypot(zx, zy); l1z = math.hypot(zx - 1.0, zy)
        lvz = math.hypot(vx - zx, vy - zy)
        res[k, 0] = 0.0; res[k, 1] = 0.0; res[k, 2] = 0.0
        if l0v > 1.0 or l1v > 1.0 or l0z > 1.0 or l1z > 1.0 or lvz > 1.0:
            continue
        res[k, 2] = 1.0
        # farthest points: 0 = o, 1 = e1, 2 = the other of v, z
        muv = l0v; fv = 0
        if l1v > muv:
            muv = l1v; fv = 1
        if lvz > muv:
            muv = lvz; fv = 2
        muz = l0z; fz = 0
        if l1z > muz:
            muz = l1z; fz = 1
        if lvz > muz:
            muz = lvz; fz = 2
        a = np.empty(6)
        a[0] = 2 * kappa - 1.0
        a[1] = kappa * (1.0 + muv) - l0v
        a[2] = kappa * (1.0 + muz) - l0z
        a[3] = kappa * (1.0 + muv) - l1v
        a[4] = kappa * (1.0 + muz) - l1z
        a[5] = kappa * (muv + muz) - lvz
        hasT0 = (fv == 0) or (fz == 0)
        hasT1 = (fv == 1) or (fz == 1)
        cx = np.array([0.0, 1.0, vx, zx]); cy = np.array([0.0, 0.0, vy, zy])
        rr = np.array([1.0, 1.0, muv, muz])
        U = union_area(cx, cy, rr)
        out = np.empty(2)
        if c == 0.0:
            shape_terms(kappa, 0.0, a, hasT0, hasT1, out)
            fac = 0.5 * math.gamma(3.5) * U ** (-3.5)
            res[k, 0] = out[0] * fac
            res[k, 1] = out[1] * fac
        else:
            s0 = 0.0; s1 = 0.0
            for q in range(nodes.shape[0]):
                r = nodes[q]
                shape_terms(kappa, -c / r, a, hasT0, hasT1, out)
                f = weights[q] * r ** 6 * math.exp(-r * r * U)
                s0 += f * out[0]
                s1 += f * out[1]
            res[k, 0] = s0
            res[k, 1] = s1


def main():
    kappa = float(sys.argv[1]); c = float(sys.argv[2])
    N = int(sys.argv[3]); NB = int(sys.argv[4]); seed = int(sys.argv[5])
    nn = int(sys.argv[6]) if len(sys.argv) > 6 else 96
    RMAX = 3.5
    x, wq = np.polynomial.legendre.leggauss(nn)
    nodes = 0.5 * RMAX * (x + 1.0)
    weights = 0.5 * RMAX * wq
    rng = np.random.default_rng(seed)
    h = math.sqrt(3.0) / 2.0
    t0 = time.time()
    batch = []
    for b in range(NB):
        V = np.column_stack([rng.random(N), (rng.random(N) * 2 - 1) * h])
        Z = np.column_stack([rng.random(N), (rng.random(N) * 2 - 1) * h])
        res = np.zeros((N, 3))
        run(kappa, c, V, Z, nodes, weights, res)
        # integral over the 4-dimensional box of volume 3, times pi/2
        batch.append([3.0 * (math.pi / 2) * res[:, 0].mean(), 3.0 * (math.pi / 2) * res[:, 1].mean(),
                      3.0 * res[:, 2].mean()])
    bt = np.array(batch)
    m = bt.mean(0)
    se = bt.std(0, ddof=1) / np.sqrt(NB)
    out = dict(kappa=kappa, c=c, N=N, NB=NB, seed=seed, nodes=nn, seconds=round(time.time() - t0, 1),
               V4=(m[0], se[0]), MG=(m[1], se[1]), W=(m[0] - m[1], float(np.std(bt[:, 0] - bt[:, 1], ddof=1) / np.sqrt(NB))),
               volume_D4=(m[2], se[2]))
    print(json.dumps(out, indent=1))
    with open(f'logs/quad_W_{kappa}_{c}_{N}x{NB}_{seed}_n{nn}.json', 'w') as fh:
        json.dump(out, fh, indent=1)


if __name__ == '__main__':
    main()
