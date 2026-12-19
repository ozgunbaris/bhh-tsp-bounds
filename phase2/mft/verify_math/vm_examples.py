r"""vm_examples.py (task verify_math): the counterexamples quoted in STATEMENT.md Section 4.2 and in the d2 summary,
recomputed with the independent functions of vm_tours.py, and the same sets for Mfc.5t and Mft.

1. Remark rem:joint(a) of the phase-1 paper: five points, kappa = 0.54, c = -0.08, the other points of cX far away.
2. The five-point set of mft/d2_values (check_example.log), whole set, kappa = 0.54, c = -0.08.
For each claim: C at every point, the right side of the claims inequality with the own group term and with the
phase-1 group term, the left side (smallest sum of w over the pairs outside a tour), and the whole bound against the
shortest tour.
usage: python3 vm_examples.py
"""
import math

import numpy as np

from vm_tours import claim, knn_local, is_group_of, delta_paths, ncl, held_karp

KAP, CC = 0.54, -0.08
SPECS = [('M', 0, 0.0, 0), ('MfT.3', 2, 0.3, 1), ('MfT.15', 2, 0.15, 1), ('Mfc.5t', 3, 0.5, 2), ('Mft', 0, 0.0, 2),
         ('Mfc.4', 3, 0.4, 1)]


def run(name, P):
    n = len(P)
    NB, d3 = knn_local(P, n)
    y = KAP * d3 + CC / 2
    D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))
    W = np.maximum(y[:, None] + y[None, :] - D, 0.0)
    np.fill_diagonal(W, 0.0)
    sw = W[np.triu_indices(n, 1)].sum()
    lhs = sw + held_karp(-W, n)
    Lmin = held_karp(D, n)
    Z = np.maximum(D - y[:, None] - y[None, :], 0.0)
    gap = 0.0
    for x in range(n):
        zz = sorted(Z[x, v] for v in range(n) if v != x)
        gap += 0.5 * (zz[0] + zz[1])
    fp = 0.0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if ncl(NB, a, b, c) >= 2:
                    fp += min(W[a, b], W[a, c], W[b, c])
    groups = []
    for x in range(n):
        g = is_group_of(NB, x)
        if g[0] == x:
            groups.append(g)
    print(f'{name}: n = {n}, closed groups {[list(g) for g in groups]}, sum of gamma over F+ = {fp:.10f}')
    print(f'  left side (sum w - max_H sum_H w) = {lhs:.10f}; shortest tour {Lmin:.10f}; '
          f'2 sum y - sum w + gaps = {2 * y.sum() - sw + gap:.10f}')
    Mv = np.array([claim(u, NB, W, 0, 0.0, 0) for u in range(n)])
    for (nm, sr, lam, pr) in SPECS:
        Cv = np.array([claim(u, NB, W, sr, lam, pr) for u in range(n)])
        own = fp + Cv.sum()
        p1 = fp + Cv.sum()
        for g in groups:
            dl = delta_paths(W, g)
            for t in range(4):
                tri = [g[(t + 1) % 4], g[(t + 2) % 4], g[(t + 3) % 4]]
                if ncl(NB, *tri) >= 2:
                    dl -= min(W[tri[0], tri[1]], W[tri[0], tri[2]], W[tri[1], tri[2]])
            own += dl - Cv[list(g)].sum()
            p1 += dl - Mv[list(g)].sum()
        whole_own = 2 * y.sum() - sw + own + gap
        whole_p1 = 2 * y.sum() - sw + p1 + gap
        print(f'  {nm:7s} C = [{", ".join(f"{v:.10f}" for v in Cv)}]')
        print(f'          own group term: RHS - LHS = {own - lhs:+.3e}, whole bound - shortest tour = {whole_own - Lmin:+.3e};'
              f'  phase-1 group term: RHS - LHS = {p1 - lhs:+.10f}, whole bound - shortest tour = {whole_p1 - Lmin:+.10f}')


if __name__ == '__main__':
    P1 = np.array([[-0.24, -0.455], [0.011, -0.096], [-0.332, 0.188], [0.186, -0.027], [-0.862, -0.265]])
    run('rem:joint(a)', P1)
    P2 = np.array([[-0.124747, 1.540963], [0.917851, 1.626146], [1.311983, 0.149130], [0.208477, 0.190972],
                   [2.491891, 2.085055]])
    run('d2 example', P2)
