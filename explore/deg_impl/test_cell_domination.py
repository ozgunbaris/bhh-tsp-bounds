"""
Numerical test of the inclusion step of Proposition "cells" (draft_section_degree.tex): the probability of the
cell event E' is at most the probability of the event {2M >= x} at every point of the cell.

For a random cell (squares A1, A2 of side h, level cell [z0, z1], size bin [D0, D1] for c < 0) the script takes
the radii and count limits of the cell event from verified_deg.single_cell.  For random points of the cell
(xi1 in A1, xi2 in A2, both in the unit disk, a level eta in [z0, z1], a size D in the bin) it evaluates, in
ordinary floating point and for this fixed size D,
    P_D(E')            with the radii and limits of the cell, disks at the centres of the squares, and
    P_D(2M > x)        at the point, with sigma_j = 2 eta + rho_j/kappa - 1 - c/(kappa D), sigmabar_j = 1 + beta_j/kappa - 2 eta,
both as signed sums of eight terms (deg_float.window_sum with a fixed size).  The first must not exceed the second.
Control: with radii of the cell event taken at the centres of the squares (no margins) the inequality must fail
for some points; the script reports the number of such failures and stops with an error if there is none.

Usage: python3 test_cell_domination.py ncells npoints seed
"""
import sys
import math
import numpy as np
import verified_deg as V
import deg_float as F


def main():
    ncells = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    npts = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 9
    rng = np.random.default_rng(seed)
    info = np.zeros(13)
    work = F.make_work()
    px = np.zeros(3); py = np.zeros(3); rl = np.zeros(3); ru = np.zeros(3)
    kl = np.zeros(3, np.int64); ku = np.zeros(3, np.int64)
    cx = np.zeros(3); cy = np.zeros(3); crl = np.zeros(3); cru = np.zeros(3)
    ckl = np.zeros(3, np.int64); cku = np.zeros(3, np.int64)
    stat = {False: dict(cells=0, pts=0, viol=0, worst=0.0, ctrl=0, slack=0.0), True: dict(cells=0, pts=0, viol=0, worst=0.0, ctrl=0, slack=0.0)}
    tries = 0
    while min(stat[False]['cells'], stat[True]['cells']) < ncells and tries < 2000 * ncells:
        tries += 1
        cneg = bool(tries % 2)
        st = stat[cneg]
        if st['cells'] >= ncells:
            continue
        kappa = 0.54 if cneg else 0.5
        c = -0.08 if cneg else 0.0
        k = int(rng.integers(4, 8))
        h = 1.0 / (1 << k)
        n = 1 << k
        i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
        a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h); a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h)
        if math.hypot(*a1) >= 1 or math.hypot(*a2) >= 1:
            continue
        dz = float(rng.choice([0.005, 0.01, 0.02]))
        z0 = dz * int(rng.integers(0, 25))
        z1 = z0 + dz
        if cneg:
            ts = float(rng.choice([0.005, 0.01, 0.02, 0.04]))
            b = int(rng.integers(1, int(0.25 / ts) + 2))
            D0 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * b) * ts)))
            D1 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * (b - 1)) * ts))) if b > 1 else 4.0
            tsh = float(V.up(-c / V.dn(kappa * D0)))
            v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, 1, D0, min(D1, 1e300), info)
        else:
            D0 = 0.3; D1 = 3.0
            v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, 0.0, 0, 0.0, 1e300, info)
        if info[12] != 2.0 or v <= 0.0:
            continue
        st['cells'] += 1
        cx[0], cy[0] = a1; cx[1], cy[1] = a2; cx[2] = 1.0; cy[2] = 0.0
        for j in range(3):
            crl[j] = info[j]; cru[j] = info[3 + j]; ckl[j] = int(info[6 + j]); cku[j] = int(info[9 + j])
        for _ in range(npts):
            x1 = (a1[0] + h * (rng.random() - 0.5), a1[1] + h * (rng.random() - 0.5))
            x2 = (a2[0] + h * (rng.random() - 0.5), a2[1] + h * (rng.random() - 0.5))
            if math.hypot(*x1) >= 1 or math.hypot(*x2) >= 1:
                continue
            eta = z0 + dz * rng.random()
            D = D0 + (D1 - D0) * rng.random()
            t = -c / (kappa * D)
            pcell = F.window_sum(cx, cy, crl, cru, ckl, cku, 2, D, 0.0, work)
            if F.point_setup(x1[0], x1[1], x2[0], x2[1], kappa, eta + 0.5 * t, eta, px, py, rl, ru, kl, ku):
                ppoint = F.window_sum(px, py, rl, ru, kl, ku, 2, D, 0.0, work)
            else:
                ppoint = 0.0
            st['pts'] += 1
            d = pcell - ppoint
            if d > 1e-11:
                st['viol'] += 1
                st['worst'] = max(st['worst'], d)
                if st['viol'] <= 3:
                    print('VIOLATION', kappa, c, k, a1, a2, z0, z1, D0, D1, x1, x2, eta, D, pcell, ppoint)
            st['slack'] += max(ppoint - pcell, 0.0)
            # control: the event of the centre of the cell at the lower level edge, without margins
            if F.point_setup(a1[0], a1[1], a2[0], a2[1], kappa, z0 + 0.5 * (-c / (kappa * D1)), z0, px, py, rl, ru, kl, ku):
                pc = F.window_sum(px, py, rl, ru, kl, ku, 2, D, 0.0, work)
                if pc - ppoint > 1e-9:
                    st['ctrl'] += 1
    bad = 0
    for cneg in (False, True):
        st = stat[cneg]
        print('%s: %d usable cells with a positive value, %d points; cell probability above point probability: %d (largest excess %.2e); '
              'mean of point minus cell probability %.3e; control (centre event without margins above the point event): %d points'
              % ('kappa=0.54, c=-0.08' if cneg else 'kappa=0.5, c=0', st['cells'], st['pts'], st['viol'], st['worst'],
                 st['slack'] / max(st['pts'], 1), st['ctrl']))
        bad += st['viol']
        if st['ctrl'] == 0:
            bad += 1
            print('the control has no failure')
    print('RESULT: %s' % ('PASS' if bad == 0 else 'FAIL'))
    sys.exit(0 if bad == 0 else 1)


if __name__ == '__main__':
    main()
