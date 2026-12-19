"""
diag_rows.py  (explore3/P1_lookahead/theorem/check_mc, 10 December 2026)

Per-row test of Lemma Y1.5 on the toy design of mc_factorization.py: for every row of P_1 (cells y1, y2 // 2, g2,
g3 // 2) and of P_2 (cells y2, y3, g3, g4), the Monte Carlo law of the spur class against spurW_row, and the joint
law of (J_1, J_2) given all six cells against the product of the two row laws (conditional independence).
Usage: nice -n 15 python3 -I -B diag_rows.py N_batches batch_size seed > ../logs/diag_rows_<seed>.log
"""
import math
import os
import sys

import numpy as np
from scipy.stats import chi2

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mc_factorization as mc  # noqa: E402

NJ = mc.NJ


def main():
    nb_ = int(sys.argv[1]); bs = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    # key of all six cells: y1 (8), y2 (8), y3 (4), g2 (4), g3 (4), g4 (2)
    cnt = np.zeros((8, 8, 4, 4, 4, 2, NJ, NJ))
    N = 0
    for _ in range(nb_):
        o = mc.batch(rng, bs)
        N += bs
        np.add.at(cnt, (o['y81'], o['y82'], o['y43'], o['g42'], o['g43'], o['g24'], o['J1'] - 1, o['J2'] - 1), 1.0)
    print('# diag_rows.py N=%d seed=%d theta=%s' % (N, seed, mc.THETA))
    # rows of P_2: (y2, y3, g3, g4)
    c2 = cnt.sum(axis=(0, 3, 6))          # -> (y2, y3, g3, g4, J2)
    pear = 0.0; dof = 0; worst = []
    for y2 in range(8):
        for y3 in range(4):
            for g3 in range(4):
                for g4 in range(2):
                    w = mc.spurW_row(y2, y3, g3, g4)
                    c = c2[y2, y3, g3, g4]
                    n = c.sum()
                    for j in range(NJ):
                        if w[j] > 0:
                            e = n * w[j]
                            pear += (c[j] - e) ** 2 / e
                            z = (c[j] - e) / math.sqrt(e * (1 - w[j])) if w[j] < 1 else 0.0
                            worst.append((abs(z), z, ('P2', y2, y3, g3, g4, j + 1), c[j] / n, w[j]))
                    dof += int(np.sum(w > 0)) - 1
    print('P_2 rows: Pearson %.1f with %d dof, p %.4f' % (pear, dof, chi2.sf(pear, dof)))
    # rows of P_1: (y1, y2 // 2, g2, g3 // 2)
    c1full = cnt.sum(axis=(2, 5, 7))      # -> (y1, y2, g2, g3, J1)
    pear1 = 0.0; dof1 = 0
    for y1 in range(8):
        for y24 in range(4):
            for g2 in range(4):
                for g32 in range(2):
                    c = c1full[y1, 2 * y24:2 * y24 + 2, g2, 2 * g32:2 * g32 + 2].sum(axis=(0, 1))
                    w = mc.spurW_row(y1, y24, g2, g32)
                    n = c.sum()
                    for j in range(NJ):
                        if w[j] > 0:
                            e = n * w[j]
                            pear1 += (c[j] - e) ** 2 / e
                            z = (c[j] - e) / math.sqrt(e * (1 - w[j])) if w[j] < 1 else 0.0
                            worst.append((abs(z), z, ('P1', y1, y24, g2, g32, j + 1), c[j] / n, w[j]))
                    dof1 += int(np.sum(w > 0)) - 1
    print('P_1 rows: Pearson %.1f with %d dof, p %.4f' % (pear1, dof1, chi2.sf(pear1, dof1)))
    # conditional independence of (J_1, J_2) given all six cells, and the 24-cell table recomputed from the counts
    pearj = 0.0; dofj = 0
    tab_mc = np.zeros((NJ, NJ, 2, 2)); tab_ex = np.zeros((NJ, NJ, 2, 2))
    mu = (1 / 8) * (1 / 8) * (1 / 4) * (1 / 4) * (1 / 4) * (1 / 2)
    for y1 in range(8):
        for y2 in range(8):
            for y3 in range(4):
                for g2 in range(4):
                    for g3 in range(4):
                        for g4 in range(2):
                            w1 = mc.spurW_row(y1, y2 // 2, g2, g3 // 2)
                            w2 = mc.spurW_row(y2, y3, g3, g4)
                            c = cnt[y1, y2, y3, g2, g3, g4]
                            n = c.sum()
                            ex = np.outer(w1, w2)
                            m = ex > 0
                            pearj += float(np.sum((c[m] - n * ex[m]) ** 2 / (n * ex[m])))
                            dofj += int(m.sum()) - 1
                            own2 = 1 if (y2 <= 1 or y2 >= 6) else 0
                            tab_mc[:, :, g3 // 2, own2] += c / N
                            tab_ex[:, :, g3 // 2, own2] += mu * ex
    print('joint (J_1, J_2) given the six cells against the product of the row laws: Pearson %.1f with %d dof, p %.4f'
          % (pearj, dofj, chi2.sf(pearj, dofj)))
    pe = 0.0; nc = 0
    for idx in np.ndindex(tab_ex.shape):
        if tab_ex[idx] > 0:
            pe += N * (tab_mc[idx] - tab_ex[idx]) ** 2 / tab_ex[idx]; nc += 1
    print('24-cell table (J_1, J_2, 2-cell of G_3, direction of P_2): Pearson %.2f with %d dof, p %.4f'
          % (pe, nc - 1, chi2.sf(pe, nc - 1)))
    cell_mass = cnt.sum(axis=(6, 7)) / N
    pm = 0.0
    for idx in np.ndindex(cell_mass.shape):
        pm += N * (cell_mass[idx] - mu) ** 2 / mu
    print('cell tuples (8192) against the uniform product law: Pearson %.1f with 8191 dof, p %.4f'
          % (pm, chi2.sf(pm, 8191)))
    worst.sort(reverse=True)
    print('largest deviations (|z|, z, row, MC frequency, exact):')
    for t in worst[:12]:
        print('  %.2f %+.2f %s %.5f %.5f' % t)


if __name__ == '__main__':
    main()
