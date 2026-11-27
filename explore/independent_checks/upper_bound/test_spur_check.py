"""
test_spur_check.py  (independent check of the upper bound)

Tests of the spur tables of classes_check.spur_tables.
1. Reference by quadrature: for a sample of rows, R_j for all j and Theta_J are computed with mpmath at 30
   digits.  The class data come from mpmath's logarithm (not from ivfix), and every area
   area{(x, y) in [x1, x2] x [y1, y2] : x^2 + y^2 <= r^2} is the integral over x of
   min(max(sqrt((r^2 - x^2)_+) - y1, 0), y2 - y1), split at its two breakpoints (mpmath.quad).
   The checker's upper doubles must lie at or above the references, its lower doubles at or below.
2. With --engine: every entry of the engine's tables (ub_classes.make_spur, row layout from its docstring) is
   compared with the checker's enclosure: the engine's upper double must be at least the checker's lower double
   (else the engine's value is below an enclosure of the exact value), and the difference of the two upper
   doubles is printed in units of the spacing of doubles.

usage: python3 test_spur_check.py <h2> <Ng> <Ny> <ke> <d> <E> <c0> <step> <K> [--engine] [--rows N]
"""
import math
import os
import random
import sys
import time
from fractions import Fraction as Fr

import mpmath
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)


def ref_class_data(h, Ng, Ny):
    mpmath.mp.dps = 30
    H = mpmath.mpf(Fr(h).numerator) / mpmath.mpf(Fr(h).denominator)
    S = [mpmath.mpf(1) - mpmath.mpf(a) / Ng for a in range(Ng)] + [mpmath.mpf(0)]
    q = [mpmath.mpf(0)] + [-mpmath.log(S[a]) / H for a in range(1, Ng)]
    mu, var = [], []
    for a in range(Ng):
        if a == Ng - 1:
            mu.append(q[a] + 1 / H)
            var.append(1 / H ** 2)
        else:
            qq = -mpmath.log(S[a + 1]) / H
            dd = qq - q[a]
            mu.append(q[a] + 1 / H - dd * S[a + 1] / (S[a] - S[a + 1]))
            var.append(1 / H ** 2 - dd ** 2 * S[a] * S[a + 1] / (S[a] - S[a + 1]) ** 2)
    tb = [H * b / Ny for b in range(Ny + 1)]
    return H, q, mu, var, tb


def area_quad(x1, x2, y1, y2, r2):
    if r2 <= x1 * x1 + y1 * y1:
        return mpmath.mpf(0)

    def col(x):
        t = r2 - x * x
        if t <= 0:
            return mpmath.mpf(0)
        return min(max(mpmath.sqrt(t) - y1, 0), y2 - y1)

    pts = [x1]
    for t in (r2 - y2 * y2, r2 - y1 * y1):
        if t > 0:
            s = mpmath.sqrt(t)
            if x1 < s < x2:
                pts.append(s)
    pts = sorted(set(pts)) + [x2]
    return mpmath.fsum(mpmath.quad(col, [pts[i], pts[i + 1]]) for i in range(len(pts) - 1))


def ref_row(row, H, q, mu, var, tb, Ny, ke, c0, step, K):
    e, digs, b = row
    import classes_check as CC
    if CC.dirn(b, Ny, ke) == -1:
        ob = (tb[b] + tb[b + 1]) / 2
    else:
        ob = H - (tb[b] + tb[b + 1]) / 2
    tau2 = (tb[b + 1] - tb[b]) ** 2 / 12
    R = [mpmath.mpf(0)]
    for J in range(1, K + 1):
        th = mpmath.mpf(Fr(c0).numerator) / Fr(c0).denominator + J * mpmath.mpf(Fr(step).numerator) / Fr(step).denominator
        tot = mpmath.mpf(0)
        mp_ = mpmath.mpf(0)
        vp = mpmath.mpf(0)
        for p in range(e + 1):
            a = digs[p]
            if a > 0:
                tot += area_quad(mp_, mp_ + q[a], ob, ob + H, th * th / 4 - vp - tau2)
            mp_ += mu[a]
            vp += var[a]
        R.append(1 - mpmath.exp(-tot))
    Th = [mpmath.mpf(0)]
    for J in range(1, K + 1):
        th = mpmath.mpf(Fr(c0).numerator) / Fr(c0).denominator + J * mpmath.mpf(Fr(step).numerator) / Fr(step).denominator
        Th.append(Th[-1] + (R[J] - R[J - 1]) * th)
    return R, Th


def main():
    a = sys.argv
    h2, Ng, Ny, ke, d, E = a[1], int(a[2]), int(a[3]), int(a[4]), int(a[5]), int(a[6])
    c0, step, K = a[7], a[8], int(a[9])
    nrows = int(a[a.index('--rows') + 1]) if '--rows' in a else 6
    import classes_check as CC
    cl = CC.Classes(h2, Ng, Ny, 1, 0)
    t0 = time.time()
    sp = CC.spur_tables(cl, d, E, ke, c0, step, K, verbose=True)
    t_mine = time.time() - t0
    rows = sp['rows']
    # 1. references
    H, q, mu, var, tb = ref_class_data(cl.h, Ng, Ny)
    rng = random.Random(3)
    pick = sorted(set([0, len(rows) - 1] + rng.sample(range(len(rows)), min(nrows, len(rows)))))
    bad = 0
    worst = [0.0, 0.0, 0.0]
    t0 = time.time()
    for ri in pick:
        R, Th = ref_row(rows[ri], H, q, mu, var, tb, Ny, ke, c0, step, K)
        for J in range(1, K + 1):
            up3 = (sp['R0'][ri][J], sp['R1'][ri][J], sp['TH'][ri][J])
            lo3 = sp['LO'][ri][J]
            ref3 = (1 - R[J], R[J], Th[J])
            for t in range(3):
                tol = mpmath.mpf(10) ** -27 * (1 + abs(ref3[t]))
                if not (mpmath.mpf(lo3[t]) - tol <= ref3[t] <= mpmath.mpf(up3[t]) + tol):
                    bad += 1
                    print('OUTSIDE row', rows[ri], 'J', J, 'part', t, 'ref', mpmath.nstr(ref3[t], 20), 'enc', lo3[t], up3[t])
                if ref3[t] > 1e-300:
                    worst[t] = max(worst[t], float((mpmath.mpf(up3[t]) - ref3[t]) / ref3[t]))
    print('reference rows %d x %d thresholds: outside %d; largest relative excess of the upper doubles: '
          '1-R %.2e, R %.2e, Theta %.2e (%.1f s, check tables %.1f s)'
          % (len(pick), K, bad, worst[0], worst[1], worst[2], time.time() - t0, t_mine), flush=True)
    # 2. engine
    if '--engine' in a:
        sys.path.insert(0, os.path.join(ROOT, 'upper', 'spur_final'))
        import ub_classes
        ecls = ub_classes.make_classes(math.sqrt(float(h2)), Ng, Ny, 'eq', 'eq', sub=1, tail=0)
        esp = ub_classes.make_spur(ecls, max(d, 1) + 1, d, E, ke, c0, step, K)
        tab = np.asarray(esp['tab'])
        soff = [int(x) for x in esp['soff']]
        nb = int(esp['nb'])
        ebad = 0
        dmax = [0.0, 0.0, 0.0]
        dmin = [0.0, 0.0, 0.0]
        for ri, (e, digs, b) in enumerate(rows):
            code = 0
            for g in digs:
                code = code * Ng + g
            bidx = b if b < ke else ke + (Ny - 1 - b)
            er = (soff[e] + code) * nb + bidx
            for J in range(K + 1):
                for t, mine_up in enumerate((sp['R0'][ri][J], sp['R1'][ri][J], sp['TH'][ri][J])):
                    ev = float(tab[er, J, t])
                    mine_lo = sp['LO'][ri][J][t]
                    if ev < mine_lo:
                        ebad += 1
                        print('ENGINE BELOW the check enclosure: row', rows[ri], 'J', J, 'part', t, ev, mine_lo)
                    if mine_up > 0:
                        dd = (ev - mine_up) / (math.nextafter(mine_up, math.inf) - mine_up)
                        dmax[t] = max(dmax[t], dd)
                        dmin[t] = min(dmin[t], dd)
        print('engine entries %d: below the lower double of the check %d; engine upper double minus check upper '
              'double in spacings: 1-R [%.0f, %.0f], R [%.0f, %.0f], Theta [%.0f, %.0f]'
              % (len(rows) * (K + 1) * 3, ebad, dmin[0], dmax[0], dmin[1], dmax[1], dmin[2], dmax[2]))
        bad += ebad
    print('ALL PASS' if bad == 0 else 'SOME FAILED')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
