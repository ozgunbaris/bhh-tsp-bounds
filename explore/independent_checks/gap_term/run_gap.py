"""Independent full recomputation of the verified sum (gapsum) of Section 8.6.

Usage:
  python3 run_gap.py HEXP SCHEDULE MAXLEV HFEXP TAG
    HEXP     h = 2^-HEXP (width of rho-cells and of bins)
    SCHEDULE level steps, e.g. 1/128  or  1/32:1/1024,1/8:1/512,1:1/256
    MAXLEV   largest number of levels
    HFEXP    h of the floating-point choice of the cells at the first level
    TAG      name of the output files in results/

Everything follows the paper (Section 8.6, grid paragraph of the gap term):
cells with edges at multiples of 1/16, a' <= 2.5, b' <= 2.75, s' <= 3 and
a < b', b < s'; bins and rho-cells of width h; eps = 2^-20; thresholds in exact
rational arithmetic rounded down to multiples of 2^-30 and replaced by 0 when
negative; rho-bar the smallest multiple of h >= s' with floating-point tail
< 1e-14; level j uses the cells with a positive verified value at level j-1.

Two tracks are evaluated:
  A (paper rule): level 1 = float choice (P > 1e-12 and P - Nbar/2 > -1e-9 with
     Nbar without the tail, on the grid HFEXP), later levels = cells with
     positive lower value at the previous level.  Its lower bound L_j is the
     independent counterpart of the production b_j.
  B (superset): level 1 = all 19,080 cells, later levels = cells with positive
     upper value at the previous level.  Its upper bound U_j bounds the exact
     level value of every cell set produced by a correct run of the paper rule.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as F

import numpy as np
from numba import njit

import gapcore as gc

KAPPA = 0.54
CC = -0.08
KF = F(KAPPA)
CF = F(CC)
EPS = 2.0 ** -20
WID = 0.0625
NA, NB, NS = 40, 44, 48
HERE = os.path.dirname(os.path.abspath(__file__))


def enumerate_cells():
    out = [(ia, ib, js) for ia in range(NA) for ib in range(NB) for js in range(NS)
           if ia <= ib <= js]
    return np.array(out, dtype=np.int64)


def parse_schedule(spec, maxlev):
    xs = []
    x = F(0)
    for seg in spec.split(','):
        if ':' in seg:
            end, step = seg.split(':')
        else:
            end, step = '1', seg
        end = F(end)
        step = F(step)
        while x < end and len(xs) < maxlev:
            x += step
            xs.append(x)
    return xs


def tl_table(hexp, xi, Lmax):
    """T_L - 2^10 with T_L = floor(2^30 (L h - c - xi)/kappa), exact"""
    h = F(1, 2 ** hexp)
    A = h * 2 ** 30 / KF
    B = (CF + xi) * 2 ** 30 / KF
    # (A L - B) = (a L - b)/d with integers
    d = A.denominator * B.denominator // math.gcd(A.denominator, B.denominator)
    a = A.numerator * (d // A.denominator)
    b = B.numerator * (d // B.denominator)
    return np.array([(a * L - b) // d - 2 ** 10 for L in range(Lmax)], dtype=np.int64)


def rho_bar(sp, xi_f, h):
    rb = sp
    while True:
        g = (rb - CC - xi_f) / KAPPA - sp
        if g > 0:
            x = math.pi * g * g
            t = KAPPA * max(KAPPA, rb / g) * math.exp(-x) * (x * x / 2 + 2 * x + 3)
            if t < 1e-14:
                return rb
        rb += h


def frac_lo(q):
    f = float(q)
    while F(f) > q:
        f = float(np.nextafter(f, -np.inf))
    return f


def frac_hi(q):
    f = float(q)
    while F(f) < q:
        f = float(np.nextafter(f, np.inf))
    return f


def tail(sp, xi, rb):
    g = (F(rb) - CF - xi) / KF - F(sp)
    assert g > 0
    return gc.tail_bounds(rb, KAPPA, frac_lo(g), frac_hi(g))


@njit(cache=True)
def sum_dn(x):
    s = 0.0
    for v in x:
        s = np.nextafter(s + v, -np.inf)
    return s if s > 0.0 else 0.0


@njit(cache=True)
def sum_up(x):
    s = 0.0
    for v in x:
        s = np.nextafter(s + v, np.inf)
    return s


def slab_eval(js, ids, cells, xi, hexp, TL, with_tail=True):
    """bounds of Nbar_xi(C) for the cells ids of the slab js"""
    m = 2 ** (hexp - 4)
    h = 2.0 ** -hexp
    Q = js + 1
    sp = Q * WID
    sig = np.array([js * WID + k * h for k in range(m + 1)])
    rb = rho_bar(sp, float(xi), h)
    Lmax = int(round(rb / h))
    assert Lmax * h == rb
    ia = cells[ids, 0]
    ib = cells[ids, 1]
    cell_minL = ia * m
    Lmin = int(cell_minL.min())
    pidx = {}
    pq1 = []
    pq2 = []
    pmin = []
    cp = np.empty((len(ids), 4), dtype=np.int64)
    for c in range(len(ids)):
        for t, (e1, e2) in enumerate(((0, 0), (1, 0), (0, 1), (1, 1))):
            key = (int(ia[c]) + e1, int(ib[c]) + e2)
            if key not in pidx:
                pidx[key] = len(pq1)
                pq1.append(key[0])
                pq2.append(key[1])
                pmin.append(int(cell_minL[c]))
            p = pidx[key]
            pmin[p] = min(pmin[p], int(cell_minL[c]))
            cp[c, t] = p
    pq1 = np.array(pq1, dtype=np.int64)
    pq2 = np.array(pq2, dtype=np.int64)
    pmin = np.array(pmin, dtype=np.int64)
    big = 1 << 40
    rad_minL = np.full(Q + 1, big, dtype=np.int64)
    q2_minL = np.full(Q + 1, big, dtype=np.int64)
    for p in range(len(pq1)):
        rad_minL[pq1[p]] = min(rad_minL[pq1[p]], pmin[p])
        rad_minL[pq2[p]] = min(rad_minL[pq2[p]], pmin[p])
        q2_minL[pq2[p]] = min(q2_minL[pq2[p]], pmin[p])
    TLm = TL[Lmin:Lmax].copy()
    assert len(TLm) == Lmax - Lmin
    out_lo, out_hi, nneg = gc.slab_kernel(Q, WID, sig, h, EPS, Lmin, TLm, cp, cell_minL,
                                          pq1, pq2, pmin, rad_minL, q2_minL)
    Nl, Nh = gc.row_sums(out_lo, out_hi)
    if with_tail:
        tl, th = tail(sp, xi, rb)
        Nl = np.nextafter(Nl + tl, -np.inf)
        Nl[Nl < 0] = 0.0
        Nh = np.nextafter(Nh + th, np.inf)
    else:
        tl = th = 0.0
    return Nl, Nh, th, rb, int(nneg.sum()), len(pq1), Lmax - Lmin


def eval_cells(ids_all, cells, xi, hexp, with_tail=True):
    """Nbar bounds for the cells ids_all (any order); returns arrays aligned with ids_all"""
    TLmax = 0
    m = 2 ** (hexp - 4)
    h = 2.0 ** -hexp
    for js in range(NS):
        TLmax = max(TLmax, int(round(rho_bar((js + 1) * WID, float(xi), h) / h)))
    TL = tl_table(hexp, xi, TLmax + 1)
    Nl = np.zeros(len(ids_all))
    Nh = np.zeros(len(ids_all))
    th_all = np.zeros(len(ids_all))
    stats = {'nneg': 0, 'pairs': 0, 'Lcells': 0}
    pos = {int(c): i for i, c in enumerate(ids_all)}
    js_of = cells[ids_all, 2]
    for js in range(NS):
        sel = ids_all[js_of == js]
        if len(sel) == 0:
            continue
        a, b, th, rb, nneg, npair, nL = slab_eval(js, sel, cells, xi, hexp, TL, with_tail)
        ii = np.array([pos[int(c)] for c in sel])
        Nl[ii] = a
        Nh[ii] = b
        th_all[ii] = th
        stats['nneg'] += nneg
        stats['pairs'] += npair
        stats['Lcells'] += nL
    return Nl, Nh, th_all, stats


def hexd(x):
    return float(x).hex()


def main():
    hexp = int(sys.argv[1])
    sched = sys.argv[2]
    maxlev = int(sys.argv[3])
    hfexp = int(sys.argv[4])
    tag = sys.argv[5]
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    os.makedirs(os.path.join(HERE, 'logs'), exist_ok=True)
    logf = open(os.path.join(HERE, 'logs', f'run_{tag}.log'), 'w')

    def log(s):
        print(s, flush=True)
        logf.write(s + '\n')
        logf.flush()

    t00 = time.time()
    levels = parse_schedule(sched, maxlev)
    cells = enumerate_cells()
    n = len(cells)
    log(f'independent gap term run {tag}: h = 2^-{hexp}, bins 2^-{hexp}, cells 1/16, '
        f'schedule {sched} ({len(levels)} levels at most), choice grid 2^-{hfexp}, '
        f'kappa = {KAPPA!r}, c = {CC!r}, eps = 2^-20, threads {os.environ.get("NUMBA_NUM_THREADS")}')
    Pl, Ph = gc.cell_probs(cells[:, 0], cells[:, 1], cells[:, 2], WID)
    log(f'cells {n}; sum of P_hi {sum_up(Ph):.12f}, sum of P_lo {sum_dn(Pl):.12f}, '
        f'max width {np.max(Ph - Pl):.3e} [{time.time() - t00:.0f}s]')

    # ---- floating-point choice of the cells at the first level (track A)
    t0 = time.time()
    Pm = 0.5 * (Pl + Ph)
    pre = np.nonzero(Pm > 1e-12)[0]
    Nl, Nh, _, st = eval_cells(pre, cells, levels[0], hfexp, with_tail=False)
    valf = Pm[pre] - 0.25 * (Nl + Nh)
    candA = pre[valf > -1e-9]
    posf = float(np.sum(np.maximum(valf[valf > -1e-9], 0.0)))
    log(f'choice (h = 2^-{hfexp}) at t = {levels[0]}: {len(pre)} cells with P > 1e-12, '
        f'{len(candA)} candidates, value of the positive ones {posf:.8f} '
        f'[{time.time() - t0:.0f}s]')
    np.save(os.path.join(HERE, 'results', f'choice_{tag}.npy'),
            np.column_stack([pre, valf]))

    inA = np.zeros(n, dtype=bool)
    inA[candA] = True
    inB = np.ones(n, dtype=bool)
    tot_lo = 0.0
    tot_hiA = 0.0
    tot_hi = 0.0
    tot_loB = 0.0
    totA_exact = F(0)
    rows = []
    setsA = []
    setsB = []
    prev = F(0)
    for j, xi in enumerate(levels, start=1):
        if not inA.any() and not inB.any():
            break
        t0 = time.time()
        dxi = xi - prev
        prev = xi
        ids = np.nonzero(inB)[0]
        setsA.append(np.packbits(inA))
        setsB.append(np.packbits(inB))
        Nl, Nh, th, st = eval_cells(ids, cells, xi, hexp)
        vlo = np.nextafter(Pl[ids] - 0.5 * Nh, -np.inf)
        vhi = np.nextafter(Ph[ids] - 0.5 * Nl, np.inf)
        a_mask = inA[ids]
        LA = sum_dn(np.maximum(vlo[a_mask], 0.0))
        UA = sum_up(np.maximum(vhi[a_mask], 0.0))
        UB = sum_up(np.maximum(vhi, 0.0))
        LB = sum_dn(np.maximum(vlo, 0.0))
        nA = int(a_mask.sum())
        posA = int(np.sum(vlo[a_mask] > 0))
        posAhi = int(np.sum(vhi[a_mask] > 0))
        nB = len(ids)
        posB = int(np.sum(vhi > 0))
        maxtail = float(th[a_mask].max()) if nA else 0.0
        h = 2.0 ** -hexp
        maxtail_all = max(tail((js + 1) * WID, xi, rho_bar((js + 1) * WID, float(xi), h))[1]
                          for js in range(NS))
        dx = float(dxi)
        tot_lo = float(np.nextafter(tot_lo + dx * LA, -np.inf))
        tot_hiA = float(np.nextafter(tot_hiA + dx * UA, np.inf))
        tot_hi = float(np.nextafter(tot_hi + dx * UB, np.inf))
        tot_loB = float(np.nextafter(tot_loB + dx * LB, -np.inf))
        totA_exact += dxi * F(LA)
        newA = np.zeros(n, dtype=bool)
        newA[ids[a_mask & (vlo > 0)]] = True
        newB = np.zeros(n, dtype=bool)
        newB[ids[vhi > 0]] = True
        dt = time.time() - t0
        rows.append([j, float(xi), dx, nA, posA, LA, nB, posB, UB, LB, maxtail, tot_lo, tot_hi,
                     st['nneg'], dt, UA, posAhi, maxtail_all, tot_hiA, tot_loB])
        log(f'level {j:4d} t = {xi} = {float(xi):.6f}: A {nA:6d} cells, positive {posA:6d}, '
            f'L_j {LA:.12e} = {hexd(LA)}, U_j(A) {UA:.12e}; B {nB:6d} cells, positive {posB:6d}, '
            f'U_j(B) {UB:.12e}; max tail {maxtail_all:.2e}; total {tot_lo:.15e}'
            f'{"; NEGATIVE P_hi " + str(st["nneg"]) if st["nneg"] else ""} [{dt:.0f}s]')
        inA = newA
        inB = newB
        np.save(os.path.join(HERE, 'results', f'levels_{tag}.npy'), np.array(rows))
        np.savez_compressed(os.path.join(HERE, 'results', f'sets_{tag}.npz'),
                            A=np.array(setsA), B=np.array(setsB))
    tex = totA_exact
    log(f'RESULT {tag}: lower bound (paper rule) {tot_lo!r} = {hexd(tot_lo)}; '
        f'exact rational sum of dt*L_j rounded down {frac_lo(tex)!r}; '
        f'upper bound of the exact sum on the same cells {tot_hiA!r}; '
        f'upper bound on the superset cells {tot_hi!r}; lower bound on the superset cells '
        f'{tot_loB!r}; {len(rows)} levels, {time.time() - t00:.0f}s')
    with open(os.path.join(HERE, 'results', f'result_{tag}.json'), 'w') as f:
        json.dump({'tag': tag, 'hexp': hexp, 'schedule': sched, 'hfexp': hfexp,
                   'lower': tot_lo, 'lower_hex': hexd(tot_lo), 'upper_same_cells': tot_hiA,
                   'upper_superset': tot_hi, 'lower_superset': tot_loB,
                   'exact_lower_sum': frac_lo(tex), 'levels': len(rows),
                   'seconds': time.time() - t00}, f, indent=1)
    logf.close()


if __name__ == '__main__':
    main()
