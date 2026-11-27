"""Tests of gapcore.py against mpmath at 40 digits.

1. exp(-x), arctan and lens enclosures on random and edge-case arguments.
2. The polynomial of Lemma lem:Gform and the corner functions against a brute
   force enumeration of all exponent vectors in mpmath.
3. The tail bound of Proposition prop:gapcells.
4. One slab of the kernel on coarse grids against a direct mpmath evaluation of
   the first sum of (Nbar), with thresholds, l range and weights recomputed
   here from the definitions.
Prints the number of checks, failures and the largest relative widths.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as F

import mpmath as mp
import numpy as np

import gapcore as gc
import run_gap as rg

mp.mp.dps = 40
random.seed(12345)
fails = []
nchk = 0


def chk(name, lo, hi, exact, info=''):
    global nchk
    nchk += 1
    if not (mp.mpf(lo) <= exact <= mp.mpf(hi)):
        fails.append((name, lo, hi, exact, info))


def relw(lo, hi, exact):
    if exact == 0:
        return float(hi - lo)
    return float((mp.mpf(hi) - mp.mpf(lo)) / abs(exact))


# ------------------------------------------------------------ 1. exp, atan
wmax = 0.0
xs = [0.0, 5e-324, 1e-300, 1e-17, 1e-8, 0.1, 0.5, math.log(2), 1.0, 2.0, 10.0, 36.5, 100.0,
      350.0, 699.99, 700.0, 701.0, 745.0]
for k in range(1, 40):
    xs.append(k * math.log(2))
    xs.append(float(np.nextafter(k * math.log(2), 0)))
    xs.append(float(np.nextafter(k * math.log(2), 1e9)))
for _ in range(4000):
    xs.append(random.uniform(0, 60))
for _ in range(1000):
    xs.append(random.uniform(0, 700))
for x in xs:
    lo, hi = gc.expneg_lo(x), gc.expneg_hi(x)
    ex = mp.exp(-mp.mpf(x))
    chk('expneg', lo, hi, ex, x)
    if x < 690:
        wmax = max(wmax, relw(lo, hi, ex))
print(f'exp(-x): {len(xs)} arguments, max relative width {wmax:.2e}')

wmax = 0.0
ws = [0.0, 5e-324, 1e-300, 1e-20, 1e-8, 0.05, 1.0, 1e8, 1e300]
ws += [float(b) for b in gc.BR] + [float(np.nextafter(b, 0)) for b in gc.BR] + \
      [float(np.nextafter(b, 9)) for b in gc.BR]
ws += [float(c) for c in gc.CT]
for _ in range(4000):
    ws.append(math.exp(random.uniform(-30, 30)))
for _ in range(2000):
    ws.append(random.uniform(0, 12))
for w in ws:
    lo, hi = gc.atan_lo(w), gc.atan_hi(w)
    ex = mp.atan(mp.mpf(w))
    chk('atan', lo, hi, ex, w)
    if w > 1e-290:
        wmax = max(wmax, relw(lo, hi, ex))
print(f'arctan: {len(ws)} arguments, max relative width {wmax:.2e}')


def lens_mp(s, t, d):
    s, t, d = mp.mpf(s), mp.mpf(t), mp.mpf(d)
    if s == 0 or t == 0 or d >= s + t:
        return mp.mpf(0)
    if d <= abs(s - t):
        return mp.pi * min(s, t) ** 2
    A = (d * d + s * s - t * t) / (2 * d * s)
    B = (d * d + t * t - s * s) / (2 * d * t)
    Fh = (s + t - d) * (d + s - t) * (d - s + t) * (d + s + t)
    return s * s * mp.acos(A) + t * t * mp.acos(B) - mp.sqrt(Fh) / 2


def q(x, e):
    return math.floor(x * 2 ** e) / 2 ** e


wmax = 0.0
amax = 0.0
nl = 0
cases = []
for _ in range(6000):
    s = q(random.uniform(0, 3.2), 12)
    t = q(random.uniform(0, 7.5), 30)
    d = q(random.uniform(0, 4.5), 12) + 2.0 ** -20
    cases.append((s, t, d))
for _ in range(3000):          # near tangency and near containment
    s = q(random.uniform(0.01, 3.0), 12)
    d = q(random.uniform(0.01, 4.0), 12) + 2.0 ** -20
    j = random.choice([1, 2, 3, 17, 1000, 2 ** 20])
    tt = random.choice([d - s, s - d, d + s])
    t = tt + random.choice([-1, 1]) * j * 2.0 ** -30
    if t <= 0:
        continue
    cases.append((s, q(t, 30), d))
for s, t, d in cases:
    tt = t * t
    lo, hi = gc.lens(s, t, d, float(np.nextafter(tt, -np.inf)), float(np.nextafter(tt, np.inf)))
    ex = lens_mp(s, t, d)
    chk('lens', lo, hi, ex, (s, t, d))
    nl += 1
    amax = max(amax, float(hi - lo))
    if ex > 1e-6:
        wmax = max(wmax, relw(lo, hi, ex))
print(f'lens: {nl} cases, max absolute width {amax:.2e}, max relative width (area > 1e-6) {wmax:.2e}')


# --------------------------------------------- 2. polynomial, G and P^o corners
def poly_mp(x, y, x4, M, K4):
    """all exponents p1..p4, q1..q3 in 0..2 with the constraints of Lemma lem:Gform"""
    S = mp.mpf(0)
    fac = [mp.mpf(1), mp.mpf(1), mp.mpf(2)]
    R = range(3)
    for p1 in R:
        for q1 in R:
            n1 = p1 + q1
            if n1 > M[0]:
                continue
            t1 = x[0] ** p1 / fac[p1] * y[0] ** q1 / fac[q1]
            for p2 in R:
                for q2 in R:
                    n2 = n1 + p2 + q2
                    if n2 > M[1]:
                        continue
                    t2 = t1 * x[1] ** p2 / fac[p2] * y[1] ** q2 / fac[q2]
                    for p3 in R:
                        for q3 in R:
                            n3 = n2 + p3 + q3
                            if n3 > M[2]:
                                continue
                            t3 = t2 * x[2] ** p3 / fac[p3] * y[2] ** q3 / fac[q3]
                            for p4 in R:
                                if p1 + p2 + p3 + p4 > K4:
                                    continue
                                S += t3 * x4 ** p4 / fac[p4]
    return S


for _ in range(1500):
    x = [random.choice([0.0, random.uniform(0, 3)]) for _ in range(3)]
    y = [random.choice([0.0, random.uniform(0, 3)]) for _ in range(3)]
    x4 = random.choice([0.0, random.uniform(0, 5)])
    K = sorted(random.choice([-1, 0, 1, 2]) for _ in range(3))
    M = (min(K), min(K[1:]), K[2])
    K4 = random.choice([1, 2])
    lo = gc.poly_lo(x[0], y[0], x[1], y[1], x[2], y[2], x4, M[0], M[1], M[2], K4)
    hi = gc.poly_hi(x[0], y[0], x[1], y[1], x[2], y[2], x4, M[0], M[1], M[2], K4)
    ex = poly_mp([mp.mpf(v) for v in x], [mp.mpf(v) for v in y], mp.mpf(x4), M, K4)
    chk('poly', lo, hi, ex, (x, y, x4, M, K4))
print('polynomial: 1500 random cases')


def G_mp(r1, r2, r3, tau, rho):
    """Lemma lem:Gform directly in mpmath"""
    rs = sorted([(mp.mpf(r1), 0), (mp.mpf(r2), 1), (mp.mpf(r3), 2)], key=lambda z: z[0])
    tau = mp.mpf(tau)
    rho = mp.mpf(rho)
    Lam = [mp.mpf(0)]
    Om = [mp.mpf(0)]
    for r, _ in rs:
        lv = lens_mp(r, tau, rho)
        Lam.append(lv)
        Om.append(mp.pi * r * r - lv)
    x = [Lam[i] - Lam[i - 1] for i in (1, 2, 3)]
    y = [Om[i] - Om[i - 1] for i in (1, 2, 3)]
    x4 = mp.pi * tau * tau - Lam[3]
    U = sum(x) + sum(y) + x4
    K = [rs[i][1] - (1 if rho <= rs[i][0] else 0) for i in range(3)]
    K4 = 2 - (1 if rho <= tau else 0)
    M = (min(K), min(K[1:]), K[2])
    if M[0] < 0:
        return mp.mpf(0)
    return mp.exp(-U) * poly_mp(x, y, x4, M, K4)


def Po_mp(r1, r2, r3):
    rs = sorted([(mp.mpf(r1), 0), (mp.mpf(r2), 1), (mp.mpf(r3), 2)], key=lambda z: z[0])
    y = [mp.pi * (rs[0][0] ** 2)] + [mp.pi * (rs[i][0] ** 2 - rs[i - 1][0] ** 2) for i in (1, 2)]
    K = [rs[i][1] for i in range(3)]
    M = (min(K), min(K[1:]), K[2])
    return mp.exp(-mp.pi * rs[2][0] ** 2) * poly_mp([0, 0, 0], y, 0, M, 2)


# P^o corners
for _ in range(600):
    r = [q(random.uniform(0, 3), 4) for _ in range(3)]
    lo, hi = gc.po_corner(*r)
    chk('po_corner', lo, hi, Po_mp(*r), r)
print('P^o corners: 600 random cases')

# generic G through the table interface
nG = 0
for _ in range(2500):
    rho = q(random.uniform(0, 3.5), 8) + 2.0 ** -20
    tau = max(0.0, q(random.uniform(-1, 4.5), 30))
    if random.random() < 0.1:
        tau = rho
    s0 = q(random.uniform(0, 2.9), 8)
    s1 = s0 + 2.0 ** -8
    sp = math.ceil(s1 * 16) / 16
    radii = [q(random.uniform(0, sp), 4) for _ in range(2)]
    radii = [random.choice([radii[0], s0, s1, sp]), random.choice([radii[1], s0, s1, sp])]
    tab = [radii[0], radii[1], s0, s1, sp]
    tt = tau * tau
    t2lo, t2hi = float(np.nextafter(tt, -np.inf)), float(np.nextafter(tt, np.inf))
    if tau == 0:
        t2lo = t2hi = 0.0
    ll = np.zeros(5)
    lh = np.zeros(5)
    ol = np.zeros(5)
    oh = np.zeros(5)
    for i, r in enumerate(tab):
        ll[i], lh[i], ol[i], oh[i] = gc._lens_entry(r, tau, rho, t2lo, t2hi)
    pit2lo = float(np.nextafter(gc.PI_LO * t2lo, -np.inf)) if tau > 0 else 0.0
    pit2hi = float(np.nextafter(gc.PI_HI * t2hi, np.inf)) if tau > 0 else 0.0
    Es = []
    for i in (2, 3, 4):
        Es.append(gc.expneg_lo(float(np.nextafter(oh[i] + pit2hi, np.inf))))
        Es.append(gc.expneg_hi(max(0.0, float(np.nextafter(ol[i] + pit2lo, -np.inf)))))
    for r3i in (2, 3):
        lo, hi = gc.g_generic(tab[0], tab[1], tab[r3i], 0, 1, r3i, ll, lh, ol, oh, rho, tau,
                              pit2lo, pit2hi, s0, s1, *Es)
        chk('G', lo, hi, G_mp(tab[0], tab[1], tab[r3i], tau, rho), (tab, r3i, tau, rho))
        nG += 1
print(f'G (generic path): {nG} random cases')

# ------------------------------------------------------------------- 3. tail
for _ in range(300):
    g = random.uniform(0.05, 6)
    rb = q(random.uniform(0.1, 4), 8)
    glo = float(np.nextafter(g, 0))
    ghi = float(np.nextafter(g, 9))
    tl, th = gc.tail_bounds(rb, rg.KAPPA, glo, ghi)
    gg = mp.mpf(g)
    xx = mp.pi * gg * gg
    ex = mp.mpf(rg.KAPPA) * max(mp.mpf(rg.KAPPA), rb / gg) * mp.exp(-xx) * (xx * xx / 2 + 2 * xx + 3)
    chk('tail', tl, th, ex, (g, rb))
print('tail: 300 random cases')


# --------------------------------------------- 4. one slab against mpmath
def nbar_first_sum_mp(cell, xi, hexp, rb):
    """first sum of (Nbar) for one cell, every term in mpmath"""
    ia, ib, js = (int(v) for v in cell)
    h = F(1, 2 ** hexp)
    m = 2 ** (hexp - 4)
    a, a1 = F(ia, 16), F(ia + 1, 16)
    b, b1 = F(ib, 16), F(ib + 1, 16)
    s = F(js, 16)
    tot = mp.mpf(0)
    Lstart = int(a / h)
    Lend = int(F(rb) / h)
    for L in range(Lstart, Lend):
        l = L * h
        rho = l + F(1, 2 ** 20)
        wgt = mp.pi * ((l + h) ** 2 - l ** 2)
        inner = mp.mpf(0)
        for k in range(1, m + 1):
            sk0 = s + (k - 1) * h
            sk1 = s + k * h
            X = (l - rg.CF - xi) / rg.KF - F(1, 2 ** 20) - sk1
            tau = F(math.floor(X * 2 ** 30), 2 ** 30)
            if tau < 0:
                tau = F(0)
            for e1, e2, e3 in itertools.product((0, 1), repeat=3):
                sg = (-1) ** (e1 + e2 + e3)
                inner += sg * G_mp(float((a, a1)[e1]), float((b, b1)[e2]),
                                   float((sk0, sk1)[e3]), float(tau), float(rho))
        tot += wgt * inner
    return tot


mp.mp.dps = 30
cells = rg.enumerate_cells()
for hexp, xi in ((4, F(1, 128)), (5, F(3, 64)), (6, F(1, 1024))):
    for js in (3, 10, 17):
        ids = np.nonzero(cells[:, 2] == js)[0]
        pick = ids[np.array(random.sample(range(len(ids)), min(5, len(ids))))]
        diag = [c for c in ids if cells[c, 0] == cells[c, 1] or cells[c, 1] == cells[c, 2]]
        pick = np.unique(np.concatenate([pick, np.array(random.sample(diag, 3))]))
        Nl, Nh, th, st = rg.eval_cells(pick, cells, xi, hexp, with_tail=False)
        rb = rg.rho_bar((js + 1) / 16, float(xi), 2.0 ** -hexp)
        for i, c in enumerate(pick):
            ex = nbar_first_sum_mp(tuple(cells[c]), xi, hexp, rb)
            chk('slab', Nl[i], Nh[i], ex, (tuple(cells[c]), hexp, str(xi)))
            print(f'  slab h=2^-{hexp} xi={xi} cell {tuple(cells[c])}: '
                  f'[{Nl[i]:.15e}, {Nh[i]:.15e}] exact {mp.nstr(ex, 16)} '
                  f'rel width {relw(Nl[i], Nh[i], ex):.1e}', flush=True)

print(f'TOTAL checks {nchk}, failures {len(fails)}')
for f_ in fails[:20]:
    print('FAIL', f_)
sys.exit(1 if fails else 0)
