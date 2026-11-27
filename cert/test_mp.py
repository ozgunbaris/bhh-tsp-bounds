"""Tests of aoverified.py against independent 40-digit mpmath computations and exact rationals.

1. lens_enc30 against the lens formula with mpmath acos (random and near-branch arguments).
2. corner_full_v (one corner, with and without partner) against a direct enumeration of all Poisson count
   vectors of the Venn regions (no recursion), at random radii, orders, ties and thresholds.
3. cell_probs_v (no partner) against the triple integral of the density e^{-u3} of (pi r1^2, pi r2^2, pi r3^2)
   on u1 < u2 < u3 (mpmath quad), at random cells including interleaved and open ones.
4. level_E_v on small configurations (two r1 cells x two r2 cells, two D_o bins, a few d-cells; shared corner
   tables and caches) against the same sum evaluated with the enumeration of 2.  Four configurations have v > 0
   everywhere; two have a D_o slice far above r1, so that v < 0 (clamped to 0 by level_E_v; D_x > v then holds
   always) at the first d-cells and v > 0 at the last ones.
5. thresholds v: floor property and the inequality (d - c - t)/kappa - |d - d*| >= (l - c - t)/kappa - eps,
   in exact rationals.
6. tail_hi against mpmath quad of int_{dcut}^inf 2 pi d P(Poisson(pi g(d)^2) <= 2) dd: random cases with
   e = c + t + kappa s1 > 0, and D_o cells s1 = 1/16, 1/8 with small t, where e <= 0 and the factor
   max(kappa, dcut/g) equals kappa.
7. the d-cell weight up(PI_HI * h(2l+h)) against pi((l+h)^2 - l^2).
8. interval extension on wide boxes: every enclosure passed to poly_corner and exp_union (r^2, lens areas, pi v^2,
   gamma) is widened by a relative 1e-3.  The results must contain the 40-digit values of the polynomial and of
   exp(-X) at the lower and upper ends of the area box that the documented formulas give, and they must contain
   the results for the unwidened enclosures (inclusion isotonicity).  A swapped lower/upper pair fails here.
9. one full level in exact rationals: level 1 of the coarse grid (t = 1/128, h = ks = 2^-6, widths 1/16, float
   prescreen as in run_ao.py).  level_value_v must not exceed the exact sum of max(0, P_lo - (E_fin + T_k)/2) over
   the candidates and must select the same cells; add_level must not exceed the exact value; the tails T_k of
   six D_o slices must exceed the 40-digit integrals.
Every enclosure must contain the mpmath value; widths are reported.  Tightness checks (fail if exceeded):
corner relative width 1e-8 (values above 1e-12), cell probability absolute width 1e-10, level sums 1e-6
relative excess, tail bound at most 1.1 times the integral (2.0 when e <= 0), level value within 1e-12 of the
exact sum; they catch mutations that keep a bound valid but loosen it (for example a wrong sign).

usage: python3 test_mp.py [n_random]      (AO_PATH, AO_MODULE select another copy of the module, for the
                                          semantic mutation test)
"""
import sys
import os
import itertools
import math
import random
import time
from fractions import Fraction as Fr
import numpy as np
from mpmath import mp, mpf, acos, sqrt, exp, pi, factorial, quad, inf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aogrid import vtable, KAPPA, C, KAPPA_D, VBITS  # noqa: E402
import importlib  # noqa: E402
if os.environ.get('AO_PATH'):
    sys.path.insert(0, os.environ['AO_PATH'])
_M = importlib.import_module(os.environ.get('AO_MODULE', 'aoverified'))
lens_enc30, corner_full_v, cell_probs_v, level_E_v, tail_hi = (_M.lens_enc30, _M.corner_full_v, _M.cell_probs_v,
                                                               _M.level_E_v, _M.tail_hi)
PI_HI, up, INFK, EPS30, SH = _M.PI_HI, _M.up, _M.INFK, _M.EPS30, _M.SH
from aofloat import level_E_f, cell_probs_f, tail_f  # noqa: E402

mp.dps = 40
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(20261125)
fails = []
T00 = time.time()


def check(name, lo, hi, ref):
    if not (mpf(lo) <= ref <= mpf(hi)):
        fails.append((name, lo, hi, ref))
        return False
    return True


def lens_mp(d, r, v):
    if r <= 0 or v <= 0 or d >= r + v:
        return mpf(0)
    if d <= abs(r - v):
        return pi * min(r, v) ** 2
    c1 = (d * d + r * r - v * v) / (2 * d * r)
    c2 = (d * d + v * v - r * r) / (2 * d * v)
    K = (-d + r + v) * (d + r - v) * (d - r + v) * (d + r + v)
    return r * r * acos(c1) + v * v * acos(c2) - sqrt(K) / 2


def pois(A, n):
    return exp(-A) * A ** n / factorial(n)


def corner_mp(cons, d, v, with_x):
    """P(N(r) <= cap for (key, cap) in cons [, #background in B(x,v) <= 2 - 1{d <= v}]) by enumeration of the
    counts of all Venn regions (each count <= 2 suffices: every region count is bounded by a cap)."""
    if any(k >= INFK for k, _ in cons):
        return mpf(0)
    act = {}
    for k, cap in cons:
        if k > 0:
            act[k] = min(cap, act.get(k, 9))
    keys = sorted(act)
    rad = [mpf(k) / 4096 for k in keys]
    caps = [act[k] for k in keys]
    n = len(rad)
    L = [lens_mp(d, r, v) if with_x else mpf(0) for r in rad]
    xin = [1 if (with_x and d <= r) else 0 for r in rad]
    areas = []
    pr2 = mpf(0); pL = mpf(0)
    for i in range(n):
        ann = pi * (rad[i] ** 2 - pr2)
        areas += [L[i] - pL, ann - (L[i] - pL)]
        pr2 = rad[i] ** 2; pL = L[i]
    areas.append(pi * v * v - pL if with_x else mpf(0))
    nmax = 2 - (1 if (with_x and d <= v) else 0)
    P = [[pois(A, c) for c in range(3)] for A in areas]
    tot = mpf(0)
    for cnt in itertools.product(range(3), repeat=len(areas)):
        cum = 0; ok = True
        for i in range(n):
            cum += cnt[2 * i] + cnt[2 * i + 1]
            if cum + xin[i] > caps[i]:
                ok = False
                break
        if not ok:
            continue
        if sum(cnt[2 * i] for i in range(n)) + cnt[-1] > (nmax if with_x else 0):
            continue
        w = mpf(1)
        for a, c in enumerate(cnt):
            w *= P[a][c]
        tot += w
    return tot


def rand_key(lo=0, hi=2.75):
    return rng.randrange(int(lo * 256), int(hi * 256) + 1) * 16      # multiples of 2^-8, in units of 2^-12


def tail_ref(dcut, t, s1):
    """40-digit int_{dcut}^inf 2 pi d P(Poisson(pi g(d)^2) <= 2) dd, g(d) = (d - c - t)/kappa - s1 (rationals in)"""
    kap = mpf(KAPPA.numerator) / KAPPA.denominator; cc = mpf(C.numerator) / C.denominator
    tt = mpf(t.numerator) / t.denominator; ss = mpf(s1.numerator) / s1.denominator

    def integrand(d):
        gg = (d - cc - tt) / kap - ss
        u = pi * gg * gg
        return 2 * pi * d * exp(-u) * (1 + u + u * u / 2)
    d0 = mpf(dcut.numerator) / dcut.denominator
    return quad(integrand, [d0, d0 + mpf(1) / 16, d0 + mpf(1) / 4, d0 + 1, inf])


# ---------------------------------------------------------------- 1. lens
wmax = 0.0; amax = 0.0
for it in range(NR * 4):
    r30 = rand_key(0.01, 3.0) * SH
    v30 = rng.randrange(1, 3 * 2 ** 30)
    mode = it % 4
    if mode == 0:
        d30 = rng.randrange(1, 6 * 2 ** 30)
    elif mode == 1:
        d30 = r30 + v30 - rng.randrange(0, 3)                    # near tangency from outside
    elif mode == 2:
        d30 = max(1, abs(r30 - v30) + rng.randrange(-2, 3))        # near containment
    else:
        d30 = rand_key(0.01, 2.0) * SH + EPS30
    lo, hi = lens_enc30(d30, r30, v30)
    ref = lens_mp(mpf(d30) / 2 ** 30, mpf(r30) / 2 ** 30, mpf(v30) / 2 ** 30)
    check('lens', lo, hi, ref)
    amax = max(amax, hi - lo)
    if ref > 1e-6:
        wmax = max(wmax, (hi - lo) / float(ref))
print(f'1. lens_enc30: {NR * 4} cases, failures {sum(1 for f in fails if f[0] == "lens")}, '
      f'max absolute width {amax:.2e}, max relative width for areas above 1e-6 {wmax:.2e}', flush=True)

# ---------------------------------------------------------------- 2. corners
nfail0 = len(fails); wmax = 0.0; nz = 0
for it in range(NR):
    with_x = it % 4 != 0
    ka = rand_key(0, 1.6) if rng.random() > 0.15 else 0
    kb = rand_key(0, 2.0) if rng.random() > 0.1 else 0
    kc = rand_key(0.2, 2.75)
    if it % 7 == 0:
        kb = ka                                        # ties
    if it % 11 == 0:
        kc = kb
    if it % 13 == 0:
        ka = INFK
    d30 = rand_key(0.0, 2.6) * SH + EPS30
    v30 = rng.randrange(0, int(2.5 * 2 ** 30)) if rng.random() > 0.1 else 0
    if it % 9 == 0:
        v30 = d30 + rng.randrange(-1, 2)              # partner position on the threshold circle
    lo, hi = corner_full_v(ka, kb, kc, d30, v30, with_x)
    ref = corner_mp([(ka, 0), (kb, 1), (kc, 2)], mpf(d30) / 2 ** 30, mpf(v30) / 2 ** 30, with_x)
    check('corner', lo, hi, ref)
    if ref > 1e-300:
        wmax = max(wmax, (hi - lo) / float(ref)); nz += 1
    if ref > 1e-12 and (hi - lo) > 1e-8 * float(ref):
        fails.append(('corner-loose', ka, kb, kc, d30, v30, lo, hi))
print(f'2. corner_full_v: {NR} cases ({nz} nonzero), failures {len(fails) - nfail0}, '
      f'max relative width {wmax:.2e}', flush=True)


# ---------------------------------------------------------------- 3. cell probabilities without partner
def cell_prob_mp(a0, a1, b0, b1, s0, s1):
    """P(a0 <= r1 < a1, b0 <= r2 < b1, s0 < r3 <= s1) = int e^{-u3} F(u3) du3, u = pi r^2"""
    def U(x):
        return inf if x is None else pi * x * x
    al0, al1, be0, be1, si0, si1 = U(a0), U(a1), U(b0), U(b1), U(s0), U(s1)

    def F(u):
        hi2 = min(be1, u)
        if hi2 <= be0:
            return mpf(0)
        pts = sorted(set([be0, hi2] + [p for p in (al0, al1) if be0 < p < hi2]))
        tot = mpf(0)
        for p, q in zip(pts[:-1], pts[1:]):
            m = (p + q) / 2
            if m < al0:
                continue
            if m <= al1:
                tot += ((q - al0) ** 2 - (p - al0) ** 2) / 2
            else:
                tot += (al1 - al0) * (q - p)
        return tot
    bps = sorted(set([si0] + [p for p in (al0, al1, be0, be1) if si0 < p < si1] + ([si1] if si1 != inf else [])))
    if si1 == inf:
        bps.append(inf)
    return sum(quad(lambda u: exp(-u) * F(u), [p, q]) for p, q in zip(bps[:-1], bps[1:]))


nfail0 = len(fails); wmax = 0.0; amax = 0.0
for it in range(NR // 3):
    a0 = rand_key(0, 1.5); a1 = a0 + rng.randrange(1, 40) * 16
    b0 = rand_key(0, 1.8) if it % 3 else a0; b1 = b0 + rng.randrange(1, 40) * 16
    s0 = rand_key(0.1, 2.2) if it % 4 else b0; s1 = s0 + rng.randrange(1, 40) * 16
    if it % 10 == 0:
        a1 = INFK
    if it % 15 == 0:
        s1 = INFK
    A = np.array([a0, a1], np.int64); B = np.array([b0, b1], np.int64); S = np.array([s0, s1], np.int64)
    Pl, Ph = cell_probs_v(A, B, S, np.ones((1, 1, 1), np.bool_))
    f = lambda k: None if k >= INFK else mpf(k) / 4096
    ref = cell_prob_mp(f(a0), f(a1), f(b0), f(b1), f(s0), f(s1))
    check('cellP', Pl[0, 0, 0], Ph[0, 0, 0], ref)
    amax = max(amax, Ph[0, 0, 0] - Pl[0, 0, 0])
    if Ph[0, 0, 0] - Pl[0, 0, 0] > 1e-10:
        fails.append(('cellP-loose', a0, a1, b0, b1, s0, s1))
    if ref > 1e-6:
        wmax = max(wmax, (Ph[0, 0, 0] - Pl[0, 0, 0]) / float(ref))
print(f'3. cell_probs_v: {NR // 3} cells, failures {len(fails) - nfail0}, max absolute width {amax:.2e}, '
      f'max relative width for P above 1e-6 {wmax:.2e}', flush=True)


# ---------------------------------------------------------------- 4. level_E_v on small configurations
def level_cfg(A, B, S, t, h_u, dcut, gaps, fl, cnt):
    """level_E_v (and level_E_f) on one D_o cell with 2 x 2 (r1, r2) cells against the 40-digit sum of corners"""
    cand = np.zeros((2, 2, 1), np.bool_)
    for i in range(2):
        for j in range(2):
            cand[i, j, 0] = A[i] < B[j + 1] and B[j] < S[1]
    Fv = vtable(t, h_u, int(dcut[0] // h_u) + 2)
    E = level_E_v(Fv, h_u, h_u, A, B, S, cand, dcut)
    Ef = level_E_f(Fv, h_u, h_u, A, B, S, cand, dcut)
    for i in range(2):
        for j in range(2):
            if not cand[i, j, 0]:
                continue
            ref = mpf(0)
            for il in range(int(A[i] // h_u), int(dcut[0] // h_u)):
                l_u = il * h_u
                d = (mpf(l_u) * SH + EPS30) / 2 ** 30
                w = pi * (mpf(l_u + h_u) ** 2 - mpf(l_u) ** 2) / 4096 ** 2
                for sa in range(int(S[0]), int(S[1]), h_u):
                    sb = sa + h_u
                    v30 = int(Fv[il]) - EPS30 - sb * SH
                    # for v <= 0 the event D_x > v holds for every configuration; with v = 0 every region of
                    # B(x, v) in corner_mp has area 0, so the enumeration puts no condition on B(x, v)
                    if v30 <= 0:
                        cnt['vneg'] += 1
                        v30 = 0
                    else:
                        cnt['vpos'] += 1
                    v = mpf(v30) / 2 ** 30
                    U = mpf(0)
                    for ia in range(2):
                        for ib in range(2):
                            for js in range(2):
                                sgn = (-1) ** (ia + ib + js)
                                U += sgn * corner_mp([(int(A[i + ia]), 0), (int(B[j + ib]), 1), ((sa, sb)[js], 2)],
                                                     d, v, True)
                    ref += w * U
            check('levelE', 0.0, E[i, j, 0], ref)
            if ref > 0 and mpf(E[i, j, 0]) > ref * (1 + mpf('1e-6')):
                fails.append(('levelE-loose', i, j, E[i, j, 0], ref))
            if ref > 0:
                gaps.append(float((mpf(E[i, j, 0]) - ref) / ref)); fl.append(abs(Ef[i, j, 0] - float(ref)) / float(ref))


nfail0 = len(fails); gaps = []; fl = []; cnt4 = {'vneg': 0, 'vpos': 0}
for it in range(4):
    h_u = 64
    a0 = rand_key(0.3, 1.0) // h_u * h_u
    A = np.array([a0, a0 + 128, a0 + 256], np.int64)
    b0 = (a0 + rng.choice([0, 64, 128])) // h_u * h_u
    B = np.array([b0, b0 + 128, b0 + 256], np.int64)
    s0 = b0 + rng.choice([0, 128, 256])
    S = np.array([s0, s0 + 128], np.int64)
    t = Fr(rng.randrange(1, 64), 256)
    level_cfg(A, B, S, t, h_u, np.array([a0 + 5 * h_u], np.int64), gaps, fl, cnt4)
rng4 = random.Random(4004)
for it in range(2):
    # r1 in [1/4, 5/16), D_o in (5/8, 21/32]: v < 0 at the d-cells l < kappa (s' + eps) + c + t (about 0.27 + t)
    h_u = 64
    a0 = 1024
    A = np.array([a0, a0 + 128, a0 + 256], np.int64)
    b0 = a0 + 64 * it
    B = np.array([b0, b0 + 128, b0 + 256], np.int64)
    s0 = a0 + 1536
    S = np.array([s0, s0 + 128], np.int64)
    t = Fr(rng4.randrange(1, 64), 1024)
    level_cfg(A, B, S, t, h_u, np.array([a0 + 7 * h_u], np.int64), gaps, fl, cnt4)
print(f'4. level_E_v: {len(gaps)} cells on 6 configurations ({cnt4["vneg"]} (d-cell, bin) terms with v <= 0, '
      f'{cnt4["vpos"]} with v > 0), failures {len(fails) - nfail0}, relative excess of '
      f'the verified value over the 40-digit value: max {max(gaps):.2e}, min {min(gaps):.2e}; float version '
      f'relative error max {max(fl):.2e}', flush=True)

# ---------------------------------------------------------------- 5. thresholds
nfail0 = len(fails)
for it in range(NR * 3):
    h_u = rng.choice([8, 16, 32, 64])
    il = rng.randrange(0, 4 * 4096 // h_u)
    l = Fr(il * h_u, 4096)
    t = Fr(rng.randrange(1, 300), 512)
    sb = rng.randrange(0, 3 * 4096 // h_u) * h_u
    F = vtable(t, h_u, il + 1)[il]
    v30 = int(F) - EPS30 - sb * SH
    vex = (l - C - t) / KAPPA - Fr(EPS30, 2 ** 30) - Fr(sb, 4096)
    if not (v30 <= vex * 2 ** 30 < v30 + 1):
        fails.append(('vfloor', il, t, sb))
    dstar = l + Fr(EPS30, 2 ** 30)
    for _ in range(3):
        d = l + Fr(rng.randrange(0, 10 ** 6), 10 ** 6) * Fr(h_u, 4096)
        if not ((d - C - t) / KAPPA - abs(d - dstar) >= (l - C - t) / KAPPA - Fr(EPS30, 2 ** 30)):
            fails.append(('vshift', il, t, d))
print(f'5. thresholds: {NR * 3} cases, failures {len(fails) - nfail0}', flush=True)

# ---------------------------------------------------------------- 6. tails
nfail0 = len(fails); ratios = []
for it in range(30):
    s1 = Fr(rng.randrange(64, 700), 256)
    t = Fr(rng.randrange(1, 256), 512)
    dcut = s1 + Fr(rng.randrange(256, 700), 256)
    g = (dcut - C - t) / KAPPA - s1
    if g <= 0:
        continue
    glo = math.floor(g * 2 ** 30) / 2 ** 30
    T = tail_hi(float(dcut), glo, KAPPA_D)
    ref = tail_ref(dcut, t, s1)
    check('tail', 0.0, T, ref)
    ratios.append(T / float(ref) if ref > 0 else float('inf'))
    if ratios[-1] > 1.1:
        fails.append(('tail-loose', float(s1), float(t), float(dcut), ratios[-1]))
nf6a = len(fails) - nfail0
# D_o cells with s1 = 1/16, 1/8 and small t: e = c + t + kappa s1 <= 0 for 8 of the 12 (s1, t), and then
# d/g <= kappa, so the factor kappa of max(kappa, dcut/g) is the one that bounds the integral.  These cases test
# containment; for dcut = 1/16 the factor max(kappa, dcut/g) is loose by up to a factor 2, so the tightness limit
# is 2.5 here (the random cases above keep the limit 1.1).
rneg = []; rpos = []
for s1 in (Fr(1, 16), Fr(1, 8)):
    for t in (Fr(1, 1024), Fr(1, 256), Fr(1, 128), Fr(1, 64), Fr(1, 32), Fr(3, 64)):
        e = C + t + KAPPA * s1
        for dc_u in (256, 1024, 4096, 8192):
            dcut = Fr(dc_u, 4096)
            g = (dcut - C - t) / KAPPA - s1
            assert g > 0
            glo = math.floor(g * 2 ** 30) / 2 ** 30
            T = tail_hi(float(dcut), glo, KAPPA_D)
            ref = tail_ref(dcut, t, s1)
            check('tail-e', 0.0, T, ref)
            r = T / float(ref)
            (rneg if e <= 0 else rpos).append(r)
            if r > 2.5:
                fails.append(('tail-loose', float(s1), float(t), float(dcut), r))
print(f'6. tail_hi: {len(ratios)} random cases, ratio bound/integral in [{min(ratios):.3f}, {max(ratios):.3f}], '
      f'failures {nf6a}; {len(rneg) + len(rpos)} cases with s1 = 1/16, 1/8 ({len(rneg)} with c + t + kappa s1 <= 0, '
      f'ratio in [{min(rneg):.3f}, {max(rneg):.3f}]; {len(rpos)} with e > 0, ratio in [{min(rpos):.3f}, '
      f'{max(rpos):.3f}]), failures {len(fails) - nfail0 - nf6a}', flush=True)

# ---------------------------------------------------------------- 7. weights
nfail0 = len(fails)
for it in range(NR):
    h_u = rng.choice([8, 16, 32, 64]); l_u = rng.randrange(0, 5 * 4096 // h_u) * h_u
    hh = h_u / 4096; lo_ = l_u / 4096
    w = up(PI_HI * (hh * (2.0 * lo_ + hh)))
    assert hh * (2.0 * lo_ + hh) == float(Fr(h_u * (2 * l_u + h_u), 4096 ** 2))
    check('weight', 0.0, w, pi * (mpf(l_u + h_u) ** 2 - mpf(l_u) ** 2) / 4096 ** 2)
print(f'7. weights: {NR} cases, failures {len(fails) - nfail0}', flush=True)


# ---------------------------------------------------------------- 8. interval extension on wide boxes
def box_poly(cons, enc, gam, nmax, with_x, side):
    """40-digit polynomial factor of a corner at the lower (side 0) or upper (side 1) end of the area box defined
    by the enclosures enc[key] = (q_lo, q_hi, L_lo, L_hi, x) of r^2 and of |B(o, r) n B(x, v)| and gam = (lo, hi)
    of gamma, with the formulas documented in aoverified.poly_corner (sorted distinct keys, q_0 = L_0 = 0):
        A_i     in [pi max(0, q_i^lo - q_{i-1}^hi), pi (q_i^hi - q_{i-1}^lo)],
        alpha_i in [max(0, L_i^lo - L_{i-1}^hi), min(L_i^hi - L_{i-1}^lo, A_i^hi)]   (0 without partner),
        beta_i  in [max(0, A_i^lo - alpha_i^hi), A_i^hi - alpha_i^lo].
    The polynomial is the sum over counts u_i in alpha_i, w_i in beta_i, g in gamma with cumulative counts at most
    the caps k - x and sum u + g <= nmax of prod alpha^u/u! beta^w/w! gamma^g/g!."""
    if any(k >= INFK for k, _ in cons):
        return mpf(0)
    act = {}
    for key, k in cons:
        if key > 0:
            cap = k - enc[key][4]
            if cap < 0:
                return mpf(0)
            act[key] = min(cap, act.get(key, 9))
    keys = sorted(act)
    caps = [act[k] for k in keys]
    al = []; be = []
    pql = mpf(0); pqh = mpf(0); pLl = mpf(0); pLh = mpf(0)
    for key in keys:
        ql, qh, Ll, Lh = (mpf(z) for z in enc[key][:4])
        Alo = pi * max(mpf(0), ql - pqh); Ahi = pi * (qh - pql)
        if with_x:
            alo = max(mpf(0), Ll - pLh); ahi = min(Lh - pLl, Ahi)
        else:
            alo = mpf(0); ahi = mpf(0)
        blo = max(mpf(0), Alo - ahi); bhi = Ahi - alo
        al.append(alo if side == 0 else ahi); be.append(blo if side == 0 else bhi)
        pql, pqh, pLl, pLh = ql, qh, Ll, Lh
    g = mpf(gam[side]) if with_x else mpf(0)
    n = len(keys)
    out = [mpf(0)]

    def rec(i, cum, cv, wgt):
        if i == n:
            if with_x:
                out[0] += wgt * sum(g ** m / factorial(m) for m in range(nmax - cv + 1))
            else:
                out[0] += wgt
            return
        for u in range(3):
            if (with_x and cv + u > nmax) or (not with_x and u > 0):
                break
            for w in range(3):
                if cum + u + w > caps[i]:
                    break
                rec(i + 1, cum + u + w, cv + u, wgt * al[i] ** u / factorial(u) * be[i] ** w / factorial(w))
    rec(0, 0, 0, mpf(1))
    return out[0]


rng8 = random.Random(8008); nfail0 = len(fails); nlens = 0; F8 = 1e-3; wb8 = np.zeros((2, 2, 3, 3))
for it in range(NR):
    with_x = it % 5 != 0
    ka = rng8.randrange(1, 160) * 16 if rng8.random() > 0.15 else 0
    kb = rng8.randrange(1, 180) * 16 if rng8.random() > 0.1 else 0
    kc = rng8.randrange(10, 200) * 16
    if it % 7 == 0:
        kb = ka
    if it % 11 == 0:
        kc = kb
    if it % 17 == 0:
        ka = INFK
    d30 = rng8.randrange(0, 220) * 16 * SH + EPS30
    v30 = rng8.randrange(2 ** 26, int(2.5 * 2 ** 30))
    if it % 9 == 0:
        v30 = d30
    keys = (ka, kb, kc)
    nmax = 1 if (with_x and d30 <= v30) else 2
    enc0 = {}
    for k in set(keys):
        if k >= INFK or k <= 0:
            enc0[k] = (0.0, 0.0, 0.0, 0.0, 0)
            continue
        q = (k / 4096) ** 2
        L = lens_enc30(d30, k * SH, v30) if with_x else (0.0, 0.0)
        enc0[k] = (q, q, L[0], L[1], 1 if (with_x and d30 <= k * SH) else 0)
    encw = {k: (q0 * (1 - F8), q1 * (1 + F8), L0 * (1 - F8), L1 * (1 + F8), x)
            for k, (q0, q1, L0, L1, x) in enc0.items()}
    v = v30 * 2.0 ** -30
    V0 = (_M.dnp(_M.PI_LO * _M.dnp(v * v)), up(PI_HI * up(v * v))) if with_x else (0.0, 0.0)
    Vw = (V0[0] * (1 - F8), V0[1] * (1 + F8))
    km = max(k for k in keys if k < INFK) if any(k < INFK for k in keys) else 0
    if km > 0 and enc0[km][3] > 0:
        nlens += 1
    # exp_union: point and wide
    if 0 < km:
        e0 = _M.exp_union(enc0[km][0], enc0[km][1], V0[0], V0[1], enc0[km][2], enc0[km][3], with_x)
        ew = _M.exp_union(encw[km][0], encw[km][1], Vw[0], Vw[1], encw[km][2], encw[km][3], with_x)
        qlw, qhw, Llw, Lhw = (mpf(z) for z in encw[km][:4])
        Xlo = pi * qlw + (max(mpf(0), mpf(Vw[0]) - Lhw) if with_x else 0)
        Xhi = pi * qhw + (max(mpf(0), mpf(Vw[1]) - Llw) if with_x else 0)
        if not (mpf(ew[0]) <= exp(-Xhi) and mpf(ew[1]) >= exp(-Xlo)):
            fails.append(('box-exp', it, ew[0], ew[1], exp(-Xhi), exp(-Xlo)))
        if with_x and not (mpf(ew[2]) <= max(mpf(0), mpf(Vw[0]) - Lhw) and mpf(ew[3]) >= max(mpf(0), mpf(Vw[1]) - Llw)):
            fails.append(('box-gamma', it, ew[2], ew[3]))
        if not (ew[0] <= e0[0] and ew[1] >= e0[1] and ew[2] <= e0[2] and ew[3] >= e0[3]):
            fails.append(('isotone-exp', it, e0, ew))
        g0 = (e0[2], e0[3])
    else:
        g0 = (0.0, 0.0)
    gw = (g0[0] * (1 - F8), g0[1] * (1 + F8))

    def call(enc, gam):
        args = []
        for k, kk in zip(keys, (0, 1, 2)):
            ql, qh, Ll, Lh, x = enc[k]
            args += [k, kk, ql, qh, Ll, Lh, x]
        return _M.poly_corner(*args, nmax, gam[0], gam[1], with_x, wb8)
    p0 = call(enc0, g0); pw = call(encw, gw)
    cons = [(ka, 0), (kb, 1), (kc, 2)]
    blo = box_poly(cons, encw, gw, nmax, with_x, 0)
    bhi = box_poly(cons, encw, gw, nmax, with_x, 1)
    if not (mpf(pw[0]) <= blo and mpf(pw[1]) >= bhi):
        fails.append(('box-poly', it, keys, d30, v30, pw, float(blo), float(bhi)))
    if not (pw[0] <= p0[0] and pw[1] >= p0[1]):
        fails.append(('isotone-poly', it, keys, d30, v30, p0, pw))
print(f'8. wide boxes (relative widening {F8:g}): {NR} corners ({nlens} with a nonempty lens at the largest '
      f'radius), failures {len(fails) - nfail0}', flush=True)

# ---------------------------------------------------------------- 9. one full level in exact rationals
nfail0 = len(fails); t9 = time.time()
A9 = np.arange(0, 10241, 256, dtype=np.int64)          # the partition of run_ao.py with widths 1/16
B9 = np.arange(0, 11265, 256, dtype=np.int64)
S9 = np.arange(0, 12289, 256, dtype=np.int64)
ii = np.arange(len(A9) - 1)[:, None, None]; jj = np.arange(len(B9) - 1)[None, :, None]
kk = np.arange(len(S9) - 1)[None, None, :]
mask9 = (A9[ii] < B9[jj + 1]) & (B9[jj] < S9[kk + 1]) & (A9[ii] < S9[kk + 1])
h9 = 64; t9l = Fr(1, 128)
Plo9, Phi9 = cell_probs_v(A9, B9, S9, mask9)
Pf9 = cell_probs_f(A9, B9, S9, mask9)
ns9 = len(S9) - 1
dcut9 = np.zeros(ns9, np.int64); Tk9 = np.zeros(ns9); s1s = []
for k in range(ns9):                                   # run_ao.dcut_and_tail with tail_hi of the module under test
    s1 = Fr(int(S9[k + 1]), 4096)
    l_u = int(S9[k + 1])
    while tail_f(l_u / 4096, float(t9l), float(s1)) > 1e-14:
        l_u += h9
    l_u = -(-l_u // h9) * h9
    g = (Fr(l_u, 4096) - C - t9l) / KAPPA - s1
    assert g > 0
    dcut9[k] = l_u
    Tk9[k] = tail_hi(l_u / 4096, math.floor(g * 2 ** 30) / 2 ** 30, KAPPA_D)
    s1s.append(s1)
Fv9 = vtable(t9l, h9, int(dcut9.max() // h9) + 2)
Ef9 = level_E_f(Fv9, h9, h9, A9, B9, S9, mask9 & (Pf9 > 1e-12), dcut9)
cand9 = mask9 & (Pf9 > 1e-12) & ((Pf9 - Ef9 / 2) > -1e-9)
E9 = level_E_v(Fv9, h9, h9, A9, B9, S9, cand9, dcut9)
b9, npos9, pos9 = _M.level_value_v(Plo9, E9, Tk9, cand9)
ex9 = Fr(0); posx = np.zeros_like(cand9)
for i, j, k in zip(*np.nonzero(cand9)):
    val = Fr(float(Plo9[i, j, k])) - (Fr(float(E9[i, j, k])) + Fr(float(Tk9[k]))) / 2
    if val > 0:
        ex9 += val; posx[i, j, k] = True
if not Fr(float(b9)) <= ex9:
    fails.append(('level-value-above-exact', float(b9), float(ex9)))
if not np.array_equal(pos9, posx):
    fails.append(('level-value-cells', int(npos9), int(posx.sum())))
if ex9 - Fr(float(b9)) > Fr(1, 10 ** 12):
    fails.append(('level-value-loose', float(b9), float(ex9)))
tot9 = _M.add_level(1e-4, 1.0 / 128, b9)
exl = Fr(1e-4) + Fr(1, 128) * Fr(float(b9))
if not (Fr(float(tot9)) <= exl and exl - Fr(float(tot9)) < Fr(1, 10 ** 18)):
    fails.append(('add-level', float(tot9), float(exl)))
nt9 = 0; rt9 = []
for k in (0, 1, 2, 5, 20, 47):
    ref = tail_ref(Fr(int(dcut9[k]), 4096), t9l, s1s[k])
    nt9 += 1; rt9.append(float(mpf(Tk9[k]) / ref))
    check('tail-prod', 0.0, Tk9[k], ref)
print(f'9. level t = 1/128, h = ks = 2^-6: {int(cand9.sum())} candidates (coarse log 12256), positive {int(npos9)} '
      f'(exact {int(posx.sum())}, log 7225), b_1 = {float(b9):.12e} = {float(b9).hex()} (log 8.601510878416e-03), '
      f'exact sum {float(ex9):.15e}, gap {float(ex9 - Fr(float(b9))):.2e}; tails of {nt9} D_o slices '
      f'(s1 = 1/16 and 1/8 with e <= 0) bound/integral in [{min(rt9):.4f}, {max(rt9):.4f}]; failures '
      f'{len(fails) - nfail0} [{time.time() - t9:.0f}s]', flush=True)

print(f'TOTAL FAILURES: {len(fails)}   [{time.time() - T00:.0f}s]')
for f in fails[:20]:
    print('   ', f)
