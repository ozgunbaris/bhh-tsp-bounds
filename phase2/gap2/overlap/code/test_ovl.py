"""Tests of the verified overlap-correction code (ovl_verified.py, ovl_dlow.py); DESIGN_OVERLAP.md Section 7.5.

Parts (each prints its counts; the last line is 'total failures: K'):
  A  Corollary O3 (D_cov) against the exact Phi(0) - Phi(vs) in 40-digit mpmath: point means (bound <= exact and
     kept fraction) and boxes of means (bound <= exact at random points of the box); tolerance 1e-30 for the
     mpmath rounding of an exact 0 (cases with m2, m3 <= 0, where Phi does not depend on vs)             [test 1]
  B  sure_iv / poss_iv against the exact ray set {r >= 0 : r^2 - 2 b r + p <= 0} in mpmath, also with b, p
     perturbed inside the bounds                                                                          [test 3]
  C  sector_b: b(psi) = dx cos psi + dy sin psi at random psi of a sector (mpmath) inside [bmin, bmax]
  D  dist_range_v: distances at random points (mpmath) inside the enclosure
  E  cos_range_v: cos at random points and at the critical points (mpmath) inside the enclosure
  F  Lemma O4 discs: exact disc inclusions |c1 - c2| + R1 <= R2 in mpmath for random configurations of the box and
     far points of the piece (B2in in B2 in B2out, B3 likewise, Xs in X in Xe, p1 and O discs)           [test 2]
  G  sweep_v: lower bounds vs <= the exact Venn atoms and f- <= f <= f+ at random (F, x) of (box, piece); exact
     areas from the pilot's all_inter (floating point, Green's theorem; tolerance 1e-10)                  [test 3]
  H  main_box: a2, a3, U, pi_i at random points of the box (pilot main_areas, floating point) inside the
     enclosures; decided box statuses agree with the point memberships                                     [test 4]
  I  end to end, pointwise: the value of a sub-piece (recomputed from the same primitives as corr_box) <= the exact
     c_x = L6_x - E_p1 P(x bad, E2, E3) at random (F, x) of (box, sub-piece) (pilot functions, exact atoms,
     floating point, tolerance 1e-12); at the same points the value is <= c_state at the true count state (Lemma O7:
     the enumerated states contain it); every kept sub-piece has no point of R2 u R3 at 24 points of its outer
     arc u = ub; half of the pieces lie next to p3 or p2 and half of the u-steps below 0.06            [tests 4, 5]
  J  end to end, integrated: corr_box(Z) <= Corr(F) for random F in Z, Corr(F) by a 3 x 3 midpoint rule on every
     (u-step, piece) cell of the exact c_x (floating point; Corr- is 0.3 to 0.6 of Corr, far beyond the quadrature
     error)                                                                                                   [test 6]
  K  D-(C_k) <= D+(C_k) of vp_cells (and the ratio) on cells of random columns; D- against a midpoint rule of
     rho Jac in u (floating point, 4^3 points per sub-cell; D- more than 0.2 percent above it counts as a failure,
     a floating-point check, not a proof)                                                                     [test 7]
  L  the grid lookup of ovl_run.sub_ranges: the chosen runs of boxes cover random hulls (exact comparisons), and a
     hull that reaches an s edge by one double stays in one s range
  N  corr_box on one u-step equals the sum of the sub-piece values of the Python re-implementation used in I (so
     the state enumeration and the R exclusion inside corr_box are those validated by I), on u-steps at the
     o-in-X surface u* and below u = 0.06
  M  c_state (Lemmas O2 and O6) <= the exact p1 mixture sum_(a,i) P(a,i) D_(a,i) plus the coupling part, with the
     same lower bounds D_(a,i) and v-masses, at random exact (pi, f) inside random enclosures (floating point)
usage: nice -n 15 env NUMBA_NUM_THREADS=2 python3 test_ovl.py [--parts ABCDEFGHIJKLMN] [--n N] [--seed S]
"""
import argparse
import math
import os
import sys
import time

import ovl_env  # noqa: F401
import mpmath as mp
import numpy as np
from numba import njit

import ovl_verified as OV  # noqa: E402
import ovl_dlow as ODL  # noqa: E402
import vp_cells as VC  # noqa: E402
import vp_main as VM  # noqa: E402
import vp_tables as VT  # noqa: E402
from vp_poisson import NROW, KC  # noqa: E402

_PILOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pilot'))
if _PILOT not in sys.path:
    sys.path.insert(0, _PILOT)
import ovl_pilot as OP  # noqa: E402
from venn_copy import all_inter, lens  # noqa: E402

mp.mp.dps = 40
KAPPA = OV.KAPPA
C = OV.C
FAIL = 0


def fail(msg):
    global FAIL
    FAIL += 1
    if FAIL <= 30:
        print('  FAIL', msg)


# ============================================================================================ exact Poisson (mpmath)
def mpois(n, mu):
    if n < 0:
        return mp.mpf(0)
    mu = mp.mpf(mu)
    if mu == 0:
        return mp.mpf(1) if n == 0 else mp.mpf(0)
    return mp.exp(-mu) * mu ** n / mp.factorial(n)


def mcdf(n, mu):
    return mp.fsum(mpois(k, mu) for k in range(0, n + 1)) if n >= 0 else mp.mpf(0)


def msf(n, mu):
    return mp.mpf(1) if n <= 0 else 1 - mcdf(n - 1, mu)


def mJ(m2, m3, a, b, s):
    M = max(m2, m3, 0)
    tot = msf(M, s)
    for y in range(M):
        tot += mpois(y, s) * msf(m2 - y, a) * msf(m3 - y, b)
    return tot


def mPhi(K, m2, m3, A, a2, a3, U, v2, v3, v23):
    if K < 0:
        return mp.mpf(0)
    A, a2, a3, U, v2, v3, v23 = (mp.mpf(z) for z in (A, a2, a3, U, v2, v3, v23))
    tot = mp.mpf(0)
    for j2 in range(K + 1):
        for j3 in range(K + 1 - j2):
            for j23 in range(K + 1 - j2 - j3):
                w = mpois(j2, v2) * mpois(j3, v3) * mpois(j23, v23)
                tot += w * mcdf(K - j2 - j3 - j23, A - v2 - v3 - v23) * mJ(m2 - j2 - j23, m3 - j3 - j23, a2 - v2,
                                                                          a3 - v3, U - v23)
    return tot


# ============================================================================================ A
def part_A(n, rng):
    print('A: Corollary O3 against exact Phi(0) - Phi(vs) (mpmath 40 digits)')
    CT = np.empty((11, NROW, KC))
    nviol = 0
    ratios = []
    nbox = 0
    nbviol = 0
    rbox = []
    for trial in range(n):
        K = int(rng.integers(-1, 3))
        m2 = int(rng.integers(-1, 4))
        m3 = int(rng.integers(-1, 4))
        A = float(rng.uniform(0.2, 4))
        a2 = float(rng.uniform(0.0, 2))
        a3 = float(rng.uniform(0.0, 2))
        U = float(rng.uniform(0, 0.8))
        s2 = float(rng.uniform(0, 1) * a2)
        s3 = float(rng.uniform(0, 1) * a3)
        s23 = float(rng.uniform(0, 1) * U)
        if rng.random() < 0.15:
            s2 = 0.0
        if rng.random() < 0.15:
            s23 = 0.0
        tot = s2 + s3 + s23
        if tot > A:
            f = A / tot * float(rng.uniform(0.3, 0.99))
            s2 *= f
            s3 *= f
            s23 *= f
        ex = mPhi(K, m2, m3, A, a2, a3, U, 0, 0, 0) - mPhi(K, m2, m3, A, a2, a3, U, s2, s3, s23)
        OV.build_cov(A, A, a2, a2, a3, a3, U, U, s2, s3, s23, CT)
        d = OV.D_cov(K, m2, m3, s2, s3, s23, CT)
        if not (d >= 0.0) or mp.mpf(d) > ex + mp.mpf('1e-30'):
            nviol += 1
            fail('A point K=%d m=(%d,%d) bound %r exact %s' % (K, m2, m3, d, mp.nstr(ex, 20)))
        if ex > mp.mpf('1e-6'):
            ratios.append(float(mp.mpf(d) / ex))
        # boxes of means: the bound over the box must not exceed the exact difference at any point of the box
        if trial % 4 == 0:
            e = float(rng.uniform(0.01, 0.1))
            Alo = max(A * (1 - e), s2 + s3 + s23)
            ranges = [(Alo, A * (1 + e)), (max(a2 * (1 - e), s2), a2 * (1 + e)), (max(a3 * (1 - e), s3), a3 * (1 + e)),
                      (max(U * (1 - e), s23), U * (1 + e))]
            OV.build_cov(ranges[0][0], ranges[0][1], ranges[1][0], ranges[1][1], ranges[2][0], ranges[2][1],
                         ranges[3][0], ranges[3][1], s2, s3, s23, CT)
            db = OV.D_cov(K, m2, m3, s2, s3, s23, CT)
            nbox += 1
            mn = None
            for _ in range(6):
                pt = [float(rng.uniform(lo, hi)) for lo, hi in ranges]
                if rng.random() < 0.3:
                    pt = [lo if rng.random() < 0.5 else hi for lo, hi in ranges]
                exb = (mPhi(K, m2, m3, pt[0], pt[1], pt[2], pt[3], 0, 0, 0)
                       - mPhi(K, m2, m3, pt[0], pt[1], pt[2], pt[3], s2, s3, s23))
                mn = exb if mn is None or exb < mn else mn
            if mp.mpf(db) > mn + mp.mpf('1e-30'):
                nbviol += 1
                fail('A box bound %r exact min %s' % (db, mp.nstr(mn, 20)))
            if ex > mp.mpf('1e-6'):
                rbox.append(float(mp.mpf(db) / ex))
    r = np.array(ratios)
    print('  %d point cases: %d above exact; kept fraction (exact > 1e-6, %d cases): min %.6f median %.6f' % (
        n, nviol, r.size, r.min() if r.size else np.nan, np.median(r) if r.size else np.nan))
    rb = np.array(rbox)
    print('  %d box cases: %d above the exact minimum at sampled points; kept fraction: min %.3f median %.3f' % (
        nbox, nbviol, rb.min() if rb.size else np.nan, np.median(rb) if rb.size else np.nan))


# ============================================================================================ B
def exact_set(b, p):
    b = mp.mpf(b)
    p = mp.mpf(p)
    if p <= 0:
        return mp.mpf(0), b + mp.sqrt(b * b - p)
    if b > 0 and b * b >= p:
        q = mp.sqrt(b * b - p)
        return b - q, b + q
    return None


def part_B(n, rng):
    print('B: sure and possible ray intervals (mpmath)')
    bad = 0
    nn = 0
    for _ in range(n):
        b = float(rng.uniform(-2, 2))
        p = float(rng.uniform(-2, 2))
        if rng.random() < 0.2:
            p = b * b * float(rng.uniform(0.98, 1.02))
        if rng.random() < 0.1:
            p = 0.0
        # true (b', p') with b' >= b, p' <= p for the sure set; b' <= b, p' >= p for the possible set
        for kind in range(2):
            db = float(rng.uniform(0, 0.05)) * (1 if rng.random() < 0.7 else 0)
            dp = float(rng.uniform(0, 0.05)) * (1 if rng.random() < 0.7 else 0)
            if kind == 0:
                lo, hi = OV.sure_iv(b, p)
                E = exact_set(mp.mpf(b) + db, mp.mpf(p) - dp)
                if lo <= hi:
                    nn += 1
                    if E is None or not (E[0] <= lo and hi <= E[1]):
                        bad += 1
                        fail('B sure b=%r p=%r (%r, %r) exact %s' % (b, p, lo, hi, E))
            else:
                lo, hi = OV.poss_iv(b, p)
                E = exact_set(mp.mpf(b) - db, mp.mpf(p) + dp)
                if E is not None:
                    nn += 1
                    if not (lo <= hi and lo <= E[0] and E[1] <= hi):
                        bad += 1
                        fail('B poss b=%r p=%r (%r, %r) exact %s' % (b, p, lo, hi, E))
    print('  %d nonempty checks, %d failures' % (nn, bad))


# ============================================================================================ C
def part_C(n, rng):
    print('C: b(psi) over a sector (mpmath)')
    ANG, CS = OV.sector_table(64)
    BE = np.empty((65, 4))
    bad = 0
    for _ in range(n):
        dx = float(rng.uniform(-3, 3))
        dy = float(rng.uniform(-3, 3))
        if rng.random() < 0.1:
            dx = 0.0
        dxl = dxh = dx
        dyl = dyh = dy
        OV.b_ends(dxl, dxh, dyl, dyh, CS, BE)
        dnh = float(np.nextafter(math.hypot(dx, dy) * (1 + 1e-15), np.inf))
        q = int(rng.integers(0, 64))
        bmin, bmax = OV.sector_b(BE, q, dnh)
        for k in range(20):
            psi = mp.mpf(ANG[q]) + (mp.mpf(ANG[q + 1]) - mp.mpf(ANG[q])) * mp.mpf(k) / 19
            v = dx * mp.cos(psi) + dy * mp.sin(psi)
            if v < bmin or v > bmax:
                bad += 1
                fail('C dx=%r dy=%r sector %d value %s range (%r, %r)' % (dx, dy, q, mp.nstr(v, 20), bmin, bmax))
                break
    print('  %d sectors, %d failures' % (n, bad))


# ============================================================================================ D, E
def part_D(n, rng):
    print('D: distance ranges (mpmath)')
    bad = 0
    for _ in range(n):
        r1 = sorted(rng.uniform(0.01, 3, 2))
        r2 = sorted(rng.uniform(0.01, 3, 2))
        if rng.random() < 0.3:
            r2 = [r1[0], r1[0] + float(rng.uniform(0, 0.05))]
        d0 = float(rng.uniform(-7, 4))
        d1 = d0 + float(rng.uniform(0, 1.5))
        lo, hi = OV.dist_range_v(float(r1[0]), float(r1[1]), float(r2[0]), float(r2[1]), d0, d1)
        for k in range(40):
            a = mp.mpf(r1[0]) + (mp.mpf(r1[1]) - mp.mpf(r1[0])) * mp.mpf(rng.random() if k > 3 else k % 2)
            b = mp.mpf(r2[0]) + (mp.mpf(r2[1]) - mp.mpf(r2[0])) * mp.mpf(rng.random() if k > 3 else k // 2)
            g = mp.mpf(d0) + (mp.mpf(d1) - mp.mpf(d0)) * mp.mpf(rng.random())
            v = mp.sqrt(a * a + b * b - 2 * a * b * mp.cos(g))
            if v < lo or v > hi:
                bad += 1
                fail('D value %s range (%r, %r)' % (mp.nstr(v, 20), lo, hi))
                break
    print('  %d cases, %d failures' % (n, bad))


def part_E(n, rng):
    print('E: cos ranges (mpmath)')
    bad = 0
    for _ in range(n):
        a = float(rng.uniform(-12, 11))
        b = a + float(rng.uniform(0, 3) if rng.random() < 0.9 else rng.uniform(0, 1e-9))
        lo, hi = OV.cos_range_v(a, b)
        pts = [mp.mpf(a), mp.mpf(b)] + [mp.mpf(a) + (mp.mpf(b) - mp.mpf(a)) * mp.mpf(rng.random())
                                         for _ in range(20)]
        for k in range(-4, 5):
            c = k * mp.pi
            if mp.mpf(a) <= c <= mp.mpf(b):
                pts.append(c)
        for x in pts:
            v = mp.cos(x)
            if v < lo or v > hi:
                bad += 1
                fail('E [%r, %r] cos %s range (%r, %r)' % (a, b, mp.nstr(v, 20), lo, hi))
                break
    print('  %d intervals, %d failures' % (n, bad))


# ============================================================================================ random boxes
def rand_box(rng, hset=(0.005, 0.01, 0.02), nphis=(32, 64)):
    h = float(rng.choice(hset))
    r3lo = round(float(rng.uniform(0.5, 1.8)) / h) * h
    r3hi = r3lo + h
    smax = max(0.0, ((1 - KAPPA) * r3lo + 0.08 - 0.01) / (1 + KAPPA) - h)
    slo = math.floor(float(rng.uniform(0, smax)) / h) * h
    shi = slo + h
    nph = int(rng.choice(nphis))
    b = int(rng.integers(0, nph))
    e = VT.phi_bin_edges(nph)
    t = float(rng.choice([0.0025, 0.01, 0.03, 0.06, 0.12, 0.2]))
    return t, r3lo, r3hi, slo, shi, float(e[b]), float(e[b + 1])


def mW(t, r3, q):
    return (q - mp.mpf(C) - t) / mp.mpf(KAPPA) - r3


def incl(c1, R1, c2, R2):
    """B(c1, R1) inside B(c2, R2) (R1 < 0: empty)"""
    if R1 < 0:
        return True
    return mp.sqrt((c1[0] - c2[0]) ** 2 + (c1[1] - c2[1]) ** 2) + R1 <= R2


def part_F(n, rng):
    print('F: Lemma O4 disc inclusions (mpmath)')
    bad = 0
    ncase = 0
    D = np.empty((7, 3))
    for _ in range(n):
        t, r3lo, r3hi, slo, shi, phlo, phhi = rand_box(rng)
        if not OV.box_discs(t, r3lo, r3hi, slo, shi, phlo, phhi, D):
            continue
        nth = int(rng.choice([32, 48]))
        jt = int(rng.integers(0, nth))
        dth = (2.0 * OV.PI_LO) / nth
        tha = -OV.PI_LO + jt * dth
        thb = OV.PI_LO if jt == nth - 1 else -OV.PI_LO + (jt + 1) * dth
        ua = round(float(rng.uniform(0, 0.29)), 2)
        ub = round(ua + 0.01, 10)
        x0, y0, gs, ge = OV.x_discs(t, r3lo, r3hi, ua, ub, tha, thb)
        for _k in range(8):
            ncase += 1
            r3 = mp.mpf(r3lo) + (mp.mpf(r3hi) - mp.mpf(r3lo)) * mp.mpf(rng.random())
            s = mp.mpf(slo) + (mp.mpf(shi) - mp.mpf(slo)) * mp.mpf(rng.random())
            ph = mp.mpf(phlo) + (mp.mpf(phhi) - mp.mpf(phlo)) * mp.mpf(rng.random())
            r2 = r3 - s
            p2 = (r2 * mp.cos(ph), r2 * mp.sin(ph))
            w2 = mW(t, r3, r2)
            w3 = mW(t, r3, r3)
            u = mp.mpf(ua) + (mp.mpf(ub) - mp.mpf(ua)) * mp.mpf(rng.random())
            th = mp.mpf(tha) + (mp.mpf(thb) - mp.mpf(tha)) * mp.mpf(rng.random())
            x = ((r3 + u) * mp.cos(th), (r3 + u) * mp.sin(th))
            g = mW(t, r3, r3 + u)
            o = (mp.mpf(0), mp.mpf(0))
            checks = [
                ('B2in', incl((mp.mpf(D[0, 0]), mp.mpf(D[0, 1])), mp.mpf(D[0, 2]), p2, w2)),
                ('B2out', incl(p2, w2, (mp.mpf(D[1, 0]), mp.mpf(D[1, 1])), mp.mpf(D[1, 2]))),
                ('B3in', incl((mp.mpf(D[2, 0]), mp.mpf(D[2, 1])), mp.mpf(D[2, 2]), (r3, mp.mpf(0)), w3)),
                ('B3out', incl((r3, mp.mpf(0)), w3, (mp.mpf(D[3, 0]), mp.mpf(D[3, 1])), mp.mpf(D[3, 2]))),
                ('Oout', incl(o, r3, o, mp.mpf(D[4, 2]))),
                ('P1in', incl(o, mp.mpf(D[5, 2]), o, r2)),
                ('P1out', incl(o, r2, o, mp.mpf(D[6, 2]))),
                ('Xs', incl((mp.mpf(x0), mp.mpf(y0)), mp.mpf(gs), x, g)),
                ('Xe', incl(x, g, (mp.mpf(x0), mp.mpf(y0)), mp.mpf(ge))),
            ]
            for name, okv in checks:
                if not okv:
                    bad += 1
                    fail('F %s box %r piece (%r, %r, %r, %r)' % (name, (t, r3lo, r3hi, slo, shi, phlo, phhi), ua, ub,
                                                                 tha, thb))
    print('  %d (configuration, far point) cases, 9 inclusions each, %d failures' % (ncase, bad))


# ============================================================================================ exact quantities (float)
@njit(cache=True)
def exact_atoms(t, r3, s, ph, u, th, out):
    """out: sigma23, sigma2, sigma3, f00, f10, f01, f11 (exact areas, floating point)"""
    r2 = r3 - s
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    g = (r3 + u - C - t) / KAPPA - r3
    cx = np.empty(4)
    cy = np.empty(4)
    rr = np.empty(4)
    o16 = np.empty(16)
    cx[0] = (r3 + u) * math.cos(th)
    cy[0] = (r3 + u) * math.sin(th)
    rr[0] = g
    cx[1] = r2 * math.cos(ph)
    cy[1] = r2 * math.sin(ph)
    rr[1] = w2
    cx[2] = r3
    cy[2] = 0.0
    rr[2] = w3
    cx[3] = 0.0
    cy[3] = 0.0
    rr[3] = r3
    all_inter(cx, cy, rr, 4, o16)
    sg23 = max(o16[7] - o16[15], 0.0)
    out[0] = sg23
    out[1] = max(o16[3] - o16[11] - sg23, 0.0)
    out[2] = max(o16[5] - o16[13] - sg23, 0.0)
    rr[3] = r2
    all_inter(cx, cy, rr, 4, o16)
    a = math.pi * r2 * r2
    out[6] = max(o16[15], 0.0) / a
    out[4] = max(o16[11] - o16[15], 0.0) / a
    out[5] = max(o16[13] - o16[15], 0.0) / a
    out[3] = max(o16[9] - o16[11] - o16[13] + o16[15], 0.0) / a


@njit(cache=True)
def exact_cx(t, r3, s, ph, u, th):
    """c_x = L6_x - E_p1 P(x bad, E2, E3 | F, x) at a configuration and far point (pilot functions, exact atoms,
    floating point); -1 if x lies in R2 u R3 (no correction there).  Where c_x is exactly 0, rounding can give values
    of about -1e-18, so callers test R membership with < -0.5."""
    r2 = r3 - s
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    if w2 <= 0.0 or w3 <= 0.0:
        return 0.0
    o16 = np.empty(16)
    cx = np.empty(4)
    cy = np.empty(4)
    rr = np.empty(4)
    ma = np.empty(9)
    W = np.zeros((14, OP.KMAX))
    OP.main_areas(t, r2, r3, ph, o16, cx, cy, rr, ma)
    a2 = ma[0]
    a3 = ma[1]
    U = ma[2]
    pi = ma[3:7].copy()
    p2x = r2 * math.cos(ph)
    p2y = r2 * math.sin(ph)
    d23 = math.sqrt((p2x - r3) ** 2 + p2y ** 2)
    k2p = (1 if r2 < w2 else 0) + (1 if d23 < w2 else 0)
    k3p = (1 if r3 < w3 else 0) + (1 if d23 < w3 else 0)
    rho = r3 + u
    xx = rho * math.cos(th)
    yy = rho * math.sin(th)
    g = (rho - C - t) / KAPPA - r3
    dx2 = math.sqrt((xx - p2x) ** 2 + (yy - p2y) ** 2)
    dx3 = math.sqrt((xx - r3) ** 2 + yy ** 2)
    if dx2 <= (rho - r2) / KAPPA or dx3 <= (rho - r3) / KAPPA:
        return -1.0
    A = max(math.pi * g * g - lens(rho, r3, g), 0.0)
    k0 = (1 if rho < g else 0) + (1 if dx2 < g else 0) + (1 if dx3 < g else 0)
    e2 = 1 if dx2 < w2 else 0
    e3 = 1 if dx3 < w3 else 0
    m2e = 3 - k2p - e2
    m3e = 3 - k3p - e3
    Q0 = OP.cdf1(2 - k0, A)
    dQ = OP.pmf1(2 - k0, A)
    fcv = lens(rho, r2, g) / (math.pi * r2 * r2)
    Jv = np.empty(4)
    for i in range(4):
        i2 = 1 if (i == 1 or i == 3) else 0
        i3 = 1 if (i == 2 or i == 3) else 0
        Jv[i] = OP.jpt_areas(m2e - i2, m3e - i3, a2, a3, U, W)
    L6 = Q0 * (pi[0] * Jv[0] + pi[1] * Jv[1] + pi[2] * Jv[2] + pi[3] * Jv[3]) - dQ * fcv * Jv[0]
    at = np.empty(7)
    exact_atoms(t, r3, s, ph, u, th, at)
    f = at[3:7].copy()
    Eex = 0.0
    for a in range(2):
        for i in range(4):
            i2 = 1 if (i == 1 or i == 3) else 0
            i3 = 1 if (i == 2 or i == 3) else 0
            pr = f[i] if a == 1 else max(pi[i] - f[i], 0.0)
            if pr <= 0.0:
                continue
            Eex += pr * OP.phi_far(2 - k0 - a, m2e - i2, m3e - i3, A, a2, a3, U, at[1], at[2], at[0], W)
    return L6 - Eex


def part_G(n, rng):
    print('G: sure-sector areas against exact Venn atoms (all_inter, floating point, tol 1e-10)')
    ANG, CS = OV.sector_table(64)
    D = np.empty((7, 3))
    BE = np.empty((7, 65, 4))
    SP = np.empty((7, 4))
    J = np.empty((4, 2))
    res = np.empty(11)
    at = np.empty(7)
    bad = 0
    ncase = 0
    keep = []
    for _ in range(n):
        t, r3lo, r3hi, slo, shi, phlo, phhi = rand_box(rng)
        if not OV.box_discs(t, r3lo, r3hi, slo, shi, phlo, phhi, D):
            continue
        nth = int(rng.choice([32, 48]))
        jt = int(rng.integers(0, nth))
        dth = (2.0 * OV.PI_LO) / nth
        tha = -OV.PI_LO + jt * dth
        thb = OV.PI_LO if jt == nth - 1 else -OV.PI_LO + (jt + 1) * dth
        ua = round(float(rng.uniform(0, 0.2)), 2)
        ub = round(ua + 0.01, 10)
        x0, y0, gs, ge = OV.x_discs(t, r3lo, r3hi, ua, ub, tha, thb)
        OV.sweep_v(x0, y0, gs, ge, D, ANG, CS, BE, SP, J, res)
        for _k in range(10):
            ncase += 1
            r3 = float(rng.uniform(r3lo, r3hi))
            s = float(rng.uniform(slo, shi))
            ph = float(rng.uniform(phlo, phhi))
            u = float(rng.uniform(ua, ub))
            th = float(rng.uniform(tha, thb))
            exact_atoms(t, r3, s, ph, u, th, at)
            tol = 1e-10
            for k in range(3):
                if res[k] > at[k] + tol:
                    bad += 1
                    fail('G atom %d bound %r exact %r' % (k, res[k], at[k]))
            r2 = r3 - s
            for i in range(4):
                fl = res[3 + i] / (math.pi * (r3hi - slo) ** 2)
                fu = res[7 + i] / (math.pi * (r3lo - shi) ** 2)
                if fl > at[3 + i] + tol or at[3 + i] > fu + tol:
                    bad += 1
                    fail('G f%d (%r, %r) exact %r' % (i, fl, fu, at[3 + i]))
            if at[1] + at[2] + at[0] > 1e-3:
                keep.append((res[0] + res[1] + res[2]) / (at[0] + at[1] + at[2]))
    kk = np.array(keep)
    print('  %d cases, %d failures; kept fraction of the shared atoms: median %.3f' % (
        ncase, bad, np.median(kk) if kk.size else np.nan))


def part_H(n, rng):
    print('H: main-area enclosures over a box (pilot main_areas at random points, floating point)')
    MA = np.empty(18)
    o16 = np.empty(16)
    cx = np.empty(4)
    cy = np.empty(4)
    rr = np.empty(4)
    ma = np.empty(9)
    bad = 0
    nb = 0
    for _ in range(n):
        t, r3lo, r3hi, slo, shi, phlo, phhi = rand_box(rng)
        if not OV.main_box(t, r3lo, r3hi, slo, shi, phlo, phhi, 4, MA):
            continue
        nb += 1
        for _k in range(30):
            r3 = float(rng.uniform(r3lo, r3hi))
            s = float(rng.uniform(slo, shi))
            ph = float(rng.uniform(phlo, phhi))
            OP.main_areas(t, r3 - s, r3, ph, o16, cx, cy, rr, ma)
            tol = 1e-11
            vals = [(ma[0], MA[0], MA[1]), (ma[1], MA[2], MA[3]), (ma[2], MA[4], MA[5])]
            for i in range(4):
                vals.append((ma[3 + i], MA[6 + i], MA[10 + i]))
            for k, (v, lo, hi) in enumerate(vals):
                if v < lo - tol or v > hi + tol:
                    bad += 1
                    fail('H quantity %d value %r range (%r, %r)' % (k, v, lo, hi))
            r2 = r3 - s
            w2 = (r2 - C - t) / KAPPA - r3
            w3 = (r3 - C - t) / KAPPA - r3
            d23 = math.sqrt((r2 * math.cos(ph) - r3) ** 2 + (r2 * math.sin(ph)) ** 2)
            mem = [r2 <= w2, r3 <= w3, d23 <= w2, d23 <= w3]
            for k in range(4):
                stv = MA[14 + k]
                if stv >= 0 and bool(stv == 1.0) != mem[k]:
                    bad += 1
                    fail('H status %d decided %r point %r' % (k, stv, mem[k]))
    print('  %d boxes x 30 points, %d failures' % (nb, bad))


def subpiece_values(t, box, ua, ub, tha, thb, nsub, ANG, CS):
    """the values cP' of the nsub sub-pieces of one piece, recomputed with the primitives of corr_box (same rules)"""
    r3lo, r3hi, slo, shi, phlo, phhi = box
    D = np.empty((7, 3))
    MA = np.empty(18)
    if not OV.box_discs(t, r3lo, r3hi, slo, shi, phlo, phhi, D):
        return None
    if not OV.main_box(t, r3lo, r3hi, slo, shi, phlo, phhi, 4, MA):
        return None
    _, _, _, _, ctl, cth, _, _ = VT.level_consts(t)
    w2lo, w2hi = VM.w2_range(r3lo, r3hi, slo, shi, t)
    w3lo, w3hi = VM.w3_range(r3lo, r3hi, t)
    r2lo = float(np.nextafter(r3lo - shi, -np.inf))
    r2hi = float(np.nextafter(r3hi - slo, np.inf))
    den_hi = float(np.nextafter(OV.PI_HI * float(np.nextafter(r2hi * r2hi, np.inf)), np.inf))
    den_lo = float(np.nextafter(OV.PI_LO * float(np.nextafter(r2lo * r2lo, -np.inf)), -np.inf))
    TM = np.empty((3, NROW, KC))
    from vp_poisson import pois_tab_iv
    for k in range(3):
        pois_tab_iv(MA[2 * k], MA[2 * k + 1], KC - 1, 1, TM[k])
    Alo = VT.A_lo_pt(ua, r3lo, ctl, cth)
    Ahi = VT.A_hi_pt(ub, r3hi, ctl, cth)
    glo, _ = VT.g_pt(ua, r3lo, ctl, cth)
    _, ghi = VT.g_pt(ub, r3hi, ctl, cth)
    ko0, _ = VT.ko_iv(ua, r3hi, ctl, cth)
    _, ko1 = VT.ko_iv(ub, r3lo, ctl, cth)
    sox = 1 if ko0 >= 0.0 else (0 if ko1 < 0.0 else -1)
    rho0 = float(np.nextafter(r3lo + ua, -np.inf))
    rho1 = float(np.nextafter(r3hi + ub, np.inf))
    r3x = float(np.nextafter(ub * OV.INVK_HI, np.inf))
    r2x = float(np.nextafter(float(np.nextafter(shi + ub, np.inf)) * OV.INVK_HI, np.inf))
    x0, y0, gs, ge = OV.x_discs(t, r3lo, r3hi, ua, ub, tha, thb)
    BE = np.empty((7, ANG.size, 4))
    SP = np.empty((7, 4))
    J = np.empty((4, 2))
    res = np.empty(11)
    OV.sweep_v(x0, y0, gs, ge, D, ANG, CS, BE, SP, J, res)
    s23, s2, s3 = res[0], res[1], res[2]
    fl = np.array([max(float(np.nextafter(res[3 + i] / den_hi, -np.inf)), 0.0) for i in range(4)])
    fu = np.array([min(float(np.nextafter(res[7 + i] / den_lo, np.inf)), 1.0) for i in range(4)])
    CT = np.empty((11, NROW, KC))
    OV.build_cov(Alo, Ahi, MA[0], MA[1], MA[2], MA[3], MA[4], MA[5], s2, s3, s23, CT)
    out = []
    for sp in range(nsub):
        a0 = tha + sp * ((thb - tha) / nsub)
        a1 = thb if sp == nsub - 1 else tha + (sp + 1) * ((thb - tha) / nsub)
        d3min, d3max = OV.dist_range_v(rho0, rho1, r3lo, r3hi, a0, a1)
        if not d3min > r3x:
            out.append((a0, a1, None))
            continue
        d2min, d2max = OV.dist_range_v(rho0, rho1, r2lo, r2hi, float(np.nextafter(a0 - phhi, -np.inf)),
                                       float(np.nextafter(a1 - phlo, np.inf)))
        if not d2min > r2x:
            out.append((a0, a1, None))
            continue

        def st(dmin, dmax, lo, hi):
            return 1 if dmax <= lo else (0 if dmin > hi else -1)
        sv = [sox, st(d2min, d2max, glo, ghi), st(d3min, d3max, glo, ghi), st(d2min, d2max, w2lo, w2hi),
              st(d3min, d3max, w3lo, w3hi), int(MA[14]), int(MA[16]), int(MA[15]), int(MA[17])]
        free = [k for k in range(9) if sv[k] < 0]
        if 2 ** len(free) > OV.NSTMAX:
            out.append((a0, a1, None))
            continue
        cmin = np.inf
        for z in range(2 ** len(free)):
            stv = list(sv)
            for b, k in enumerate(free):
                stv[k] = (z >> b) & 1
            k0 = stv[0] + stv[1] + stv[2]
            m2e = 3 - stv[5] - stv[6] - stv[3]
            m3e = 3 - stv[7] - stv[8] - stv[4]
            v = OV.c_state(k0, m2e, m3e, Alo, Ahi, fl, fu, MA[6:10].copy(), MA[10:14].copy(), s2, s3, s23, CT, TM)
            cmin = min(cmin, v)
        out.append((a0, a1, cmin))
    ctx = (Alo, Ahi, fl, fu, MA[6:10].copy(), MA[10:14].copy(), s2, s3, s23, CT, TM)
    return out, ctx


def exact_state(t, r3, s, ph, u, th):
    """(k0, m2e, m3e, margin) of a configuration and far point (floating point): the count state that Lemma O7
    enumerates, and the smallest distance of a membership test to its threshold"""
    r2 = r3 - s
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    rho = r3 + u
    g = (rho - C - t) / KAPPA - r3
    p2x = r2 * math.cos(ph)
    p2y = r2 * math.sin(ph)
    xx = rho * math.cos(th)
    yy = rho * math.sin(th)
    d2 = math.hypot(xx - p2x, yy - p2y)
    d3 = math.hypot(xx - r3, yy)
    d23 = math.hypot(p2x - r3, p2y)
    tests = [(rho, g), (d2, g), (d3, g), (d2, w2), (d3, w3), (r2, w2), (d23, w2), (r3, w3), (d23, w3)]
    st = [1 if a <= b else 0 for a, b in tests]
    margin = min(abs(a - b) for a, b in tests)
    k0 = st[0] + st[1] + st[2]
    m2e = 3 - st[5] - st[6] - st[3]
    m3e = 3 - st[7] - st[8] - st[4]
    return k0, m2e, m3e, margin


def part_I(n, rng):
    print('I: sub-piece values against the exact c_x at random (F, x) (floating point, tol 1e-12)')
    ANG, CS = OV.sector_table(64)
    bad = 0
    ncase = 0
    npos = 0
    nrchk = 0
    nstate = 0
    ratios = []
    for _ in range(n):
        t, r3lo, r3hi, slo, shi, phlo, phhi = rand_box(rng, hset=(0.01, 0.02), nphis=(32,))
        nth = 48
        dth = (2.0 * OV.PI_LO) / nth
        jt = int(rng.integers(0, nth))
        if rng.random() < 0.5:
            # half of the pieces next to p3 (angle 0) or p2 (angle phi), where the R regions and the count
            # surfaces lie
            th0 = 0.0 if rng.random() < 0.5 else float(rng.uniform(phlo, phhi))
            th0 += float(rng.uniform(-1.5, 1.5)) * dth
            jt = min(max(int(math.floor((th0 + OV.PI_LO) / dth)), 0), nth - 1)
        tha = -OV.PI_LO + jt * dth
        thb = OV.PI_LO if jt == nth - 1 else -OV.PI_LO + (jt + 1) * dth
        ua = round(float(rng.uniform(0, 0.15) if rng.random() < 0.5 else rng.uniform(0, 0.06)), 2)
        ub = round(ua + 0.01, 10)
        res = subpiece_values(t, (r3lo, r3hi, slo, shi, phlo, phhi), ua, ub, tha, thb, 8, ANG, CS)
        if res is None:
            continue
        vals, ctx = res
        for a0, a1, v in vals:
            if v is None:
                continue
            # R exclusion: no corner of (box, u = ub, th at the sub-piece ends) and no point on the outer arc lies in
            # R2 u R3 (the R regions grow with u, so the outer arc u = ub is where a wrong exclusion shows first)
            for k in range(24):
                r3 = r3lo if k % 2 == 0 else r3hi
                s = slo if (k // 2) % 2 == 0 else shi
                ph = phlo if (k // 4) % 2 == 0 else phhi
                th = a0 if (k // 8) % 3 == 0 else (a1 if (k // 8) % 3 == 1 else float(rng.uniform(a0, a1)))
                if exact_cx(t, r3, s, ph, ub, th) < -0.5:          # -1 marks R2 u R3; rounding gives only ~1e-18
                    bad += 1
                    fail('I kept sub-piece reaches R2 u R3 at the outer arc: box %r u %r th %r' % (
                        (t, r3lo, r3hi, slo, shi, phlo, phhi), ub, th))
                    break
            nrchk += 1
            if v <= 0.0:
                continue
            npos += 1
            for _k in range(6):
                r3 = float(rng.uniform(r3lo, r3hi))
                s = float(rng.uniform(slo, shi))
                ph = float(rng.uniform(phlo, phhi))
                u = float(rng.uniform(ua, ub))
                th = float(rng.uniform(a0, a1))
                cx = exact_cx(t, r3, s, ph, u, th)
                ncase += 1
                # the enumerated states contain the true one: v <= c_state at the true state (same inputs, exact)
                k0, m2e, m3e, margin = exact_state(t, r3, s, ph, u, th)
                if margin > 1e-9:
                    cs = OV.c_state(k0, m2e, m3e, ctx[0], ctx[1], ctx[2], ctx[3], ctx[4], ctx[5], ctx[6], ctx[7],
                                    ctx[8], ctx[9], ctx[10])
                    nstate += 1
                    if v > cs * (1 + 1e-12) + 1e-300:
                        bad += 1
                        fail('I value %r above c_state %r at the true state (%d, %d, %d)' % (v, cs, k0, m2e, m3e))
                if cx < -0.5:
                    bad += 1
                    fail('I kept sub-piece contains a point of R2 u R3')
                    continue
                if v > cx + 1e-12:
                    bad += 1
                    fail('I value %r exact %r box %r u (%r, %r) th (%r, %r)' % (
                        v, cx, (t, r3lo, r3hi, slo, shi, phlo, phhi), ua, ub, a0, a1))
                if cx > 1e-6:
                    ratios.append(v / cx)
    r = np.array(ratios)
    print('  %d points in %d sub-pieces with positive value (%d with the true-state test), R exclusion checked at 24 '
          'outer-arc points of %d kept sub-pieces, %d failures; ratio bound/exact: median %.3f' % (
              ncase, npos, nstate, nrchk, bad, np.median(r) if r.size else np.nan))


def corr_quad(t, r3, s, ph, ug, nth, m=3):
    """int c_x dx over r3 < |x| <= r3 + ug[-1], x outside R2 u R3, midpoint rule m x m per (u-step, piece) cell"""
    tot = 0.0
    dth = 2.0 * math.pi / nth
    for q in range(ug.size - 1):
        ua = ug[q]
        ub = ug[q + 1]
        for jt in range(nth):
            tha = -math.pi + jt * dth
            for iu in range(m):
                u = ua + (iu + 0.5) * (ub - ua) / m
                for it in range(m):
                    th = tha + (it + 0.5) * dth / m
                    c = exact_cx(t, r3, s, ph, u, th)
                    if c > 0.0:
                        tot += c * (r3 + u) * (ub - ua) / m * dth / m
    return tot


def part_J(n, rng):
    print('J: corr_box(Z) against the integral of the exact c_x for random F in Z (floating point quadrature)')
    ANG, CS = OV.sector_table(64)
    ug = OV.default_ugrid_ovl(0.2, 0.01)
    info = np.zeros(OV.NI)
    bad = 0
    ratios = []
    nn = 0
    for _ in range(n):
        t, r3lo, r3hi, slo, shi, phlo, phhi = rand_box(rng, hset=(0.02,), nphis=(32,))
        v = OV.corr_box(t, r3lo, r3hi, slo, shi, phlo, phhi, ug, 48, 8, 4, ANG, CS, info)
        for _k in range(2):
            r3 = float(rng.uniform(r3lo, r3hi))
            s = float(rng.uniform(slo, shi))
            ph = float(rng.uniform(phlo, phhi))
            cq = corr_quad(t, r3, s, ph, ug, 48)
            nn += 1
            if v > cq * (1 + 1e-3) + 1e-12:
                bad += 1
                fail('J box %r Corr- %r quadrature %r' % ((t, r3lo, r3hi, slo, shi, phlo, phhi), v, cq))
            if cq > 1e-6:
                ratios.append(v / cq)
    r = np.array(ratios)
    print('  %d configurations, %d failures; ratio Corr-/Corr: min %.3f median %.3f max %.3f' % (
        nn, bad, r.min() if r.size else np.nan, np.median(r) if r.size else np.nan, r.max() if r.size else np.nan))


def part_K(n, rng):
    print('K: D-(C_k) against D+ of vp_cells and a midpoint rule of rho Jac')
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    PS = np.empty((60000, VC.NP))
    out = np.empty((5, VM.NOUT))
    info = np.zeros(VC.NINFO_C, np.int64)
    DL = np.empty(4)
    bad = 0
    rat = []
    ratq = []
    ncell = 0
    for _ in range(n):
        t = float(rng.choice([0.0025, 0.01, 0.06, 0.15]))
        ne = VC.column_edges(t, 100.0, 2.3, E, FS)
        i = int(rng.integers(20, ne - 1))
        nc = VC.column_cells(t, E, FS, i, 100.0, 0.01, PS)
        for c in rng.integers(0, nc, 4):
            P = PS[c]
            ODL.d_lower_cell(P, DL)
            VC.cell_bounds_c(P, out, info)
            ncell += 1
            for k in range(4):
                Dp = out[1 + k, VM.OUT_D]
                if DL[k] < 0.0 or (np.isfinite(Dp) and DL[k] > Dp):
                    bad += 1
                    fail('K D- %r D+ %r' % (DL[k], Dp))
                if np.isfinite(Dp) and Dp > 0.0:
                    rat.append(DL[k] / Dp)
            # midpoint rule of rho Jac over the sub-cells (centre values of tiny boxes), 4 x 4 x 4 per sub-cell
            CK = np.empty((VC.NCK, 2))
            VC.cell_consts(P, CK)
            Xp = np.empty((VM.NQ, 7, 2))
            Bc = np.empty((VC.NBC, 2))
            FL = np.zeros((7, 2))
            FH = np.zeros((7, 2))
            for k in range(4):
                ir = k % 2
                js = k // 2
                m = 4
                acc = 0.0
                okq = True
                for a in range(m):
                    for b in range(m):
                        for cc in range(m):
                            u1 = (ir + (a + 0.5) / m) / 2
                            u2 = (js + (b + 0.5) / m) / 2
                            u3 = (cc + 0.5) / m
                            ub = np.array([[u1, u1], [u2, u2], [u3, u3]])
                            hw0 = np.zeros(3)
                            if VC.base_jets_u_st(P, CK, ub, Xp, 0, Bc, hw0, FL, FH) != VC.ST_OK:
                                okq = False
                                continue
                            acc += 0.5 * (Xp[VM.Q_RHO, 0, 0] + Xp[VM.Q_RHO, 0, 1])
                if okq:
                    q = acc / m ** 3 * 0.25
                    if q > 0:
                        ratq.append(DL[k] / q)
                        if DL[k] > q * (1 + 2e-3):
                            bad += 1
                            fail('K D- %r above the midpoint estimate %r by more than 0.2 percent' % (DL[k], q))
    r = np.array(rat)
    rq = np.array(ratq)
    print('  %d cells, %d failures; D-/D+: min %.4f median %.4f; D-/midpoint: min %.4f median %.4f max %.4f' % (
        ncell, bad, r.min() if r.size else np.nan, np.median(r) if r.size else np.nan,
        rq.min() if rq.size else np.nan, np.median(rq) if rq.size else np.nan, rq.max() if rq.size else np.nan))


def part_M(n, rng):
    print('M: c_state (Lemmas O2, O6) against the exact p1 mixture of the same lower bounds D_(a,i) at random '
          'consistent (pi, f)')
    from vp_poisson import pois_tab_iv, pois_pmf_iv
    CT = np.empty((11, NROW, KC))
    TM = np.empty((3, NROW, KC))
    bad = 0
    rat = []
    for _ in range(n):
        A = float(rng.uniform(0.3, 4))
        a2 = float(rng.uniform(0.02, 2))
        a3 = float(rng.uniform(0.02, 2))
        U = float(rng.uniform(0, 0.8))
        e = float(rng.uniform(0, 0.15))
        rngs = [(A * (1 - e), A * (1 + e)), (a2 * (1 - e), a2 * (1 + e)), (a3 * (1 - e), a3 * (1 + e)),
                (U * (1 - e), U * (1 + e))]
        s2 = float(rng.uniform(0, 0.9)) * rngs[1][0]
        s3 = float(rng.uniform(0, 0.9)) * rngs[2][0]
        s23 = float(rng.uniform(0, 0.9)) * rngs[3][0]
        if s2 + s3 + s23 > rngs[0][0]:
            f = rngs[0][0] / (s2 + s3 + s23) * 0.9
            s2 *= f
            s3 *= f
            s23 *= f
        OV.build_cov(rngs[0][0], rngs[0][1], rngs[1][0], rngs[1][1], rngs[2][0], rngs[2][1], rngs[3][0], rngs[3][1],
                     s2, s3, s23, CT)
        for k in range(3):
            pois_tab_iv(rngs[1 + k][0], rngs[1 + k][1], KC - 1, 1, TM[k])
        k0 = int(rng.integers(0, 4))
        m2e = int(rng.integers(0, 4))
        m3e = int(rng.integers(0, 4))
        # exact (pi, f) and enclosures of varying width
        pi = rng.dirichlet(np.ones(4) * 0.7)
        g = rng.uniform(0, 1, 4) * (rng.random(4) < 0.8)
        fx = pi * g
        w = float(rng.choice([0.0, 0.01, 0.05, 0.2]))
        pilo = np.maximum(pi - w * rng.random(4), 0.0)
        pihi = np.minimum(pi + w * rng.random(4), 1.0)
        fl = np.maximum(fx - w * rng.random(4), 0.0)
        fu = np.minimum(fx + w * rng.random(4), 1.0)
        v = OV.c_state(k0, m2e, m3e, rngs[0][0], rngs[0][1], fl, fu, pilo, pihi, s2, s3, s23, CT, TM)
        # exact mixture with the same lower bounds of D and of the v-masses
        ccpl = 0.0
        if k0 <= 2:
            dq, _ = pois_pmf_iv(2 - k0, rngs[0][0], rngs[0][1])
            v10 = OV._vlo(0, m2e, m3e, TM[0], TM[1], TM[2])
            v01 = OV._vlo(1, m2e, m3e, TM[0], TM[1], TM[2])
            v11 = OV._vlo(2, m2e, m3e, TM[0], TM[1], TM[2])
            ccpl = dq * (fx[1] * v10 + fx[2] * v01 + fx[3] * (v10 + v01 + v11))
        mix = ccpl
        for i in range(4):
            i2 = 1 if i in (1, 3) else 0
            i3 = 1 if i in (2, 3) else 0
            D0 = OV.D_cov(2 - k0, m2e - i2, m3e - i3, s2, s3, s23, CT)
            D1 = OV.D_cov(1 - k0, m2e - i2, m3e - i3, s2, s3, s23, CT)
            mix += (pi[i] - fx[i]) * D0 + fx[i] * D1
        if v > mix * (1 + 1e-12) + 1e-300:
            bad += 1
            fail('M c_state %r above the exact mixture %r (k0 %d, m %d %d, width %g)' % (v, mix, k0, m2e, m3e, w))
        if mix > 1e-9:
            rat.append(v / mix)
    r = np.array(rat)
    print('  %d cases, %d failures; ratio c_state/mixture: median %.4f' % (n, bad, np.median(r) if r.size else
                                                                          np.nan))


def part_N(n, rng):
    print('N: corr_box on one u-step against the sum of the reference sub-piece values (subpiece_values, the rules '
          'of corr_box re-implemented in Python); u-steps at the o-in-X surface u* and next to p3 (exact agreement '
          'up to 1e-9 relative)')
    ANG, CS = OV.sector_table(64)
    info = np.zeros(OV.NI)
    bad = 0
    nn = 0
    npos = 0
    dn_ = lambda x: float(np.nextafter(x, -np.inf))  # noqa: E731
    for q in range(n):
        if q % 2 == 0:
            t = float(rng.choice([0.08, 0.12, 0.2]))
            box = rand_box(rng, hset=(0.02,), nphis=(32,))[1:]
            r3c = 0.5 * (box[0] + box[1])
            ust = ((2 * KAPPA - 1) * r3c + C + t) / (1 - KAPPA)
            if not (0.0 <= ust < 0.29):
                continue
            ua = math.floor(ust / 0.01) * 0.01
        else:
            t, *box = rand_box(rng, hset=(0.01, 0.02), nphis=(32,))
            ua = round(float(rng.uniform(0, 0.05)), 2)
        ua = round(ua, 10)
        ub = round(ua + 0.01, 10)
        ug = np.array([ua, ub])
        v = OV.corr_box(t, box[0], box[1], box[2], box[3], box[4], box[5], ug, 48, 8, 4, ANG, CS, info)
        _, _, _, _, ctl, cth, _, _ = VT.level_consts(t)
        Alo = VT.A_lo_pt(ua, box[0], ctl, cth)
        from vp_poisson import pois_cdf_iv
        if pois_cdf_iv(2, Alo, Alo)[1] < OV.QCUT:
            continue
        area_u = max(dn_(dn_(ub - ua) * dn_(box[0] + dn_(0.5 * dn_(ua + ub)))), 0.0)
        dth = (2.0 * OV.PI_LO) / 48
        tot = 0.0
        okr = True
        for jt in range(48):
            tha = -OV.PI_LO + jt * dth
            thb = OV.PI_LO if jt == 47 else -OV.PI_LO + (jt + 1) * dth
            res = subpiece_values(t, tuple(box), ua, ub, tha, thb, 8, ANG, CS)
            if res is None:
                okr = False
                break
            ptot = 0.0
            for a0, a1, cm in res[0]:
                if cm is None or not (cm > 0.0):
                    continue
                ptot = dn_(ptot + max(dn_(cm * dn_(a1 - a0)), 0.0))
            if ptot > 0.0:
                tot = dn_(tot + max(dn_(area_u * ptot), 0.0))
        if not okr:
            continue
        nn += 1
        if tot > 0:
            npos += 1
        if abs(v - tot) > 1e-9 * max(abs(v), abs(tot)) + 1e-300:
            bad += 1
            fail('N corr_box %r reference %r box %r t %r u (%r, %r)' % (v, tot, box, t, ua, ub))
    print('  %d (box, u-step) cases (%d with a positive value), %d failures' % (nn, npos, bad))


def part_L(n, rng):
    print('L: coverage of sub-cell hulls by the correction grid (ovl_run.sub_ranges, exact double comparisons)')
    import ovl_run as OR
    SR, PR = OR.box_grid(0.02, 119, 32)
    GR = np.array([[np.nextafter(1.0, 0), np.nextafter(1.02, 2)], [np.nextafter(1.02, 0), np.nextafter(1.04, 2)],
                   [np.nextafter(1.04, 0), np.nextafter(1.06, 2)]])
    out = np.empty(6, np.int64)
    bad = 0
    single = 0
    nsing = 0
    for _ in range(n):
        g = int(rng.integers(0, 3))
        a = float(rng.uniform(GR[g, 0], GR[g, 1] - 0.005))
        s0 = float(rng.uniform(0, 2.0))
        p0 = float(rng.uniform(0, 3.0))
        if rng.random() < 0.5:         # a hull that reaches an s edge from inside by a few doubles
            s0 = float(np.nextafter(round(s0 / 0.02) * 0.02, -1.0))
            nsing += 1
        hb = np.array([a, a + 0.005, s0, s0 + 0.004, p0, p0 + float(rng.uniform(0, 0.05))])
        if hb[2] < 0:
            hb[2] = 0.0
        if not OR.sub_ranges(hb, g, GR, SR, PR, out):
            bad += 1
            fail('L hull %r not covered' % hb)
            continue
        g0, g1, j0, j1, b0, b1 = out
        ok = GR[g0, 0] <= hb[0] and GR[g1, 1] >= hb[1] and SR[j0, 0] <= max(hb[2], 0) and SR[j1, 1] >= hb[3] and \
            PR[b0, 0] <= hb[4] and PR[b1, 1] >= min(hb[5], PR[-1, 1])
        for k in range(j0, j1):
            ok = ok and SR[k, 1] >= SR[k + 1, 0]
        for k in range(b0, b1):
            ok = ok and PR[k, 1] >= PR[k + 1, 0]
        for k in range(g0, g1):
            ok = ok and GR[k, 1] >= GR[k + 1, 0]
        if not ok:
            bad += 1
            fail('L hull %r ranges %r do not cover it' % (hb, out))
        if j0 == j1:
            single += 1
    print('  %d hulls (%d reaching an s edge by one double), %d failures; hulls covered by one s range: %d' % (
        n, nsing, bad, single))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--parts', default='ABCDEFGHIJKLMN')
    ap.add_argument('--n', type=int, default=1000)
    ap.add_argument('--seed', type=int, default=20261207)
    a = ap.parse_args()
    rng = np.random.default_rng(a.seed)
    print('test_ovl.py parts %s, n %d, seed %d, start %s CST' % (
        a.parts, a.n, a.seed, time.strftime('%H:%M:%S', time.gmtime(time.time() - 6 * 3600))))
    sizes = dict(A=a.n, B=20 * a.n, C=10 * a.n, D=10 * a.n, E=10 * a.n, F=a.n, G=a.n // 2, H=a.n // 5, I=a.n // 5,
                 J=max(a.n // 100, 4), K=max(a.n // 50, 5), L=10 * a.n, M=5 * a.n, N=max(a.n // 5, 20))
    funcs = dict(A=part_A, B=part_B, C=part_C, D=part_D, E=part_E, F=part_F, G=part_G, H=part_H, I=part_I,
                 J=part_J, K=part_K, L=part_L, M=part_M, N=part_N)
    for p in a.parts:
        t0 = time.time()
        funcs[p](sizes[p], rng)
        print('  part %s: %.1f s' % (p, time.time() - t0), flush=True)
    print('total failures: %d' % FAIL)


if __name__ == '__main__':
    main()
