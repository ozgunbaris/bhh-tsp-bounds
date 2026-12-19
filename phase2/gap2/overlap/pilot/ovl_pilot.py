"""Mac pilot of the verified overlap correction of the gap term (gap2/overlap/DESIGN_OVERLAP.md, Sections 4 and 6).
Floating point, round to nearest: every value printed by this program is an estimate, never a bound.

For a sample of Palm configurations F = (p1, p2, p3) (exact law: pi r3^2 ~ Gamma(3), inner points uniform) and a list
of levels t, the program computes per (configuration, level):
  G     = P(E2 E3 | p2, p3)                                   (main-term integrand, p1 averaged by patterns)
  BON   = P(E1 | F) J(00, i(p1))                              (FKG bonus at the sampled p1)
  F6    = int_{x not in R2 u R3} L6_x dx                      (far term in the form of DESIGN Lemma 6)
  C0    = int (L6_x - E_p1 P(x bad, E2, E3 | F, x)) dx       (all that any correction of L6 can recover)
  C1    = int (L6_x - E_p1 Phi_x(piece atoms, exact F)) dx   (overlap bound with pieces, exact configuration)
  C2[b] = sum over (u-step, theta-piece) of the box-uniform lower bound c-(piece; Z_b(F)) times the area element,
          Z_b(F) the correction box of box-set b that contains F (DESIGN_OVERLAP.md Section 4: Lemmas O1 to O6);
          this is the value a verified table entry of that box would hold, computed in floating point.
The x integrals of F6, C0, C1 use one node per (u-step, theta-piece) cell, randomly shifted per (configuration,
level) (unbiased). C2 is evaluated per cell exactly as the table rule prescribes (no node).
Selection: sel = 1{G + BON - F6 > 0} (per configuration; the audited run selects per sub-cell with verified values).
Pointwise check: at every node x the box-uniform piece value c- must not exceed L6_x - E_p1 exact_x (the node lies in
the piece and F in the box); violations are counted (VIOL). The pilot takes box ranges of the main areas from 9
points of the box (not an enclosure), so a violation would show where the verified enclosure matters.

The Harris-loss lower bound is D_cov (Lemma O3, covariance expansion). D_lb and build_lam_tabs implement the
superseded lambda-integral form (kept for diag_lambda.py; build_lam_tabs with vs = 0 also fills the main-area tables
Tm of the coupling part). NLAM is unused by C2.
usage: nice -n 15 env NUMBA_NUM_THREADS=2 python3 ovl_pilot.py NCONF SEED NTH TAG [levels] [boxsets]
  NTH: number of theta-pieces on the circle (48 = pieces of pi/24, 32 = pi/16)
  levels: comma list of t (default LEVELS below); boxsets: 'h:nphi;h:nphi' (default '0.02:32;0.01:64')
"""
import math
import os
import sys
import time

import numpy as np
from numba import njit, prange

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
from venn_copy import PI, TWO_PI, KAPPA, C, lens, all_inter  # noqa: E402

KMAX = 8
NLAM = 2
MSEC = 64
UGRID = np.array([0.0] + [round(0.01 * k, 10) for k in range(1, 31)] + [round(0.3 + 0.02 * k, 10) for k in range(1, 21)]
                 + [round(0.7 + 0.05 * k, 10) for k in range(1, 11)])          # 60 steps, u <= 1.2
LEVELS = [0.0025, 0.01, 0.02, 0.035, 0.05, 0.07, 0.09, 0.12, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5]
QCUT = 1e-10
NSUBP = 8
NOUT_BASE = 8      # G, BON, F6, C0, C1, VIOL, NPIECE, NMULTI


# ------------------------------------------------------------------------------------------------ Poisson tables
@njit(cache=True)
def pmf_row(lam, out):
    if lam <= 0.0:
        out[0] = 1.0
        for k in range(1, KMAX):
            out[k] = 0.0
        return
    v = math.exp(-lam)
    out[0] = v
    for k in range(1, KMAX):
        v = v * lam / k
        out[k] = v


@njit(cache=True)
def tab(lo, hi, PM, SM, wa, wb):
    """PM[k] = min of P(N = k) over means in [lo, hi] (unimodal: an end); SM[k] = min of P(N >= k) = value at lo"""
    if lo < 0.0:
        lo = 0.0
    if hi < lo:
        hi = lo
    pmf_row(lo, wa)
    pmf_row(hi, wb)
    s = 0.0
    SM[0] = 1.0
    for k in range(KMAX):
        PM[k] = wa[k] if wa[k] < wb[k] else wb[k]
        if k >= 1:
            s += wa[k - 1]
            v = 1.0 - s
            SM[k] = v if v > 0.0 else 0.0


@njit(inline='always')
def gP(T, k):
    if k < 0 or k >= KMAX:
        return 0.0
    return T[k]


@njit(inline='always')
def gS(T, k):
    if k <= 0:
        return 1.0
    if k >= KMAX:
        return 0.0
    return T[k]


@njit(cache=True)
def v10(m2, m3, PA, SA, PB, SB, PS):
    tot = 0.0
    for y in range(max(m2, 0)):
        tot += PS[y] * gP(PA, m2 - 1 - y) * gS(SB, m3 - y)
    return tot


@njit(cache=True)
def v01(m2, m3, PA, SA, PB, SB, PS):
    tot = 0.0
    for y in range(max(m3, 0)):
        tot += PS[y] * gS(SA, m2 - y) * gP(PB, m3 - 1 - y)
    return tot


@njit(cache=True)
def v11(m2, m3, PA, SA, PB, SB, PS):
    tot = 0.0
    for y in range(max(min(m2, m3), 0)):
        tot += PS[y] * gP(PA, m2 - 1 - y) * gP(PB, m3 - 1 - y)
    return tot


@njit(cache=True)
def Jpt(m2, m3, PA, SA, PB, SB, PS, SS):
    """J(m2, m3) from point tables"""
    M = max(m2, m3, 0)
    tot = gS(SS, M)
    for y in range(M):
        tot += PS[y] * gS(SA, m2 - y) * gS(SB, m3 - y)
    return tot


@njit(cache=True)
def Vat(al, m2, m3, PA, SA, PB, SB, PS):
    if al == 0:
        return v10(m2, m3, PA, SA, PB, SB, PS)
    if al == 1:
        return v01(m2, m3, PA, SA, PB, SB, PS)
    return v10(m2, m3, PA, SA, PB, SB, PS) + v01(m2, m3, PA, SA, PB, SB, PS) + v11(m2, m3, PA, SA, PB, SB, PS)


@njit(cache=True)
def phi_far(K, m2, m3, A, a2, a3, U, s2, s3, s23, W):
    """P(N_X <= K, Y2 >= m2, Y3 >= m3) with shared atoms s2 (X n B2 only), s3, s23 and the marginal areas
    A = |X minus O|, a2 = |B2 minus (B3 u O)|, a3, U = |B2 n B3 minus O| (point values)"""
    if K < 0:
        return 0.0
    P2 = W[0]; P3 = W[1]; P23 = W[2]; PX = W[3]; PA = W[4]; SA = W[5]; PB = W[6]; SB = W[7]; PS = W[8]; SS = W[9]
    wa = W[10]; wb = W[11]; SX = W[12]; S2 = W[13]
    tab(s2, s2, P2, S2, wa, wb)
    tab(s3, s3, P3, S2, wa, wb)
    tab(s23, s23, P23, S2, wa, wb)
    tab(A - s2 - s3 - s23, A - s2 - s3 - s23, PX, SX, wa, wb)
    tab(a2 - s2, a2 - s2, PA, SA, wa, wb)
    tab(a3 - s3, a3 - s3, PB, SB, wa, wb)
    tab(U - s23, U - s23, PS, SS, wa, wb)
    tot = 0.0
    for j2 in range(K + 1):
        for j3 in range(K + 1 - j2):
            for j23 in range(K + 1 - j2 - j3):
                w = P2[j2] * P3[j3] * P23[j23]
                if w == 0.0:
                    continue
                n = K - j2 - j3 - j23
                cdf = 1.0 - gS(SX, n + 1)
                tot += w * cdf * Jpt(m2 - j2 - j23, m3 - j3 - j23, PA, SA, PB, SB, PS, SS)
    return tot


@njit(cache=True)
def jpt_areas(m2, m3, a2, a3, U, W):
    PA = W[4]; SA = W[5]; PB = W[6]; SB = W[7]; PS = W[8]; SS = W[9]; wa = W[10]; wb = W[11]
    tab(a2, a2, PA, SA, wa, wb)
    tab(a3, a3, PB, SB, wa, wb)
    tab(U, U, PS, SS, wa, wb)
    return Jpt(m2, m3, PA, SA, PB, SB, PS, SS)


@njit(cache=True)
def pmf1(k, a):
    if k < 0:
        return 0.0
    if a <= 0.0:
        return 1.0 if k == 0 else 0.0
    v = math.exp(-a)
    for j in range(1, k + 1):
        v *= a / j
    return v


@njit(cache=True)
def cdf1(k, a):
    if k < 0:
        return 0.0
    s = 0.0
    for j in range(k + 1):
        s += pmf1(j, a)
    return min(s, 1.0)


@njit(cache=True)
def sf1(k, a):
    if k <= 0:
        return 1.0
    return max(1.0 - cdf1(k - 1, a), 0.0)


# ------------------------------------------------------------------------------------------------ geometry
@njit(cache=True)
def cos_range(a0, a1):
    """min and max of cos over [a0, a1] (a1 - a0 < 2 pi)"""
    c0 = math.cos(a0)
    c1 = math.cos(a1)
    lo = min(c0, c1)
    hi = max(c0, c1)
    # contains a multiple of 2 pi?
    k = math.ceil(a0 / TWO_PI)
    if k * TWO_PI <= a1:
        hi = 1.0
    k = math.ceil((a0 - PI) / TWO_PI)
    if k * TWO_PI + PI <= a1:
        lo = -1.0
    return lo, hi


@njit(cache=True)
def dist_range(rlo1, rhi1, rlo2, rhi2, dlo, dhi):
    """range of |P - Q| for |P| in [rlo1, rhi1], |Q| in [rlo2, rhi2], angle(P) - angle(Q) in [dlo, dhi]"""
    cl, ch = cos_range(dlo, dhi)
    mx = 0.0
    for a in (rlo1, rhi1):
        for b in (rlo2, rhi2):
            v = a * a + b * b - 2.0 * a * b * cl
            if v > mx:
                mx = v
    mn = 1e300
    for a in (rlo1, rhi1):
        b = min(max(a * ch, rlo2), rhi2)
        v = a * a + b * b - 2.0 * a * b * ch
        if v < mn:
            mn = v
    for b in (rlo2, rhi2):
        a = min(max(b * ch, rlo1), rhi1)
        v = a * a + b * b - 2.0 * a * b * ch
        if v < mn:
            mn = v
    return math.sqrt(max(mn, 0.0)), math.sqrt(max(mx, 0.0))


@njit(cache=True)
def wfar(t, r3, u):
    """badness radius of a far point at |x| = r3 + u (p = 0 threshold)"""
    return (u - C - t) / KAPPA + (1.0 / KAPPA - 1.0) * r3


@njit(cache=True)
def Aof(t, r3, u):
    w = wfar(t, r3, u)
    if w <= 0.0:
        return 0.0
    return max(PI * w * w - lens(r3 + u, r3, w), 0.0)


@njit(cache=True)
def ray_iv(cx, cy, R, xcx, xcy, a0, a1):
    """sure and possible radial intervals of disc B((cx, cy), R) on rays from (xcx, xcy) with angle in [a0, a1];
    empty interval: lo > hi"""
    if R <= 0.0:
        return 1.0, 0.0, 1.0, 0.0
    dx = cx - xcx
    dy = cy - xcy
    d2 = dx * dx + dy * dy
    d = math.sqrt(d2)
    if d == 0.0:
        return 0.0, R, 0.0, R
    be = math.atan2(dy, dx)
    cl, ch = cos_range(a0 - be, a1 - be)
    bmin = d * cl
    bmax = d * ch
    R2 = R * R
    if d <= R:
        q = R2 - d2
        return 0.0, bmin + math.sqrt(q + bmin * bmin), 0.0, bmax + math.sqrt(q + bmax * bmax)
    q = d2 - R2
    b0 = math.sqrt(q)
    slo = 1.0
    shi = 0.0
    plo = 1.0
    phi = 0.0
    if bmin >= b0:
        rt = math.sqrt(bmin * bmin - q)
        shi = bmin + rt
        slo = q / shi
    if bmax >= b0:
        rt = math.sqrt(bmax * bmax - q)
        phi = bmax + rt
        plo = q / phi
    return slo, shi, plo, phi


@njit(cache=True)
def meas_minus(lo, hi, J, nj, buf):
    """int r dr over [lo, hi] minus the union of the nj intervals J[k] = (lo_k, hi_k)"""
    if hi <= lo:
        return 0.0
    tot = 0.5 * (hi * hi - lo * lo)
    m = 0
    for k in range(nj):
        a = max(J[k, 0], lo)
        b = min(J[k, 1], hi)
        if b > a:
            buf[m, 0] = a
            buf[m, 1] = b
            m += 1
    # sort by start (m <= 3)
    for i in range(1, m):
        a = buf[i, 0]
        b = buf[i, 1]
        j = i - 1
        while j >= 0 and buf[j, 0] > a:
            buf[j + 1, 0] = buf[j, 0]
            buf[j + 1, 1] = buf[j, 1]
            j -= 1
        buf[j + 1, 0] = a
        buf[j + 1, 1] = b
    cur_a = -1.0
    cur_b = -2.0
    for i in range(m):
        a = buf[i, 0]
        b = buf[i, 1]
        if a > cur_b:
            if cur_b > cur_a:
                tot -= 0.5 * (cur_b * cur_b - cur_a * cur_a)
            cur_a = a
            cur_b = b
        elif b > cur_b:
            cur_b = b
    if cur_b > cur_a:
        tot -= 0.5 * (cur_b * cur_b - cur_a * cur_a)
    return tot if tot > 0.0 else 0.0


@njit(cache=True)
def sweep(xcx, xcy, gs, ge, D, M, res, J, buf):
    """sure-sector areas (Lemma O5): res[0:3] = lower bounds of the shared atoms s23, s2, s3 inside B(xc, gs);
    res[3:7] = lower bounds of |B(o, r2) n X n R_i| (i = 00, 10, 01, 11) inside B(xc, gs);
    res[7:11] = upper bounds of the same inside B(xc, ge).
    D rows: 0 B2in, 1 B2out, 2 B3in, 3 B3out, 4 Oout, 5 P1in, 6 P1out; columns cx, cy, R"""
    for k in range(11):
        res[k] = 0.0
    S = np.empty((7, 2))
    P = np.empty((7, 2))
    dpsi = TWO_PI / M
    for q in range(M):
        a0 = q * dpsi
        a1 = a0 + dpsi
        for k in range(7):
            s0, s1, p0, p1 = ray_iv(D[k, 0], D[k, 1], D[k, 2], xcx, xcy, a0, a1)
            S[k, 0] = s0
            S[k, 1] = s1
            P[k, 0] = p0
            P[k, 1] = p1
        # lower measures inside [0, gs]
        if gs > 0.0:
            # s23: S0 n S2 minus P4
            lo = max(0.0, max(S[0, 0], S[2, 0]))
            hi = min(gs, min(S[0, 1], S[2, 1]))
            J[0, 0] = P[4, 0]; J[0, 1] = P[4, 1]
            res[0] += dpsi * meas_minus(lo, hi, J, 1, buf)
            # s2: S0 minus P3, P4
            lo = max(0.0, S[0, 0]); hi = min(gs, S[0, 1])
            J[0, 0] = P[3, 0]; J[0, 1] = P[3, 1]; J[1, 0] = P[4, 0]; J[1, 1] = P[4, 1]
            res[1] += dpsi * meas_minus(lo, hi, J, 2, buf)
            # s3: S2 minus P1, P4
            lo = max(0.0, S[2, 0]); hi = min(gs, S[2, 1])
            J[0, 0] = P[1, 0]; J[0, 1] = P[1, 1]; J[1, 0] = P[4, 0]; J[1, 1] = P[4, 1]
            res[2] += dpsi * meas_minus(lo, hi, J, 2, buf)
            # p1 regions inside P1in
            lo5 = max(0.0, S[5, 0]); hi5 = min(gs, S[5, 1])
            # 00: minus P1, P3
            J[0, 0] = P[1, 0]; J[0, 1] = P[1, 1]; J[1, 0] = P[3, 0]; J[1, 1] = P[3, 1]
            res[3] += dpsi * meas_minus(lo5, hi5, J, 2, buf)
            # 10: n S0 minus P3
            J[0, 0] = P[3, 0]; J[0, 1] = P[3, 1]
            res[4] += dpsi * meas_minus(max(lo5, S[0, 0]), min(hi5, S[0, 1]), J, 1, buf)
            # 01: n S2 minus P1
            J[0, 0] = P[1, 0]; J[0, 1] = P[1, 1]
            res[5] += dpsi * meas_minus(max(lo5, S[2, 0]), min(hi5, S[2, 1]), J, 1, buf)
            # 11: n S0 n S2
            res[6] += dpsi * meas_minus(max(lo5, max(S[0, 0], S[2, 0])), min(hi5, min(S[0, 1], S[2, 1])), J, 0, buf)
        # upper measures inside [0, ge] n P6
        lo6 = max(0.0, P[6, 0]); hi6 = min(ge, P[6, 1])
        J[0, 0] = S[0, 0]; J[0, 1] = S[0, 1]; J[1, 0] = S[2, 0]; J[1, 1] = S[2, 1]
        res[7] += dpsi * meas_minus(lo6, hi6, J, 2, buf)
        J[0, 0] = S[2, 0]; J[0, 1] = S[2, 1]
        res[8] += dpsi * meas_minus(max(lo6, P[1, 0]), min(hi6, P[1, 1]), J, 1, buf)
        J[0, 0] = S[0, 0]; J[0, 1] = S[0, 1]
        res[9] += dpsi * meas_minus(max(lo6, P[3, 0]), min(hi6, P[3, 1]), J, 1, buf)
        res[10] += dpsi * meas_minus(max(lo6, max(P[1, 0], P[3, 0])), min(hi6, min(P[1, 1], P[3, 1])), J, 0, buf)


# ------------------------------------------------------------------------------------------------ main areas
@njit(cache=True)
def main_areas(t, r2, r3, phi, out, cx, cy, rr, res):
    """res: a2, a3, U, pi00, pi10, pi01, pi11, w2, w3 at a configuration (p3 at angle 0)"""
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    res[7] = w2
    res[8] = w3
    p2x = r2 * math.cos(phi)
    p2y = r2 * math.sin(phi)
    cx[0] = p2x; cy[0] = p2y; rr[0] = w2
    cx[1] = r3; cy[1] = 0.0; rr[1] = w3
    cx[2] = 0.0; cy[2] = 0.0; rr[2] = r3
    all_inter(cx, cy, rr, 3, out)
    U = max(out[3] - out[7], 0.0)
    res[0] = max(out[1] - out[3] - out[5] + out[7], 0.0)
    res[1] = max(out[2] - out[3] - out[6] + out[7], 0.0)
    res[2] = U
    rr[2] = r2
    all_inter(cx, cy, rr, 3, out)
    a = PI * r2 * r2
    p11 = max(out[7], 0.0) / a
    p10 = max(out[5] - out[7], 0.0) / a
    p01 = max(out[6] - out[7], 0.0) / a
    res[3] = max(1.0 - p10 - p01 - p11, 0.0)
    res[4] = p10
    res[5] = p01
    res[6] = p11


# ------------------------------------------------------------------------------------------------ D lower bound
@njit(cache=True)
def build_lam_tabs(q, nlam, Alo, Ahi, a2lo, a2hi, a3lo, a3hi, Ulo, Uhi, s2, s3, s23, T, wa, wb):
    """tables over the mean intervals of the lambda-subinterval q (Lemma O3): T rows
    0 P2, 1 P3, 2 P23, 3 PX, 4 PA, 5 SA, 6 PB, 7 SB, 8 PS, 9 SS, 10 scratch"""
    la = q / nlam
    lb = (q + 1) / nlam
    st = s2 + s3 + s23
    tab(la * s2, lb * s2, T[0], T[10], wa, wb)
    tab(la * s3, lb * s3, T[1], T[10], wa, wb)
    tab(la * s23, lb * s23, T[2], T[10], wa, wb)
    tab(Alo - lb * st, Ahi - la * st, T[3], T[10], wa, wb)
    tab(a2lo - lb * s2, a2hi - la * s2, T[4], T[5], wa, wb)
    tab(a3lo - lb * s3, a3hi - la * s3, T[6], T[7], wa, wb)
    tab(Ulo - lb * s23, Uhi - la * s23, T[8], T[9], wa, wb)


@njit(cache=True)
def D_lb(K, m2, m3, s2, s3, s23, TT, nlam):
    """lower bound of H - Phi (Lemma O3) from the lambda tables TT[q]"""
    if K < 0:
        return 0.0
    tot = 0.0
    for q in range(nlam):
        T = TT[q]
        for al in range(3):
            sa = s2 if al == 0 else (s3 if al == 1 else s23)
            if sa <= 0.0:
                continue
            acc = 0.0
            for j2 in range(K + 1):
                for j3 in range(K + 1 - j2):
                    for j23 in range(K + 1 - j2 - j3):
                        w = T[0, j2] * T[1, j3] * T[2, j23] * T[3, K - j2 - j3 - j23]
                        if w == 0.0:
                            continue
                        acc += w * Vat(al, m2 - j2 - j23, m3 - j3 - j23, T[4], T[5], T[6], T[7], T[8])
            tot += sa * acc / nlam
    return tot



@njit(cache=True)
def build_cov_tabs(Alo, Ahi, a2lo, a2hi, a3lo, a3hi, Ulo, Uhi, s2, s3, s23, T, wa, wb):
    """tables for the covariance expansion (DESIGN_OVERLAP.md Lemma O3): rows
    0 P(S2 = j) at the exact mean s2, 1 P(S3 = j), 2 P(S23 = j) (point values, the shared means are exact numbers);
    3, 4, 5 minima of P(Xr = n) for Xr ~ Pois(A - s2), Pois(A - s2 - s3), Pois(A - s2 - s3 - s23), A in [Alo, Ahi];
    6/7 PA/SA for Ya ~ Pois(a2 - s2); 8/9 PB/SB for Yb ~ Pois(a3); 10/11 for Pois(a3 - s3);
    12/13 PS/SS for Ys ~ Pois(U); 14/15 for Pois(U - s23); 16 scratch"""
    tab(s2, s2, T[0], T[16], wa, wb)
    tab(s3, s3, T[1], T[16], wa, wb)
    tab(s23, s23, T[2], T[16], wa, wb)
    tab(Alo - s2, Ahi - s2, T[3], T[16], wa, wb)
    tab(Alo - s2 - s3, Ahi - s2 - s3, T[4], T[16], wa, wb)
    tab(Alo - s2 - s3 - s23, Ahi - s2 - s3 - s23, T[5], T[16], wa, wb)
    tab(a2lo - s2, a2hi - s2, T[6], T[7], wa, wb)
    tab(a3lo, a3hi, T[8], T[9], wa, wb)
    tab(a3lo - s3, a3hi - s3, T[10], T[11], wa, wb)
    tab(Ulo, Uhi, T[12], T[13], wa, wb)
    tab(Ulo - s23, Uhi - s23, T[14], T[15], wa, wb)


@njit(inline='always')
def prange_lb(PX, lo, hi):
    """lower bound of P(lo <= Xr <= hi) as a sum of per-mass minima"""
    tot = 0.0
    a = lo if lo > 0 else 0
    for n in range(a, hi + 1):
        tot += gP(PX, n)
    return tot


@njit(cache=True)
def D_cov(K, m2, m3, s2, s3, s23, T):
    """lower bound of H - Phi(s2, s3, s23) by the exact covariance expansion of Lemma O3 (three single-atom steps
    in the order s2, s3, s23), every term a product of nonnegative factors, each replaced by its minimum over the
    box; terms with w' > WT are dropped (they are nonnegative)"""
    if K < 0:
        return 0.0
    WT = 6
    tot = 0.0
    # step 1: atom X n B2 minus B3; rest independent
    if s2 > 0.0:
        for w in range(K + 1):
            for wp in range(w + 1, WT + 1):
                pp = T[0, w] * gP(T[0], wp)
                if pp == 0.0:
                    continue
                px = prange_lb(T[3], K - wp + 1, K - w)
                if px == 0.0:
                    continue
                vs = 0.0
                for y in range(w, wp):
                    vs += v10(m2 - y, m3, T[6], T[7], T[8], T[9], T[12])
                tot += pp * px * vs
    # step 2: atom X n B3 minus B2; condition on S2 = j
    if s3 > 0.0:
        for j in range(K + 1):
            pj = T[0, j]
            if pj == 0.0:
                continue
            for w in range(K - j + 1):
                for wp in range(w + 1, WT + 1):
                    pp = pj * T[1, w] * gP(T[1], wp)
                    if pp == 0.0:
                        continue
                    px = prange_lb(T[4], K - j - wp + 1, K - j - w)
                    if px == 0.0:
                        continue
                    vs = 0.0
                    for y in range(w, wp):
                        vs += v01(m2 - j, m3 - y, T[6], T[7], T[10], T[11], T[12])
                    tot += pp * px * vs
    # step 3: atom X n B2 n B3; condition on S2 = j2, S3 = j3
    if s23 > 0.0:
        for j2 in range(K + 1):
            for j3 in range(K + 1 - j2):
                pj = T[0, j2] * T[1, j3]
                if pj == 0.0:
                    continue
                for w in range(K - j2 - j3 + 1):
                    for wp in range(w + 1, WT + 1):
                        pp = pj * T[2, w] * gP(T[2], wp)
                        if pp == 0.0:
                            continue
                        px = prange_lb(T[5], K - j2 - j3 - wp + 1, K - j2 - j3 - w)
                        if px == 0.0:
                            continue
                        vs = 0.0
                        for y in range(w, wp):
                            vs += (v10(m2 - j2 - y, m3 - j3 - y, T[6], T[7], T[10], T[11], T[14])
                                   + v01(m2 - j2 - y, m3 - j3 - y, T[6], T[7], T[10], T[11], T[14])
                                   + v11(m2 - j2 - y, m3 - j3 - y, T[6], T[7], T[10], T[11], T[14]))
                        tot += pp * px * vs
    return tot

@njit(cache=True)
def vsum_lb(which, m2, m3, T):
    """lower bound of J(e, i) - J(e, 00) for i = 10 (which 0), 01 (1), 11 (2) over the main-area box"""
    return Vat(which, m2, m3, T[4], T[5], T[6], T[7], T[8])



@njit(cache=True)
def c_state(st, Alo, Ahi, fl, fu, pilo, pihi, s2, s3, s23, CT, Tm, nlam):
    """lower bound of L6_x - E_p1 Phi_x for one count state (DESIGN_OVERLAP.md Lemmas O2, O3, O6):
    st = (o in X, p2 in X, p3 in X, x in B2, x in B3, o in B2, p3 in B2, o in B3, p2 in B3)"""
    k0 = st[0] + st[1] + st[2]
    m2e = 3 - st[5] - st[6] - st[3]
    m3e = 3 - st[7] - st[8] - st[4]
    ccpl = 0.0
    if k0 <= 2:
        dQm = min(pmf1(2 - k0, Alo), pmf1(2 - k0, Ahi))
        ccpl = dQm * (fl[1] * vsum_lb(0, m2e, m3e, Tm) + fl[2] * vsum_lb(1, m2e, m3e, Tm)
                      + fl[3] * vsum_lb(2, m2e, m3e, Tm))
    psum = 0.0
    acc = 0.0
    mmin = 1e300
    for i in range(4):
        if pihi[i] <= 0.0:
            continue
        i2 = 1 if (i == 1 or i == 3) else 0
        i3 = 1 if (i == 2 or i == 3) else 0
        D0 = D_cov(2 - k0, m2e - i2, m3e - i3, s2, s3, s23, CT)
        D1 = 0.0
        if fu[i] > 0.0:
            D1 = D_cov(2 - k0 - 1, m2e - i2, m3e - i3, s2, s3, s23, CT)
        gl = fl[i] / pihi[i]
        if gl > 1.0:
            gl = 1.0
        gh = 1.0
        if pilo[i] > 0.0:
            gh = min(1.0, fu[i] / pilo[i])
        if fu[i] <= 0.0:
            gh = 0.0
        if gl > gh:
            gl = gh
        m = min((1.0 - gl) * D0 + gl * D1, (1.0 - gh) * D0 + gh * D1)
        psum += pilo[i]
        acc += pilo[i] * m
        if m < mmin:
            mmin = m
    if mmin > 1e299:
        mmin = 0.0
    return ccpl + acc + max(1.0 - psum, 0.0) * mmin

# ------------------------------------------------------------------------------------------------ one config, level
@njit(cache=True)
def config_level(t, r1, r2, r3, phi, p1x, p1y, ush, thsh, ugrid, nth, H, NPH, nlam, msec, out):
    nb = H.shape[0]
    for k in range(out.shape[0]):
        out[k] = 0.0
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    if w2 <= 0.0 or w3 <= 0.0:
        return
    o16 = np.empty(16)
    cx = np.empty(4); cy = np.empty(4); rr = np.empty(4)
    ma = np.empty(9)
    W = np.zeros((14, KMAX))
    wa = np.empty(KMAX); wb = np.empty(KMAX)
    main_areas(t, r2, r3, phi, o16, cx, cy, rr, ma)
    a2 = ma[0]; a3 = ma[1]; U = ma[2]
    pi = ma[3:7].copy()
    p2x = r2 * math.cos(phi); p2y = r2 * math.sin(phi)
    p3x = r3; p3y = 0.0
    d23 = math.sqrt((p2x - p3x) ** 2 + (p2y - p3y) ** 2)
    k2p = (1 if r2 < w2 else 0) + (1 if d23 < w2 else 0)
    k3p = (1 if r3 < w3 else 0) + (1 if d23 < w3 else 0)
    m20 = 3 - k2p
    m30 = 3 - k3p
    G = 0.0
    for i in range(4):
        i2 = 1 if (i == 1 or i == 3) else 0
        i3 = 1 if (i == 2 or i == 3) else 0
        G += pi[i] * jpt_areas(m20 - i2, m30 - i3, a2, a3, U, W)
    out[0] = G
    # FKG bonus at the sampled p1
    w1 = (r1 - C - t) / KAPPA - r3
    k1 = 0
    A1 = 0.0
    if w1 > 0.0:
        k1 = (1 if r1 < w1 else 0) + (1 if (p2x - p1x) ** 2 + (p2y - p1y) ** 2 < w1 * w1 else 0) \
             + (1 if (p3x - p1x) ** 2 + (p3y - p1y) ** 2 < w1 * w1 else 0)
        A1 = max(PI * w1 * w1 - lens(r1, r3, w1), 0.0)
    pe1 = sf1(3 - k1, A1)
    ii2 = 1 if (p1x - p2x) ** 2 + (p1y - p2y) ** 2 < w2 * w2 else 0
    ii3 = 1 if (p1x - p3x) ** 2 + (p1y - p3y) ** 2 < w3 * w3 else 0
    out[1] = pe1 * jpt_areas(m20 - ii2, m30 - ii3, a2, a3, U, W)
    if G <= 0.0:
        return
    # ---- boxes (Section 4 of DESIGN_OVERLAP.md): ranges over 9 points (pilot), disc bounds, config states
    s = r3 - r2
    BX = np.empty((nb, 32))
    Dd = np.empty((nb, 7, 3))
    for b in range(nb):
        h = H[b]
        dph = PI / NPH[b]
        r3lo = math.floor(r3 / h) * h
        r3hi = r3lo + h
        slo = math.floor(s / h) * h
        shi = slo + h
        phlo = math.floor(phi / dph) * dph
        phhi = phlo + dph
        r2lo = max(r3lo - shi, 0.0)
        r2hi = r3hi - slo
        BX[b, 0] = r3lo; BX[b, 1] = r3hi; BX[b, 2] = slo; BX[b, 3] = shi; BX[b, 4] = phlo; BX[b, 5] = phhi
        BX[b, 6] = r2lo; BX[b, 7] = r2hi
        ct = (-C - t) / KAPPA
        w2lo = ct + (1.0 / KAPPA - 1.0) * r3lo - shi / KAPPA
        w2hi = ct + (1.0 / KAPPA - 1.0) * r3hi - slo / KAPPA
        w3lo = ct + (1.0 / KAPPA - 1.0) * r3lo
        w3hi = ct + (1.0 / KAPPA - 1.0) * r3hi
        BX[b, 8] = w2lo; BX[b, 9] = w2hi; BX[b, 10] = w3lo; BX[b, 11] = w3hi
        # main-area ranges from 9 points of the box (pilot approximation of an enclosure)
        lo = np.full(7, 1e300)
        hi = np.full(7, -1e300)
        for c3 in range(3):
            rr3 = r3lo if c3 == 0 else (r3hi if c3 == 1 else 0.5 * (r3lo + r3hi))
            for cs in range(3):
                ss = slo if cs == 0 else (shi if cs == 1 else 0.5 * (slo + shi))
                for cp in range(3):
                    if (c3 == 2) != (cs == 2) or (c3 == 2) != (cp == 2):
                        continue
                    pp = phlo if cp == 0 else (phhi if cp == 1 else 0.5 * (phlo + phhi))
                    rr2 = rr3 - ss
                    if rr2 <= 1e-9:
                        rr2 = 1e-9
                    main_areas(t, rr2, rr3, pp, o16, cx, cy, rr, ma)
                    for k in range(7):
                        lo[k] = min(lo[k], ma[k])
                        hi[k] = max(hi[k], ma[k])
        for k in range(7):
            BX[b, 12 + k] = max(lo[k], 0.0)
            BX[b, 19 + k] = hi[k]
        # config states: o in B2 (r2 - w2 <= 0, linear in r3, s), p3 in B2, o in B3, p2 in B3
        fmin = 1e300; fmax = -1e300
        for rr3 in (r3lo, r3hi):
            for ss in (slo, shi):
                f = rr3 * (2.0 - 1.0 / KAPPA) + ss * (1.0 / KAPPA - 1.0) - ct
                fmin = min(fmin, f); fmax = max(fmax, f)
        BX[b, 26] = 1.0 if fmax < 0.0 else (0.0 if fmin >= 0.0 else 0.5)
        dmin, dmax = dist_range(r3lo, r3hi, r2lo, r2hi, phlo, phhi)
        BX[b, 27] = 1.0 if dmax < w2lo else (0.0 if dmin >= w2hi else 0.5)
        g3a = r3lo * (2.0 - 1.0 / KAPPA) - ct
        g3b = r3hi * (2.0 - 1.0 / KAPPA) - ct
        BX[b, 28] = 1.0 if max(g3a, g3b) < 0.0 else (0.0 if min(g3a, g3b) >= 0.0 else 0.5)
        BX[b, 29] = 1.0 if dmax < w3lo else (0.0 if dmin >= w3hi else 0.5)
        # discs of Lemma O4
        r3c = 0.5 * (r3lo + r3hi)
        r2c = 0.5 * (r2lo + r2hi)
        phc = 0.5 * (phlo + phhi)
        qin = max(r3c - shi, 0.0)
        qout = r3c - slo
        Dd[b, 0, 0] = qin * math.cos(phc); Dd[b, 0, 1] = qin * math.sin(phc)
        Dd[b, 0, 2] = w2lo - 0.5 * h - qin * (phhi - phlo) / 2.0
        Dd[b, 1, 0] = qout * math.cos(phc); Dd[b, 1, 1] = qout * math.sin(phc)
        Dd[b, 1, 2] = w2hi + 0.5 * h + qout * (phhi - phlo) / 2.0
        Dd[b, 2, 0] = r3c; Dd[b, 2, 1] = 0.0; Dd[b, 2, 2] = w3lo - 0.5 * h
        Dd[b, 3, 0] = r3c; Dd[b, 3, 1] = 0.0; Dd[b, 3, 2] = w3hi + 0.5 * h
        Dd[b, 4, 0] = 0.0; Dd[b, 4, 1] = 0.0; Dd[b, 4, 2] = r3hi
        Dd[b, 5, 0] = 0.0; Dd[b, 5, 1] = 0.0; Dd[b, 5, 2] = r2lo
        Dd[b, 6, 0] = 0.0; Dd[b, 6, 1] = 0.0; Dd[b, 6, 2] = r2hi
    # ---- far integrals
    dth = TWO_PI / nth
    nu = ugrid.shape[0] - 1
    res = np.empty(11)
    Jw = np.empty((4, 2))
    buf = np.empty((4, 2))
    TT = np.zeros((nlam, 11, KMAX))
    CT = np.zeros((17, KMAX))
    Tm = np.zeros((11, KMAX))
    st_states = np.empty((64, 9), np.int64)
    F6 = 0.0; C0 = 0.0; C1 = 0.0
    viol = 0; npiece = 0; nmulti = 0
    C2 = np.zeros(nb)
    fc_area = PI * r2 * r2
    Jv = np.empty(4)
    f = np.empty(4)
    sv = np.empty(9)
    fu = np.empty(4)
    fl = np.empty(4)
    cache = np.empty(512)
    st1 = np.empty(9, np.int64)
    for qu in range(nu):
        ua = ugrid[qu]
        ub = ugrid[qu + 1]
        # quick cut: Q(0, A) at the inner end of the step is negligible for this and all later steps (A grows with
        # u and r3, and every box has r3lo > r3 - 0.05)
        if cdf1(2, Aof(t, max(r3 - 0.05, 1e-6), ua)) < QCUT:
            break
        for jt in range(nth):
            tha = -PI + jt * dth
            thb = tha + dth
            thc = tha + 0.5 * dth
            # ---------------- node (reference values)
            un = ua + ush * (ub - ua)
            thn = tha + thsh * dth
            rho = r3 + un
            xx = rho * math.cos(thn)
            yy = rho * math.sin(thn)
            wt = (ub - ua) * dth * rho
            g = wfar(t, r3, un)
            dx2 = math.sqrt((xx - p2x) ** 2 + (yy - p2y) ** 2)
            dx3 = math.sqrt((xx - p3x) ** 2 + (yy - p3y) ** 2)
            node_ok = not (dx2 <= (rho - r2) / KAPPA or dx3 <= (rho - r3) / KAPPA)
            ctrue = -1.0
            if node_ok:
                A = max(PI * g * g - lens(rho, r3, g), 0.0)
                k0 = (1 if rho < g else 0) + (1 if dx2 < g else 0) + (1 if dx3 < g else 0)
                e2 = 1 if dx2 < w2 else 0
                e3 = 1 if dx3 < w3 else 0
                m2e = m20 - e2
                m3e = m30 - e3
                Q0 = cdf1(2 - k0, A)
                dQ = pmf1(2 - k0, A)
                fcv = lens(rho, r2, g) / fc_area
                for i in range(4):
                    i2 = 1 if (i == 1 or i == 3) else 0
                    i3 = 1 if (i == 2 or i == 3) else 0
                    Jv[i] = jpt_areas(m2e - i2, m3e - i3, a2, a3, U, W)
                L6 = Q0 * (pi[0] * Jv[0] + pi[1] * Jv[1] + pi[2] * Jv[2] + pi[3] * Jv[3]) - dQ * fcv * Jv[0]
                F6 += wt * L6
                if Q0 > QCUT:
                    # exact atoms
                    cx[0] = xx; cy[0] = yy; rr[0] = g
                    cx[1] = p2x; cy[1] = p2y; rr[1] = w2
                    cx[2] = p3x; cy[2] = p3y; rr[2] = w3
                    cx[3] = 0.0; cy[3] = 0.0; rr[3] = r3
                    all_inter(cx, cy, rr, 4, o16)
                    sg23 = max(o16[7] - o16[15], 0.0)
                    sg2 = max(o16[3] - o16[11] - sg23, 0.0)
                    sg3 = max(o16[5] - o16[13] - sg23, 0.0)
                    rr[3] = r2
                    all_inter(cx, cy, rr, 4, o16)
                    f[3] = max(o16[15], 0.0) / fc_area
                    f[1] = max(o16[11] - o16[15], 0.0) / fc_area
                    f[2] = max(o16[13] - o16[15], 0.0) / fc_area
                    f[0] = max(o16[9] - o16[11] - o16[13] + o16[15], 0.0) / fc_area
                    # piece atoms at the exact configuration (x at its own radius)
                    gsn = g - rho * dth / 2.0
                    t23 = 0.0; t2 = 0.0; t3 = 0.0
                    if gsn > 0.0:
                        cx[0] = rho * math.cos(thc); cy[0] = rho * math.sin(thc); rr[0] = gsn
                        rr[3] = r3
                        all_inter(cx, cy, rr, 4, o16)
                        t23 = min(max(o16[7] - o16[15], 0.0), sg23)
                        t2 = min(max(o16[3] - o16[11] - (o16[7] - o16[15]), 0.0), sg2)
                        t3 = min(max(o16[5] - o16[13] - (o16[7] - o16[15]), 0.0), sg3)
                    Eex = 0.0
                    Epc = 0.0
                    for a in range(2):
                        for i in range(4):
                            i2 = 1 if (i == 1 or i == 3) else 0
                            i3 = 1 if (i == 2 or i == 3) else 0
                            pr = f[i] if a == 1 else max(pi[i] - f[i], 0.0)
                            if pr <= 0.0:
                                continue
                            K = 2 - k0 - a
                            Eex += pr * phi_far(K, m2e - i2, m3e - i3, A, a2, a3, U, sg2, sg3, sg23, W)
                            Epc += pr * phi_far(K, m2e - i2, m3e - i3, A, a2, a3, U, t2, t3, t23, W)
                    ctrue = L6 - Eex
                    C0 += wt * ctrue
                    C1 += wt * (L6 - Epc)
            # ---------------- box-uniform piece values (one per box set)
            for b in range(nb):
                r3lo = BX[b, 0]; r3hi = BX[b, 1]; slo = BX[b, 2]; shi = BX[b, 3]
                phlo = BX[b, 4]; phhi = BX[b, 5]; r2lo = BX[b, 6]; r2hi = BX[b, 7]
                w2lo = BX[b, 8]; w2hi = BX[b, 9]; w3lo = BX[b, 10]; w3hi = BX[b, 11]
                h = r3hi - r3lo
                Alo = Aof(t, r3lo, ua)
                Ahi = Aof(t, r3hi, ub)
                if cdf1(2, Alo) < QCUT:
                    continue
                rlo1 = r3lo + ua
                rhi1 = r3hi + ub
                # whole piece surely in R3 u R2 region checks are done per sub-piece below
                wlo = wfar(t, r3lo, ua)
                whi = wfar(t, r3hi, ub)
                r3c = 0.5 * (r3lo + r3hi)
                xcx = (r3c + ua) * math.cos(thc)
                xcy = (r3c + ua) * math.sin(thc)
                gs = wlo - 0.5 * h - (r3c + ua) * dth / 2.0
                ge = whi + 0.5 * h + (ub - ua) + (r3c + ua) * dth / 2.0
                sweep(xcx, xcy, gs, ge, Dd[b], msec, res, Jw, buf)
                s23 = res[0]; s2 = res[1]; s3 = res[2]
                fl[0] = res[3] / (PI * r2hi * r2hi)
                fl[1] = res[4] / (PI * r2hi * r2hi)
                fl[2] = res[5] / (PI * r2hi * r2hi)
                fl[3] = res[6] / (PI * r2hi * r2hi)
                if s23 + s2 + s3 <= 0.0 and fl[1] + fl[2] + fl[3] <= 0.0:
                    continue
                npiece += 1
                for i in range(4):
                    fu[i] = res[7 + i] / (PI * r2lo * r2lo) if r2lo > 0.0 else 1.0
                a2lo = BX[b, 12]; a3lo = BX[b, 13]; Ulo = BX[b, 14]
                a2hi = BX[b, 19]; a3hi = BX[b, 20]; Uhi = BX[b, 21]
                build_cov_tabs(Alo, Ahi, a2lo, a2hi, a3lo, a3hi, Ulo, Uhi, s2, s3, s23, CT, wa, wb)
                build_lam_tabs(0, 1, Alo, Ahi, a2lo, a2hi, a3lo, a3hi, Ulo, Uhi, 0.0, 0.0, 0.0, Tm, wa, wb)
                pilo = BX[b, 15:19]
                pihi = BX[b, 22:26]
                for z in range(512):
                    cache[z] = -1.0
                usl = ((2.0 * KAPPA - 1.0) * r3hi + C + t) / (1.0 - KAPPA)
                ush_ = ((2.0 * KAPPA - 1.0) * r3lo + C + t) / (1.0 - KAPPA)
                sox = 1.0 if ua >= usl else (0.0 if ub < ush_ else 0.5)
                dsub = dth / NSUBP
                piece_tot = 0.0
                multi = False
                for sp in range(NSUBP):
                    a0 = tha + sp * dsub
                    a1 = a0 + dsub
                    d3min, d3max = dist_range(rlo1, rhi1, r3lo, r3hi, a0, a1)
                    if d3min <= ub / KAPPA:
                        continue
                    d2min, d2max = dist_range(rlo1, rhi1, r2lo, r2hi, a0 - phhi, a1 - phlo)
                    if d2min <= (shi + ub) / KAPPA:
                        continue
                    sv[0] = sox
                    sv[1] = 1.0 if d2max < wlo else (0.0 if d2min >= whi else 0.5)
                    sv[2] = 1.0 if d3max < wlo else (0.0 if d3min >= whi else 0.5)
                    sv[3] = 1.0 if d2max < w2lo else (0.0 if d2min >= w2hi else 0.5)
                    sv[4] = 1.0 if d3max < w3lo else (0.0 if d3min >= w3hi else 0.5)
                    sv[5] = BX[b, 26]; sv[6] = BX[b, 27]; sv[7] = BX[b, 28]; sv[8] = BX[b, 29]
                    nst = 1
                    for k in range(9):
                        if sv[k] == 0.5:
                            nst *= 2
                    if nst > 64:
                        continue
                    if nst > 1:
                        multi = True
                    cmin = 1e300
                    for z in range(nst):
                        zz = z
                        key = 0
                        for k in range(9):
                            if sv[k] == 0.5:
                                bit = zz & 1
                                zz >>= 1
                            else:
                                bit = int(sv[k])
                            st1[k] = bit
                            key = key * 2 + bit
                        if cache[key] < 0.0:
                            cache[key] = c_state(st1, Alo, Ahi, fl, fu, pilo, pihi, s2, s3, s23, CT, Tm, nlam)
                        if cache[key] < cmin:
                            cmin = cache[key]
                    if cmin > 1e299 or cmin < 0.0:
                        cmin = 0.0
                    piece_tot += cmin * dsub
                    # pointwise check at the node (node inside the sub-piece and F inside the box)
                    if b == 0 and ctrue >= 0.0 and thn >= a0 and thn < a1:
                        if cmin * dth > (ctrue + 1e-12 * (1.0 + abs(ctrue))) * dth:
                            viol += 1
                if multi:
                    nmulti += 1
                C2[b] += piece_tot * (ub - ua) * (r3lo + 0.5 * (ua + ub))
    out[2] = F6
    out[3] = C0
    out[4] = C1
    out[5] = viol
    out[6] = npiece
    out[7] = nmulti
    for b in range(nb):
        out[NOUT_BASE + b] = C2[b]


@njit(parallel=True, cache=True)
def run(R, PH, P1, levels, ush, thsh, ugrid, nth, H, NPH, nlam, msec, OUT):
    n = R.shape[0]
    nl = levels.shape[0]
    for o in prange(n):
        row = np.empty(OUT.shape[2])
        for k in range(nl):
            config_level(levels[k], R[o, 0], R[o, 1], R[o, 2], PH[o], P1[o, 0], P1[o, 1], ush[o, k], thsh[o, k],
                         ugrid, nth, H, NPH, nlam, msec, row)
            for j in range(OUT.shape[2]):
                OUT[o, k, j] = row[j]


def sample_configs(n, seed):
    """Palm configurations of the three nearest points: pi r3^2 ~ Gamma(3, 1); given r3 the two inner points are iid
    uniform in B(o, r3); p3 rotated to angle 0, p2 reflected to angle phi in (0, pi)"""
    rng = np.random.default_rng(seed)
    r3 = np.sqrt(rng.gamma(3.0, 1.0, n) / math.pi)
    ra = r3 * np.sqrt(rng.random(n))
    rb = r3 * np.sqrt(rng.random(n))
    r1 = np.minimum(ra, rb)
    r2 = np.maximum(ra, rb)
    phi = math.pi * rng.random(n)
    a1 = 2.0 * math.pi * rng.random(n)
    P1 = np.stack([r1 * np.cos(a1), r1 * np.sin(a1)], 1)
    R = np.stack([r1, r2, r3], 1)
    return R, phi, P1


def main():
    nconf = int(sys.argv[1]); seed = int(sys.argv[2]); nth = int(sys.argv[3]); tag = sys.argv[4]
    levels = LEVELS
    if len(sys.argv) > 5 and sys.argv[5] != '-':
        levels = [float(v) for v in sys.argv[5].split(',')]
    boxsets = '0.02:32;0.01:64'
    if len(sys.argv) > 6:
        boxsets = sys.argv[6]
    H = np.array([float(b.split(':')[0]) for b in boxsets.split(';')])
    NPH = np.array([float(b.split(':')[1]) for b in boxsets.split(';')])
    lev = np.array(levels)
    R, PH, P1 = sample_configs(nconf, seed)
    rng = np.random.default_rng(seed + 777)
    ush = rng.random((nconf, len(levels)))
    thsh = rng.random((nconf, len(levels)))
    OUT = np.zeros((nconf, len(levels), NOUT_BASE + len(H)))
    t0 = time.time()
    run(R[:2], PH[:2], P1[:2], lev[:1], ush[:2], thsh[:2], UGRID, nth, H, NPH, NLAM, MSEC, OUT[:2, :1])
    t1 = time.time()
    run(R, PH, P1, lev, ush, thsh, UGRID, nth, H, NPH, NLAM, MSEC, OUT)
    t2 = time.time()
    fn = os.path.join(_HERE, f'pilot_{tag}_n{nconf}_s{seed}_nth{nth}.npz')
    np.savez(fn, OUT=OUT, R=R, PH=PH, P1=P1, levels=lev, H=H, NPH=NPH, nth=nth, nlam=NLAM, msec=MSEC, ugrid=UGRID,
             compile_s=t1 - t0, run_s=t2 - t1)
    print(f'pilot {tag}: {nconf} configurations, seed {seed}, nth {nth} (pieces of 2pi/{nth}), levels {levels}, '
          f'box sets {boxsets}, nlam {NLAM}, sectors {MSEC}; compile {t1 - t0:.0f} s, run {t2 - t1:.0f} s; saved {fn}')


if __name__ == '__main__':
    main()
