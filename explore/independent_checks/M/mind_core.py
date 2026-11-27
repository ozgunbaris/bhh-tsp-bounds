"""
Independent lower bound for the degree term  Mbar = E^o[M(o)]  (second program for production job bhh-deg-c08).

Written from the statements of explore/deg_impl/draft_section_degree.tex: Proposition prop:Mcells (items (i) to (vii)
and the sum (eq:Mcells)), Lemma lem:gradbeta, Lemma lem:power (area of a union of disks, parts (a) to (c)), Lemma
lem:threedisks, the inclusion-exclusion formulas of Remark rem:powercode, Remark rem:Mrounding and the paragraph on
the symmetries after the proof of Proposition prop:Mcells.  The production routines (cert/verified_deg.py and its
copies) were not read; only the docstrings of their interface functions disk_cells, M_lower, single_cell,
union_enclosure and g_bounds were printed, for the argument conventions.

Arithmetic: doubles; every inexact operation whose result enters a bound is followed by np.nextafter in the
direction of the bound (helpers up/dn of this file, inlined; the reused routines of tind_core.py and t2_core.py use
their own np.nextafter helpers).  No fastmath.  Constants and grid data that do not depend on the level or
the size bin are computed in exact rational arithmetic in Python and rounded outward once (functions in the
section "setup").  Elementary functions:
  - arctangent and arccosine at a double point: atan01_lo/hi and acos_lo/hi of the independent T2 program
    (explore/independent_checks/T2_T3/fast/t2/t2_core.py: table of atan(j/128) and a short alternating series);
  - e^{-x}: own reduction x = n ln2/64 + r with the two-part ln 2 of explore/independent_checks/T/tind_core.py,
    a table of 2^{-j/64} (tightest doubles, decided in exact rational arithmetic), and the alternating Taylor
    series of e^{-r}, 0 <= r <= 0.011, cut after an even (upper bound) or odd (lower bound) term;
  - Gamma(7/2 + n, x), n = 0..7: for x <= 8 the series gamma(7/2, x) = x^{7/2} e^{-x} sum_k x^k / (7/2)_{k+1}
    with a geometric tail bound and Gamma(7/2, x) = Gamma(7/2) - gamma(7/2, x); for x > 8 the Laplace continued
    fraction of erfc, evaluated backwards from the tail interval [sqrt x, inf); upward recursion
    Gamma(a+1, x) = a Gamma(a, x) + x^a e^{-x} (all terms positive).

The cell value (Proposition prop:Mcells): for each eps in {0,1}^3 with all count limits >= 0, the areas alpha_T
come from the eight unions u(S) = |B(o,1) u U_{j in S} B_j| by the formulas of Remark rem:powercode, and each union
is enclosed with Lemma lem:power: sum_i r_i^2 m_i / 2 + sum_{i<k} d_ik L_ik / 2, where m_i is 2 pi minus the
measure of the union of the arcs of circle i inside the other disks (inner arcs for the upper bound of m_i, outer
arcs for the lower bound) and L_ik is 2 ell_ik times the measure of the parameters u in [0, 1] of the common chord
that satisfy (1 - u) f_m(z^-) + u f_m(z^+) >= 0 (upper bounds of f_m with >= for the upper bound, lower bounds with
> for the lower bound).  Terms with even |eps| use lower bounds of alpha_T and of G_n(U) at the upper bound of U;
terms with odd |eps| use upper bounds of alpha_T and of G_n(U) at the lower bound of U.  A cell whose signed sum has
a lower bound <= 0 contributes 0.

The sum (eq:Mcells) with the symmetries: the first square runs over the squares ia of the upper half disk (list of
disk_cells_list, rows with y outer and x inner, the order of production's disk_cells), the second over the squares
ib >= ia and their mirror images, with the factor 4 for ib > ia and 2 for ib = ia.  For a fixed pair and level the
bins b = 1, 2, ... are taken until the first bin that is not usable; when the first bin of a level is not usable,
no later level is usable either (the lower radii grow with the bin and with the level, the upper radii fall with the
level, so the four conditions of item (v) are monotone).

Work items: the second-square sequence of a first square (ib = ia..n-1, each with s = 0 upper and s = 1 mirror) is
cut into chunks of ITEM_LEN entries.  Each item returns its sum as a pair of doubles (hi, lo) whose exact sum is a
lower bound of the exact sum of its rounded-down pair terms, together with its counts, in its own output row, so the
values do not depend on the number of threads.  The parallel loop visits the items in a fixed random order for load
balance.  Python adds the items in exact rational arithmetic and multiplies by pi kappa / 2 with a rational lower
bound of pi.
"""
import math
import os
import sys
from fractions import Fraction

import numpy as np
from numba import njit, prange

_HERE = os.path.dirname(os.path.abspath(__file__))
_TDIR = os.path.normpath(os.path.join(_HERE, "..", "T"))
_T2DIR = os.path.normpath(os.path.join(_HERE, "..", "T2_T3", "fast", "t2"))
for _d in (_TDIR, _T2DIR):
    if _d not in sys.path:
        sys.path.insert(0, _d)
from tind_core import PI_LO, PI_HI, TWOPI_LO, TWOPI_HI, PIH_LO, PIH_HI  # noqa: E402
from tind_core import LN2A, LN2B_LO, LN2B_HI  # noqa: E402
from t2_core import atan01_lo, atan01_hi, acos_lo, acos_hi, PI_LO_FRAC, decimal_down  # noqa: E402

INF = np.inf


@njit(cache=True, inline='always')
def up(x):
    """the next double above x (np.nextafter)"""
    return np.nextafter(x, INF)


@njit(cache=True, inline='always')
def dn(x):
    """the next double below x (np.nextafter)"""
    return np.nextafter(x, -INF)


ITEM_LEN = 256            # second-square entries per work item
NCNT = 4                  # counters per item: events, positives, failures, pairs

# ================================================================================================= setup (Python)


def frac(x):
    return Fraction(float(x))


def floor_double(F):
    """largest double <= the rational F"""
    F = Fraction(F)
    x = float(F)
    while Fraction(x) > F:
        x = float(np.nextafter(x, -np.inf))
    while True:
        y = float(np.nextafter(x, np.inf))
        if Fraction(y) <= F:
            x = y
        else:
            return x


def ceil_double(F):
    """smallest double >= the rational F"""
    return -floor_double(-Fraction(F))


def sqrt_iv(q, bits=160):
    """rationals lo <= sqrt(q) <= hi, hi - lo <= 2^-bits, for a rational q >= 0"""
    q = Fraction(q)
    if q == 0:
        return Fraction(0), Fraction(0)
    n, d = q.numerator, q.denominator
    N = (n * d) << (2 * bits)
    r = math.isqrt(N)
    lo = Fraction(r, d << bits)
    hi = lo if r * r == N else Fraction(r + 1, d << bits)
    return lo, hi


SQRT2_IV = sqrt_iv(2)
SQ2_HI = ceil_double(SQRT2_IV[1])     # smallest double >= sqrt 2
PI_HI_FRAC = PI_LO_FRAC + Fraction(1, 10 ** 40)          # pi < PI_LO_FRAC + 1e-40 (40 truncated decimals)


def _exp_tables():
    """T[j] = 2^(-j/64): largest double <= and smallest double >= (exact test y^64 against 2^-j)"""
    lo = np.empty(64)
    hi = np.empty(64)
    for j in range(64):
        t = Fraction(1, 2 ** j)
        y = 2.0 ** (-j / 64.0)
        while Fraction(y) ** 64 > t:
            y = float(np.nextafter(y, -np.inf))
        while Fraction(float(np.nextafter(y, np.inf))) ** 64 <= t:
            y = float(np.nextafter(y, np.inf))
        lo[j] = y
        hi[j] = y if Fraction(y) ** 64 == t else float(np.nextafter(y, np.inf))
    return lo, hi


EXP_TLO, EXP_THI = _exp_tables()
C1_64 = LN2A / 64.0                     # exact: LN2A has 32 significant bits
C2_64_LO = LN2B_LO / 64.0               # exact scalings
C2_64_HI = LN2B_HI / 64.0
INV_C64 = float.fromhex('0x1.71547652b82fep+6')   # about 64 / ln 2; only used to choose the reduction integer


def _gamma_consts(nmax=8):
    """bounds of Gamma(7/2 + n), n = 0..nmax-1: Gamma(n + 1/2) = (2n-1)!!/2^n sqrt(pi)"""
    s_lo, _ = sqrt_iv(PI_LO_FRAC)
    _, s_hi = sqrt_iv(PI_HI_FRAC)
    lo = np.empty(nmax)
    hi = np.empty(nmax)
    for n in range(nmax):
        m = n + 3                        # Gamma(m + 1/2)
        c = Fraction(1)
        for i in range(1, m + 1):
            c *= Fraction(2 * i - 1, 2)
        lo[n] = floor_double(c * s_lo)
        hi[n] = ceil_double(c * s_hi)
    return lo, hi


GA_LO, GA_HI = _gamma_consts()


# ================================================================================================= exp(-x)
@njit(cache=True)
def _red64(x):
    """x = n ln2/64 + r with r in [rlo, rhi] inside [0, 0.0109]; x >= 0 double, x <= 745"""
    n = int(x * INV_C64)
    for _ in range(6):
        t = x - n * C1_64                       # n * C1_64 is exact (n < 2^17, C1_64 has 32 bits)
        tlo = dn(t)
        thi = up(t)
        rlo = dn(tlo - up(n * C2_64_HI))
        rhi = up(thi - dn(n * C2_64_LO))
        if rlo < 0.0 and n > 0:
            n -= 1
            continue
        if rhi > 0.0109:
            n += 1
            continue
        if rlo < 0.0:
            rlo = 0.0
        return n, rlo, rhi
    return -1, 0.0, 0.0


@njit(cache=True)
def _em_hi(r):
    """upper bound of e^{-r} for a double 0 <= r <= 0.011: partial sum up to r^6/6! (the next term is negative)"""
    r2l = dn(r * r)
    r2h = up(r * r)
    r3l = dn(r2l * r)
    r3h = up(r2h * r)
    r4h = up(r2h * r2h)
    r5l = dn(dn(r2l * r2l) * r)
    r6h = up(r3h * r3h)
    s = up(r6h / 720.0)
    s = up(s - dn(r5l / 120.0))
    s = up(s + up(r4h / 24.0))
    s = up(s - dn(r3l / 6.0))
    s = up(s + r2h * 0.5)
    s = up(s - r)
    return up(s + 1.0)


@njit(cache=True)
def _em_lo(r):
    """lower bound of e^{-r} for a double 0 <= r <= 0.011: partial sum up to -r^7/7! (the next term is positive)"""
    r2l = dn(r * r)
    r2h = up(r * r)
    r3h = up(r2h * r)
    r4l = dn(r2l * r2l)
    r5h = up(up(r2h * r2h) * r)
    r6l = dn(dn(r2l * r) * dn(r2l * r))
    r7h = up(up(r3h * r3h) * r)
    s = -up(r7h / 5040.0)
    s = dn(s + dn(r6l / 720.0))
    s = dn(s - up(r5h / 120.0))
    s = dn(s + dn(r4l / 24.0))
    s = dn(s - up(r3h / 6.0))
    s = dn(s + r2l * 0.5)
    s = dn(s - r)
    return dn(s + 1.0)


@njit(cache=True)
def exp_neg_lo(x):
    """lower bound of e^{-x} for a double x >= 0 (0 for x > 700)"""
    if x > 700.0:
        return 0.0
    if x == 0.0:
        return 1.0
    n, rlo, rhi = _red64(x)
    if n < 0:
        return 0.0
    m = n >> 6
    j = n & 63
    v = dn(EXP_TLO[j] * _em_lo(rhi))
    return math.ldexp(v, -m)


@njit(cache=True)
def exp_neg_hi(x):
    """upper bound of e^{-x} for a double x >= 0 (1e-304 > e^{-700} for x > 700)"""
    if x > 700.0:
        return 1e-304
    if x == 0.0:
        return 1.0
    n, rlo, rhi = _red64(x)
    if n < 0:
        return 1.0
    m = n >> 6
    j = n & 63
    v = up(EXP_THI[j] * _em_hi(rlo))
    return math.ldexp(v, -m)


# ================================================================================================= work arrays
# One float array W and one int array IW per thread; the routines below index them with these fixed offsets and
# never create array views (a view costs reference counting on every call).
O_CX = 0        # 4: centre x of the sites o, a1, a2, a3
O_CY = 4        # 4: centre y
O_RAD = 8       # 8: radius of disk j (0..3) with choice e (0 lower, 1 upper) at O_RAD + 2 j + e (0 = no disk)
O_PG = 16       # 60: static pair data PG(p, c) at O_PG + 10 p + c (p = PID[i, k]): d lo, d hi, u x lo, u x hi,
                #     u y lo, u y hi (unit vector from c_i to c_k), angle of c_k - c_i (lo, hi), angle of c_i - c_k
O_PS = 76       # 360: pair slot data PS(s, c) at O_PS + 15 s + c (see pair_slot)
O_UL = 436      # 64: lower bounds of the union areas, slot Smask*8 + (e & Smask)
O_UH = 500      # 64: upper bounds
O_QS = 564      # 12: arc piece starts
O_QE = 576      # 12: arc piece ends
O_AL = 588      # 4: arc centre angle lo
O_AH = 592      # 4: arc centre angle hi
O_BL = 596      # 4: arc half-width lo
O_BH = 600      # 4: arc half-width hi
O_A = 604       # 8: alpha_T in the order a1, a2, a3, a12, a13, a23, a123
O_CC = 612      # 8: c_n
O_GG = 620      # 8: G_n
O_G1 = 628      # 8: Gamma scratch
O_G2 = 636      # 8: Gamma scratch
NW = 648
I_PST = 0       # 24: stamps of the pair slots
I_UST = 24      # 64: stamps of the union slots
I_KL = 88       # 3: k_j
I_KU = 91       # 3: kbar_j
I_IDX = 94      # 4: disks of the current union
I_ECH = 98      # 4: their radius choices
I_KK = 102      # 3: count limits of the current eps
I_STAMP = 105   # stamp counter
I_FORCE = 106   # test interface: forced bin kind + 1 (0 = not forced)
NIW = 110


# ================================================================================================= Gamma(7/2+n, x)
@njit(cache=True, inline='always')
def _exact_sq(s, x):
    """True if s*s equals x exactly (Dekker product)"""
    c = 134217729.0 * s
    sh = c - (c - s)
    sl = s - sh
    p = s * s
    e = ((sh * sh - p) + 2.0 * sh * sl) + sl * sl
    return p == x and e == 0.0


@njit(cache=True, inline='always')
def _sqrt_lo(x):
    s = math.sqrt(x)
    return s if _exact_sq(s, x) else dn(s)


@njit(cache=True, inline='always')
def _sqrt_hi(x):
    s = math.sqrt(x)
    return s if _exact_sq(s, x) else up(s)


@njit(cache=True, inline='always')
def _cf_N(y):
    if y >= 12.0:
        return 10
    if y >= 8.0:
        return 14
    if y >= 6.0:
        return 20
    if y >= 4.0:
        return 30
    return 48


@njit(cache=True)
def gamma_inc_lo(x, nmax, W, off):
    """W[off + n] <= Gamma(7/2 + n, x) for n = 0..nmax (nmax <= 7), x >= 0 a double"""
    if x == 0.0:
        for n in range(nmax + 1):
            W[off + n] = GA_LO[n]
        return
    if x <= 8.0:
        # Gamma(7/2) minus an upper bound of gamma(7/2, x) = x^{7/2} e^{-x} sum_k t_k, t_k = x^k / (7/2)_{k+1}
        t = up(2.0 / 7.0)
        s = t
        k = 1
        while True:
            t = up(up(t * x) / (3.5 + k))
            s = up(s + t)
            q = up(x / (4.5 + k))                       # bound of t_{k+j+1} / t_{k+j}, j >= 0
            if q < 0.5 and t <= s * 1e-18:
                s = up(s + up(up(t * q) / dn(1.0 - q)))  # geometric tail
                break
            k += 1
            if k > 200:
                s = INF
                break
        p = up(up(up(x * x) * x) * _sqrt_hi(x))         # x^{7/2}
        g = up(up(p * exp_neg_hi(x)) * s)
        v = dn(GA_LO[0] - g)
        W[off] = v if v > 0.0 else 0.0
        pl = dn(dn(dn(dn(x * x) * x) * _sqrt_lo(x)) * exp_neg_lo(x))   # x^{7/2} e^{-x}
        a = 3.5
        for n in range(1, nmax + 1):
            W[off + n] = dn(dn(a * W[off + n - 1]) + pl)    # Gamma(a+1, x) = a Gamma(a, x) + x^a e^{-x}
            pl = dn(pl * x)
            a += 1.0
        return
    # x > 8: Gamma(a, x) = e^{-x} Q(a), Q(1/2) = 1/T, T = y + (1/2)/(y + 1/(y + (3/2)/(y + ...))), y = sqrt x,
    # the tail of the continued fraction lies in [y, inf); Q(a+1) = a Q(a) + x^a
    yl = _sqrt_lo(x)
    yh = _sqrt_hi(x)
    N = _cf_N(yl)
    tl = yl
    th = INF
    for n in range(N, 0, -1):
        a = 0.5 * n
        nl = dn(yl + dn(a / th)) if th < INF else yl
        nh = up(yh + up(a / tl))
        tl = nl
        th = nh
    q = dn(1.0 / th)
    pw = yl
    q = dn(dn(0.5 * q) + pw)
    pw = dn(pw * x)
    q = dn(dn(1.5 * q) + pw)
    pw = dn(pw * x)
    q = dn(dn(2.5 * q) + pw)
    e = exp_neg_lo(x)
    W[off] = dn(e * q)
    a = 3.5
    for n in range(1, nmax + 1):
        pw = dn(pw * x)
        q = dn(dn(a * q) + pw)
        W[off + n] = dn(e * q)
        a += 1.0


@njit(cache=True)
def gamma_inc_hi(x, nmax, W, off):
    """W[off + n] >= Gamma(7/2 + n, x) for n = 0..nmax (nmax <= 7), x >= 0 a double"""
    if x == 0.0:
        for n in range(nmax + 1):
            W[off + n] = GA_HI[n]
        return
    if x <= 8.0:
        t = dn(2.0 / 7.0)
        s = t
        k = 1
        while True:
            t = dn(dn(t * x) / (3.5 + k))
            s = dn(s + t)
            if t <= s * 1e-18 and x < 3.5 + k:
                break
            k += 1
            if k > 200:
                break
        p = dn(dn(dn(x * x) * x) * _sqrt_lo(x))
        g = dn(dn(p * exp_neg_lo(x)) * s)
        W[off] = up(GA_HI[0] - g)
        ph = up(up(up(up(x * x) * x) * _sqrt_hi(x)) * exp_neg_hi(x))
        a = 3.5
        for n in range(1, nmax + 1):
            W[off + n] = up(up(a * W[off + n - 1]) + ph)
            ph = up(ph * x)
            a += 1.0
        return
    yl = _sqrt_lo(x)
    yh = _sqrt_hi(x)
    N = _cf_N(yl)
    tl = yl
    th = INF
    for n in range(N, 0, -1):
        a = 0.5 * n
        nl = dn(yl + dn(a / th)) if th < INF else yl
        nh = up(yh + up(a / tl))
        tl = nl
        th = nh
    q = up(1.0 / tl)
    pw = yh
    q = up(up(0.5 * q) + pw)
    pw = up(pw * x)
    q = up(up(1.5 * q) + pw)
    pw = up(pw * x)
    q = up(up(2.5 * q) + pw)
    e = exp_neg_hi(x)
    W[off] = up(e * q)
    a = 3.5
    for n in range(1, nmax + 1):
        pw = up(pw * x)
        q = up(up(a * q) + pw)
        W[off + n] = up(e * q)
        a += 1.0


# ================================================================================================= size integrals
# bin kinds: 0 = all sizes D in [0, inf) (c = 0); 1 = [D_lo, inf); 2 = [D_lo, D_hi];
# G_n(U) = 2 int_bin D^{6+2n} e^{-D^2 U} dD = U^{-n-7/2} (Gamma(n+7/2, U D_lo^2) - Gamma(n+7/2, U D_hi^2))
@njit(cache=True)
def g_lower(W, U, kind, d2lo_up, d2hi_dn, nmax):
    """W[O_GG + n] <= G_n(U') for all U' <= U (G_n decreases in U), n = 0..nmax"""
    v = dn(1.0 / up(up(up(U * U) * U) * _sqrt_hi(U)))     # U^{-7/2}
    if kind == 0:
        for n in range(nmax + 1):
            W[O_GG + n] = dn(GA_LO[n] * v)
            v = dn(v / U)
        return
    x = up(U * d2lo_up)
    gamma_inc_lo(x, nmax, W, O_G1)
    if kind == 1:
        for n in range(nmax + 1):
            W[O_GG + n] = dn(W[O_G1 + n] * v)
            v = dn(v / U)
        return
    y = dn(U * d2hi_dn)
    if y <= x:
        for n in range(nmax + 1):
            W[O_GG + n] = 0.0
        return
    gamma_inc_hi(y, nmax, W, O_G2)
    for n in range(nmax + 1):
        d = dn(W[O_G1 + n] - W[O_G2 + n])
        W[O_GG + n] = dn(d * v) if d > 0.0 else 0.0
        v = dn(v / U)


@njit(cache=True)
def g_upper(W, U, kind, d2lo_dn, d2hi_up, nmax):
    """W[O_GG + n] >= G_n(U') for all U' >= U, n = 0..nmax"""
    v = up(1.0 / dn(dn(dn(U * U) * U) * _sqrt_lo(U)))
    if kind == 0:
        for n in range(nmax + 1):
            W[O_GG + n] = up(GA_HI[n] * v)
            v = up(v / U)
        return
    x = dn(U * d2lo_dn)
    gamma_inc_hi(x, nmax, W, O_G1)
    if kind == 1:
        for n in range(nmax + 1):
            W[O_GG + n] = up(W[O_G1 + n] * v)
            v = up(v / U)
        return
    y = up(U * d2hi_up)
    gamma_inc_lo(y, nmax, W, O_G2)
    for n in range(nmax + 1):
        d = up(W[O_G1 + n] - W[O_G2 + n])
        W[O_GG + n] = up(d * v) if d > 0.0 else 0.0
        v = up(v / U)


# ================================================================================================= angles
@njit(cache=True)
def atan2_iv(vx, vy):
    """enclosure of the angle in (-pi, pi] of the vector (vx, vy) of exact doubles, not both 0"""
    ax = abs(vx)
    ay = abs(vy)
    if ay <= ax:
        if ay == 0.0:
            tl = 0.0
            th = 0.0
        else:
            tl = atan01_lo(dn(ay / ax))
            th = atan01_hi(min(up(ay / ax), 1.0))
    else:
        if ax == 0.0:
            tl = PIH_LO
            th = PIH_HI
        else:
            al = atan01_lo(dn(ax / ay))
            ah = atan01_hi(min(up(ax / ay), 1.0))
            tl = dn(PIH_LO - ah)
            th = up(PIH_HI - al)
    if vx >= 0.0 and vy >= 0.0:
        return tl, th
    if vx < 0.0 and vy >= 0.0:
        return dn(PI_LO - th), up(PI_HI - tl)
    if vx >= 0.0 and vy < 0.0:
        return -th, -tl
    return dn(tl - PI_HI), up(th - PI_LO)


# ================================================================================================= union of disks
@njit(cache=True)
def _merge(W, m, d):
    """measure of the union of the intervals [W[O_QS+i], W[O_QE+i]], i < m; d < 0 rounded down, d > 0 up"""
    if m == 0:
        return 0.0
    for i in range(1, m):
        a = W[O_QS + i]
        b = W[O_QE + i]
        j = i - 1
        while j >= 0 and W[O_QS + j] > a:
            W[O_QS + j + 1] = W[O_QS + j]
            W[O_QE + j + 1] = W[O_QE + j]
            j -= 1
        W[O_QS + j + 1] = a
        W[O_QE + j + 1] = b
    tot = 0.0
    cs = W[O_QS]
    ce = W[O_QE]
    for i in range(1, m + 1):
        if i < m and W[O_QS + i] <= ce:
            if W[O_QE + i] > ce:
                ce = W[O_QE + i]
            continue
        if d < 0:
            ln = dn(ce - cs)
            tot = ln if tot == 0.0 else dn(tot + ln)
        else:
            ln = up(ce - cs)
            tot = ln if tot == 0.0 else up(tot + ln)
        if i < m:
            cs = W[O_QS + i]
            ce = W[O_QE + i]
    return tot


@njit(cache=True)
def arc_cover(W, n):
    """bounds (lo, hi) of the measure of the union of the arcs [f - p, f + p] (mod 2 pi) of a circle, i < n, with
    centre angle f in [W[O_AL+i], W[O_AH+i]] and half-width p in [W[O_BL+i], W[O_BH+i]]; the lower bound uses the
    inner arcs [f_hi - p_lo, f_lo + p_lo], the upper bound the outer arcs [f_lo - p_hi, f_hi + p_hi]; an arc is
    cut at 0 and 2 pi, with outward (outer) or inward (inner) rounding of the shifts by 2 pi"""
    m = 0
    for i in range(n):
        pl = W[O_BL + i]
        if pl <= 0.0:
            continue
        s = up(W[O_AH + i] - pl)
        e = dn(W[O_AL + i] + pl)
        if not (s < e):
            continue
        a = s if s > 0.0 else 0.0
        b = e if e < TWOPI_LO else TWOPI_LO
        if a < b:
            W[O_QS + m] = a
            W[O_QE + m] = b
            m += 1
        if s < 0.0:
            a = up(s + TWOPI_HI)
            b = dn(e + TWOPI_LO)
            if b > TWOPI_LO:
                b = TWOPI_LO
            if a < 0.0:
                a = 0.0
            if a < b:
                W[O_QS + m] = a
                W[O_QE + m] = b
                m += 1
        if e > TWOPI_HI:
            b = dn(e - TWOPI_HI)
            if b > 0.0:
                W[O_QS + m] = 0.0
                W[O_QE + m] = b
                m += 1
    clo = _merge(W, m, -1)
    m = 0
    for i in range(n):
        ph = W[O_BH + i]
        if ph <= 0.0:
            continue
        s = dn(W[O_AL + i] - ph)
        e = up(W[O_AH + i] + ph)
        if up(e - s) >= TWOPI_LO:
            return clo, TWOPI_HI
        a = s if s > 0.0 else 0.0
        b = e if e < TWOPI_HI else TWOPI_HI
        if a < b:
            W[O_QS + m] = a
            W[O_QE + m] = b
            m += 1
        if s < 0.0:
            a = dn(s + TWOPI_LO)
            if a < 0.0:
                a = 0.0
            b = up(e + TWOPI_HI)
            if b > TWOPI_HI:
                b = TWOPI_HI
            if a < b:
                W[O_QS + m] = a
                W[O_QE + m] = b
                m += 1
        if e > TWOPI_LO:
            W[O_QS + m] = 0.0
            W[O_QE + m] = up(e - TWOPI_LO)
            m += 1
    chi = _merge(W, m, 1)
    if chi > TWOPI_HI:
        chi = TWOPI_HI
    return clo, chi


@njit(cache=True, inline='always')
def _imul(alo, ahi, blo, bhi):
    """product of two intervals of any signs"""
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    return dn(min(min(p1, p2), min(p3, p4))), up(max(max(p1, p2), max(p3, p4)))


@njit(cache=True)
def pair_slot(W, s, ri, rk, p, i):
    """data of the disks B(c_i, ri), B(c_k, rk) of the pair p = PID[i, k] (Lemma lem:power (c)), with the distance
    d in [PG(p,0), PG(p,1)] (> 0) and the unit vector u from c_i to c_k in PG(p, 2..5); written to PS(s, .):
      0-1 half-width of the arc of circle i inside B_k, 2-3 of circle k inside B_i, 4-5 half-length ell of the
      common chord (t_ik = (d^2 + ri^2 - rk^2)/(2d), ell^2 = ri^2 - t_ik^2), 6-9 box of z^- (x lo, x hi, y lo, y hi),
      10-13 box of z^+, 14 = 1 if the chord may be nonempty"""
    g = O_PG + 10 * p
    o = O_PS + 15 * s
    dlo = W[g]
    dhi = W[g + 1]
    ri2l = dn(ri * ri)
    ri2h = up(ri * ri)
    rk2l = dn(rk * rk)
    rk2h = up(rk * rk)
    nl = dn(dn(dn(dlo * dlo) + ri2l) - rk2h)
    nh = up(up(up(dhi * dhi) + ri2h) - rk2l)
    tl = dn(nl / (2.0 * dhi)) if nl >= 0.0 else dn(nl / (2.0 * dlo))
    th = up(nh / (2.0 * dlo)) if nh >= 0.0 else up(nh / (2.0 * dhi))
    W[o] = acos_lo(up(th / ri))
    W[o + 1] = acos_hi(dn(tl / ri))
    tkl = dn(dlo - th)
    tkh = up(dhi - tl)
    W[o + 2] = acos_lo(up(tkh / rk))
    W[o + 3] = acos_hi(dn(tkl / rk))
    if tl >= 0.0:
        t2l = dn(tl * tl)
        t2h = up(th * th)
    elif th <= 0.0:
        t2l = dn(th * th)
        t2h = up(tl * tl)
    else:
        t2l = 0.0
        t2h = up(max(tl * tl, th * th))
    e2h = up(ri2h - t2l)
    if e2h <= 0.0:
        W[o + 4] = 0.0
        W[o + 5] = 0.0
        W[o + 14] = 0.0
        return
    e2l = dn(ri2l - t2h)
    elh = up(math.sqrt(e2h))
    ell = dn(math.sqrt(e2l)) if e2l > 0.0 else 0.0
    if ell < 0.0:
        ell = 0.0
    W[o + 4] = ell
    W[o + 5] = elh
    uxl = W[g + 2]
    uxh = W[g + 3]
    uyl = W[g + 4]
    uyh = W[g + 5]
    txl, txh = _imul(tl, th, uxl, uxh)
    tyl, tyh = _imul(tl, th, uyl, uyh)
    lyl, lyh = _imul(ell, elh, uyl, uyh)
    lxl, lxh = _imul(ell, elh, uxl, uxh)
    cix = W[O_CX + i]
    ciy = W[O_CY + i]
    # z^- = c_i + t u + ell (uy, -ux),  z^+ = c_i + t u - ell (uy, -ux)
    W[o + 6] = dn(dn(cix + txl) + lyl)
    W[o + 7] = up(up(cix + txh) + lyh)
    W[o + 8] = dn(dn(ciy + tyl) - lxh)
    W[o + 9] = up(up(ciy + tyh) - lxl)
    W[o + 10] = dn(dn(cix + txl) - lyh)
    W[o + 11] = up(up(cix + txh) - lyl)
    W[o + 12] = dn(dn(ciy + tyl) + lxl)
    W[o + 13] = up(up(ciy + tyh) + lxh)
    W[o + 14] = 1.0


@njit(cache=True, inline='always')
def _sq_iv(l, h):
    if l >= 0.0:
        return dn(l * l), up(h * h)
    if h <= 0.0:
        return dn(h * h), up(l * l)
    return 0.0, up(max(l * l, h * h))


@njit(cache=True, inline='always')
def fbox(zxl, zxh, zyl, zyh, cx, cy, r2l, r2h):
    """bounds of f(z) = |z - c|^2 - r^2 over the box z in [zxl, zxh] x [zyl, zyh]"""
    sxl, sxh = _sq_iv(dn(zxl - cx), up(zxh - cx))
    syl, syh = _sq_iv(dn(zyl - cy), up(zyh - cy))
    return dn(dn(sxl + syl) - r2h), up(up(sxh + syh) - r2l)


# pair index of the disks (i, k), i < k, of the sites 0 = o, 1 = a1, 2 = a2, 3 = a3 = (1, 0)
PID = np.array([[-1, 0, 1, 2], [0, -1, 3, 4], [1, 3, -1, 5], [2, 4, 5, -1]], dtype=np.int64)


@njit(cache=True)
def get_slot(W, IW, i, k, ei, ek, st_ev, st_lv):
    """slot of the pair data of the disks i < k with radius choices ei, ek (0 lower, 1 upper), computed if stale;
    slots of upper disks only are valid for the whole level (stamp st_lv), the others for one event (st_ev)"""
    p = PID[i, k]
    s = p * 4 + ek if p <= 2 else p * 4 + 2 * ei + ek
    need = st_lv if (ei == 1 or i == 0) and ek == 1 else st_ev
    if IW[I_PST + s] != need:
        pair_slot(W, s, W[O_RAD + 2 * i + ei], W[O_RAD + 2 * k + ek], p, i)
        IW[I_PST + s] = need
    return s


@njit(cache=True)
def union_area(W, IW, Smask, e, st_ev, st_lv, same12):
    """bounds (lo, hi) of |B(o,1) u U_{j in S} B(a_j, r_j^{e_j})|: Lemma lem:power, sum_i r_i^2 m_i / 2 +
    sum_{i<k} d_ik L_ik / 2, with Lemma lem:power (b) for the degenerate cases; Smask bit j-1 = disk j present,
    e bit j-1 = radius choice of disk j; disks of radius 0 are absent; of two concentric disks (same12) the smaller
    one is dropped"""
    n = 1
    IW[I_IDX] = 0
    IW[I_ECH] = 1
    for j in range(1, 4):
        if (Smask >> (j - 1)) & 1:
            ej = (e >> (j - 1)) & 1
            if W[O_RAD + 2 * j + ej] > 0.0:
                IW[I_IDX + n] = j
                IW[I_ECH + n] = ej
                n += 1
    if same12:
        p1 = -1
        p2 = -1
        for q in range(n):
            if IW[I_IDX + q] == 1:
                p1 = q
            elif IW[I_IDX + q] == 2:
                p2 = q
        if p1 >= 0 and p2 >= 0:
            r1 = W[O_RAD + 2 + IW[I_ECH + p1]]
            r2 = W[O_RAD + 4 + IW[I_ECH + p2]]
            drop = p2 if r1 >= r2 else p1
            for q in range(drop, n - 1):
                IW[I_IDX + q] = IW[I_IDX + q + 1]
                IW[I_ECH + q] = IW[I_ECH + q + 1]
            n -= 1
    if n == 1:
        return PI_LO, PI_HI
    alo = 0.0
    ahi = 0.0
    for q in range(n):
        i = IW[I_IDX + q]
        ei = IW[I_ECH + q]
        na = 0
        for q2 in range(n):
            if q2 == q:
                continue
            k = IW[I_IDX + q2]
            ek = IW[I_ECH + q2]
            if i < k:
                s = get_slot(W, IW, i, k, ei, ek, st_ev, st_lv)
                g = O_PG + 10 * PID[i, k]
                W[O_AL + na] = W[g + 6]
                W[O_AH + na] = W[g + 7]
                W[O_BL + na] = W[O_PS + 15 * s]
                W[O_BH + na] = W[O_PS + 15 * s + 1]
            else:
                s = get_slot(W, IW, k, i, ek, ei, st_ev, st_lv)
                g = O_PG + 10 * PID[k, i]
                W[O_AL + na] = W[g + 8]
                W[O_AH + na] = W[g + 9]
                W[O_BL + na] = W[O_PS + 15 * s + 2]
                W[O_BH + na] = W[O_PS + 15 * s + 3]
            na += 1
        clo, chi = arc_cover(W, na)
        mlo = dn(TWOPI_LO - chi)
        if mlo < 0.0:
            mlo = 0.0
        mhi = up(TWOPI_HI - clo)
        r = W[O_RAD + 2 * i + ei]
        if r == 1.0:
            v = 0.5 * mlo
            w = 0.5 * mhi
        else:
            v = dn(dn(r * r) * mlo) * 0.5
            w = up(up(r * r) * mhi) * 0.5
        alo = v if alo == 0.0 else dn(alo + v)
        ahi = w if ahi == 0.0 else up(ahi + w)
    for q in range(n):
        i = IW[I_IDX + q]
        ei = IW[I_ECH + q]
        for q2 in range(q + 1, n):
            k = IW[I_IDX + q2]
            ek = IW[I_ECH + q2]
            s = get_slot(W, IW, i, k, ei, ek, st_ev, st_lv)
            o = O_PS + 15 * s
            if W[o + 14] == 0.0:
                continue
            g = O_PG + 10 * PID[i, k]
            ulo_l = 0.0
            uhi_l = 1.0
            ulo_h = 0.0
            uhi_h = 1.0
            empty_l = False
            empty_h = False
            for q3 in range(n):
                if q3 == q or q3 == q2:
                    continue
                m = IW[I_IDX + q3]
                rm = W[O_RAD + 2 * m + IW[I_ECH + q3]]
                if rm == 1.0:
                    r2l = 1.0
                    r2h = 1.0
                else:
                    r2l = dn(rm * rm)
                    r2h = up(rm * rm)
                cmx = W[O_CX + m]
                cmy = W[O_CY + m]
                fml, fmh = fbox(W[o + 6], W[o + 7], W[o + 8], W[o + 9], cmx, cmy, r2l, r2h)
                fpl, fph = fbox(W[o + 10], W[o + 11], W[o + 12], W[o + 13], cmx, cmy, r2l, r2h)
                # upper bound: the closed condition (1-u) f(z^-) + u f(z^+) >= 0 with upper bounds of f
                if not empty_h:
                    if fmh >= 0.0 and fph >= 0.0:
                        pass
                    elif fmh < 0.0 and fph < 0.0:
                        empty_h = True
                    elif fmh >= 0.0:
                        u = up(fmh / dn(fmh - fph))
                        if u < uhi_h:
                            uhi_h = u
                    else:
                        u = dn(-fmh / up(fph - fmh))
                        if u > ulo_h:
                            ulo_h = u
                # lower bound: the strict condition with lower bounds of f
                if not empty_l:
                    if fml > 0.0 and fpl > 0.0:
                        pass
                    elif fml <= 0.0 and fpl <= 0.0:
                        empty_l = True
                    elif fml > 0.0:
                        u = dn(fml / up(fml - fpl))
                        if u < uhi_l:
                            uhi_l = u
                    else:
                        u = up(-fml / dn(fpl - fml))
                        if u > ulo_l:
                            ulo_l = u
            if not empty_h and uhi_h > ulo_h:
                fh = up(uhi_h - ulo_h) if ulo_h > 0.0 else uhi_h
                if fh > 1.0:
                    fh = 1.0
                w = up(up(W[g + 1] * W[o + 5]) * fh)
                ahi = w if ahi == 0.0 else up(ahi + w)
            if not empty_l and uhi_l > ulo_l and W[o + 4] > 0.0:
                fl = dn(uhi_l - ulo_l) if ulo_l > 0.0 else uhi_l
                if fl > 0.0:
                    v = dn(dn(W[g] * W[o + 4]) * fl)
                    alo = v if alo == 0.0 else dn(alo + v)
    return alo, ahi


@njit(cache=True)
def get_union(W, IW, Smask, e, st_ev, st_lv, same12):
    """memoised union_area in slot Smask*8 + (e & Smask); unions of upper disks only are kept for the level"""
    em = e & Smask
    s = Smask * 8 + em
    need = st_lv if em == Smask else st_ev
    if IW[I_UST + s] != need:
        lo, hi = union_area(W, IW, Smask, em, st_ev, st_lv, same12)
        W[O_UL + s] = lo
        W[O_UH + s] = hi
        IW[I_UST + s] = need
    return s


# ================================================================================================= cell value
@njit(cache=True, inline='always')
def _mul(a, b, d):
    """a * b rounded down (d < 0) or up (d > 0); exact when a factor is 1"""
    if a == 1.0:
        return b
    if b == 1.0:
        return a
    return dn(a * b) if d < 0 else up(a * b)


@njit(cache=True, inline='always')
def _add(a, b, d):
    if a == 0.0:
        return b
    if b == 0.0:
        return a
    return dn(a + b) if d < 0 else up(a + b)


@njit(cache=True, inline='always')
def _pw(a, a2h, i):
    """a^i / i! for i = 0, 1, 2, with a2h the rounded a^2/2"""
    if i == 0:
        return 1.0
    if i == 1:
        return a
    return a2h


@njit(cache=True, inline='always')
def _half_sq(a, d):
    return (dn(a * a) if d < 0 else up(a * a)) * 0.5


@njit(cache=True)
def msum(W, k1, k2, k3, d):
    """W[O_CC + n] = sum over the families m in M(k) with |m| = n of prod_T A_T^{m_T} / m_T!, rounded down (d < 0)
    or up (d > 0); M(k) = families m_T >= 0 (T a nonempty subset of {1,2,3}) with sum_{T contains j} m_T <= k_j
    (Lemma lem:threedisks); A_T = W[O_A + t] >= 0 in the order a1, a2, a3, a12, a13, a23, a123; k_j <= 2.
    Returns the largest n with W[O_CC + n] possibly > 0."""
    for n in range(7):
        W[O_CC + n] = 0.0
    a1 = W[O_A]
    a2 = W[O_A + 1]
    a3 = W[O_A + 2]
    a12 = W[O_A + 3]
    a13 = W[O_A + 4]
    a23 = W[O_A + 5]
    a123 = W[O_A + 6]
    h1 = _half_sq(a1, d)
    h2 = _half_sq(a2, d)
    h3 = _half_sq(a3, d)
    h12 = _half_sq(a12, d)
    h13 = _half_sq(a13, d)
    h23 = _half_sq(a23, d)
    h123 = _half_sq(a123, d)
    top = 0
    m123max = min(k1, min(k2, k3)) if a123 > 0.0 else 0
    for m123 in range(m123max + 1):
        c0 = _pw(a123, h123, m123)
        r1 = k1 - m123
        r2 = k2 - m123
        r3 = k3 - m123
        m12max = min(r1, r2) if a12 > 0.0 else 0
        for m12 in range(m12max + 1):
            c1 = _mul(c0, _pw(a12, h12, m12), d)
            m13max = min(r1 - m12, r3) if a13 > 0.0 else 0
            for m13 in range(m13max + 1):
                c2 = _mul(c1, _pw(a13, h13, m13), d)
                m23max = min(r2 - m12, r3 - m13) if a23 > 0.0 else 0
                for m23 in range(m23max + 1):
                    coef = _mul(c2, _pw(a23, h23, m23), d)
                    if coef == 0.0:
                        continue
                    K1 = r1 - m12 - m13 if a1 > 0.0 else 0
                    K2 = r2 - m12 - m23 if a2 > 0.0 else 0
                    K3 = r3 - m13 - m23 if a3 > 0.0 else 0
                    base = m123 + m12 + m13 + m23
                    for i1 in range(K1 + 1):
                        f1 = _mul(coef, _pw(a1, h1, i1), d)
                        for i2 in range(K2 + 1):
                            f2 = _mul(f1, _pw(a2, h2, i2), d)
                            for i3 in range(K3 + 1):
                                f3 = _mul(f2, _pw(a3, h3, i3), d)
                                nn = base + i1 + i2 + i3
                                W[O_CC + nn] = _add(W[O_CC + nn], f3, d)
                                if nn > top:
                                    top = nn
    return top


# the pairs (i, k) of the disks 1..3 (0-based) with the third index m and the index t of alpha_{ik} in A
TRIP = np.array([[0, 1, 2, 3], [0, 2, 1, 4], [1, 2, 0, 5]], dtype=np.int64)


@njit(cache=True)
def cell_psi(W, IW, st_ev, st_lv, same12, kind, d2lo_up, d2lo_dn, d2hi_up, d2hi_dn):
    """lower bound of Psi (before the positive part) for a usable cell: radii W[O_RAD + 2j + e] (e = 0 lower,
    0 = no lower disk; e = 1 upper), count limits IW[I_KL + j], IW[I_KU + j], bin of the given kind"""
    psi = 0.0
    for eps in range(8):
        ok = True
        par = 0
        for j in range(3):
            if (eps >> j) & 1:
                kj = IW[I_KU + j]
                par += 1
            else:
                kj = IW[I_KL + j]
            IW[I_KK + j] = kj
            if kj < 0:
                ok = False
        if not ok:
            continue
        even = (par & 1) == 0
        # J: the disks that can hold points (count limit >= 1 and a disk present); alpha_T = 0 or m_T = 0 else
        Jm = 0
        for j in range(3):
            if IW[I_KK + j] >= 1 and W[O_RAD + 2 * (j + 1) + ((eps >> j) & 1)] > 0.0:
                Jm |= 1 << j
            else:
                IW[I_KK + j] = 0
        s7 = get_union(W, IW, 7, eps, st_ev, st_lv, same12)
        for t in range(7):
            W[O_A + t] = 0.0
        if Jm != 0:
            for j in range(3):
                if (Jm >> j) & 1:
                    so = get_union(W, IW, 7 ^ (1 << j), eps, st_ev, st_lv, same12)
                    if even:
                        v = dn(W[O_UL + s7] - W[O_UH + so])
                    else:
                        v = up(W[O_UH + s7] - W[O_UL + so])
                    W[O_A + j] = v if v > 0.0 else 0.0
            # alpha_ik = u(i,m) + u(k,m) - u(123) - u(m), m the third index
            for q in range(3):
                i = TRIP[q, 0]
                k = TRIP[q, 1]
                m = TRIP[q, 2]
                if ((Jm >> i) & 1) and ((Jm >> k) & 1):
                    sim = get_union(W, IW, (1 << i) | (1 << m), eps, st_ev, st_lv, same12)
                    skm = get_union(W, IW, (1 << k) | (1 << m), eps, st_ev, st_lv, same12)
                    sm = get_union(W, IW, 1 << m, eps, st_ev, st_lv, same12)
                    if even:
                        v = dn(dn(W[O_UL + sim] + W[O_UL + skm]) - up(W[O_UH + s7] + W[O_UH + sm]))
                    else:
                        v = up(up(W[O_UH + sim] + W[O_UH + skm]) - dn(W[O_UL + s7] + W[O_UL + sm]))
                    W[O_A + TRIP[q, 3]] = v if v > 0.0 else 0.0
            if Jm == 7:
                # alpha_123 = u(1) + u(2) + u(3) - u(12) - u(13) - u(23) + u(123) - pi
                s1 = get_union(W, IW, 1, eps, st_ev, st_lv, same12)
                s2 = get_union(W, IW, 2, eps, st_ev, st_lv, same12)
                s4 = get_union(W, IW, 4, eps, st_ev, st_lv, same12)
                s3 = get_union(W, IW, 3, eps, st_ev, st_lv, same12)
                s5 = get_union(W, IW, 5, eps, st_ev, st_lv, same12)
                s6 = get_union(W, IW, 6, eps, st_ev, st_lv, same12)
                if even:
                    pos = dn(dn(dn(W[O_UL + s1] + W[O_UL + s2]) + W[O_UL + s4]) + W[O_UL + s7])
                    neg = up(up(up(W[O_UH + s3] + W[O_UH + s5]) + W[O_UH + s6]) + PI_HI)
                    v = dn(pos - neg)
                else:
                    pos = up(up(up(W[O_UH + s1] + W[O_UH + s2]) + W[O_UH + s4]) + W[O_UH + s7])
                    neg = dn(dn(dn(W[O_UL + s3] + W[O_UL + s5]) + W[O_UL + s6]) + PI_LO)
                    v = up(pos - neg)
                W[O_A + 6] = v if v > 0.0 else 0.0
        k1 = IW[I_KK]
        k2 = IW[I_KK + 1]
        k3 = IW[I_KK + 2]
        if even:
            top = msum(W, k1, k2, k3, -1)
            g_lower(W, W[O_UH + s7], kind, d2lo_up, d2hi_dn, top)
            x = 0.0
            for n in range(top + 1):
                c = W[O_CC + n]
                gn = W[O_GG + n]
                if c > 0.0 and gn > 0.0:
                    x = _add(x, _mul(c, gn, -1), -1)
            psi = _add(psi, x, -1)
        else:
            top = msum(W, k1, k2, k3, 1)
            g_upper(W, W[O_UL + s7], kind, d2lo_dn, d2hi_up, top)
            x = 0.0
            for n in range(top + 1):
                c = W[O_CC + n]
                gn = W[O_GG + n]
                if c > 0.0 and gn > 0.0:
                    x = _add(x, _mul(c, gn, 1), 1)
            if x > 0.0:
                psi = dn(psi - x)
    return psi


# ================================================================================================= sums
@njit(cache=True, inline='always')
def two_sum(a, b):
    s = a + b
    bb = s - a
    e = (a - (s - bb)) + (b - bb)
    return s, e


@njit(cache=True)
def _sum_up(a, b, c, d, e):
    """a double >= a + b + c + d + e (exact sum of the five doubles): error-free additions, the errors added with
    upward rounding"""
    s, err = two_sum(a, b)
    s, er = two_sum(s, c)
    err = er if err == 0.0 else up(err + er)
    s, er = two_sum(s, d)
    err = er if err == 0.0 else up(err + er)
    s, er = two_sum(s, e)
    err = er if err == 0.0 else up(err + er)
    if err > 0.0:
        return up(s + err)
    return s


@njit(cache=True)
def _sum_dn(a, b, c, d, e):
    """a double <= a + b + c + d + e (exact sum of the five doubles)"""
    s, err = two_sum(a, b)
    s, er = two_sum(s, c)
    err = er if err == 0.0 else dn(err + er)
    s, er = two_sum(s, d)
    err = er if err == 0.0 else dn(err + er)
    s, er = two_sum(s, e)
    err = er if err == 0.0 else dn(err + er)
    if err < 0.0:
        return dn(s + err)
    return s


NSQ = 40


@njit(cache=True)
def pair_value(SQ, r1, r2, same, kap, q3, delta, ETA, DETA, NL, BT, BD, NB, kind0, W, IW, cnt):
    """sum over the levels l and bins b of (eta_l - eta_{l-1}) Psi for the square rows r1 (first square) and r2
    (second square or its mirror), rounded down; same: the two squares are equal (concentric disks 1 and 2).
    cnt[0] += cell events (usable cells), cnt[1] += cells with Psi > 0, cnt[2] += failures."""
    a1x = SQ[r1, 0]
    a1y = SQ[r1, 1]
    a2x = SQ[r2, 0]
    a2y = SQ[r2, 1]
    W[O_CX] = 0.0
    W[O_CY] = 0.0
    W[O_CX + 1] = a1x
    W[O_CY + 1] = a1y
    W[O_CX + 2] = a2x
    W[O_CY + 2] = a2y
    W[O_CX + 3] = 1.0
    W[O_CY + 3] = 0.0
    W[O_RAD] = 1.0
    W[O_RAD + 1] = 1.0
    # static pair data: pairs (0,1), (0,2) from the rows (|a|, a/|a|, angles of a and -a), pairs (1,3), (2,3)
    # (|a - a3|, (a3 - a)/|a3 - a|, angles of a3 - a and a - a3), pair (0,3) exact, pair (1,2) below
    for c in range(2):
        r = r1 if c == 0 else r2
        g = O_PG + 10 * c
        W[g] = SQ[r, 2]
        W[g + 1] = SQ[r, 3]
        W[g + 2] = SQ[r, 12]
        W[g + 3] = SQ[r, 13]
        W[g + 4] = SQ[r, 14]
        W[g + 5] = SQ[r, 15]
        W[g + 6] = SQ[r, 20]
        W[g + 7] = SQ[r, 21]
        W[g + 8] = SQ[r, 22]
        W[g + 9] = SQ[r, 23]
        g = O_PG + 10 * (4 + c)
        W[g] = SQ[r, 6]
        W[g + 1] = SQ[r, 7]
        W[g + 2] = SQ[r, 16]
        W[g + 3] = SQ[r, 17]
        W[g + 4] = SQ[r, 18]
        W[g + 5] = SQ[r, 19]
        W[g + 6] = SQ[r, 24]
        W[g + 7] = SQ[r, 25]
        W[g + 8] = SQ[r, 26]
        W[g + 9] = SQ[r, 27]
    g = O_PG + 20
    W[g] = 1.0
    W[g + 1] = 1.0
    W[g + 2] = 1.0
    W[g + 3] = 1.0
    W[g + 4] = 0.0
    W[g + 5] = 0.0
    W[g + 6] = 0.0
    W[g + 7] = 0.0
    W[g + 8] = PI_LO
    W[g + 9] = PI_HI
    vx = a2x - a1x                                       # exact (grid coordinates)
    vy = a2y - a1y
    if same:
        d12l = 0.0
        d12h = 0.0
    else:
        d2 = vx * vx + vy * vy                           # exact for the grids (k <= 24)
        d12l = _sqrt_lo(d2)
        d12h = _sqrt_hi(d2)
        g = O_PG + 30
        W[g] = d12l
        W[g + 1] = d12h
        W[g + 2] = dn(vx / d12h) if vx >= 0.0 else dn(vx / d12l)
        W[g + 3] = up(vx / d12l) if vx >= 0.0 else up(vx / d12h)
        W[g + 4] = dn(vy / d12h) if vy >= 0.0 else dn(vy / d12l)
        W[g + 5] = up(vy / d12l) if vy >= 0.0 else up(vy / d12h)
        f0, f1 = atan2_iv(vx, vy)
        W[g + 6] = f0
        W[g + 7] = f1
        f0, f1 = atan2_iv(-vx, -vy)
        W[g + 8] = f0
        W[g + 9] = f1
    two_d = 2.0 * delta
    l12l = dn(d12l - two_d)
    if l12l < 0.0:
        l12l = 0.0
    l12h = up(d12h + two_d) if d12h > 0.0 else two_d
    # lower bounds b_ij of lambda_ij - rho_i (item (ii) of Proposition prop:Mcells, Lemma lem:gradbeta)
    rho1h = SQ[r1, 5]
    rho2h = SQ[r2, 5]
    b21 = dn(l12l - rho2h)
    b12 = dn(l12l - rho1h)
    if (not same) and d12l > two_d:
        g = O_PG + 30
        for c in range(2):
            # c = 0: i = 2, j = 1 (e_21 = u12, e_2 = a2/|a2|); c = 1: i = 1, j = 2 (e_12 = -u12, e_1 = a1/|a1|)
            r = r2 if c == 0 else r1
            if SQ[r, 2] > delta:
                if c == 0:
                    exl = W[g + 2]
                    exh = W[g + 3]
                    eyl = W[g + 4]
                    eyh = W[g + 5]
                else:
                    exl = -W[g + 3]
                    exh = -W[g + 2]
                    eyl = -W[g + 5]
                    eyh = -W[g + 4]
                dxl = dn(exl - SQ[r, 13])
                dxh = up(exh - SQ[r, 12])
                dyl = dn(eyl - SQ[r, 15])
                dyh = up(eyh - SQ[r, 14])
                mx = max(-dxl, dxh)
                my = max(-dyl, dyh)
                nrm = up(math.sqrt(up(up(mx * mx) + up(my * my))))
                gg = up(nrm + up(SQ2_HI * up(up(two_d / d12l) + up(delta / SQ[r, 2]))))
                if gg > 2.0:
                    gg = 2.0
                bound = dn(dn(dn(d12l - SQ[r, 3]) - delta) - up(delta * gg))
                if c == 0:
                    if bound > b21:
                        b21 = bound
                else:
                    if bound > b12:
                        b12 = bound
    beta1 = min(b21, SQ[r1, 10])
    beta2 = min(b12, SQ[r2, 10])
    beta3 = min(SQ[r1, 11], SQ[r2, 11])
    pb1 = dn(beta1 / kap)
    pb2 = dn(beta2 / kap)
    pb3 = dn(beta3 / kap)
    q1 = SQ[r1, 28]
    q2 = SQ[r2, 28]
    tl1a = SQ[r1, 4]
    tl1c = SQ[r1, 8]
    tl2a = SQ[r2, 4]
    tl2c = SQ[r2, 8]
    tu1c = SQ[r1, 9]
    tu2c = SQ[r2, 9]
    for s in range(24):
        IW[I_PST + s] = -1
    for s in range(64):
        IW[I_UST + s] = -1
    stamp = IW[I_STAMP]
    total = 0.0
    for l in range(1, NL + 1):
        eta2 = 2.0 * ETA[l]
        # upper radii (item (iii)): rbar_j = 1 + beta_j/kappa - 2 eta - delta_j, rounded down
        ru1 = _sum_dn(1.0, pb1, -eta2, -delta, 0.0)
        ru2 = _sum_dn(1.0, pb2, -eta2, -delta, 0.0)
        ru3 = _sum_dn(1.0, pb3, -eta2, 0.0, 0.0)
        if ru1 <= 0.0 or ru2 <= 0.0 or ru3 <= 0.0:
            break
        # kbar_j (item (iv)): 2 minus the number of the upper distance bounds <= rbar_j
        IW[I_KU] = 2 - (rho1h <= ru1) - (l12h <= ru1) - (tu1c <= ru1)
        IW[I_KU + 1] = 2 - (rho2h <= ru2) - (l12h <= ru2) - (tu2c <= ru2)
        IW[I_KU + 2] = 2 - (1.0 <= ru3) - (tu1c <= ru3) - (tu2c <= ru3)
        W[O_RAD + 3] = ru1
        W[O_RAD + 5] = ru2
        W[O_RAD + 7] = ru3
        stamp += 1
        st_lv = stamp
        acc = 0.0
        stop_levels = False
        for b in range(1, NB + 1):
            tb = BT[b]
            # lower radii (item (iii)): s_j = 2 eta + rho_hi_j/kappa - 1 + tbar_b, r_j = s_j + delta_j if s_j > 0
            s1 = _sum_up(eta2, q1, -1.0, tb, 0.0)
            s2 = _sum_up(eta2, q2, -1.0, tb, 0.0)
            s3 = _sum_up(eta2, q3, -1.0, tb, 0.0)
            rl1 = _sum_up(eta2, q1, -1.0, tb, delta) if s1 > 0.0 else 0.0
            rl2 = _sum_up(eta2, q2, -1.0, tb, delta) if s2 > 0.0 else 0.0
            rl3 = s3 if s3 > 0.0 else 0.0
            # k_j (item (iv)): 2 minus the number of the lower distance bounds <= r_j; 2 without a lower disk
            k1 = (2 - (tl1a <= rl1) - (l12l <= rl1) - (tl1c <= rl1)) if rl1 > 0.0 else 2
            k2 = (2 - (tl2a <= rl2) - (l12l <= rl2) - (tl2c <= rl2)) if rl2 > 0.0 else 2
            k3 = (2 - (1.0 <= rl3) - (tl1c <= rl3) - (tl2c <= rl3)) if rl3 > 0.0 else 2
            IW[I_KL] = k1
            IW[I_KL + 1] = k2
            IW[I_KL + 2] = k3
            # item (v): usable
            usable = (ru1 >= rl1 and ru2 >= rl2 and ru3 >= rl3 and k1 >= 0 and k2 >= 0 and k3 >= 0
                      and IW[I_KU] <= k1 and IW[I_KU + 1] <= k2 and IW[I_KU + 2] <= k3)
            if not usable:
                if b == 1:
                    stop_levels = True
                break
            if b == NB and kind0 == 2:
                cnt[2] += 1                              # bins exhausted while usable: must not happen
            W[O_RAD + 2] = rl1
            W[O_RAD + 4] = rl2
            W[O_RAD + 6] = rl3
            stamp += 1
            cnt[0] += 1
            kind = kind0
            if kind0 == 2 and b == 1:
                kind = 1
            if IW[I_FORCE] > 0:
                kind = IW[I_FORCE] - 1
            v = cell_psi(W, IW, stamp, st_lv, same, kind, BD[b, 0], BD[b, 1], BD[b, 2], BD[b, 3])
            if v > 0.0:
                cnt[1] += 1
                acc = v if acc == 0.0 else dn(acc + v)
        if acc > 0.0:
            v = _mul(DETA[l], acc, -1)
            total = v if total == 0.0 else dn(total + v)
        if stop_levels:
            break
    IW[I_STAMP] = stamp
    return total


@njit(cache=True)
def cell_at(SQ, r1, r2, same, kap, q3, delta, eta, tb, kind, d2lo_up, d2lo_dn, d2hi_up, d2hi_dn, info):
    """test interface: the single cell of the rows r1, r2 at the level edge eta, shift tb of the lower radii and
    the bin given by kind and the squared bin ends; returns the lower bound of Psi (0 if not usable) and writes
    info[0:3] lower radii, info[3:6] upper radii, info[6:9] k_j, info[9:12] kbar_j, info[12] = 1 if usable"""
    ETA = np.array([0.0, eta])
    DETA = np.array([0.0, 1.0])
    BT = np.array([0.0, tb])
    BD = np.zeros((2, 4))
    BD[1, 0] = d2lo_up
    BD[1, 1] = d2lo_dn
    BD[1, 2] = d2hi_up
    BD[1, 3] = d2hi_dn
    W = np.zeros(NW)
    IW = np.zeros(NIW, dtype=np.int64)
    cnt = np.zeros(NCNT, dtype=np.int64)
    IW[I_FORCE] = kind + 1
    v = pair_value(SQ, r1, r2, same, kap, q3, delta, ETA, DETA, 1, BT, BD, 1, 0, W, IW, cnt)
    for j in range(3):
        info[j] = W[O_RAD + 2 * (j + 1)]
        info[3 + j] = W[O_RAD + 2 * (j + 1) + 1]
        info[6 + j] = IW[I_KL + j]
        info[9 + j] = IW[I_KU + j]
    info[12] = cnt[0]
    return v


@njit(cache=True)
def _pair_geom_generic(W, p, xi, yi, xk, yk):
    """test interface: static pair data PG(p) for arbitrary double centres (interval arithmetic throughout)"""
    g = O_PG + 10 * p
    dxl = dn(xk - xi)
    dxh = up(xk - xi)
    dyl = dn(yk - yi)
    dyh = up(yk - yi)
    sxl, sxh = _sq_iv(dxl, dxh)
    syl, syh = _sq_iv(dyl, dyh)
    dl = dn(math.sqrt(dn(sxl + syl)))
    dh = up(math.sqrt(up(sxh + syh)))
    W[g] = dl
    W[g + 1] = dh
    W[g + 2] = dn(dxl / dh) if dxl >= 0.0 else dn(dxl / dl)
    W[g + 3] = up(dxh / dl) if dxh >= 0.0 else up(dxh / dh)
    W[g + 4] = dn(dyl / dh) if dyl >= 0.0 else dn(dyl / dl)
    W[g + 5] = up(dyh / dl) if dyh >= 0.0 else up(dyh / dh)
    vx, ex = two_sum(xk, -xi)
    vy, ey = two_sum(yk, -yi)
    if ex == 0.0 and ey == 0.0:
        # the differences are exact
        f0, f1 = atan2_iv(vx, vy)
        f2, f3 = atan2_iv(-vx, -vy)
        W[g + 6] = f0
        W[g + 7] = f1
        W[g + 8] = f2
        W[g + 9] = f3
    else:
        W[g + 6] = -PI_HI
        W[g + 7] = PI_HI
        W[g + 8] = -PI_HI
        W[g + 9] = PI_HI


@njit(cache=True)
def union_test(cx, cy, r, mask):
    """test interface: bounds (lo, hi) of |B(o,1) u U_{j in mask} B((cx[j], cy[j]), r[j])|, j = 1..3 (index 0 of
    the arrays unused); the centres must differ from each other and from o, except that sites 1 and 2 may coincide
    (concentric disks)"""
    W = np.zeros(NW)
    IW = np.zeros(NIW, dtype=np.int64)
    W[O_RAD] = 1.0
    W[O_RAD + 1] = 1.0
    for j in range(1, 4):
        W[O_CX + j] = cx[j]
        W[O_CY + j] = cy[j]
        W[O_RAD + 2 * j] = r[j]
        W[O_RAD + 2 * j + 1] = r[j]
    same12 = cx[1] == cx[2] and cy[1] == cy[2]
    for i in range(4):
        for k in range(i + 1, 4):
            if i == 1 and k == 2 and same12:
                continue
            _pair_geom_generic(W, PID[i, k], W[O_CX + i], W[O_CY + i], W[O_CX + k], W[O_CY + k])
    for q in range(24):
        IW[I_PST + q] = -1
    return union_area(W, IW, mask, 0, 1, 2, same12)


@njit(cache=True)
def g_test(U, kind, d2lo_up, d2lo_dn, d2hi_up, d2hi_dn, nmax, out):
    """test interface: out[0:8] lower and out[8:16] upper bounds of G_n(U), n = 0..nmax"""
    W = np.zeros(NW)
    g_lower(W, U, kind, d2lo_up, d2hi_dn, nmax)
    for n in range(nmax + 1):
        out[n] = W[O_GG + n]
    g_upper(W, U, kind, d2lo_dn, d2hi_up, nmax)
    for n in range(nmax + 1):
        out[8 + n] = W[O_GG + n]


@njit(cache=True)
def gamma_test(x, nmax, out):
    """test interface: out[0:8] lower and out[8:16] upper bounds of Gamma(7/2 + n, x)"""
    W = np.zeros(NW)
    gamma_inc_lo(x, nmax, W, O_G1)
    gamma_inc_hi(x, nmax, W, O_G2)
    for n in range(nmax + 1):
        out[n] = W[O_G1 + n]
        out[8 + n] = W[O_G2 + n]


@njit(cache=True)
def msum_test(k1, k2, k3, A, d, out):
    """test interface: out[0:7] = c_n of msum for the areas A (7 values), direction d; returns top"""
    W = np.zeros(NW)
    for t in range(7):
        W[O_A + t] = A[t]
    top = msum(W, k1, k2, k3, d)
    for n in range(7):
        out[n] = W[O_CC + n]
    return top


@njit(cache=True)
def run_item(SQ, WGT, ia, jb0, jb1, kap, q3, delta, ETA, DETA, NL, BT, BD, NB, kind0, W, IW, cnt):
    """sum over the second-square entries jb0 <= jb < jb1 of the first square ia: entry jb is the square
    ib = ia + jb // 2, upper (jb even) or mirrored (jb odd); returns (hi, lo) with hi + lo <= the exact sum of the
    rounded-down terms factor w(A1) w(A2) pair_value (factor 4 for ib > ia, 2 for ib = ia)"""
    hi = 0.0
    lo = 0.0
    r1 = 2 * ia
    for jb in range(jb0, jb1):
        ib = ia + jb // 2
        mir = jb & 1
        r2 = 2 * ib + mir
        same = (ib == ia) and (mir == 0)
        cnt[3] += 1
        pv = pair_value(SQ, r1, r2, same, kap, q3, delta, ETA, DETA, NL, BT, BD, NB, kind0, W, IW, cnt)
        if pv <= 0.0:
            continue
        fw = (4.0 if ib > ia else 2.0) * WGT[ia] * WGT[ib]   # exact: integer counts times powers of 2
        t = dn(fw * pv)
        s, e = two_sum(hi, t)
        hi = s
        lo = e if lo == 0.0 else dn(lo + e)
    return hi, lo


@njit(parallel=True, cache=True)
def run_items(SQ, WGT, ITEMS, ORDER, kap, q3, delta, ETA, DETA, NL, BT, BD, NB, kind0, OUT, OCNT):
    """all work items ITEMS[i] = (ia, jb0, jb1), visited in the fixed order ORDER (a permutation, so that every
    thread gets a mix of cheap and costly items); each item has its own output row, so the values do not depend on
    the number of threads or on the scheduling"""
    nit = ITEMS.shape[0]
    for q in prange(nit):
        it = ORDER[q]
        W = np.zeros(NW)
        IW = np.zeros(NIW, dtype=np.int64)
        cnt = np.zeros(NCNT, dtype=np.int64)
        hi, lo = run_item(SQ, WGT, ITEMS[it, 0], ITEMS[it, 1], ITEMS[it, 2], kap, q3, delta, ETA, DETA, NL, BT,
                          BD, NB, kind0, W, IW, cnt)
        OUT[it, 0] = hi
        OUT[it, 1] = lo
        for c in range(NCNT):
            OCNT[it, c] = cnt[c]


# ================================================================================================= grid (Python)
def disk_cells_list(k):
    """squares [i h, (i+1) h] x [j h, (j+1) h], h = 2^-k, j >= 0, with at least one of their 64 squares of side h/8
    inside the closed unit disk; order: j outer, i inner (ascending).  Returns (cx, cy, count) with the centres and
    the number of the 64 small squares inside (64 for a square inside the disk).  Exact integer arithmetic."""
    N = 1 << k
    out = []
    for j in range(N):
        row = []
        for i in range(-N, N):
            # farthest corner of the square from o: (max(|i|, |i+1|), j + 1) in units of h
            fx = max(abs(i), abs(i + 1))
            fy = j + 1
            if fx * fx + fy * fy <= N * N:
                cnt = 64
            else:
                cnt = 0
                M = 8 * N
                for u in range(8 * i, 8 * i + 8):
                    gx = max(abs(u), abs(u + 1))
                    for v in range(8 * j, 8 * j + 8):
                        gy = v + 1
                        if gx * gx + gy * gy <= M * M:
                            cnt += 1
            if cnt > 0:
                row.append(((2 * i + 1) / (2.0 * N), (2 * j + 1) / (2.0 * N), cnt))
        out.extend(row)
    cx = np.array([r[0] for r in out])
    cy = np.array([r[1] for r in out])
    cn = np.array([r[2] for r in out], dtype=np.int64)
    return cx, cy, cn


def delta_of(k):
    """smallest double >= h / sqrt 2 = h sqrt(2)/2, h = 2^-k"""
    h = Fraction(1, 2 ** k)
    return ceil_double(h * SQRT2_IV[1] / 2)


def make_rows(centers, k, kappa):
    """square rows for the squares of side 2^-k with the given centres (list of (x, y) doubles), one row each:
       0 ax, 1 ay, 2-3 |a| lo/hi, 4 rho_lo = (|a| - delta)_+, 5 rho_hi = |a| + delta, 6-7 |a - a3| lo/hi,
       8 lambda_lo(a, a3) = (|a - a3| - delta)_+, 9 lambda_hi(a, a3) = |a - a3| + delta,
       10 b_3j = lambda_lo(a, a3) - 1 (lower bound of lambda_3j - rho_3), 11 b_j3 (lower bound of lambda_j3 - rho_j
       with Lemma lem:gradbeta), 12-15 unit vector a/|a| (x lo, x hi, y lo, y hi), 16-19 unit vector
       (a3 - a)/|a3 - a|, 20-21 angle of a, 22-23 angle of -a, 24-25 angle of a3 - a, 26-27 angle of a - a3,
       28 q = rho_hi / kappa rounded up.
    All entries except the angles come from exact rational arithmetic (square roots enclosed to 2^-160) rounded
    outward once; the angles come from atan2_iv."""
    D = Fraction(delta_of(k))
    K = Fraction(float(kappa))
    s2hi = SQRT2_IV[1]
    SQ = np.zeros((len(centers), NSQ))
    for r, (x, y) in enumerate(centers):
        ax = Fraction(float(x))
        ay = Fraction(float(y))
        R2 = ax * ax + ay * ay
        Rl, Rh = sqrt_iv(R2)
        L2 = (ax - 1) ** 2 + ay * ay
        Ll, Lh = sqrt_iv(L2)
        row = SQ[r]
        row[0] = float(ax)
        row[1] = float(ay)
        row[2] = floor_double(Rl)
        row[3] = ceil_double(Rh)
        row[4] = floor_double(max(Rl - D, Fraction(0)))
        row[5] = ceil_double(Rh + D)
        row[6] = floor_double(Ll)
        row[7] = ceil_double(Lh)
        lam_lo = max(Ll - D, Fraction(0))
        row[8] = floor_double(lam_lo)
        row[9] = ceil_double(Lh + D)
        row[10] = floor_double(lam_lo - 1)
        # b_j3: i = this square, j = 3 (delta_j = 0): max(lambda_lo - rho_hi, bound of Lemma lem:gradbeta)
        b = lam_lo - (Rh + D)
        if D < Rl and D < Ll:
            ex = (ax - 1, ay)
            comp = []
            for c in range(2):
                v1 = sorted([ex[c] / Ll, ex[c] / Lh])
                v2 = sorted([(ax, ay)[c] / Rl, (ax, ay)[c] / Rh])
                comp.append(max(abs(v1[0] - v2[1]), abs(v1[1] - v2[0])))
            nrm_hi = sqrt_iv(comp[0] ** 2 + comp[1] ** 2)[1]
            G = nrm_hi + s2hi * (D / Ll + D / Rl)
            if G > 2:
                G = Fraction(2)
            bound = Ll - Rh - D * G
            if bound > b:
                b = bound
        row[11] = floor_double(b)
        for (c0, num, Lo, Hi) in ((12, ax, Rl, Rh), (14, ay, Rl, Rh), (16, 1 - ax, Ll, Lh), (18, -ay, Ll, Lh)):
            v = sorted([num / Lo, num / Hi])
            row[c0] = floor_double(v[0])
            row[c0 + 1] = ceil_double(v[1])
        row[28] = ceil_double(Fraction(row[5]) / K)
        row[20], row[21] = atan2_iv(row[0], row[1])
        row[22], row[23] = atan2_iv(-row[0], -row[1])
        row[24], row[25] = atan2_iv(1.0 - row[0], -row[1])
        row[26], row[27] = atan2_iv(row[0] - 1.0, row[1])
    return SQ


def build_rows(k, kappa):
    """rows for the upper squares (row 2i) and their mirror images (row 2i+1) of disk_cells_list(k)"""
    cx, cy, cn = disk_cells_list(k)
    centers = []
    for i in range(len(cx)):
        centers.append((float(cx[i]), float(cy[i])))
        centers.append((float(cx[i]), -float(cy[i])))
    SQ = make_rows(centers, k, kappa)
    h = Fraction(1, 2 ** k)
    WGT = cn.astype(np.float64) * float(Fraction(1, 64) * h * h)
    return SQ, WGT, cn, delta_of(k)


def single_cell(kappa, a1, a2, k, eta, tb, D0, D1):
    """test interface with the arguments of production's single_cell: the cell of the squares of side 2^-k around
    a1 and a2 at the level edge eta, shift tb of the lower radii, bin [D0, D1] (D0 = 0 and D1 = inf: all sizes;
    D1 >= 1e299: infinite bin).  Returns (value, info) with info as in cell_at."""
    SQ = make_rows([a1, a2], k, kappa)
    same = (float(a1[0]) == float(a2[0]) and float(a1[1]) == float(a2[1]))
    q3 = ceil_double(Fraction(1) / Fraction(float(kappa)))
    dl = delta_of(k)
    if D0 == 0.0 and D1 >= 1e299:
        kind = 0
        b = (0.0, 0.0, 0.0, 0.0)
    elif D1 >= 1e299:
        kind = 1
        lo2 = Fraction(float(D0)) ** 2
        b = (ceil_double(lo2), floor_double(lo2), INF, INF)
    else:
        kind = 2
        lo2 = Fraction(float(D0)) ** 2
        hi2 = Fraction(float(D1)) ** 2
        b = (ceil_double(lo2), floor_double(lo2), ceil_double(hi2), floor_double(hi2))
    info = np.zeros(13)
    v = cell_at(SQ, 0, 1, same, float(kappa), q3, dl, float(eta), float(tb), kind, b[0], b[1], b[2], b[3], info)
    return v, info


def level_edges(step, zmax):
    """edges i * step (the double product), i = 0..i1, with i1 as in cert/run_deg.py: the integer nearest to
    zmax/step if the quotient lies within 1e-9 of an integer, else the next integer above"""
    q1 = zmax / step
    i1 = int(round(q1)) if abs(q1 - round(q1)) <= 1e-9 * max(1.0, abs(q1)) else int(math.ceil(q1))
    eta = np.array([i * step for i in range(i1 + 1)])
    deta = np.zeros(i1 + 1)
    for l in range(1, i1 + 1):
        deta[l] = floor_double(Fraction(float(eta[l])) - Fraction(float(eta[l - 1])))
    return eta, deta


def size_bins(kappa, c, tstep, tmax=2.05):
    """bins for c < 0: D_0 = inf > D_1 > D_2 > ..., D_b = the largest double <= -c / (2 kappa b tstep), and
    tbar_b = the smallest double >= -c / (kappa D_b) (exact rational arithmetic); bins until tbar_b > tmax
    (no cell is usable for tbar >= 2, see the note in the module docstring of run_mind.py).
    Returns BT[b] (b = 1..NB; BT[0] unused), BD[b] = (D_lo^2 up, D_lo^2 down, D_hi^2 up, D_hi^2 down), NB, kind.
    For c = 0: one bin [0, inf) with tbar = 0 (kind 0)."""
    if c == 0.0:
        BT = np.zeros(2)
        BD = np.zeros((2, 4))
        return BT, BD, 1, 0
    K = Fraction(float(kappa))
    C = Fraction(float(c))
    T = Fraction(float(tstep))
    Ds = [None]
    Ts = [0.0]
    b = 1
    while True:
        Db = floor_double(-C / (2 * K * b * T))
        tb = ceil_double(-C / (K * Fraction(Db)))
        Ds.append(Db)
        Ts.append(tb)
        if tb > tmax:
            break
        b += 1
    NB = len(Ds) - 1
    BT = np.array(Ts)
    BD = np.zeros((NB + 1, 4))
    for b in range(1, NB + 1):
        lo2 = Fraction(Ds[b]) ** 2
        BD[b, 0] = ceil_double(lo2)
        BD[b, 1] = floor_double(lo2)
        if b >= 2:
            hi2 = Fraction(Ds[b - 1]) ** 2
            BD[b, 2] = ceil_double(hi2)
            BD[b, 3] = floor_double(hi2)
        else:
            BD[b, 2] = INF
            BD[b, 3] = INF
    return BT, BD, NB, 2


def make_items(n, ia0, ia1, item_len=ITEM_LEN):
    """work items (ia, jb0, jb1) for the first squares ia0 <= ia < ia1 of a list of n squares"""
    out = []
    for ia in range(ia0, ia1):
        L = 2 * (n - ia)
        for j0 in range(0, L, item_len):
            out.append((ia, j0, min(L, j0 + item_len)))
    return np.array(out, dtype=np.int64)


class Grid:
    """all data of a run: constants, square rows, levels, bins"""

    def __init__(self, kappa, c, k, zstep, zmax, tstep):
        self.kappa = float(kappa)
        self.c = float(c)
        self.k = int(k)
        self.zstep = float(zstep)
        self.zmax = float(zmax)
        self.tstep = float(tstep) if self.c < 0.0 else 0.0
        if not (0.0 < self.kappa < 1.0 and self.c <= 0.0):
            raise ValueError("requires 0 < kappa < 1 and c <= 0")
        self.SQ, self.WGT, self.CN, self.delta = build_rows(self.k, self.kappa)
        self.n = len(self.WGT)
        self.ETA, self.DETA = level_edges(self.zstep, self.zmax)
        self.NL = len(self.ETA) - 1
        self.BT, self.BD, self.NB, self.kind0 = size_bins(self.kappa, self.c, self.tstep)
        self.q3 = ceil_double(Fraction(1) / Fraction(self.kappa))

    def run(self, ia0, ia1, item_len=ITEM_LEN, items=None):
        """returns (items, OUT, OCNT) for the first squares ia0 <= ia < ia1"""
        if items is None:
            items = make_items(self.n, ia0, ia1, item_len)
        OUT = np.zeros((len(items), 2))
        OCNT = np.zeros((len(items), NCNT), dtype=np.int64)
        if len(items):
            order = np.random.default_rng(20261127).permutation(len(items)).astype(np.int64)
            run_items(self.SQ, self.WGT, items, order, self.kappa, self.q3, self.delta, self.ETA, self.DETA,
                      self.NL, self.BT, self.BD, self.NB, self.kind0, OUT, OCNT)
        return items, OUT, OCNT

    def total(self, OUT):
        """exact rational sum of the item values (hi + lo)"""
        s = Fraction(0)
        for i in range(OUT.shape[0]):
            s += Fraction(float(OUT[i, 0])) + Fraction(float(OUT[i, 1]))
        return s

    def scale(self, S):
        """pi kappa / 2 times the rational S, with the rational lower bound PI_LO_FRAC of pi"""
        return PI_LO_FRAC * Fraction(self.kappa) * S / 2
