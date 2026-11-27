"""
Independent upper and lower cell sums for the pair integral J (paper/bhh_bounds.tex, Section 5).

Written from formula (5.4), Proposition 5.3 and the appendix formula for the area of two disks.
No production routine is imported or copied.  Rounding: IEEE doubles with np.nextafter after every
inexact operation (ru = step up, rd = step down); exp, arctan and the lens area are enclosed by the
routines of this file, whose constants are computed at import time in exact rational arithmetic.

Cell sums (rho_i = 6 i / M, sigma_j = j / K, a(rho) = (rho - c)/kappa, w1_i = 2 pi kappa (rho_i^2 - rho_{i-1}^2),
w2_i = 2 pi ((rho_i^3 - rho_{i-1}^3)/3 - c (rho_i^2 - rho_{i-1}^2)/2)):

  upper  U = sum_i [ w1_i Theta(a(rho_{i-1})) + w2_i (1/K) sum_j Gbar_ij ] + 1e-20      (Proposition 5.3)
  lower  L = sum_i [ w1_i Theta(a(rho_i))     + w2_i (1/K) sum_j Gund_ij ]               (same argument reversed)

Gbar_ij uses the lower bounds A12 = Lam(s-,t-,rho_i), A1 = pi s-^2 - Lam(s-,t+,rho_{i-1}), A2 = pi t-^2 - Lam(s+,t-,rho_{i-1})
and the limits n = k-1-[s- > rho_i], k-1-[t- > rho_i]; Gund_ij uses the upper bounds A12 = Lam(s+,t+,rho_{i-1}),
A1 = pi s+^2 - Lam(s+,t-,rho_i), A2 = pi t+^2 - Lam(s-,t+,rho_i) and the limits k-1-[s+ > rho_{i-1}], k-1-[t+ > rho_{i-1}].
G is evaluated as exp(-(A12+A1+A2)) * sum_m A12^m/m! q_{n1-m}(A1) q_{n2-m}(A2), q_n(A) = sum_{l<=n} A^l/l!.
k = 3 gives J of Section 5, k = 2 gives the variant J_2 of Section 9 (limits k-1-[.], Theta_2 = erfc(sqrt(pi) a)/2).

Theta and the weights are computed with Python's decimal module at 60 digits with directed rounding
(contexts ROUND_FLOOR and ROUND_CEILING); the row sums of G come from the numba kernel.

usage: python3 jind.py <k> <kappa> <c> <kexp> [--rows FILE.npz] [--log FILE] [--chunks N]
       grid M = 3*2^kexp cells in rho, K = 2^(kexp+1) cells in sigma (the grid of the routine J_upper)
"""
import math, os, sys, time
from fractions import Fraction as Fr
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, Inexact, InvalidOperation, DivisionByZero, Overflow
import numpy as np
from numba import njit, prange


# ----------------------------------------------------------------------------------------------
# exact constants (rational arithmetic), converted to the adjacent doubles
# ----------------------------------------------------------------------------------------------
def floor_double(q):
    """largest double <= q (q a Fraction)"""
    f = float(q)
    while Fr(f) > q:
        f = math.nextafter(f, -math.inf)
    while Fr(math.nextafter(f, math.inf)) <= q:
        f = math.nextafter(f, math.inf)
    return f


def ceil_double(q):
    """smallest double >= q"""
    f = float(q)
    while Fr(f) < q:
        f = math.nextafter(f, math.inf)
    while Fr(math.nextafter(f, -math.inf)) >= q:
        f = math.nextafter(f, -math.inf)
    return f


def _atan_series_bracket(x, n):
    """bracket of arctan(x) for a rational 0 <= x <= 1/2: alternating series with decreasing terms"""
    s = Fr(0)
    for m in range(n):
        t = x ** (2 * m + 1) / (2 * m + 1)
        s = s + t if m % 2 == 0 else s - t
    nxt = x ** (2 * n + 1) / (2 * n + 1)
    return (s, s + nxt) if n % 2 == 0 else (s - nxt, s)


def pi_bracket():
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)"""
    a_lo, a_hi = _atan_series_bracket(Fr(1, 5), 60)
    b_lo, b_hi = _atan_series_bracket(Fr(1, 239), 30)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def ln2_bracket():
    """ln 2 = sum_{n>=1} 1/(n 2^n); the tail after N terms is at most 1/((N+1) 2^N)"""
    N = 140
    s = sum(Fr(1, n * 2 ** n) for n in range(1, N + 1))
    return s, s + Fr(1, (N + 1) * 2 ** N)


def expneg_bracket(q, n=40):
    """bracket of exp(-q) for a rational |q| < 1"""
    terms = [Fr(1)]
    for m in range(1, n + 2):
        terms.append(terms[-1] * (-q) / m)
    s = sum(terms[:n + 1])
    if q >= 0:      # alternating, decreasing terms: consecutive partial sums bracket the value
        s2 = s + terms[n + 1]
        return (min(s, s2), max(s, s2))
    # q < 0: positive terms with ratio |q|/(m+1) <= 1/2 beyond m = n
    return (s, s + 2 * abs(terms[n + 1]))


PI_FR = pi_bracket()
LN2_FR = ln2_bracket()
PI_LO, PI_HI = floor_double(PI_FR[0]), ceil_double(PI_FR[1])
PIH_LO, PIH_HI = floor_double(PI_FR[0] / 2), ceil_double(PI_FR[1] / 2)

# Cody-Waite split ln2 = C1 + C2 with C1 a multiple of 2^-32, so that k*C1 is exact for k < 2^21
C1_FR = Fr(math.floor(LN2_FR[0] * 2 ** 32), 2 ** 32)
C1 = float(C1_FR)
assert Fr(C1) == C1_FR
C2_LO, C2_HI = floor_double(LN2_FR[0] - C1_FR), ceil_double(LN2_FR[1] - C1_FR)
assert C2_LO > 0.0
INVLN2 = float(1 / LN2_FR[0])        # only used to choose k; no bound depends on it

# exp(-j/128) for j = -2 .. 95
JOFF = 2
_te = [expneg_bracket(Fr(j, 128)) for j in range(-JOFF, 96)]
TE_LO = np.array([floor_double(lo) for lo, hi in _te])
TE_HI = np.array([ceil_double(hi) for lo, hi in _te])

# arctan(k/32) for k = 0 .. 32; for k/32 > 1/2 use arctan x = pi/4 - arctan((1-x)/(1+x))
_ta = []
for _k in range(33):
    _x = Fr(_k, 32)
    if _x <= Fr(1, 2):
        _ta.append(_atan_series_bracket(_x, 70))
    else:
        _y = (1 - _x) / (1 + _x)
        _lo, _hi = _atan_series_bracket(_y, 70)
        _ta.append((PI_FR[0] / 4 - _hi, PI_FR[1] / 4 - _lo))
TA_LO = np.array([floor_double(lo) for lo, hi in _ta])
TA_HI = np.array([ceil_double(hi) for lo, hi in _ta])

INV3_LO, INV3_HI = floor_double(Fr(1, 3)), ceil_double(Fr(1, 3))
INV5_LO, INV5_HI = floor_double(Fr(1, 5)), ceil_double(Fr(1, 5))
INV6_LO, INV6_HI = floor_double(Fr(1, 6)), ceil_double(Fr(1, 6))
INV7_LO, INV7_HI = floor_double(Fr(1, 7)), ceil_double(Fr(1, 7))
INV9_LO, INV9_HI = floor_double(Fr(1, 9)), ceil_double(Fr(1, 9))
# |d| <= 1/63 in the arctan step, so z = d^2 <= 1/3969 and the series remainder factor z^5/11 is below EPS5
EPS5 = ceil_double(Fr(1, 3969) ** 5 / 11)
# e^-700 < 10^-304 because 700 > 304 ln 10 = 699.98..., checked in exact arithmetic in test_enclosures.py
E700_HI = 1e-304
P2NEG = np.array([2.0 ** (-k) for k in range(1101)])   # exact powers of two (normal for k <= 1022)
TINY_D = 2.0 ** -60


# ----------------------------------------------------------------------------------------------
# directed rounding
# ----------------------------------------------------------------------------------------------
@njit(inline='always')
def ru(x):
    return np.nextafter(x, np.inf)


@njit(inline='always')
def rd(x):
    return np.nextafter(x, -np.inf)


# ----------------------------------------------------------------------------------------------
# exp(-x) for a double x >= 0:  x = k ln2 + j/128 + d,  exp(-d) bracketed by the Taylor sums S7 <= e^-d <= S6
# ----------------------------------------------------------------------------------------------
@njit(error_model='numpy')
def _s6_hi(d):
    """upper bound of S6(d) = sum_{n<=6} (-d)^n/n! for 2^-60 <= d <= 1/32"""
    b5 = rd(1.0 - ru(d * INV6_HI))
    b4 = ru(1.0 - rd(rd(d * INV5_LO) * b5))
    b3 = rd(1.0 - ru((d * 0.25) * b4))
    b2 = ru(1.0 - rd(rd(d * INV3_LO) * b3))
    b1 = rd(1.0 - ru((d * 0.5) * b2))
    return ru(1.0 - rd(d * b1))


@njit(error_model='numpy')
def _s7_lo(d):
    """lower bound of S7(d) = sum_{n<=7} (-d)^n/n! for 2^-60 <= d <= 1/32"""
    c6 = rd(1.0 - ru(d * INV7_HI))
    c5 = ru(1.0 - rd(rd(d * INV6_LO) * c6))
    c4 = rd(1.0 - ru(ru(d * INV5_HI) * c5))
    c3 = ru(1.0 - rd((d * 0.25) * c4))
    c2 = rd(1.0 - ru(ru(d * INV3_HI) * c3))
    c1 = ru(1.0 - rd((d * 0.5) * c2))
    return rd(1.0 - ru(d * c1))


@njit(error_model='numpy')
def expm_hi(x):
    """upper bound of exp(-x), x >= 0"""
    if x > 700.0:
        return E700_HI
    k = int(x * INVLN2)
    kf = float(k)
    r = rd(rd(x - kf * C1) - ru(kf * C2_HI))       # r <= x - k ln2   (k*C1 is exact)
    j = int(np.floor(r * 128.0))
    d = rd(r - j * 0.0078125)                       # the exact r - j/128 is >= 0
    if d < 0.0:
        d = 0.0
    if d < TINY_D:
        s = 1.0
    else:
        s = _s6_hi(d)
    return ru(TE_HI[j + JOFF] * s) * P2NEG[k]


@njit(error_model='numpy')
def expm_lo(x):
    """lower bound of exp(-x), x >= 0"""
    if x > 700.0:
        return 0.0
    k = int(x * INVLN2)
    kf = float(k)
    r = ru(ru(x - kf * C1) - rd(kf * C2_LO))       # r >= x - k ln2
    j = int(np.floor(r * 128.0))
    d = ru(r - j * 0.0078125)
    if d < TINY_D:
        s = rd(1.0 - d)
    else:
        s = _s7_lo(d)
    return rd(TE_LO[j + JOFF] * s) * P2NEG[k]


# ----------------------------------------------------------------------------------------------
# arctan: table of arctan(k/32) and the alternating series of arctan(delta), |delta| <= 1/63
#   arctan(d) = d * qt,  q(z) - z^5/11 <= qt <= q(z),  q(z) = 1 - z/3 + z^2/5 - z^3/7 + z^4/9,  z = d^2
# ----------------------------------------------------------------------------------------------
@njit(error_model='numpy')
def _q_lo(z):
    e3 = ru(INV7_HI - rd(z * INV9_LO))
    e2 = rd(INV5_LO - ru(z * e3))
    e1 = ru(INV3_HI - rd(z * e2))
    return rd(rd(1.0 - ru(z * e1)) - EPS5)          # lower bound of q(z) - z^5/11


@njit(error_model='numpy')
def _q_hi(z):
    e3 = rd(INV7_LO - ru(z * INV9_HI))
    e2 = ru(INV5_HI - rd(z * e3))
    e1 = rd(INV3_LO - ru(z * e2))
    return ru(1.0 - rd(z * e1))                     # upper bound of q(z)


@njit(error_model='numpy')
def _atanpoly_lo(d):
    if d >= 0.0:
        return rd(d * _q_lo(ru(d * d)))
    z = rd(d * d)
    if z < 0.0:
        z = 0.0
    return rd(d * _q_hi(z))


@njit(error_model='numpy')
def _atanpoly_hi(d):
    if d >= 0.0:
        z = rd(d * d)
        if z < 0.0:
            z = 0.0
        return ru(d * _q_hi(z))
    return ru(d * _q_lo(ru(d * d)))


@njit(error_model='numpy')
def atan01_lo(w):
    """lower bound of arctan(w) for 0 <= w <= 1"""
    k = int(w * 32.0 + 0.5)
    if k > 32:
        k = 32
    cc = k * 0.03125
    num = rd(w - cc)
    if num >= 0.0:
        den = ru(1.0 + ru(w * cc))
    else:
        den = rd(1.0 + rd(w * cc))
    return rd(TA_LO[k] + _atanpoly_lo(rd(num / den)))


@njit(error_model='numpy')
def atan01_hi(w):
    """upper bound of arctan(w) for 0 <= w <= 1"""
    k = int(w * 32.0 + 0.5)
    if k > 32:
        k = 32
    cc = k * 0.03125
    num = ru(w - cc)
    if num >= 0.0:
        den = rd(1.0 + rd(w * cc))
    else:
        den = ru(1.0 + ru(w * cc))
    return ru(TA_HI[k] + _atanpoly_hi(ru(num / den)))


@njit(error_model='numpy')
def atan_lo(w):
    """lower bound of arctan(w), w >= 0"""
    if w <= 1.0:
        return atan01_lo(w)
    v = ru(1.0 / w)
    if v > 1.0:
        v = 1.0
    return rd(PIH_LO - atan01_hi(v))


@njit(error_model='numpy')
def atan_hi(w):
    """upper bound of arctan(w), w >= 0"""
    if w <= 1.0:
        return atan01_hi(w)
    v = rd(1.0 / w)
    if v < 0.0:
        v = 0.0
    return ru(PIH_HI - atan01_lo(v))


@njit(error_model='numpy')
def angle_lo(P, Q):
    """lower bound of arctan(sqrt(P'/Q')) for all P' >= P >= 0 and 0 <= Q' <= Q (not P' = Q' = 0)"""
    if P <= 0.0:
        return 0.0
    if Q <= 0.0:
        return PIH_LO
    if P <= Q:
        rr = rd(P / Q)
        if rr < 0.0:
            rr = 0.0
        w = rd(np.sqrt(rr))
        if w < 0.0:
            w = 0.0
        return atan01_lo(w)
    v = ru(np.sqrt(ru(Q / P)))
    if v > 1.0:
        v = 1.0
    return rd(PIH_LO - atan01_hi(v))


@njit(error_model='numpy')
def angle_hi(P, Q):
    """upper bound of arctan(sqrt(P'/Q')) for all 0 <= P' <= P and Q' >= Q >= 0 (not P' = Q' = 0)"""
    if P <= 0.0:
        return 0.0
    if Q <= 0.0:
        return PIH_HI
    if P <= Q:
        return atan_hi(ru(np.sqrt(ru(P / Q))))
    rr = rd(Q / P)
    if rr < 0.0:
        rr = 0.0
    v = rd(np.sqrt(rr))
    if v < 0.0:
        v = 0.0
    return ru(PIH_HI - atan01_lo(v))


# ----------------------------------------------------------------------------------------------
# area of B(o,S) cap B(u,T), |u| = R:  with F1 = S+T-R, F2 = T+R-S, F3 = S+R-T, F4 = S+T+R (all clamped at 0)
#   Lam = 2 S^2 arctan sqrt(F1F2/(F3F4)) + 2 T^2 arctan sqrt(F1F3/(F2F4)) - (1/2) sqrt(F1F2F3F4)
# The clamped formula equals the area in every configuration with R > 0 (it gives 0, pi S^2, pi T^2 in the
# special cases), and each of its three terms is monotone in the F's, so the F-intervals give bounds.
# ----------------------------------------------------------------------------------------------
@njit(inline='always')
def _two_sum(a, b):
    """s + e = a + b exactly (Knuth's TwoSum, round to nearest, no overflow)"""
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


@njit(inline='always')
def _sum3(a, b, c):
    """enclosure of a + b - c for doubles a, b, c > 0; accurate also when the result is tiny"""
    s, e = _two_sum(a, b)
    if 0.5 * c <= s and s <= 2.0 * c:      # Sterbenz: s - c is exact
        d = s - c
        return rd(d + e), ru(d + e)
    return rd(rd(s - c) + e), ru(ru(s - c) + e)


@njit(inline='always')
def _fac(S, T, R):
    F1l, F1h = _sum3(S, T, R)
    F2l, F2h = _sum3(T, R, S)
    F3l, F3h = _sum3(S, R, T)
    return F1l, F1h, F2l, F2h, F3l, F3h, rd(rd(S + T) + R), ru(ru(S + T) + R)


@njit(error_model='numpy')
def _lam_core_lo(S, T, F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h):
    F1l = max(F1l, 0.0)
    F2l = max(F2l, 0.0)
    F3l = max(F3l, 0.0)
    th1 = angle_lo(rd(F1l * F2l), ru(F3h * F4h))
    th2 = angle_lo(rd(F1l * F3l), ru(F2h * F4h))
    H = ru(ru(np.sqrt(ru(ru(F1h * F2h) * ru(F3h * F4h)))) * 0.5)
    a = rd(rd(rd(S * S) * th1) + rd(rd(T * T) * th2)) * 2.0
    v = rd(a - H)
    return v if v > 0.0 else 0.0


@njit(error_model='numpy')
def _lam_core_hi(S, T, F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h):
    F1l = max(F1l, 0.0)
    F2l = max(F2l, 0.0)
    F3l = max(F3l, 0.0)
    th1 = angle_hi(ru(F1h * F2h), rd(F3l * F4l))
    th2 = angle_hi(ru(F1h * F3h), rd(F2l * F4l))
    hh = rd(rd(F1l * F2l) * rd(F3l * F4l))
    if hh < 0.0:
        hh = 0.0
    H = rd(rd(np.sqrt(hh)) * 0.5)
    if H < 0.0:
        H = 0.0
    a = ru(ru(ru(S * S) * th1) + ru(ru(T * T) * th2)) * 2.0
    v = ru(a - H)
    m = S if S < T else T
    cap = ru(PI_HI * ru(m * m))
    return v if v < cap else cap


@njit(error_model='numpy')
def lens_lo(S, T, R):
    """lower bound of |B(o,S) cap B(u,T)|, |u| = R, for doubles S, T, R >= 0"""
    if S <= 0.0 or T <= 0.0:
        return 0.0
    if R <= 0.0:
        m = S if S < T else T
        return rd(PI_LO * rd(m * m))
    F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h = _fac(S, T, R)
    if F1h <= 0.0:
        return 0.0
    if F2h <= 0.0:
        return rd(PI_LO * rd(T * T))
    if F3h <= 0.0:
        return rd(PI_LO * rd(S * S))
    return _lam_core_lo(S, T, F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h)


@njit(error_model='numpy')
def lens_hi(S, T, R):
    """upper bound of |B(o,S) cap B(u,T)|"""
    if S <= 0.0 or T <= 0.0:
        return 0.0
    if R <= 0.0:
        m = S if S < T else T
        return ru(PI_HI * ru(m * m))
    F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h = _fac(S, T, R)
    if F1h <= 0.0:
        return 0.0
    if F2h <= 0.0:
        return ru(PI_HI * ru(T * T))
    if F3h <= 0.0:
        return ru(PI_HI * ru(S * S))
    return _lam_core_hi(S, T, F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h)


@njit(error_model='numpy')
def dif_lo(S, T, R):
    """lower bound of |B(o,S) minus B(u,T)| = pi S^2 - Lam(S,T,R) (>= 0)"""
    if S <= 0.0:
        return 0.0
    if T <= 0.0:
        return rd(PI_LO * rd(S * S))
    if R <= 0.0:
        if S <= T:
            return 0.0
        v = rd(PI_LO * rd(rd(S * S) - ru(T * T)))
        return v if v > 0.0 else 0.0
    F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h = _fac(S, T, R)
    if F1h <= 0.0:
        return rd(PI_LO * rd(S * S))
    if F2h <= 0.0:
        v = rd(PI_LO * rd(rd(S * S) - ru(T * T)))
        return v if v > 0.0 else 0.0
    if F3h <= 0.0:
        return 0.0
    v = rd(rd(PI_LO * rd(S * S)) - _lam_core_hi(S, T, F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h))
    return v if v > 0.0 else 0.0


@njit(error_model='numpy')
def dif_hi(S, T, R):
    """upper bound of pi S^2 - Lam(S,T,R)"""
    if S <= 0.0:
        return 0.0
    if T <= 0.0:
        return ru(PI_HI * ru(S * S))
    if R <= 0.0:
        if S <= T:
            return 0.0
        return ru(PI_HI * ru(ru(S * S) - rd(T * T)))
    F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h = _fac(S, T, R)
    if F1h <= 0.0:
        return ru(PI_HI * ru(S * S))
    if F2h <= 0.0:
        return ru(PI_HI * ru(ru(S * S) - rd(T * T)))
    if F3h <= 0.0:
        return 0.0
    return ru(ru(PI_HI * ru(S * S)) - _lam_core_lo(S, T, F1l, F1h, F2l, F2h, F3l, F3h, F4l, F4h))


# ----------------------------------------------------------------------------------------------
# cell values
# ----------------------------------------------------------------------------------------------
@njit(inline='always')
def _qh(n, A):
    if n == 0:
        return 1.0
    if n == 1:
        return ru(1.0 + A)
    return ru(ru(1.0 + A) + ru(ru(A * A) * 0.5))


@njit(inline='always')
def _ql(n, A):
    if n == 0:
        return 1.0
    if n == 1:
        return rd(1.0 + A)
    return rd(rd(1.0 + A) + rd(rd(A * A) * 0.5))


@njit(error_model='numpy')
def poly_hi(n1, n2, A12, A1, A2):
    """upper bound of sum_{m=0}^{min(n1,n2)} A12^m/m! q_{n1-m}(A1) q_{n2-m}(A2), n1, n2 in {0,1,2}, A's >= 0"""
    p = ru(_qh(n1, A1) * _qh(n2, A2))
    if n1 >= 1 and n2 >= 1:
        p = ru(p + ru(A12 * ru(_qh(n1 - 1, A1) * _qh(n2 - 1, A2))))
        if n1 >= 2 and n2 >= 2:
            p = ru(p + ru(ru(A12 * A12) * 0.5))
    return p


@njit(error_model='numpy')
def poly_lo(n1, n2, A12, A1, A2):
    p = rd(_ql(n1, A1) * _ql(n2, A2))
    if n1 >= 1 and n2 >= 1:
        p = rd(p + rd(A12 * rd(_ql(n1 - 1, A1) * _ql(n2 - 1, A2))))
        if n1 >= 2 and n2 >= 2:
            p = rd(p + rd(rd(A12 * A12) * 0.5))
    return p


@njit(error_model='numpy')
def cell_upper(k, sm, sp, tm, tp, r0, r1):
    """upper bound of Gbar (Proposition 5.3) for the box s in [sm,sp], t in [tm,tp], rho in [r0,r1]"""
    A12 = lens_lo(sm, tm, r1)
    A1 = dif_lo(sm, tp, r0)
    A2 = dif_lo(tm, sp, r0)
    n1 = k - 1
    n2 = k - 1
    if sm > r1:
        n1 -= 1
    if tm > r1:
        n2 -= 1
    P = poly_hi(n1, n2, A12, A1, A2)
    S = rd(rd(A12 + A1) + A2)
    if S < 0.0:
        S = 0.0
    g = ru(expm_hi(S) * P)
    return g if g < 1.0 else 1.0


@njit(error_model='numpy')
def cell_lower(k, sm, sp, tm, tp, r0, r1):
    """lower bound of G(s,t;rho) over the box (corners reversed)"""
    A12 = lens_hi(sp, tp, r0)
    A1 = dif_hi(sp, tm, r1)
    A2 = dif_hi(tp, sm, r1)
    n1 = k - 1
    n2 = k - 1
    if sp > r0:
        n1 -= 1
    if tp > r0:
        n2 -= 1
    P = poly_lo(n1, n2, A12, A1, A2)
    S = ru(ru(A12 + A1) + A2)
    g = rd(expm_lo(S) * P)
    return g if g > 0.0 else 0.0


@njit(error_model='numpy')
def gbar_lo(k, sm_lo, sm_hi, sp_lo, sp_hi, tm_lo, tm_hi, tp_lo, tp_hi, r0, r1):
    """lower bound of the exact Gbar_ij of Proposition 5.3 when the exact corners lie in the given intervals
    (used only by the audit of the production cell routine)"""
    A12 = lens_hi(sm_hi, tm_hi, r1)
    A1 = dif_hi(sm_hi, tp_lo, r0)
    A2 = dif_hi(tm_hi, sp_lo, r0)
    n1 = k - 1
    n2 = k - 1
    if sm_hi > r1:
        n1 -= 1
    if tm_hi > r1:
        n2 -= 1
    P = poly_lo(n1, n2, A12, A1, A2)
    S = ru(ru(A12 + A1) + A2)
    g = rd(expm_lo(S) * P)
    return g if g > 0.0 else 0.0


@njit(inline='always')
def a_bounds(r, kappa, c):
    """enclosure of a(r) = (r - c)/kappa, kappa > 0, c <= 0 <= r"""
    lo = rd(rd(r - c) / kappa)
    hi = ru(ru(r - c) / kappa)
    if lo < 0.0:
        lo = 0.0
    return lo, hi


@njit(error_model='numpy')
def cell_box(kappa, c, r0, r1, sg0, sg1):
    """outer box of the cell [r0,r1] x [sg0,sg1]: (s- low, s+ high, t- low, t+ high); 1 - sg exact"""
    a0l, a0h = a_bounds(r0, kappa, c)
    a1l, a1h = a_bounds(r1, kappa, c)
    sm = rd(a0l * sg0)
    if sm < 0.0:
        sm = 0.0
    sp = ru(a1h * sg1)
    tm = rd(a0l * (1.0 - sg1))
    if tm < 0.0:
        tm = 0.0
    tp = ru(a1h * (1.0 - sg0))
    return sm, sp, tm, tp


@njit(error_model='numpy')
def psum_up(b, n):
    """pairwise sum of b[0:n] >= 0 with upward rounding (destroys b)"""
    if n == 0:
        return 0.0
    while n > 1:
        h = n // 2
        for q in range(h):
            b[q] = ru(b[2 * q] + b[2 * q + 1])
        if n % 2 == 1:
            b[h] = b[n - 1]
            n = h + 1
        else:
            n = h
    return b[0]


@njit(error_model='numpy')
def psum_dn(b, n):
    if n == 0:
        return 0.0
    while n > 1:
        h = n // 2
        for q in range(h):
            b[q] = rd(b[2 * q] + b[2 * q + 1])
        if n % 2 == 1:
            b[h] = b[n - 1]
            n = h + 1
        else:
            n = h
    v = b[0]
    return v if v > 0.0 else 0.0


@njit(parallel=True, error_model='numpy')
def row_sums(k, kappa, c, rho, sig, i_start, i_stop, RU, RL, DU, DL):
    """for rows i = i_start+1 .. i_stop (cells [rho_{i-1}, rho_i]) store an upper bound of sum_j Gbar_ij in RU[i-1]
    and a lower bound of sum_j Gund_ij in RL[i-1].  DU[i-1] and DL[i-1] count the indicators of the row that the
    rounded corners do not decide (the safe choice is taken: n = k-1 in the upper sum, n = k-2 in the lower sum)."""
    K = sig.size - 1
    for i in prange(i_start + 1, i_stop + 1):
        r0 = rho[i - 1]
        r1 = rho[i]
        a0l, a0h = a_bounds(r0, kappa, c)
        a1l, a1h = a_bounds(r1, kappa, c)
        bu = np.empty(K)
        bl = np.empty(K)
        du = 0
        dl = 0
        for j in range(1, K + 1):
            sg0 = sig[j - 1]
            sg1 = sig[j]
            sm = rd(a0l * sg0)
            if sm < 0.0:
                sm = 0.0
            sp = ru(a1h * sg1)
            tm = rd(a0l * (1.0 - sg1))
            if tm < 0.0:
                tm = 0.0
            tp = ru(a1h * (1.0 - sg0))
            bu[j - 1] = cell_upper(k, sm, sp, tm, tp, r0, r1)
            bl[j - 1] = cell_lower(k, sm, sp, tm, tp, r0, r1)
            # undecided indicators (for the record only)
            if sm <= r1 and ru(a0h * sg0) > r1:
                du += 1
            if tm <= r1 and ru(a0h * (1.0 - sg1)) > r1:
                du += 1
            if sp > r0 and rd(a1l * sg1) <= r0:
                dl += 1
            if tp > r0 and rd(a1l * (1.0 - sg0)) <= r0:
                dl += 1
        RU[i - 1] = psum_up(bu, K)
        RL[i - 1] = psum_dn(bl, K)
        DU[i - 1] = du
        DL[i - 1] = dl


# ----------------------------------------------------------------------------------------------
# Theta, weights and the final sums in decimal arithmetic with directed rounding
# ----------------------------------------------------------------------------------------------
PREC = 60
DN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
EX = Context(prec=400, traps=[Inexact, InvalidOperation, DivisionByZero, Overflow])   # operations that must be exact


def _dec_bracket(q):
    return DN.divide(Decimal(q.numerator), Decimal(q.denominator)), UP.divide(Decimal(q.numerator), Decimal(q.denominator))


PI_D = (_dec_bracket(PI_FR[0])[0], _dec_bracket(PI_FR[1])[1])


def _e_inv_bracket():
    """bracket of e^-1: alternating series sum (-1)^j/j!"""
    s = Fr(0)
    t = Fr(1)
    for j in range(80):
        s = s + t if j % 2 == 0 else s - t
        t = t / (j + 1)
    # 80 terms (j = 0..79), the next term is +1/80!
    return s, s + t


_E1 = _e_inv_bracket()
E1_D = (_dec_bracket(_E1[0])[0], _dec_bracket(_E1[1])[1])


def _dpow(base, n, ctx):
    """base^n for base > 0, integer n >= 0, every product rounded in the direction of ctx"""
    r = Decimal(1)
    b = base
    while n > 0:
        if n & 1:
            r = ctx.multiply(r, b)
        n >>= 1
        if n:
            b = ctx.multiply(b, b)
    return r


def dexpm(y, upper):
    """bound of exp(-y) for a Decimal y >= 0: upper=True gives an upper bound, otherwise a lower bound"""
    ctx = UP if upper else DN
    octx = DN if upper else UP
    n = int(y)                         # floor for y >= 0
    f = EX.subtract(y, Decimal(n))     # exact (trapped otherwise)
    assert 0 <= f < 1
    en = _dpow(E1_D[1] if upper else E1_D[0], n, ctx)
    # terms f^j/j! (positive), upper and lower versions
    tl = [Decimal(1)]
    th = [Decimal(1)]
    J = 44
    for j in range(1, J + 1):
        tl.append(DN.divide(DN.multiply(tl[-1], f), j))
        th.append(UP.divide(UP.multiply(th[-1], f), j))
    # partial sum up to an even index is >= e^-f, up to an odd index is <= e^-f (decreasing terms, f < 1)
    last = J if upper else J - 1
    s = Decimal(0)
    for j in range(last + 1):
        if j % 2 == 0:
            s = ctx.add(s, th[j] if upper else tl[j])
        else:
            s = ctx.subtract(s, tl[j] if upper else th[j])
    return ctx.multiply(en, s)


def theta_bracket(k, alo, ahi):
    """enclosure [lo, hi] of Theta_k(a) for all a in [alo, ahi] (Decimals, 0 <= alo <= ahi)
    k = 3: Theta(a) = int_a^inf e^{-pi s^2}(1 + pi s^2) ds = 3/4 + a sum_n (-1)^n (n-1)/(2n+1) x^n/n!
    k = 2: Theta_2(a) = int_a^inf e^{-pi s^2} ds         = 1/2 - a sum_n (-1)^n 1/(2n+1) x^n/n!,   x = pi a^2"""
    xlo = DN.multiply(PI_D[0], DN.multiply(alo, alo))
    xhi = UP.multiply(PI_D[1], UP.multiply(ahi, ahi))
    if xhi > 50:
        # 0 <= erfc(z) <= e^{-z^2}/(z sqrt(pi)) with z = sqrt(pi) a
        elo = dexpm(xhi, False)
        ehi = dexpm(xlo, True)
        if k == 3:
            lo = DN.multiply(DN.divide(alo, 2), elo)
            fac = UP.add(UP.divide(ahi, 2), UP.divide(Decimal(3), DN.multiply(4, DN.multiply(PI_D[0], alo))))
            hi = UP.multiply(ehi, fac)
        else:
            lo = Decimal(0)
            hi = UP.divide(ehi, DN.multiply(2, DN.multiply(PI_D[0], alo)))
        return lo, hi
    # series: u_n = x^n/n! in [ul, uh]; S = sum c_n u_n with c_n = (-1)^n (n-1)/(2n+1) (k=3) or (-1)^n/(2n+1) (k=2)
    Slo = Decimal(0)
    Shi = Decimal(0)
    ul = Decimal(1)
    uh = Decimal(1)
    n = 0
    while True:
        if k == 3:
            num, den = n - 1, 2 * n + 1
        else:
            num, den = 1, 2 * n + 1
        if n % 2 == 1:
            num = -num
        if num >= 0:
            Slo = DN.add(Slo, DN.divide(DN.multiply(num, ul), den))
            Shi = UP.add(Shi, UP.divide(UP.multiply(num, uh), den))
        else:
            Slo = DN.add(Slo, DN.divide(DN.multiply(num, uh), den))
            Shi = UP.add(Shi, UP.divide(UP.multiply(num, ul), den))
        n += 1
        ul = DN.divide(DN.multiply(ul, xlo), n)
        uh = UP.divide(UP.multiply(uh, xhi), n)
        if n >= 2 * xhi + 2 and uh < Decimal('1e-48'):
            break
    # tail: sum_{m>=n} |c_m| u_m <= u_n / (1 - x/(n+1)) <= 2 u_n, since |c_m| <= 1 and n+1 >= 2x
    tail = UP.multiply(2, uh)
    Slo = DN.subtract(Slo, tail)
    Shi = UP.add(Shi, tail)
    # a * S for a in [alo, ahi] >= 0
    plo = DN.multiply(ahi if Slo < 0 else alo, Slo)
    phi = UP.multiply(alo if Shi < 0 else ahi, Shi)
    if k == 3:
        c0 = Decimal('0.75')
        return DN.add(c0, plo), UP.add(c0, phi)
    c0 = Decimal('0.5')
    return DN.subtract(c0, phi), UP.subtract(c0, plo)


def dec_floor_double(D):
    f = float(D)
    while Decimal(f) > D:
        f = math.nextafter(f, -math.inf)
    while Decimal(math.nextafter(f, math.inf)) <= D:
        f = math.nextafter(f, math.inf)
    return f


def dec_ceil_double(D):
    f = float(D)
    while Decimal(f) < D:
        f = math.nextafter(f, math.inf)
    while Decimal(math.nextafter(f, -math.inf)) >= D:
        f = math.nextafter(f, -math.inf)
    return f


def combine(k, kappa, c, rho, K, RU, RL):
    """exact-direction sums of Proposition 5.3 (upper) and of the reversed corners (lower)"""
    M = rho.size - 1
    kd, cd = Decimal(kappa), Decimal(c)
    two_pi_lo = DN.multiply(2, PI_D[0])
    two_pi_hi = UP.multiply(2, PI_D[1])
    th = []                              # Theta enclosure at every grid point
    for i in range(M + 1):
        num = EX.subtract(Decimal(float(rho[i])), cd)   # exact (trapped otherwise)
        alo = DN.divide(num, kd)
        ahi = UP.divide(num, kd)
        if alo < 0:
            alo = Decimal(0)
        th.append(theta_bracket(k, alo, ahi))
    th_up = Decimal(0); th_lo = Decimal(0); g_up = Decimal(0); g_lo = Decimal(0)
    invK = EX.divide(Decimal(1), Decimal(K))       # exact, K is a power of two
    for i in range(1, M + 1):
        p0 = Decimal(float(rho[i - 1]))
        p1 = Decimal(float(rho[i]))
        d2 = EX.subtract(EX.multiply(p1, p1), EX.multiply(p0, p0))                       # exact (trapped otherwise)
        d3 = EX.subtract(EX.multiply(EX.multiply(p1, p1), p1), EX.multiply(EX.multiply(p0, p0), p0))
        w1h = UP.multiply(UP.multiply(two_pi_hi, kd), d2)
        w1l = DN.multiply(DN.multiply(two_pi_lo, kd), d2)
        inner_h = UP.subtract(UP.divide(d3, 3), DN.divide(DN.multiply(cd, d2), 2))
        inner_l = DN.subtract(DN.divide(d3, 3), UP.divide(UP.multiply(cd, d2), 2))
        w2h = UP.multiply(two_pi_hi, inner_h)
        w2l = DN.multiply(two_pi_lo, inner_l)
        th_up = UP.add(th_up, UP.multiply(w1h, th[i - 1][1]))
        th_lo = DN.add(th_lo, DN.multiply(w1l, th[i][0]))
        g_up = UP.add(g_up, UP.multiply(w2h, UP.multiply(Decimal(float(RU[i - 1])), invK)))
        g_lo = DN.add(g_lo, DN.multiply(w2l, DN.multiply(Decimal(float(RL[i - 1])), invK)))
    upper = UP.add(UP.add(th_up, g_up), Decimal('1e-20'))
    lower = DN.add(th_lo, g_lo)
    return dict(upper=dec_ceil_double(upper), lower=dec_floor_double(lower), upper_dec=upper, lower_dec=lower,
                theta_up=th_up, theta_lo=th_lo, g_up=g_up, g_lo=g_lo)


def grids(kexp):
    M = 3 << kexp
    K = 1 << (kexp + 1)
    rho = np.arange(M + 1, dtype=np.float64) * (6.0 / M)      # 6/M = 2^(1-kexp), products exact
    sig = np.arange(K + 1, dtype=np.float64) / K
    assert rho[-1] == 6.0 and sig[-1] == 1.0
    return M, K, rho, sig


def run(k, kappa, c, kexp, chunks=32, progress=True):
    assert k in (2, 3) and 0.0 < kappa <= 0.61 and c <= 0.0
    M, K, rho, sig = grids(kexp)
    RU = np.zeros(M)
    RL = np.zeros(M)
    DU = np.zeros(M, dtype=np.int64)
    DL = np.zeros(M, dtype=np.int64)
    t0 = time.time()
    # compile on a tiny range first, so that the timing of the chunks is the computation
    row_sums(k, kappa, c, rho, sig, 0, 1, RU, RL, DU, DL)
    t_comp = time.time() - t0
    edges = [round(M * q / chunks) for q in range(chunks + 1)]
    t1 = time.time()
    for q in range(chunks):
        row_sums(k, kappa, c, rho, sig, edges[q], edges[q + 1], RU, RL, DU, DL)
        if progress:
            el = time.time() - t1
            print(f"  rows {edges[q + 1]}/{M}  elapsed {el:.0f} s  estimated total {el * M / edges[q + 1]:.0f} s", flush=True)
    t_rows = time.time() - t1
    t2 = time.time()
    res = combine(k, kappa, c, rho, K, RU, RL)
    t_comb = time.time() - t2
    res.update(M=M, K=K, RU=RU, RL=RL, DU=int(DU.sum()), DL=int(DL.sum()), t_compile=t_comp, t_rows=t_rows,
               t_combine=t_comb)
    return res


def main(argv):
    k = int(argv[1]); kappa = float(argv[2]); c = float(argv[3]); kexp = int(argv[4])
    rows_file = None; log_file = None; chunks = 32
    i = 5
    while i < len(argv):
        if argv[i] == '--rows':
            rows_file = argv[i + 1]; i += 2
        elif argv[i] == '--log':
            log_file = argv[i + 1]; i += 2
        elif argv[i] == '--chunks':
            chunks = int(argv[i + 1]); i += 2
        else:
            raise SystemExit("unknown option " + argv[i])
    import numba
    print(f"jind.py k={k} kappa={kappa!r} c={c!r} kexp={kexp} threads={numba.get_num_threads()} "
          f"numpy {np.__version__} numba {numba.__version__} python {sys.version.split()[0]}", flush=True)
    t0 = time.time()
    r = run(k, kappa, c, kexp, chunks)
    line = (f"Jind k={k} kappa={kappa!r} c={c!r} grid={r['M']}x{r['K']} upper={r['upper']!r} ({r['upper'].hex()}) "
            f"lower={r['lower']!r} ({r['lower'].hex()}) theta_up={float(r['theta_up']):.17g} g_up={float(r['g_up']):.17g} "
            f"theta_lo={float(r['theta_lo']):.17g} g_lo={float(r['g_lo']):.17g} "
            f"undecided_indicators_upper={r['DU']} lower={r['DL']} seconds_rows={r['t_rows']:.0f} seconds_combine={r['t_combine']:.0f} seconds={time.time() - t0:.0f} "
            f"threads={__import__('numba').get_num_threads()}")
    print(line, flush=True)
    print(f"exact decimal upper sum {r['upper_dec']}", flush=True)
    print(f"exact decimal lower sum {r['lower_dec']}", flush=True)
    if rows_file:
        np.savez(rows_file, RU=r['RU'], RL=r['RL'])
    if log_file:
        with open(log_file, 'a') as f:
            f.write(line + "\n")


if __name__ == '__main__':
    main(sys.argv)
