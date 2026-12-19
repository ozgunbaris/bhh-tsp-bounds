"""Interval arithmetic with outward rounding for the verified prototype of Option 1 (gap2/design/DESIGN.md), task A1.

Conventions
- An interval [lo, hi] is passed as two separate doubles with lo <= hi; every function returns a tuple (lo, hi).
- Enclosure property: for every real x in [a_lo, a_hi] (and every real y in [b_lo, b_hi] for two arguments) the
  returned pair satisfies lo <= f(x[, y]) <= hi.
- Rounding: IEEE-754 binary64 +, -, *, / and sqrt are correctly rounded to nearest, so the exact result of one
  operation lies within one double of the computed result.  Every result that may be inexact is therefore moved one
  double outward with np.nextafter (up and dn of cert/verified.py).  A product or quotient with an exact zero operand
  and a sum with an exact zero operand are exact and are not moved.
- Transcendental functions are built from + - * / sqrt only: exp from cert/verified.py expneg (Taylor recursion with
  a truncation bound), acos and atan from cert/verified.py acos_lo, acos_hi, atan_lo, atan_hi, sin and cos from
  Taylor series with a Lagrange remainder bound (this file).  No library transcendental function is called.
- Inputs must be finite doubles with lo <= hi.  Results for nan or infinite inputs are not defined.

Import: the module adds P2/cert (or, on a cluster node, the directory of this file or the working directory) to
sys.path for cert/verified.py and keeps numba's cache in NUMBA_CACHE_DIR (default: numba_cache next to this file),
so nothing is written into cert/.
"""
import math
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
if "NUMBA_CACHE_DIR" not in os.environ:
    os.environ["NUMBA_CACHE_DIR"] = os.path.join(_HERE, "numba_cache")

import numba  # noqa: E402

if not numba.config.CACHE_DIR:
    numba.config.CACHE_DIR = os.environ["NUMBA_CACHE_DIR"]

import numpy as np  # noqa: E402
from numba import njit  # noqa: E402


def _cert_dir():
    for d in (os.path.normpath(os.path.join(_HERE, "..", "..", "cert")), _HERE, os.getcwd()):
        if os.path.exists(os.path.join(d, "verified.py")):
            return d
    raise ImportError("vp_interval: cert/verified.py not found")


_CD = _cert_dir()
if _CD not in sys.path:
    sys.path.insert(0, _CD)
_dwb = sys.dont_write_bytecode
sys.dont_write_bytecode = True
from verified import up, dn, expneg, atan_lo, atan_hi, acos_lo, acos_hi, PI_LO, PI_HI  # noqa: E402,F401
sys.dont_write_bytecode = _dwb

INF = np.inf
HALF_PI_LO = 0.5 * PI_LO          # exact halving: HALF_PI_LO < pi/2 < HALF_PI_HI
HALF_PI_HI = 0.5 * PI_HI
ONE_M = 1.0 - 2.0 ** -53          # largest double below 1 (exact)
SINCOS_MAX = 4.0                  # iv_sin and iv_cos use the Taylor series on [-4, 4]


# ----------------------------------------------------------------------------------- rounding helpers
@njit(inline='always')
def dnp(x):
    """dn(x) clamped at 0: lower bound of a quantity known to be nonnegative"""
    y = dn(x)
    return y if y > 0.0 else 0.0


@njit(inline='always')
def _mdn(x, y):
    """lower bound of the exact product x*y"""
    if x == 0.0 or y == 0.0:
        return 0.0
    return dn(x * y)


@njit(inline='always')
def _mup(x, y):
    """upper bound of the exact product x*y"""
    if x == 0.0 or y == 0.0:
        return 0.0
    return up(x * y)


@njit(inline='always')
def _ddn(x, y):
    """lower bound of the exact quotient x/y, y != 0"""
    if x == 0.0:
        return 0.0
    return dn(x / y)


@njit(inline='always')
def _dup(x, y):
    """upper bound of the exact quotient x/y, y != 0"""
    if x == 0.0:
        return 0.0
    return up(x / y)


# ----------------------------------------------------------------------------------- arithmetic
@njit(cache=True)
def iv_add(a_lo, a_hi, b_lo, b_hi):
    """[a] + [b]"""
    lo = a_lo if b_lo == 0.0 else (b_lo if a_lo == 0.0 else dn(a_lo + b_lo))
    hi = a_hi if b_hi == 0.0 else (b_hi if a_hi == 0.0 else up(a_hi + b_hi))
    return lo, hi


@njit(cache=True)
def iv_sub(a_lo, a_hi, b_lo, b_hi):
    """[a] - [b]"""
    lo = a_lo if b_hi == 0.0 else (-b_hi if a_lo == 0.0 else dn(a_lo - b_hi))
    hi = a_hi if b_lo == 0.0 else (-b_lo if a_hi == 0.0 else up(a_hi - b_lo))
    return lo, hi


@njit(cache=True)
def iv_neg(a_lo, a_hi):
    """-[a] (exact)"""
    return -a_hi, -a_lo


@njit(cache=True)
def iv_hull(a_lo, a_hi, b_lo, b_hi):
    """smallest interval containing [a] and [b] (exact)"""
    return (a_lo if a_lo < b_lo else b_lo), (a_hi if a_hi > b_hi else b_hi)


@njit(cache=True)
def iv_mul(a_lo, a_hi, b_lo, b_hi):
    """[a] * [b], by the signs of the four ends (two products except when both intervals contain 0)"""
    if a_lo >= 0.0:
        if b_lo >= 0.0:
            return _mdn(a_lo, b_lo), _mup(a_hi, b_hi)
        if b_hi <= 0.0:
            return _mdn(a_hi, b_lo), _mup(a_lo, b_hi)
        return _mdn(a_hi, b_lo), _mup(a_hi, b_hi)
    if a_hi <= 0.0:
        if b_lo >= 0.0:
            return _mdn(a_lo, b_hi), _mup(a_hi, b_lo)
        if b_hi <= 0.0:
            return _mdn(a_hi, b_hi), _mup(a_lo, b_lo)
        return _mdn(a_lo, b_hi), _mup(a_lo, b_lo)
    if b_lo >= 0.0:
        return _mdn(a_lo, b_hi), _mup(a_hi, b_hi)
    if b_hi <= 0.0:
        return _mdn(a_hi, b_lo), _mup(a_lo, b_lo)
    l1 = _mdn(a_lo, b_hi)
    l2 = _mdn(a_hi, b_lo)
    h1 = _mup(a_lo, b_lo)
    h2 = _mup(a_hi, b_hi)
    return (l1 if l1 < l2 else l2), (h1 if h1 > h2 else h2)


@njit(cache=True)
def iv_div(a_lo, a_hi, b_lo, b_hi):
    """[a] / [b] for a divisor interval not containing 0; returns (-inf, inf) if b_lo <= 0 <= b_hi"""
    if b_lo > 0.0:
        lo = _ddn(a_lo, b_hi) if a_lo >= 0.0 else _ddn(a_lo, b_lo)
        hi = _dup(a_hi, b_lo) if a_hi >= 0.0 else _dup(a_hi, b_hi)
        return lo, hi
    if b_hi < 0.0:
        # a/b = -(a/(-b)) with -b in [-b_hi, -b_lo], -b_hi > 0
        nb_lo = -b_hi
        nb_hi = -b_lo
        lo = _ddn(a_lo, nb_hi) if a_lo >= 0.0 else _ddn(a_lo, nb_lo)
        hi = _dup(a_hi, nb_lo) if a_hi >= 0.0 else _dup(a_hi, nb_hi)
        return -hi, -lo
    return -INF, INF


@njit(cache=True)
def iv_sqr(a_lo, a_hi):
    """[a]^2 (lower end >= 0)"""
    if a_lo >= 0.0:
        lo = _mdn(a_lo, a_lo)
        hi = _mup(a_hi, a_hi)
    elif a_hi <= 0.0:
        lo = _mdn(a_hi, a_hi)
        hi = _mup(a_lo, a_lo)
    else:
        lo = 0.0
        m = -a_lo if -a_lo > a_hi else a_hi
        hi = _mup(m, m)
    return (lo if lo > 0.0 else 0.0), hi


@njit(cache=True)
def iv_sqrt(a_lo, a_hi):
    """sqrt([a]).  Rule for a negative lower end: the enclosure is of sqrt(x) for x in [max(a_lo, 0), a_hi].  This is
    valid whenever the true argument is known to be >= 0 (a square, an area, a product of nonnegative factors) and
    a_lo < 0 comes only from rounding.  If a_hi < 0 the input contradicts that knowledge and (nan, nan) is returned."""
    if a_hi < 0.0:
        return np.nan, np.nan
    if a_lo <= 0.0:
        lo = 0.0
    else:
        lo = dnp(math.sqrt(a_lo))
    hi = 0.0 if a_hi == 0.0 else up(math.sqrt(a_hi))
    return lo, hi


@njit(cache=True)
def iv_pow_int(a_lo, a_hi, n):
    """[a]^n for an integer n (n = 0 gives (1, 1); n < 0 needs 0 outside [a] and uses iv_div)"""
    if n == 0:
        return 1.0, 1.0
    if n < 0:
        pl, ph = _pow_pos(a_lo, a_hi, -n)
        return iv_div(1.0, 1.0, pl, ph)
    return _pow_pos(a_lo, a_hi, n)


@njit(cache=True)
def _pow_pos(a_lo, a_hi, n):
    """[a]^n for an integer n >= 1"""
    if n % 2 == 1:
        lo = _powlo(a_lo, n) if a_lo >= 0.0 else -_powhi(-a_lo, n)
        hi = _powhi(a_hi, n) if a_hi >= 0.0 else -_powlo(-a_hi, n)
        return lo, hi
    if a_lo >= 0.0:
        return _powlo(a_lo, n), _powhi(a_hi, n)
    if a_hi <= 0.0:
        return _powlo(-a_hi, n), _powhi(-a_lo, n)
    m = -a_lo if -a_lo > a_hi else a_hi
    return 0.0, _powhi(m, n)


@njit(cache=True)
def _powlo(x, n):
    """lower bound of x^n, x >= 0 exact, n >= 1 (binary powering; every factor is a nonnegative lower bound)"""
    r = 1.0
    b = x
    e = n
    first = True
    while e > 0:
        if e & 1:
            if first:
                r = b
                first = False
            else:
                r = _mdn(r, b)
                r = r if r > 0.0 else 0.0
        e >>= 1
        if e > 0:
            b = _mdn(b, b)
            b = b if b > 0.0 else 0.0
    return r


@njit(cache=True)
def _powhi(x, n):
    """upper bound of x^n, x >= 0 exact, n >= 1"""
    r = 1.0
    b = x
    e = n
    first = True
    while e > 0:
        if e & 1:
            if first:
                r = b
                first = False
            else:
                r = _mup(r, b)
        e >>= 1
        if e > 0:
            b = _mup(b, b)
    return r


# ----------------------------------------------------------------------------------- exp
@njit(cache=True)
def _exp_lo(x):
    """lower bound of exp(x) for a double x"""
    if x == 0.0:
        return 1.0
    if x < 0.0:
        lo, _ = expneg(-x)
        return lo
    _, ehi = expneg(x)              # exp(x) = 1/exp(-x) >= 1/ehi
    return dn(1.0 / ehi)


@njit(cache=True)
def _exp_hi(x):
    """upper bound of exp(x) for a double x"""
    if x == 0.0:
        return 1.0
    if x < 0.0:
        _, hi = expneg(-x)
        return hi
    elo, _ = expneg(x)
    if elo <= 0.0:
        return INF
    return up(1.0 / elo)


@njit(cache=True)
def iv_exp(a_lo, a_hi):
    """exp([a]) (increasing; from expneg of cert/verified.py)"""
    return _exp_lo(a_lo), _exp_hi(a_hi)


@njit(cache=True)
def iv_exp_neg(a_lo, a_hi):
    """exp(-[a]) for an argument interval in [0, inf) (decreasing; expneg of cert/verified.py).
    A negative lower end is allowed and handled by iv_exp."""
    if a_lo < 0.0:
        return iv_exp(-a_hi, -a_lo)
    if a_hi == 0.0:
        lo = 1.0
    else:
        lo, _ = expneg(a_hi)
    if a_lo == 0.0:
        hi = 1.0
    else:
        _, hi = expneg(a_lo)
    return lo, hi


# ----------------------------------------------------------------------------------- sin and cos
@njit(cache=True)
def sin_pt(x):
    """(lo, hi) with lo <= sin(x) <= hi for a double x with |x| <= 4.
    Partial sums of sum_k (-1)^k x^(2k+1)/(2k+1)!; after the terms k < K the Lagrange remainder is at most
    |x|^(2K+1)/(2K+1)! (all derivatives of sin are bounded by 1), which is the bound of the next term."""
    if x == 0.0:
        return 0.0, 0.0
    ax = abs(x)
    x2lo = dnp(ax * ax)
    x2hi = up(ax * ax)
    slo = ax                         # term k = 0 (exact)
    shi = ax
    tlo = ax
    thi = ax
    k = 0
    while True:
        d = float((2 * k + 2) * (2 * k + 3))
        tlo = _ddn(_mdn(tlo, x2lo), d)          # bounds of |x|^(2k+3)/(2k+3)!
        tlo = tlo if tlo > 0.0 else 0.0
        thi = _dup(_mup(thi, x2hi), d)
        k += 1
        if thi <= 1e-18 * ax or k >= 40:
            break
        if k % 2 == 1:
            slo = dn(slo - thi)
            shi = up(shi - tlo) if tlo > 0.0 else shi
        else:
            slo = dn(slo + tlo) if tlo > 0.0 else slo
            shi = up(shi + thi)
    # terms 0..k-1 are summed; thi bounds |x|^(2k+1)/(2k+1)!
    slo = dn(slo - thi)
    shi = up(shi + thi)
    if slo < -1.0:
        slo = -1.0
    if shi > 1.0:
        shi = 1.0
    if x < 0.0:
        return -shi, -slo
    return slo, shi


@njit(cache=True)
def cos_pt(x):
    """(lo, hi) with lo <= cos(x) <= hi for a double x with |x| <= 4 (Taylor series, Lagrange remainder as sin_pt)"""
    if x == 0.0:
        return 1.0, 1.0
    ax = abs(x)
    x2lo = dnp(ax * ax)
    x2hi = up(ax * ax)
    slo = 1.0                        # term k = 0 (exact)
    shi = 1.0
    tlo = 1.0
    thi = 1.0
    k = 0
    while True:
        d = float((2 * k + 1) * (2 * k + 2))
        tlo = _ddn(_mdn(tlo, x2lo), d)          # bounds of x^(2k+2)/(2k+2)!
        tlo = tlo if tlo > 0.0 else 0.0
        thi = _dup(_mup(thi, x2hi), d)
        k += 1
        if thi <= 1e-18 or k >= 40:
            break
        if k % 2 == 1:
            slo = dn(slo - thi)
            shi = up(shi - tlo) if tlo > 0.0 else shi
        else:
            slo = dn(slo + tlo) if tlo > 0.0 else slo
            shi = up(shi + thi)
    slo = dn(slo - thi)
    shi = up(shi + thi)
    if slo < -1.0:
        slo = -1.0
    if shi > 1.0:
        shi = 1.0
    return slo, shi


@njit(cache=True)
def iv_sin(a_lo, a_hi):
    """sin([a]) for [a] inside [-4, 4]; (-1, 1) otherwise.  On [-4, 4] the only critical points of sin are -pi/2 and
    pi/2; an interval that may contain one of them (tested against PI_LO/2 and PI_HI/2) gets the end -1 or 1, and
    the other ends come from the endpoint enclosures (sin is monotone between critical points)."""
    if not (a_lo >= -SINCOS_MAX and a_hi <= SINCOS_MAX):
        return -1.0, 1.0
    l1, h1 = sin_pt(a_lo)
    if a_hi == a_lo:
        return l1, h1
    l2, h2 = sin_pt(a_hi)
    lo = l1 if l1 < l2 else l2
    hi = h1 if h1 > h2 else h2
    if a_hi >= HALF_PI_LO and a_lo <= HALF_PI_HI:
        hi = 1.0
    if a_lo <= -HALF_PI_LO and a_hi >= -HALF_PI_HI:
        lo = -1.0
    return lo, hi


@njit(cache=True)
def iv_cos(a_lo, a_hi):
    """cos([a]) for [a] inside [-4, 4]; (-1, 1) otherwise.  Critical points on [-4, 4]: 0 (maximum 1) and -pi, pi
    (minimum -1), handled as in iv_sin."""
    if not (a_lo >= -SINCOS_MAX and a_hi <= SINCOS_MAX):
        return -1.0, 1.0
    l1, h1 = cos_pt(a_lo)
    if a_hi == a_lo:
        return l1, h1
    l2, h2 = cos_pt(a_hi)
    lo = l1 if l1 < l2 else l2
    hi = h1 if h1 > h2 else h2
    if a_lo <= 0.0 and a_hi >= 0.0:
        hi = 1.0
    if (a_hi >= PI_LO and a_lo <= PI_HI) or (a_lo <= -PI_LO and a_hi >= -PI_HI):
        lo = -1.0
    return lo, hi


# ----------------------------------------------------------------------------------- acos and atan
@njit(cache=True)
def iv_acos(a_lo, a_hi):
    """acos([a]) with the argument clipped to [-1, 1] (valid when the true argument is a cosine and ends outside
    [-1, 1] come from rounding).  acos decreases, so lo = acos_lo(a_hi) and hi = acos_hi(a_lo) (cert/verified.py;
    acos_lo(v) <= acos(v') for v' <= v, acos_hi(v) >= acos(v') for v' >= v)."""
    return acos_lo(a_hi), acos_hi(a_lo)


@njit(cache=True)
def _atan_lo_pos(x):
    """lower bound of atan(x), x >= 0"""
    if x > 1e8:
        # atan(x) = pi/2 - atan(1/x) and atan(1/x) <= 1/x
        return dn(HALF_PI_LO - up(1.0 / x))
    return atan_lo(x)


@njit(cache=True)
def _atan_hi_pos(x):
    """upper bound of atan(x), x >= 0"""
    if x == 0.0:
        return 0.0
    if x > 1e8:
        # atan(z) >= z (1 - z^2/3) >= z (1 - 2^-53) for z = 1/x < 1e-8
        zl = dn(1.0 / x)
        return up(HALF_PI_HI - dn(zl * ONE_M))
    return atan_hi(x)


@njit(cache=True)
def iv_atan(a_lo, a_hi):
    """atan([a]) (increasing, odd; atan_lo and atan_hi of cert/verified.py for 0 <= x <= 1e8)"""
    lo = _atan_lo_pos(a_lo) if a_lo >= 0.0 else -_atan_hi_pos(-a_lo)
    hi = _atan_hi_pos(a_hi) if a_hi >= 0.0 else -_atan_lo_pos(-a_hi)
    return lo, hi
