"""
ivfix.py  (independent check of the upper bound, explore/independent_checks/upper_bound)

Interval arithmetic on exact dyadic numbers, written for this check without an interval library.

An interval is a pair of Python integers (lo, hi) and stands for the real interval [lo/2^P, hi/2^P].
Every operation rounds its lower end down and its upper end up, with exact integer arithmetic
(floor division, shifts and math.isqrt), so every result contains the exact result of the operation on
every pair of points of the operands.  No floating-point operation is used.

Elementary functions (each one returns an enclosure; the remainder bounds are stated at the function):
    exp_iv   Taylor series of e^y for |y| <= 1/8 after halving, then repeated squaring
    log_iv   2*atanh((y-1)/(y+1)) for y in [3/4, 3/2) after scaling by a power of 2
    atan_iv  alternating series after two halvings atan(z) = 2 atan(z/(1+sqrt(1+z^2)))
    asin_iv  atan(x/sqrt(1-x^2)) for x^2 <= 1/2, pi/2 - atan(sqrt(1-x^2)/x) otherwise
    pi_iv    Machin's formula pi = 16 atan(1/5) - 4 atan(1/239)
The functions are monotone, so an interval argument is handled by enclosing the function at the two ends.
"""
import math
from fractions import Fraction

P = 320                      # bits after the binary point
SCALE = 1 << P


def _ceil_div(n, d):
    """ceil(n/d) for an integer n and a positive integer d"""
    return -((-n) // d)


class Iv:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError('empty interval')
        self.lo = lo
        self.hi = hi

    # ---------------------------------------------------------------- construction
    @staticmethod
    def exact(x):
        """smallest interval of the grid 2^-P that contains the rational number x (int, Fraction or decimal str)"""
        x = Fraction(x)
        n, d = x.numerator, x.denominator
        return Iv((n << P) // d, _ceil_div(n << P, d))

    def frac_lo(self):
        return Fraction(self.lo, SCALE)

    def frac_hi(self):
        return Fraction(self.hi, SCALE)

    def width(self):
        return Fraction(self.hi - self.lo, SCALE)

    def __repr__(self):
        return 'Iv[%.17g, %.17g]' % (float(self.frac_lo()), float(self.frac_hi()))

    # ---------------------------------------------------------------- arithmetic
    def __add__(a, b):
        b = _iv(b)
        return Iv(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __sub__(a, b):
        b = _iv(b)
        return Iv(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        return _iv(b) - a

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __mul__(a, b):
        b = _iv(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return Iv(min(p) >> P, -((-max(p)) >> P))          # >> is floor division by 2^P

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = _iv(b)
        if b.lo <= 0:
            raise ValueError('division by an interval that is not positive')
        nums = (a.lo << P, a.hi << P)
        lo = min(n // d for n in nums for d in (b.lo, b.hi))
        hi = max(_ceil_div(n, d) for n in nums for d in (b.lo, b.hi))
        return Iv(lo, hi)

    def __rtruediv__(a, b):
        return _iv(b) / a

    def divint(a, n):
        """division by a positive integer n"""
        if n <= 0:
            raise ValueError
        return Iv(a.lo // n, _ceil_div(a.hi, n))

    def mulint(a, n):
        """multiplication by an integer n"""
        if n >= 0:
            return Iv(a.lo * n, a.hi * n)
        return Iv(a.hi * n, a.lo * n)

    def sqr(a):
        """square; tighter than a*a when the interval contains 0"""
        if a.lo >= 0:
            return a * a
        if a.hi <= 0:
            return (-a) * (-a)
        m = max(-a.lo, a.hi)
        return Iv(0, -((-(m * m)) >> P))

    def sqrt(a):
        """square root; the lower end must be >= 0"""
        if a.lo < 0:
            raise ValueError('sqrt of an interval with a negative lower end')
        lo = math.isqrt(a.lo << P)
        n = a.hi << P
        hi = math.isqrt(n)
        if hi * hi < n:
            hi += 1
        return Iv(lo, hi)

    # ---------------------------------------------------------------- order
    def pos(a):
        """positive part (x)_+, a monotone function"""
        return Iv(max(a.lo, 0), max(a.hi, 0))

    def certainly_pos(a):
        return a.lo > 0

    def certainly_nonpos(a):
        return a.hi <= 0


def _iv(x):
    if isinstance(x, Iv):
        return x
    return Iv.exact(x)


def imin(a, b):
    return Iv(min(a.lo, b.lo), min(a.hi, b.hi))


def imax(a, b):
    return Iv(max(a.lo, b.lo), max(a.hi, b.hi))


def intersect(a, b):
    lo, hi = max(a.lo, b.lo), min(a.hi, b.hi)
    if lo > hi:
        raise ValueError('empty intersection: an enclosure is wrong')
    return Iv(lo, hi)


ONE = Iv(SCALE, SCALE)
ZERO = Iv(0, 0)


def _bound(fr):
    """symmetric interval [-x, x] around 0 with x >= the nonnegative rational fr"""
    t = _ceil_div(fr.numerator << P, fr.denominator)
    return Iv(-t, t)


# ==================================================================== exponential
_EXP_N = 60          # terms of the Taylor series; |y| <= 1/8 gives a remainder below 2^-460


def _exp_point(V):
    """enclosure of e^x for the grid point x = V/2^P"""
    x = Fraction(V, SCALE)
    k = 0
    while abs(x) > Fraction(1, 8) * (1 << k):
        k += 1
    y = Iv.exact(x / (1 << k))
    s = ONE
    term = ONE
    for n in range(1, _EXP_N + 1):
        term = (term * y).divint(n)
        s = s + term
    # |sum_{n > N} y^n/n!| <= |y|^(N+1)/(N+1)! * 1/(1 - |y|/(N+2)) <= 2 |y|^(N+1)/(N+1)!  with |y| <= 1/8
    s = s + _bound(Fraction(2, 8 ** (_EXP_N + 1) * math.factorial(_EXP_N + 1)))
    if s.lo <= 0:
        raise ValueError('exp enclosure not positive')
    for _ in range(k):
        s = s * s
    return s


def exp_iv(a):
    """enclosure of e^x over the interval a"""
    return Iv(_exp_point(a.lo).lo, _exp_point(a.hi).hi)


# ==================================================================== logarithm
_LOG_N = 80          # terms of the atanh series for |z| <= 1/5: remainder below 2*5^-163/163 < 2^-380
_LN2_N = 110         # terms for ln 2 = 2 atanh(1/3): remainder below 3^-223 < 2^-350
_cache = {}


def _atanh_series(z, N, zmax):
    """2 * sum_{n=0}^{N} z^(2n+1)/(2n+1) plus the remainder bound for |z| <= zmax < 1"""
    s = ZERO
    z2 = z * z
    zp = z
    for n in range(N + 1):
        s = s + zp.divint(2 * n + 1)
        zp = zp * z2
    s = s.mulint(2)
    # |2 sum_{n > N} z^(2n+1)/(2n+1)| <= 2 zmax^(2N+3) / ((2N+3)(1 - zmax^2))
    zmax = Fraction(zmax)
    return s + _bound(2 * zmax ** (2 * N + 3) / ((2 * N + 3) * (1 - zmax * zmax)))


def ln2_iv():
    if 'ln2' not in _cache:
        _cache['ln2'] = _atanh_series(Iv.exact(Fraction(1, 3)), _LN2_N, Fraction(1, 3))
    return _cache['ln2']


def _log_point(V):
    """enclosure of ln x for the grid point x = V/2^P > 0"""
    if V <= 0:
        raise ValueError('log of a number <= 0')
    x = Fraction(V, SCALE)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fraction(2) ** k
    while y >= Fraction(3, 2):
        y /= 2
        k += 1
    while y < Fraction(3, 4):
        y *= 2
        k -= 1
    z = (y - 1) / (y + 1)                        # exact rational, |z| <= 1/5
    if abs(z) > Fraction(1, 5):
        raise AssertionError
    s = _atanh_series(Iv.exact(z), _LOG_N, Fraction(1, 5))
    return s + ln2_iv().mulint(k)


def log_iv(a):
    return Iv(_log_point(a.lo).lo, _log_point(a.hi).hi)


def log_exact(x):
    """enclosure of ln x for a positive rational x (int or Fraction), without rounding the argument"""
    x = Fraction(x)
    if x <= 0:
        raise ValueError
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fraction(2) ** k
    while y >= Fraction(3, 2):
        y /= 2
        k += 1
    while y < Fraction(3, 4):
        y *= 2
        k -= 1
    z = (y - 1) / (y + 1)
    s = _atanh_series(Iv.exact(z), _LOG_N, Fraction(1, 5))
    return s + ln2_iv().mulint(k)


# ==================================================================== arctangent, pi, arcsine
_ATAN_N = 80         # terms for 0 <= z <= 0.21: remainder below 0.21^163/163 < 2^-373
_ATAN_ZMAX = Fraction(21, 100)


def _atan_series(z):
    """sum_{n=0}^{N} (-1)^n z^(2n+1)/(2n+1) plus the remainder bound; every point of z must lie in [0, 0.21]"""
    if z.lo < 0 or z.hi * _ATAN_ZMAX.denominator > SCALE * _ATAN_ZMAX.numerator:
        raise ValueError('atan series argument outside [0, 0.21]')
    s = ZERO
    z2 = z * z
    zp = z
    for n in range(_ATAN_N + 1):
        t = zp.divint(2 * n + 1)
        s = s + t if n % 2 == 0 else s - t
        zp = zp * z2
    # alternating series whose terms decrease for 0 <= z <= 1: |remainder| <= z^(2N+3)/(2N+3) <= 0.21^(2N+3)/(2N+3)
    return s + _bound(_ATAN_ZMAX ** (2 * _ATAN_N + 3) / (2 * _ATAN_N + 3))


def pi_iv():
    if 'pi' not in _cache:
        a = _atan_series(Iv.exact(Fraction(1, 5)))
        b = _atan_series(Iv.exact(Fraction(1, 239)))
        _cache['pi'] = a.mulint(16) - b.mulint(4)
    return _cache['pi']


def _atan_unit(z):
    """atan on an interval z inside [0, 1]: two halvings bring the argument below tan(pi/16) < 0.2"""
    for _ in range(2):
        z = z / (ONE + (ONE + z.sqr()).sqrt())
    return _atan_series(z).mulint(4)


def _atan_point(V):
    """enclosure of atan x for the grid point x = V/2^P >= 0"""
    if V < 0:
        raise ValueError
    if V == 0:
        return ZERO
    x = Iv(V, V)
    if V <= SCALE:
        return _atan_unit(x)
    return pi_iv().divint(2) - _atan_unit(ONE / x)      # atan x = pi/2 - atan(1/x) for x > 1


def atan_iv(a):
    """enclosure of atan over an interval with lower end >= 0"""
    if a.lo < 0:
        raise ValueError('atan_iv is written for nonnegative arguments')
    return Iv(_atan_point(a.lo).lo, _atan_point(a.hi).hi)


def _asin_point(V):
    """enclosure of asin x for the grid point x = V/2^P with 0 <= x <= 1"""
    if V < 0 or V > SCALE:
        raise ValueError('asin argument outside [0, 1]')
    if V == 0:
        return ZERO
    if V == SCALE:
        return pi_iv().divint(2)
    x = Iv(V, V)
    one_minus = Iv.exact(Fraction(SCALE * SCALE - V * V, SCALE * SCALE))   # 1 - x^2 > 0, enclosed from the exact value
    u = one_minus.sqrt()
    if 2 * V * V <= SCALE * SCALE:          # x^2 <= 1/2: the argument x/sqrt(1-x^2) is at most 1
        return atan_iv(x / u)
    return pi_iv().divint(2) - atan_iv(u / x)


def asin_iv(a):
    """enclosure of asin over an interval; the caller guarantees that the exact argument lies in [0, 1],
    so the ends are clipped to [0, 1] first"""
    lo = min(max(a.lo, 0), SCALE)
    hi = min(max(a.hi, 0), SCALE)
    return Iv(_asin_point(lo).lo, _asin_point(hi).hi)


# ==================================================================== conversion to doubles
def double_up(fr):
    """smallest double >= the rational number fr"""
    fr = Fraction(fr)
    x = float(fr)
    while Fraction(x) < fr:
        x = math.nextafter(x, math.inf)
    while True:
        y = math.nextafter(x, -math.inf)
        if Fraction(y) >= fr:
            x = y
        else:
            return x


def double_down(fr):
    """largest double <= the rational number fr"""
    return -double_up(-Fraction(fr))


def iv_up(a):
    """smallest double >= the upper end of the interval"""
    return double_up(a.frac_hi())


def iv_down(a):
    return double_down(a.frac_lo())
