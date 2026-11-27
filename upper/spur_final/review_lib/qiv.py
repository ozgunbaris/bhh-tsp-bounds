"""
qiv.py  (review code, independent of mpmath and of the reviewed files)

Rigorous interval arithmetic with exact integers.  An interval is a pair of integers (lo, hi) that stands for
[lo / 2^P, hi / 2^P].  Every operation rounds the lower end downward and the upper end upward with Python integer
arithmetic, so every result contains the exact result for all points of the operands.

Functions: add, sub, mul, div, sqrt for nonnegative intervals, and ln of a positive rational number from the
series ln(x) = 2 atanh(z), z = (x-1)/(x+1), with an explicit bound of the remainder.
"""
from fractions import Fraction
from math import isqrt

P = 320                      # binary digits after the point
ONE = 1 << P


class Q:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo = lo
        self.hi = hi

    # ---------------------------------------------------------------- constructors
    @staticmethod
    def frac(x):
        x = Fraction(x)
        n, d = x.numerator, x.denominator
        lo = (n << P) // d
        hi = -((-(n << P)) // d)
        return Q(lo, hi)

    @staticmethod
    def flt(x):
        """exact value of a Python float"""
        return Q.frac(Fraction(x))

    # ---------------------------------------------------------------- arithmetic
    def __add__(self, o):
        o = _q(o)
        return Q(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.hi, -self.lo)

    def __sub__(self, o):
        o = _q(o)
        return Q(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return _q(o) - self

    def __mul__(self, o):
        o = _q(o)
        c = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        lo = min(c) >> P                      # floor
        hi = -((-max(c)) >> P)                # ceiling
        return Q(lo, hi)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = _q(o)
        if not (o.lo > 0 or o.hi < 0):
            raise ZeroDivisionError('interval contains 0')
        c = []
        for n in (self.lo, self.hi):
            for d in (o.lo, o.hi):
                c.append(Fraction(n, d))
        lo = min(c)
        hi = max(c)
        lo_i = (lo.numerator << P) // lo.denominator
        hi_i = -((-(hi.numerator << P)) // hi.denominator)
        return Q(lo_i, hi_i)

    def __rtruediv__(self, o):
        return _q(o) / self

    def sqrt(self):
        if self.lo < 0:
            raise ValueError('sqrt of an interval with negative points')
        lo = isqrt(self.lo << P)              # floor(sqrt(lo * 2^P)) = floor(sqrt(lo/2^P) * 2^P)
        t = self.hi << P
        s = isqrt(t)
        hi = s if s * s == t else s + 1
        return Q(lo, hi)

    # ---------------------------------------------------------------- inspection
    def lo_frac(self):
        return Fraction(self.lo, ONE)

    def hi_frac(self):
        return Fraction(self.hi, ONE)

    def width(self):
        return Fraction(self.hi - self.lo, ONE)

    def mid_float(self):
        return float(Fraction(self.lo + self.hi, 2 * ONE))

    def positive(self):
        return self.lo > 0

    def __repr__(self):
        return 'Q[%r, +%.3e]' % (float(self.lo_frac()), float(self.width()))


def _q(x):
    if isinstance(x, Q):
        return x
    if isinstance(x, (int, Fraction)):
        return Q.frac(x)
    raise TypeError('only Q, int and Fraction (a float must be converted with Q.flt)')


def qmin(a, b):
    return Q(min(a.lo, b.lo), min(a.hi, b.hi))


# ---------------------------------------------------------------------- logarithm
def _atanh_frac(z, extra=24):
    """enclosure of atanh(z) for a Fraction z with 0 <= z <= 1/3; returns Q"""
    assert 0 <= z <= Fraction(1, 3)
    if z == 0:
        return Q(0, 0)
    z2 = z * z
    lo = 0
    hi = 0
    k = 0
    zp = z                                    # z^(2k+1), exact
    # the terms are positive; remainder after the term k is at most z^(2k+3) / ((2k+3)(1-z^2))
    while True:
        term = zp / (2 * k + 1)
        lo += (term.numerator << P) // term.denominator
        hi += -((-(term.numerator << P)) // term.denominator)
        zp = zp * z2
        rem = zp / ((2 * k + 3) * (1 - z2))
        if rem * (1 << (P + extra)) < 1:
            hi += -((-(rem.numerator << P)) // rem.denominator)
            break
        k += 1
    return Q(lo, hi)


_LN2 = None


def ln2():
    global _LN2
    if _LN2 is None:
        a = _atanh_frac(Fraction(1, 3))       # ln 2 = 2 atanh(1/3)
        _LN2 = Q(2 * a.lo, 2 * a.hi)
    return _LN2


def ln_frac(x):
    """enclosure of ln(x) for a Fraction x > 0"""
    x = Fraction(x)
    assert x > 0
    if x == 1:
        return Q(0, 0)
    # reduction: x = y * 2^e with 2/3 <= y <= 4/3
    e = 0
    y = x
    while y > Fraction(4, 3):
        y /= 2
        e += 1
    while y < Fraction(2, 3):
        y *= 2
        e -= 1
    z = (y - 1) / (y + 1)                     # |z| <= 1/5
    if z >= 0:
        a = _atanh_frac(z)
        r = Q(2 * a.lo, 2 * a.hi)
    else:
        a = _atanh_frac(-z)
        r = Q(-2 * a.hi, -2 * a.lo)
    if e:
        l2 = ln2()
        r = r + Q(e * l2.lo, e * l2.hi) if e > 0 else r + Q(e * l2.hi, e * l2.lo)
    return r


def double_up_bounds(q):
    """(dlo, dhi): the largest double <= lower end and the smallest double >= upper end of the Q interval"""
    import math
    lo = q.lo_frac()
    hi = q.hi_frac()
    f = float(lo)
    while Fraction(f) > lo:
        f = math.nextafter(f, -math.inf)
    while Fraction(math.nextafter(f, math.inf)) <= lo:
        f = math.nextafter(f, math.inf)
    g = float(hi)
    while Fraction(g) < hi:
        g = math.nextafter(g, math.inf)
    while Fraction(math.nextafter(g, -math.inf)) >= hi:
        g = math.nextafter(g, -math.inf)
    return f, g


if __name__ == '__main__':
    # self test against mpmath (500 digits) and against the decimal module
    import mpmath
    import decimal
    import random
    mpmath.mp.prec = 1200
    decimal.getcontext().prec = 150
    rnd = random.Random(7)
    worst = 0
    for it in range(400):
        num = rnd.randint(1, 10 ** rnd.randint(1, 9))
        den = rnd.randint(1, 10 ** rnd.randint(1, 9))
        x = Fraction(num, den)
        q = ln_frac(x)
        ref = mpmath.log(mpmath.mpf(num) / den)
        lo = mpmath.mpf(q.lo) / mpmath.mpf(2) ** P
        hi = mpmath.mpf(q.hi) / mpmath.mpf(2) ** P
        assert lo <= ref <= hi, (x, lo, ref, hi)
        dref = (decimal.Decimal(num) / decimal.Decimal(den)).ln()
        dlo = decimal.Decimal(q.lo) / (decimal.Decimal(2) ** P)
        dhi = decimal.Decimal(q.hi) / (decimal.Decimal(2) ** P)
        assert abs(dref - dlo) < decimal.Decimal(10) ** -90 and abs(dref - dhi) < decimal.Decimal(10) ** -90
        worst = max(worst, q.hi - q.lo)
        # arithmetic
        a = Q.frac(Fraction(rnd.randint(-10 ** 6, 10 ** 6), rnd.randint(1, 10 ** 6)))
        b = Q.frac(Fraction(rnd.randint(1, 10 ** 6), rnd.randint(1, 10 ** 6)))
        for (r, rr) in ((a + b, a.lo_frac() + b.lo_frac()), (a - b, a.lo_frac() - b.lo_frac()),
                        (a * b, a.lo_frac() * b.lo_frac()), (a / b, a.lo_frac() / b.lo_frac())):
            assert r.lo_frac() <= rr <= r.hi_frac() and r.width() < Fraction(1, 2 ** (P - 80))
        s = b.sqrt()
        assert s.lo_frac() ** 2 <= b.lo_frac() and s.hi_frac() ** 2 >= b.hi_frac() and s.width() < Fraction(1, 2 ** (P - 80))
    print('qiv self test passed: 400 logarithms inside the enclosure (mpmath 1200 bits, decimal 150 digits); '
          'largest width of a logarithm enclosure = %d units of 2^-%d' % (worst, P))
