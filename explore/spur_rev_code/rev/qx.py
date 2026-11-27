"""
qx.py  (review code of the spur review; independent of mpmath and of the reviewed files)

Elementary functions for the exact-integer interval arithmetic of qiv.py (class Q: an interval is a pair of
integers that stands for [lo / 2^P, hi / 2^P]; every operation rounds outward with Python integers).

  atan_pt(fr)        enclosure of arctan of a Fraction >= 0
  pi()               enclosure of pi (Machin: 16 atan(1/5) - 4 atan(1/239))
  atan2_q1(y, x)     enclosure of the angle of the point (x, y) for Q intervals x >= 0, y >= 0, not both 0
  exp_q(x)           enclosure of exp on a Q interval
  sin_pt(fr)         enclosure of sin of a Fraction in [0, 2]
All series are alternating or positive with explicit remainder bounds.
"""
from fractions import Fraction

from qiv import Q, P, ONE


def _pt(fr):
    return Q.frac(Fraction(fr))


def _divint(q, n):
    """Q interval divided by a positive integer, rounded outward (floor and ceiling of integers)"""
    return Q(q.lo // n, -((-q.hi) // n))


def _atan_series(t):
    """enclosure of arctan on the Q interval t inside [0, 1/4]: sum (-1)^k t^(2k+1)/(2k+1).
    For every point the terms decrease in absolute value, so every partial sum differs from the limit by at most
    the next term.  The interval evaluation of a partial sum encloses the partial sum of every point."""
    assert t.lo >= 0 and t.hi <= ONE // 4
    if t.hi == 0:
        return Q(0, 0)
    t2 = t * t
    pw = t
    s = Q(0, 0)
    k = 0
    while True:
        term = _divint(pw, 2 * k + 1)
        if term.hi == 0 or term.hi < 4:           # below 2^-(P-2): stop; the remainder is at most this term
            return Q(s.lo - term.hi - 1, s.hi + term.hi + 1)
        s = s + term if k % 2 == 0 else s - term
        pw = pw * t2
        k += 1


def atan_q01(t):
    """enclosure of arctan on a Q interval inside [0, 1]: three halvings atan(t) = 2 atan(t / (1 + sqrt(1+t^2)))"""
    assert t.lo >= 0 and t.hi <= ONE
    x = t
    for _ in range(3):
        x = x / (1 + (1 + x * x).sqrt())
        if x.lo < 0:
            x = Q(0, x.hi)
    # tan(pi/32) < 0.0985 < 1/4
    r = _atan_series(x)
    return Q(8 * r.lo, 8 * r.hi)


_PI = None


def pi():
    global _PI
    if _PI is None:
        a = _atan_series(_pt(Fraction(1, 5)))
        b = _atan_series(_pt(Fraction(1, 239)))
        _PI = Q(16 * a.lo - 4 * b.hi, 16 * a.hi - 4 * b.lo)
    return _PI


def atan_pt(fr):
    fr = Fraction(fr)
    assert fr >= 0
    if fr <= 1:
        return atan_q01(_pt(fr))
    hp = pi()
    r = atan_q01(_pt(1 / fr))
    return Q((hp.lo >> 1) - r.hi - 1, -((-hp.hi) >> 1) - r.lo + 1)


def atan2_q1(y, x):
    """enclosure of atan2(y, x) for Q intervals with x >= 0, y >= 0 (first quadrant, closed), y.hi > 0 or
    x.lo > 0.  The angle increases with y and decreases with x."""
    assert x.lo >= 0 and y.lo >= 0
    hp = pi()
    half_hi = -((-hp.hi) >> 1)
    # lower end: smallest y, largest x
    if y.lo == 0:
        lo = 0
    elif x.hi == 0:
        lo = (hp.lo >> 1)
    else:
        lo = atan_pt(Fraction(y.lo, x.hi)).lo
    # upper end: largest y, smallest x
    if x.lo == 0:
        hi = half_hi
    else:
        hi = atan_pt(Fraction(y.hi, x.lo)).hi
    hi = min(hi, half_hi)
    assert lo <= hi
    return Q(lo, hi)


def _exp_pt(n):
    """enclosure of exp(n / 2^P) for an integer n (any sign)"""
    # reduction: x = n/2^P/2^k with |x| <= 1/16
    k = 0
    while (abs(n) >> k) > (ONE >> 4):
        k += 1
    x = Q(n >> k, -((-n) >> k))                    # encloses n/2^(P+k)
    s = Q(ONE, ONE)
    term = Q(ONE, ONE)
    j = 0
    while True:
        j += 1
        term = _divint(term * x, j)
        s = s + term
        m = max(abs(term.lo), abs(term.hi))
        if m < 4:
            break
    # remainder: |x| <= 1/16, so the terms after the last one sum to at most |last term| * (1/16)/(1 - 1/16)
    s = Q(s.lo - m - 2, s.hi + m + 2)
    for _ in range(k):
        s = s * s
    return s


def exp_q(x):
    a = _exp_pt(x.lo)
    b = _exp_pt(x.hi)
    return Q(a.lo, b.hi)


def sin_pt(fr):
    """enclosure of sin of a Fraction in [0, 2]: alternating series with decreasing terms (x^2 < 6)"""
    fr = Fraction(fr)
    assert 0 <= fr <= 2
    x = _pt(fr)
    x2 = x * x
    term = x
    s = Q(0, 0)
    k = 0
    while True:
        if term.hi < 4:
            return Q(s.lo - term.hi - 1, s.hi + term.hi + 1)
        s = s + term if k % 2 == 0 else s - term
        term = _divint(term * x2, (2 * k + 2) * (2 * k + 3))
        k += 1


def to_mp(q, mp):
    """the two ends as mpmath mpf numbers at the current precision of mp (for printing only)"""
    return mp.mpf(q.lo) / mp.mpf(2) ** P, mp.mpf(q.hi) / mp.mpf(2) ** P


if __name__ == '__main__':
    # self test against mpmath at 1500 bits (a library that the functions above do not use)
    import random
    import mpmath
    mpmath.mp.prec = 1500
    rnd = random.Random(11)
    two = mpmath.mpf(2)

    def inside(q, ref, tolbits=P - 60):
        lo = mpmath.mpf(q.lo) / two ** P
        hi = mpmath.mpf(q.hi) / two ** P
        assert lo <= ref <= hi, (lo, ref, hi)
        assert hi - lo < two ** (-tolbits), mpmath.nstr(hi - lo, 5)
    inside(pi(), mpmath.pi)
    for it in range(600):
        fr = Fraction(rnd.randint(0, 10 ** 9), rnd.randint(1, 10 ** 9))
        if it % 3 == 0:
            fr = Fraction(rnd.randint(0, 10 ** 6), 10 ** 6 + rnd.randint(0, 5))
        inside(atan_pt(fr), mpmath.atan(mpmath.mpf(fr.numerator) / fr.denominator))
        s = Fraction(rnd.randint(0, 2 * 10 ** 9), 10 ** 9)
        inside(sin_pt(s), mpmath.sin(mpmath.mpf(s.numerator) / s.denominator))
        e = Fraction(rnd.randint(-12 * 10 ** 9, 3 * 10 ** 9), 10 ** 9)
        q = _pt(e)
        ref = mpmath.exp(mpmath.mpf(e.numerator) / e.denominator)
        r = exp_q(q)
        lo = mpmath.mpf(r.lo) / two ** P
        hi = mpmath.mpf(r.hi) / two ** P
        assert lo <= ref <= hi and (hi - lo) < two ** (-(P - 80)) * (1 + ref), (e, lo, ref, hi)
        yy = _pt(Fraction(rnd.randint(0, 10 ** 6), 10 ** 6))
        xx = _pt(Fraction(rnd.randint(1, 10 ** 6), 10 ** 6))
        a2 = atan2_q1(yy, xx)
        ref = mpmath.atan2(mpmath.mpf(yy.lo) / two ** P, mpmath.mpf(xx.lo) / two ** P)
        assert mpmath.mpf(a2.lo) / two ** P <= ref <= mpmath.mpf(a2.hi) / two ** P + two ** (-(P - 70))
    print('qx self test passed: pi, 600 arctangents, sines, exponentials and angles inside the enclosures '
          '(reference mpmath at 1500 bits)')
