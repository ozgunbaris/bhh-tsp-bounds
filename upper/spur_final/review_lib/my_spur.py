"""
my_spur.py  (review code; nothing imported from the reviewed files and nothing from mpmath)

The spur law of draft_spur.tex, Section 3, from the definitions, in the exact-integer interval arithmetic of
qiv.py / qx.py.  Grids 'eq' only.

  direction of a height class b:  -1 for b < ke, +1 for b >= Ny - ke, 0 otherwise
  o_b   = c_b (direction -1) or h - c_b (direction +1), c_b = (b + 1/2) h / Ny;  tau2 = (h/Ny)^2 / 12
  theta_j = c0 + j step  (exact rationals)
  row (e; a_1, .., a_{e+1}; b):  piece p = 0..e has the gap class a_{p+1}, width q_{a_{p+1}} (lower boundary of the
        class), m_p = sum of the class means of a_1..a_p, v_p = sum of their class variances
  area_p(theta) = area of {(u, v) in [m_p, m_p + q] x [o_b, o_b + h] : u^2 + v^2 <= theta^2/4 - v_p - tau2}
  R_J = 1 - exp(-sum_p area_p(theta_J)),   S_J = sum_{j<=J} (R_j - R_{j-1}) theta_j.

The area is evaluated by integration over the second coordinate v (the reviewed program integrates over the first
coordinate u), with the angle function atan2 from an arctangent series (the program uses an arcsine enclosure
that is checked with mpmath's interval sine).
"""
from fractions import Fraction

from qiv import Q
import qx
import my_classes as mc

ZERO = Q(0, 0)


def qmin(a, b):
    return Q(min(a.lo, b.lo), min(a.hi, b.hi))


def qmax(a, b):
    return Q(max(a.lo, b.lo), max(a.hi, b.hi))


def area_rect_disc(x1, x2, y1, y2, r2):
    """
    enclosure of the area of {(u, v): x1 <= u <= x2, y1 <= v <= y2, u^2 + v^2 <= r2}; Q intervals with
    0 <= x1 <= x2 and 0 < y1 < y2.
    For fixed v the set of u has the length  w(v) = min(max(sqrt((r2 - v^2)_+) - x1, 0), x2 - x1):
       w = x2 - x1          for v <= va = sqrt((r2 - x2^2)_+),
       w = sqrt(r2 - v^2) - x1   for va <= v <= vb = sqrt((r2 - x1^2)_+),
       w = 0                beyond.
    With va, vb clamped to [y1, y2]:
       area = (va - y1)(x2 - x1) + G(vb) - G(va) - x1 (vb - va),
       G(t) = (t sqrt(r2 - t^2) + r2 angle(t, sqrt(r2 - t^2))) / 2,   angle(t, s) = atan2(t, s) = arcsin(t / r).
    G is extended continuously by the constant r2 pi/4 for t >= r; it is used at points t > r only when va = vb.
    """
    assert x1.lo >= 0 and y1.lo > 0
    full = qmax(x2 - x1, ZERO) * (y2 - y1)
    if r2.hi <= 0 or (r2 - x1 * x1 - y1 * y1).hi <= 0:
        return ZERO
    if (r2 - x2 * x2 - y2 * y2).lo >= 0:
        return full

    def clampy(t):
        return qmin(qmax(t, y1), y2)

    def G(t):
        s = qmax(r2 - t * t, ZERO).sqrt()
        ang = qx.atan2_q1(t, s)
        r2p = qmax(r2, ZERO)
        v = t * s + r2p * ang
        return Q(v.lo >> 1, -((-v.hi) >> 1))
    va = clampy(qmax(r2 - x2 * x2, ZERO).sqrt())
    vb = clampy(qmax(r2 - x1 * x1, ZERO).sqrt())
    area = (va - y1) * (x2 - x1) + G(vb) - G(va) - x1 * (vb - va)
    lo = max(area.lo, 0)
    hi = min(area.hi, full.hi)
    assert lo <= hi
    return Q(lo, hi)


class Law:
    def __init__(self, h, Ng, Ny, ke, c0, step, K):
        self.h, self.Ng, self.Ny, self.ke, self.K = float(h), Ng, Ny, ke, K
        assert 1 <= ke and 2 * ke <= Ny
        self.hfr = Fraction(self.h)
        g = mc.gap_data(self.h, Ng, 1, 0)                 # one sub-class per class: the class moments
        self.q = [g['L'][a][0] for a in range(Ng)]        # lower boundaries q_a (q_0 = 0)
        assert self.q[0].lo == 0 and self.q[0].hi == 0
        self.mu = [g['mu'][a][0] for a in range(Ng)]
        self.var = [g['var'][a][0] for a in range(Ng)]
        self.theta = [Fraction(c0) + j * Fraction(step) for j in range(K + 1)]
        assert self.theta[1] > 0
        self._piece = {}
        self._row = {}

    def direction(self, b):
        if b < self.ke:
            return -1
        if b >= self.Ny - self.ke:
            return 1
        return 0

    def o_tau2(self, b):
        """exact Fractions: distance of the class midpoint from the common side, variance of the height"""
        d = self.direction(b)
        assert d != 0
        mid = Fraction(2 * b + 1, 2 * self.Ny) * self.hfr
        o = mid if d < 0 else self.hfr - mid
        tau2 = (self.hfr / self.Ny) ** 2 / 12
        return o, tau2

    def piece_areas(self, pre, cp, b):
        """list over J = 0..K of the area of piece with the gap class cp after the gap classes pre"""
        o, tau2 = self.o_tau2(b)
        key = (tuple(pre), cp, o)
        if key in self._piece:
            return self._piece[key]
        res = [ZERO] * (self.K + 1)
        if cp > 0:
            m = ZERO
            v = ZERO
            for c in pre:
                m = m + self.mu[c]
                v = v + self.var[c]
            x1 = m
            x2 = m + self.q[cp]
            y1 = Q.frac(o)
            y2 = Q.frac(o + self.hfr)
            for J in range(1, self.K + 1):
                r2 = Q.frac(self.theta[J] ** 2 / 4 - tau2) - v
                res[J] = area_rect_disc(x1, x2, y1, y2, r2)
        self._piece[key] = res
        return res

    def row(self, cs, b):
        """(Qc, R, S): lists over J = 0..K of Q enclosures of 1 - R_J, R_J, S_J for the row (e; cs; b), e = len(cs)-1"""
        o, _ = self.o_tau2(b)
        key = (tuple(cs), o)
        if key in self._row:
            return self._row[key]
        parts = [self.piece_areas(cs[:p], cs[p], b) for p in range(len(cs))]
        one = Q.frac(1)
        R = [ZERO]
        S = [ZERO]
        Qc = [one]
        for J in range(1, self.K + 1):
            ar = ZERO
            for pa in parts:
                ar = ar + pa[J]
            if ar.lo == 0 and ar.hi == 0:
                ex = one                                   # all pieces are empty or outside the disc: R_J = 0
            else:
                ex = qx.exp_q(-ar)
                ex = Q(max(ex.lo, 0), min(ex.hi, one.hi))  # exp(-area) lies in [0, 1]
            Rj = one - ex
            R.append(Rj)
            Qc.append(ex)
            dR = Rj - R[-2]
            dR = Q(max(dR.lo, 0), max(dR.hi, 0))           # R_J is nondecreasing in J
            S.append(S[-1] + dR * self.theta[J])
        self._row[key] = (Qc, R, S)
        return Qc, R, S


def row_index(Ng, ke, Ny, e, cs, b):
    """the row index documented in the docstring of ub_classes.make_spur, computed here from (e; cs; b):
    ((soff[e] + code) * nb + bidx), soff[e] = sum_{i<e} Ng^(i+1), code = big-endian code of cs, nb = 2 ke,
    bidx = b for b < ke and ke + (Ny - 1 - b) for b >= Ny - ke"""
    assert len(cs) == e + 1
    soff = sum(Ng ** (i + 1) for i in range(e))
    code = 0
    for c in cs:
        code = code * Ng + c
    if b < ke:
        bidx = b
    else:
        assert b >= Ny - ke
        bidx = ke + (Ny - 1 - b)
    return (soff + code) * (2 * ke) + bidx


if __name__ == '__main__':
    # self test of the area against a numerical integral over u (mpmath quadrature; test code only)
    import math
    import random
    import mpmath
    mpmath.mp.dps = 40
    rnd = random.Random(5)
    worst = 0.0
    n = 0
    for it in range(300):
        x1 = Fraction(rnd.randint(0, 2000), 1000)
        x2 = x1 + Fraction(rnd.randint(1, 2000), 1000)
        y1 = Fraction(rnd.randint(1, 2000), 1000)
        y2 = y1 + Fraction(rnd.randint(1, 2500), 1000)
        r2 = Fraction(rnd.randint(1, 16000), 1000)
        a = area_rect_disc(Q.frac(x1), Q.frac(x2), Q.frac(y1), Q.frac(y2), Q.frac(r2))
        fx1, fx2, fy1, fy2, fr2 = [mpmath.mpf(t.numerator) / t.denominator for t in (x1, x2, y1, y2, r2)]

        def ell(u):
            t = fr2 - u * u
            s = mpmath.sqrt(t) if t > 0 else mpmath.mpf(0)
            return min(max(s - fy1, 0), fy2 - fy1)
        pts = sorted(set([fx1, fx2] + [p for p in (mpmath.sqrt(max(fr2 - fy2 ** 2, 0)), mpmath.sqrt(max(fr2 - fy1 ** 2, 0)))
                                       if fx1 < p < fx2]))
        ref = mpmath.quad(ell, pts)
        lo = mpmath.mpf(a.lo) / mpmath.mpf(2) ** 320
        hi = mpmath.mpf(a.hi) / mpmath.mpf(2) ** 320
        worst = max(worst, float(abs(ref - lo)), float(abs(ref - hi)))
        if ref > 0 and ref < (fx2 - fx1) * (fy2 - fy1):
            n += 1
    print('my_spur self test: 300 areas (%d partial cuts) against quadrature over the other coordinate, largest '
          'difference %.2e' % (n, worst))
