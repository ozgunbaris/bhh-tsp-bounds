"""
ub_classes.py

Classes of gaps and heights for the strip rule, with rigorous bounds for the class probabilities and the
class moments.

Setting.  Strip of height h, Poisson intensity 1.  h is an exact double (for "h^2 = 3" the strip height is the
double nearest to sqrt(3); every h > 0 gives a valid bound, so no error is made).  A gap G has the exponential
law with rate h, a height Y is uniform on [0, h).

Gap classes [q_a, q_{a+1}), a = 0..Ng-1, q_0 = 0, q_Ng = +infinity.
Height classes [t_b, t_{b+1}), b = 0..Ny-1, t_0 = 0, t_Ny = h.

The class boundaries are real numbers defined by exact formulas (they are not doubles):
  ggrid 'eq'        survival s_a = P(G >= q_a) = 1 - a/Ng,  q_a = -ln(s_a)/h              (equal probabilities)
  ggrid 'pow:TH'    s_a = (1 - a/Ng)^TH,  q_a = -TH ln(1 - a/Ng)/h   (TH decimal string, read as exact rational)
  ggrid 'uni:Q'     q_a = a*Q/(Ng-1)/h for a <= Ng-1                  (equal widths up to Q/h, then the tail)
  ggrid 'list:c1,c2,...'  q_a = c_a/h, explicit increasing decimal strings c_1 < ... < c_{Ng-1}  (c = h*q)
  ygrid 'eq'        t_b = b*h/Ny
  ygrid 'list:u1,u2,...'  t_b = u_b*h, explicit increasing decimal strings in (0,1)

Every quantity is enclosed with mpmath interval arithmetic (context iv, PREC bits) starting from the exact
inputs (h as a double, rationals), and the enclosure is then rounded outward to doubles.

Formulas (class [L, U) of the exponential law with rate h, d = U - L, sL = exp(-hL), sU = exp(-hU), p = sL - sU):
  mean     = L + 1/h - d*sU/p
  variance = 1/h^2 - d^2*sL*sU/p^2
  last class (U = infinity): p = sL, mean = L + 1/h, variance = 1/h^2
Uniform law on [t, t'): mean (t+t')/2, variance (t'-t)^2/12, probability (t'-t)/h.

Sub-classes (parameters sub = m >= 1 and tail = T >= 0).  The cost bound of an edge may use a finer partition
than the rule.  Every gap class is split into m sub-classes of equal conditional probability (survival values
s_a - (s_a - s_{a+1}) i/m, i = 0..m), and every height class into m sub-intervals of equal width.  If T > 0,
the last (unbounded) gap class [q, infinity) is split instead into T sub-classes with the survival values
s*(1 - j/T)^3, j = 0..T (conditional probabilities (1-j/T)^3 - (1-(j+1)/T)^3; the last sub-class is unbounded).
Given the classes, the sub-class indices are independent with these conditional probabilities.  make_classes
returns the moments and conditional probabilities of the sub-classes: nsg[a] sub-classes of gap class a with
gsm, gsv, gsw (mean, variance, conditional probability), and for the heights dms (distances of the sub-interval
midpoints) and yvs (variances).  With m = 1 and T = 0 they are the class moments.
"""
import math
from fractions import Fraction

import mpmath
import numpy as np
from mpmath import iv

PREC = 200
WIDEN_BITS = 190


def _widen(x):
    """the interval x widened outward by the relative amount 2^-WIDEN_BITS at both ends.
    The interval logarithm and exponential of mpmath round an approximation with 20 extra bits and do not add
    its error, so their results are not proven enclosures.  A review of 24 November 2026 measured a deficit of
    at most 8.9e-6 units of the last place at 200 bits (relative 2^-217).  The tables of this module assume
    that the relative error of both functions at PREC bits is below 2^-WIDEN_BITS."""
    one = iv.mpf(1)
    eps = one / (iv.mpf(2) ** WIDEN_BITS)
    return x * (one + iv.mpf([-1, 1]) * eps)


def iv_log(x):
    return _widen(iv.log(x))


def iv_exp(x):
    return _widen(iv.exp(x))


def _raw_to_mpf(raw):
    old = mpmath.mp.prec
    mpmath.mp.prec = max(old, PREC + 64)
    try:
        return mpmath.mpf(raw)
    finally:
        mpmath.mp.prec = old


def f_up(x):
    """a double > upper end of the interval x (x: iv.mpf): the smallest double >= the upper end, then one more
    step upward.  The extra step makes the result independent of errors of the interval functions that are
    far below one unit in the last place of a double."""
    old = mpmath.mp.prec
    mpmath.mp.prec = PREC + 64
    try:
        hi = mpmath.mpf(x._mpi_[1])
        f = float(hi)
        while mpmath.mpf(f) < hi:
            f = math.nextafter(f, math.inf)
        if hi == 0:
            return 0.0 if f == 0.0 else f
        return math.nextafter(f, math.inf)
    finally:
        mpmath.mp.prec = old


def f_dn(x):
    """a double < lower end of the interval x (x: iv.mpf), with one extra step downward (see f_up)"""
    old = mpmath.mp.prec
    mpmath.mp.prec = PREC + 64
    try:
        lo = mpmath.mpf(x._mpi_[0])
        f = float(lo)
        while mpmath.mpf(f) > lo:
            f = math.nextafter(f, -math.inf)
        if lo == 0:
            return 0.0 if f == 0.0 else f
        return math.nextafter(f, -math.inf)
    finally:
        mpmath.mp.prec = old


def iv_frac(fr):
    """interval enclosure of a Fraction"""
    fr = Fraction(fr)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def gap_boundaries(h, Ng, ggrid):
    """
    returns (q, s): lists of length Ng+1 of iv enclosures of the boundaries q_a and of s_a = exp(-h q_a);
    q[Ng] is None (infinity) and s[Ng] = 0.
    """
    iv.prec = PREC
    hI = iv.mpf(h)
    q = [iv.mpf(0)]
    s = [iv.mpf(1)]
    kind = ggrid.split(':')[0]
    arg = ggrid.split(':', 1)[1] if ':' in ggrid else ''
    if kind == 'eq':
        for a in range(1, Ng):
            sa = iv_frac(Fraction(Ng - a, Ng))
            s.append(sa)
            q.append(-iv_log(sa) / hI)
    elif kind == 'pow':
        th = iv_frac(Fraction(arg))
        for a in range(1, Ng):
            la = iv_log(iv_frac(Fraction(Ng - a, Ng)))
            s.append(iv_exp(th * la))
            q.append(-th * la / hI)
    elif kind == 'uni':
        Q = iv_frac(Fraction(arg))
        for a in range(1, Ng):
            c = Q * iv.mpf(a) / iv.mpf(Ng - 1)
            q.append(c / hI)
            s.append(iv_exp(-c))
    elif kind == 'list':
        cs = [Fraction(t) for t in arg.split(',')]
        if len(cs) != Ng - 1:
            raise ValueError('list grid needs Ng-1 values')
        for a in range(1, Ng):
            if not (cs[a - 1] > (cs[a - 2] if a >= 2 else 0)):
                raise ValueError('list grid must be increasing and positive')
            c = iv_frac(cs[a - 1])
            q.append(c / hI)
            s.append(iv_exp(-c))
    else:
        raise ValueError('unknown gap grid ' + ggrid)
    q.append(None)
    s.append(iv.mpf(0))
    return q, s


def height_boundaries(h, Ny, ygrid):
    """returns (t, u): iv enclosures of t_b = u_b*h and the exact fractions u_b, b = 0..Ny"""
    iv.prec = PREC
    hI = iv.mpf(h)
    kind = ygrid.split(':')[0]
    arg = ygrid.split(':', 1)[1] if ':' in ygrid else ''
    if kind == 'eq':
        u = [Fraction(b, Ny) for b in range(Ny + 1)]
    elif kind == 'list':
        inner = [Fraction(t) for t in arg.split(',')]
        if len(inner) != Ny - 1:
            raise ValueError('list grid needs Ny-1 values')
        u = [Fraction(0)] + inner + [Fraction(1)]
        for b in range(Ny):
            if not u[b] < u[b + 1]:
                raise ValueError('height grid must be increasing in (0,1)')
    else:
        raise ValueError('unknown height grid ' + ygrid)
    t = [iv_frac(x) * hI for x in u]
    return t, u


def make_classes(h, Ng, Ny, ggrid='eq', ygrid='eq', sub=1, tail=0):
    """
    Returns a dict of numpy arrays (doubles, rounded outward):
      pg_lo, pg_up   gap class probabilities
      gm_lo, gm_up   gap class means
      gv_lo, gv_up   gap class variances
      py_lo, py_up   height class probabilities
      ym_lo, ym_up   height class midpoints
      yv_lo, yv_up   height class variances
      dmid_up[b,b']  upper bounds of |mid_b - mid_b'|
      dmid_lo[b,b']  lower bounds of |mid_b - mid_b'|
      q_float, t_float   boundaries rounded to nearest double (for simulation only; not part of any proof)
    and the interval objects in 'iv' for independent checks.
    """
    iv.prec = PREC
    h = float(h)
    if not (h > 0.0 and math.isfinite(h)):
        raise ValueError('h must be a positive double')
    hI = iv.mpf(h)
    q, s = gap_boundaries(h, Ng, ggrid)
    t, u = height_boundaries(h, Ny, ygrid)
    inv_h = 1 / hI
    inv_h2 = inv_h * inv_h
    pg, gm, gv = [], [], []
    for a in range(Ng):
        if a == Ng - 1:
            p = s[a]
            mean = q[a] + inv_h
            var = inv_h2
        else:
            p = s[a] - s[a + 1]
            d = q[a + 1] - q[a]
            if not (p.a > 0 and d.a > 0):
                raise ValueError('gap class %d is empty or not resolved' % a)
            mean = q[a] + inv_h - d * s[a + 1] / p
            var = inv_h2 - d * d * s[a] * s[a + 1] / (p * p)
        pg.append(p)
        gm.append(mean)
        gv.append(var)
    py, ym, yv = [], [], []
    for b in range(Ny):
        py.append(iv_frac(u[b + 1] - u[b]))
        ym.append((t[b] + t[b + 1]) / 2)
        dlt = t[b + 1] - t[b]
        yv.append(dlt * dlt / 12)
    out = {
        'h': h, 'Ng': Ng, 'Ny': Ny, 'ggrid': ggrid, 'ygrid': ygrid,
        'pg_lo': np.array([f_dn(x) for x in pg]), 'pg_up': np.array([f_up(x) for x in pg]),
        'gm_lo': np.array([f_dn(x) for x in gm]), 'gm_up': np.array([f_up(x) for x in gm]),
        'gv_lo': np.array([max(0.0, f_dn(x)) for x in gv]), 'gv_up': np.array([f_up(x) for x in gv]),
        'py_lo': np.array([f_dn(x) for x in py]), 'py_up': np.array([f_up(x) for x in py]),
        'ym_lo': np.array([f_dn(x) for x in ym]), 'ym_up': np.array([f_up(x) for x in ym]),
        'yv_lo': np.array([f_dn(x) for x in yv]), 'yv_up': np.array([f_up(x) for x in yv]),
    }
    dmu = np.zeros((Ny, Ny))
    dml = np.zeros((Ny, Ny))
    for b in range(Ny):
        for c in range(Ny):
            if b == c:
                continue
            dd = ym[b] - ym[c] if b > c else ym[c] - ym[b]      # positive interval
            dmu[b, c] = f_up(dd)
            dml[b, c] = max(0.0, f_dn(dd))
    out['dmid_up'] = dmu
    out['dmid_lo'] = dml
    # ---- sub-classes
    m = int(sub)
    T = int(tail)
    if m < 1 or T < 0:
        raise ValueError('sub must be >= 1 and tail >= 0')
    width = max(m, T)
    nsg = np.zeros(Ng, dtype=np.int64)
    gsm = [[None] * width for _ in range(Ng)]
    gsv = [[None] * width for _ in range(Ng)]
    gsw = [[None] * width for _ in range(Ng)]
    for a in range(Ng):
        sa, sb = s[a], s[a + 1]
        if a == Ng - 1 and T > 0:
            n = T
            sig = [iv_frac(Fraction(T - j, T) ** 3) for j in range(T)] + [iv.mpf(0)]
            ss = [sa * sig[j] for j in range(T)] + [iv.mpf(0)]
            ww = [iv_frac(Fraction(T - j, T) ** 3 - Fraction(T - j - 1, T) ** 3) for j in range(T)]
        else:
            n = m
            ss = [sa - (sa - sb) * iv.mpf(i) / iv.mpf(m) for i in range(m)] + [sb]
            ww = [iv_frac(Fraction(1, m)) for _ in range(m)]
        nsg[a] = n
        qq = [q[a]] + [(-iv_log(ss[i]) / hI) for i in range(1, n)] + [q[a + 1]]
        for i in range(n):
            if n == 1:
                mean, var = gm[a], gv[a]
            elif a == Ng - 1 and i == n - 1:
                mean = qq[i] + inv_h
                var = inv_h2
            else:
                p = ss[i] - ss[i + 1]
                d = qq[i + 1] - qq[i]
                if not (p.a > 0 and d.a > 0):
                    raise ValueError('gap sub-class (%d,%d) is empty or not resolved' % (a, i))
                mean = qq[i] + inv_h - d * ss[i + 1] / p
                var = inv_h2 - d * d * ss[i] * ss[i + 1] / (p * p)
            gsm[a][i] = mean
            gsv[a][i] = var
            gsw[a][i] = ww[i]

    def arr(rows, fn, fill=0.0):
        return np.array([[fn(x) if x is not None else fill for x in row] for row in rows])
    out['sub'] = m
    out['tail'] = T
    out['nsg'] = nsg
    out['gsm_lo'] = arr(gsm, f_dn)
    out['gsm_up'] = arr(gsm, f_up)
    out['gsv_lo'] = arr(gsv, lambda x: max(0.0, f_dn(x)))
    out['gsv_up'] = arr(gsv, f_up)
    out['gsw_lo'] = arr(gsw, f_dn)
    out['gsw_up'] = arr(gsw, f_up)
    ysm = [[None] * m for _ in range(Ny)]
    ysv = [[None] * m for _ in range(Ny)]
    for b in range(Ny):
        dlt = (t[b + 1] - t[b]) / iv.mpf(m)
        for i in range(m):
            ysm[b][i] = t[b] + (iv.mpf(2 * i + 1) / 2) * dlt
            ysv[b][i] = dlt * dlt / 12
    out['yvs_lo'] = np.array([[f_dn(x) for x in row] for row in ysv])
    out['yvs_up'] = np.array([[f_up(x) for x in row] for row in ysv])
    dsu = np.zeros((Ny, m, Ny, m))
    dsl = np.zeros((Ny, m, Ny, m))
    if ygrid.split(':')[0] == 'eq':
        # mid differences are integer multiples of h/(Ny*m); equal integers give identical doubles
        unit = hI / iv.mpf(Ny * m)
        cache_u = {0: 0.0}
        cache_l = {0: 0.0}
        for n in range(1, Ny * m):
            val = iv.mpf(n) * unit
            cache_u[n] = f_up(val)
            cache_l[n] = max(0.0, f_dn(val))
        for b in range(Ny):
            for i in range(m):
                for c in range(Ny):
                    for j in range(m):
                        n = abs((b * m + i) - (c * m + j))
                        dsu[b, i, c, j] = cache_u[n]
                        dsl[b, i, c, j] = cache_l[n]
    else:
        for b in range(Ny):
            for i in range(m):
                for c in range(Ny):
                    for j in range(m):
                        if (b, i) == (c, j):
                            continue
                        dd = ysm[b][i] - ysm[c][j]
                        if (b, i) < (c, j):
                            dd = -dd
                        dsu[b, i, c, j] = f_up(dd)
                        dsl[b, i, c, j] = max(0.0, f_dn(dd))
    out['dms_up'] = dsu
    out['dms_lo'] = dsl
    out['q_float'] = np.array([float(mpmath.mpf(x._mpi_[0])) for x in q[:Ng]] + [math.inf])
    out['t_float'] = np.array([float(mpmath.mpf(x._mpi_[0])) for x in t])
    out['iv'] = {'h': hI, 'q': q, 's': s, 't': t, 'u': u, 'pg': pg, 'gm': gm, 'gv': gv, 'py': py, 'ym': ym, 'yv': yv,
                 'gsm': gsm, 'gsv': gsv, 'gsw': gsw, 'ysm': ysm, 'ysv': ysv}
    # sanity: the enclosures must be narrow
    for name in ('pg', 'gm', 'gv', 'py', 'ym', 'yv'):
        lo = out[name[:2] + '_lo']
        hi = out[name[:2] + '_up']
        if not np.all(hi >= lo):
            raise AssertionError('enclosure order ' + name)
        if not np.all(hi - lo <= 1e-12 * (1.0 + np.abs(hi))):
            raise AssertionError('enclosure too wide for ' + name)
    return out


# ------------------------------------------------------------------------------------------- spur classes
"""
Spur classes (see draft_spur.tex).  The designated point P of a strip has the height class b.  Its direction is
down (lower neighbouring strip) for b < ke and up for b >= Ny - ke; the other classes have no spur.  Let o be
the distance of the midpoint of the class b from the common side with that neighbouring strip and tau2 the
variance of the height in the class.  The following gaps have the classes c_0, c_1, ..., c_e.  Piece p
(0 <= p <= e) is the rectangle (0, q_{c_p}] x [0, h) of the neighbouring strip, with first coordinates measured
from the p-th point after P and second coordinates measured from the common side.  A point zeta = (x, y) of
piece p has the bound cost
        2 sqrt( (m_p + x)^2 + v_p + (o + y)^2 + tau2 ),      m_p, v_p = sums of the class means and class
                                                            variances of c_0, ..., c_{p-1}.
C is the smallest bound cost of a point of the neighbouring Poisson process in the pieces.  With the thresholds
gam_j = c0 + j*step, j = 1..K, the spur class is the smallest j with C <= gam_j.  The set of the points of piece
p with bound cost <= gam is the part of the disc of radius sqrt(gam^2/4 - v_p - tau2) about the origin in the
rectangle [m_p, m_p + q_{c_p}] x [o, o + h], so
        R_J = P(C <= gam_J) = 1 - exp(-(sum over the pieces of these areas)),
        S_J = sum_{j <= J} (R_j - R_{j-1}) gam_j .
make_spur returns upper bounds of (1 - R_J, R_J, S_J) as doubles.
"""


def _lo(x):
    return iv.mpf(x.a)


def _hi(x):
    return iv.mpf(x.b)


def iv_min(x, y):
    return iv.mpf([min(x.a, y.a), min(x.b, y.b)])


def iv_max(x, y):
    return iv.mpf([max(x.a, y.a), max(x.b, y.b)])


def iv_sin(x):
    return _widen(iv.sin(x))


def iv_asin(x):
    """enclosure of arcsin on an interval inside [0, 1].  The end points are candidates from mpmath.asin moved
    outward; each candidate is VERIFIED with the interval sine, which is increasing on [0, pi/2]: a lower
    candidate c is accepted when sin(c) <= lower end of x, an upper candidate when sin(c) >= upper end of x.
    So the result does not rest on the accuracy of mpmath.asin."""
    zero = iv.mpf(0)
    one = iv.mpf(1)
    if not (x.a >= 0 and x.b <= 1):
        raise ValueError('iv_asin needs an interval inside [0, 1]')
    half_pi_lo = _lo(iv.pi / 2)
    half_pi_hi = _hi(iv.pi / 2)
    old = mpmath.mp.prec
    mpmath.mp.prec = PREC - 16
    try:
        al = mpmath.asin(mpmath.mpf(x._mpi_[0]))
        ah = mpmath.asin(mpmath.mpf(x._mpi_[1]))
    finally:
        mpmath.mp.prec = old
    # lower end
    if x.a == 0:
        lo = zero
    else:
        lo = None
        for bits in range(150, 40, -8):
            d = one / (iv.mpf(2) ** bits)
            c = _lo(iv.mpf(al) * (one - d) - d)
            if c.a <= 0:
                lo = zero
                break
            if c.b <= half_pi_lo.a and iv_sin(c).b <= x.a:
                lo = c
                break
        if lo is None:
            raise ArithmeticError('iv_asin: lower end not verified')
    # upper end
    hi = None
    for bits in range(150, 40, -8):
        d = one / (iv.mpf(2) ** bits)
        c = _hi(iv.mpf(ah) * (one + d) + d)
        if c.b >= half_pi_lo.a:
            hi = half_pi_hi                      # arcsin <= pi/2
            break
        if iv_sin(c).a >= x.b:
            hi = c
            break
    if hi is None:
        raise ArithmeticError('iv_asin: upper end not verified')
    return iv.mpf([lo.a, hi.b])


def iv_rect_disc_area(x1, x2, y1, y2, r2):
    """enclosure of the area of {(u, v): x1 <= u <= x2, y1 <= v <= y2, u^2 + v^2 <= r2} for intervals with
    0 <= x1 <= x2 and 0 < y1 <= y2.  Formula: with f(u) = sqrt(r2 - u^2) the area is the integral over [x1, x2]
    of min(max(f(u) - y1, 0), y2 - y1).  Let ua and ub be sqrt(r2 - y2^2) and sqrt(r2 - y1^2) (0 if negative),
    both clamped to [x1, x2].  Then
        area = (ua - x1)(y2 - y1) + P(ub) - P(ua) - y1 (ub - ua),   P(t) = (t sqrt(r2 - t^2) + r2 asin(t/r))/2.
    Every function in this formula is continuous, so the interval evaluation encloses the exact value."""
    zero = iv.mpf(0)
    one = iv.mpf(1)
    if not (x1.a >= 0 and y1.a > 0 and (x2 - x1).b >= 0 and (y2 - y1).a > 0):
        raise ValueError('iv_rect_disc_area: arguments out of range')
    full = iv_max(x2 - x1, zero) * (y2 - y1)
    if r2.b <= 0 or (r2 - x1 * x1 - y1 * y1).b <= 0:
        return zero                                  # the disc does not reach the rectangle
    if (r2 - x2 * x2 - y2 * y2).a >= 0:
        return full                                  # the disc contains the rectangle
    if not r2.a > 0:
        raise ArithmeticError('iv_rect_disc_area: radius not resolved')
    r = iv.sqrt(r2)

    def clampx(t):
        return iv_min(iv_max(t, x1), iv_max(x2, x1))

    def prim(t):
        s = iv.sqrt(iv_max(r2 - t * t, zero))
        z = iv_min(iv_max(t / r, zero), one)
        return (t * s + r2 * iv_asin(z)) / 2
    ua = clampx(iv.sqrt(iv_max(r2 - y2 * y2, zero)))
    ub = clampx(iv.sqrt(iv_max(r2 - y1 * y1, zero)))
    area = (ua - x1) * (y2 - y1) + prim(ub) - prim(ua) - y1 * (ub - ua)
    # the exact area lies in [0, full]
    lo = max(area.a, zero.a)
    hi = min(area.b, full.b)
    if not hi >= lo:
        raise ArithmeticError('iv_rect_disc_area: empty enclosure')
    return iv.mpf([lo, hi])


def spur_rows(Ng, emax, nb):
    """row offsets: the rows of extension count e start at soff[e]*nb; number of rows"""
    soff = np.zeros(emax + 2, dtype=np.int64)
    for e in range(emax + 1):
        soff[e + 1] = soff[e] + Ng ** (e + 1)
    return soff, int(soff[emax + 1]) * nb


def make_spur(cls, w, spos, emax, ke, c0, step, K, verbose=False):
    """
    Tables of the spur classes for the classes cls (from make_classes).
      spos   present index of the designated point (1..w)
      emax   largest number of extension pieces (0 <= emax <= spos - 1)
      ke     number of height classes next to each side of the strip whose points may be spurred (2 ke <= Ny)
      c0, step, K   thresholds gam_j = c0 + j*step, j = 1..K (c0, step decimal strings, read as rationals)
    Row index: ((soff[e] + code) * nb + bidx), nb = 2 ke, code = big-endian code of (c_0, ..., c_e),
    bidx = b for the down classes b < ke and ke + (Ny - 1 - b) for the up classes b >= Ny - ke.
    Returns a dict with
      tab[row, J, 0..2]     doubles >= 1 - R_J, R_J, S_J  (J = 0..K; J = 0: exactly 1, 0, 0)
      tab_lo[row, J, 0..2]  doubles <= the same numbers
      gam[J]                thresholds rounded to nearest (choice of J and simulation; not part of the proof)
      soff, nb, nrow, and float data of the pieces for the simulation;
      h, Ng, Ny, ggrid, ygrid   the parameters of the classes cls.  The tables depend on the classes only through
                            these five parameters, because sub-classes do not enter them.  ub_engine.Problem
                            refuses tables whose parameters differ from those of the classes of the case.
    """
    iv.prec = PREC
    Ng, Ny = cls['Ng'], cls['Ny']
    I = cls['iv']
    if not (1 <= spos <= w and 0 <= emax <= spos - 1 and ke >= 1 and 2 * ke <= Ny and K >= 1):
        raise ValueError('spur parameters out of range')
    c0f = Fraction(c0)
    stf = Fraction(step)
    if not (c0f >= 0 and stf > 0):
        raise ValueError('spur thresholds need c0 >= 0 and step > 0')
    gamf = [c0f + j * stf for j in range(K + 1)]
    gamI = [iv_frac(g) for g in gamf]
    hI, q, gm, gv, u = I['h'], I['q'], I['gm'], I['gv'], I['u']
    nb = 2 * ke
    soff, nrow = spur_rows(Ng, emax, nb)
    zero = iv.mpf(0)
    one = iv.mpf(1)
    # height data: distance o of the class midpoint from the common side, variance tau2
    hkey = []
    hdat = {}
    for bidx in range(nb):
        if bidx < ke:
            b = bidx
            kap = (u[b] + u[b + 1]) / 2
        else:
            b = Ny - 1 - (bidx - ke)
            kap = 1 - (u[b] + u[b + 1]) / 2
        wid = u[b + 1] - u[b]
        key = (kap, wid)
        hkey.append(key)
        if key not in hdat:
            o = iv_frac(kap) * hI
            dl = iv_frac(wid) * hI
            hdat[key] = (o, dl * dl / 12)
    # areas of the pieces: (prefix classes, class of the piece, height key) -> list over J
    piece = {}

    def piece_areas(pre, cp, key):
        k = (pre, cp, key)
        if k in piece:
            return piece[k]
        o, tau2 = hdat[key]
        res = [zero] * (K + 1)
        if cp > 0:                                   # class 0 has the lower boundary 0: empty piece
            m = zero
            v = zero
            for c in pre:
                m = m + gm[c]
                v = v + gv[c]
            x1 = m
            x2 = m + q[cp]
            y1 = o
            y2 = o + hI
            for J in range(1, K + 1):
                r2 = gamI[J] * gamI[J] / 4 - v - tau2
                res[J] = iv_rect_disc_area(x1, x2, y1, y2, r2)
        piece[k] = res
        return res
    tab = np.zeros((nrow, K + 1, 3))
    tab_lo = np.zeros((nrow, K + 1, 3))
    tab[:, 0, 0] = 1.0
    tab_lo[:, 0, 0] = 1.0
    done = {}
    maxwid = 0.0
    for e in range(emax + 1):
        for code in range(Ng ** (e + 1)):
            cs = []
            vv = code
            for _ in range(e + 1):
                cs.append(vv % Ng)
                vv //= Ng
            cs = tuple(cs[::-1])
            for bidx in range(nb):
                row = (int(soff[e]) + code) * nb + bidx
                key = hkey[bidx]
                dk = (cs, key)
                if dk in done:
                    r0 = done[dk]
                    tab[row] = tab[r0]
                    tab_lo[row] = tab_lo[r0]
                    continue
                done[dk] = row
                parts = [piece_areas(cs[:p], cs[p], key) for p in range(e + 1)]
                Rprev = zero
                S = zero
                for J in range(1, K + 1):
                    ar = zero
                    for pa in parts:
                        ar = ar + pa[J]
                    R = one - iv_exp(-ar)
                    R = iv.mpf([max(R.a, Rprev.a), min(R.b, one.b)])      # R_J is nondecreasing and <= 1
                    rho = R - Rprev
                    rho = iv.mpf([max(rho.a, zero.a), rho.b])
                    S = S + rho * gamI[J]
                    Q = one - R
                    Q = iv.mpf([max(Q.a, zero.a), Q.b])
                    tab[row, J, 0] = f_up(Q)
                    tab[row, J, 1] = f_up(R)
                    tab[row, J, 2] = f_up(S)
                    tab_lo[row, J, 0] = max(0.0, f_dn(Q))
                    tab_lo[row, J, 1] = max(0.0, f_dn(R))
                    tab_lo[row, J, 2] = max(0.0, f_dn(S))
                    Rprev = R
                wd = float(np.max(tab[row] - tab_lo[row]))
                maxwid = max(maxwid, wd)
        if verbose:
            print('spur tables: extension %d done, %d pieces' % (e, len(piece)), flush=True)
    if not (np.all(np.isfinite(tab)) and np.all(tab >= 0.0) and np.all(tab >= tab_lo)):
        raise AssertionError('spur tables: order of the enclosures')
    if not maxwid <= 1e-12:
        raise AssertionError('spur tables: enclosure too wide (%g)' % maxwid)

    def mid(x):
        return float((mpmath.mpf(x._mpi_[0]) + mpmath.mpf(x._mpi_[1])) / 2)
    out = {
        'spos': spos, 'emax': emax, 'ke': ke, 'K': K, 'c0': str(c0), 'step': str(step),
        'c0_f': float(c0f), 'step_f': float(stf), 'gam': np.array([float(g) for g in gamf]),
        'soff': soff, 'nb': nb, 'nrow': nrow, 'tab': tab, 'tab_lo': tab_lo, 'max_width': maxwid,
        # float data for the simulation (not part of any proof)
        'o_f': np.array([mid(hdat[hkey[bidx]][0]) for bidx in range(nb)]),
        'tau2_f': np.array([mid(hdat[hkey[bidx]][1]) for bidx in range(nb)]),
        'gm_f': np.array([mid(x) for x in gm]), 'gv_f': np.array([mid(x) for x in gv]),
        'n_pieces': len(piece),
        'iv': {'gam': gamI, 'gamf': gamf, 'hdat': hdat, 'hkey': hkey, 'piece': piece},
        # parameters of the classes for which the tables were made (compared in ub_engine.Problem)
        'h': cls['h'], 'Ng': cls['Ng'], 'Ny': cls['Ny'], 'ggrid': cls['ggrid'], 'ygrid': cls['ygrid'],
    }
    return out


if __name__ == '__main__':
    import sys
    h2 = float(sys.argv[1]) if len(sys.argv) > 1 else 3.0
    Ng = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    Ny = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    gg = sys.argv[4] if len(sys.argv) > 4 else 'eq'
    c = make_classes(math.sqrt(h2), Ng, Ny, gg)
    np.set_printoptions(precision=17, linewidth=200)
    for k in ('q_float', 'pg_up', 'gm_up', 'gv_up', 't_float', 'py_up', 'ym_up', 'yv_up'):
        print(k, c[k])
    print('sum pg_up - 1 =', float(np.sum(c['pg_up'])) - 1.0, ' sum pg_lo - 1 =', float(np.sum(c['pg_lo'])) - 1.0)
    print('mean of gaps (sum p*m) =', float(np.sum(c['pg_up'] * c['gm_up'])), ' 1/h =', 1.0 / c['h'])
