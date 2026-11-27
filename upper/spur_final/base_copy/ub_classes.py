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
