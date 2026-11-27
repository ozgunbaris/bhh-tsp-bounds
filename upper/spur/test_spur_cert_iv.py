"""
test_spur_cert_iv.py  (test (e) with spurs)

Independent slow re-check of the certificate inequality with spurs in mpmath interval arithmetic, for every
state of small cases.

For every state s = (f, classes) the test computes an interval for
    r*(s) = sum_{a,b} p_a pi_b  min_{J = 0..K} [ (1 - R_J) A + R_J B + S_J ]  -  V(s),
    A = min over the choices of f of [cost + V(next)],  B = the same for the frontier state after the spur
(the term is A when f has no spur or the designated point has no spur class).  r*(s) is the smallest value
that any level J can give, so r*(s) <= r(s) for the rule of the engine, and the engine must return
g >= max_s r*(s).  The engine takes for J the number of thresholds below A - B, which is the minimiser, so g
must also be close to max_s r*(s).

What is independent of ub_engine.py and of the spur part of ub_classes.py:
  * class moments from the antiderivatives and edge costs from the definition (functions of test_cert_iv.py);
  * the direction of a height class, the number of extension pieces and the gap classes of the pieces are
    recomputed from the definition for every (state, a);
  * the area of a piece is computed from the inclusion-exclusion formula with the areas of four quarter-disc
    cuts (ub_classes.py integrates the height of the cut), with an arcsine enclosure from bisection with the
    interval sine;
  * R_J, S_J from the definition; state index and next state from the documented convention.
The transitions and the map spur_to come from ub_automaton.py (validated by test_spur_automaton.py), and the
table V comes from the engine or is random.
"""
import itertools
import math
import sys
import time
from fractions import Fraction

import mpmath
import numpy as np
from mpmath import iv

import ub_automaton as ua
import ub_classes as uc
import ub_engine as ue
from test_cert_iv import edge_cost, fr, gap_subclasses

PREC_T = 120


def ivmin(x, y):
    return iv.mpf([min(x.a, y.a), min(x.b, y.b)])


def ivmax(x, y):
    return iv.mpf([max(x.a, y.a), max(x.b, y.b)])


def asin_bis(z):
    """enclosure of arcsin(z), z an interval inside [0, 1]: bisection with the interval sine on [0, pi/2]"""
    half = iv.pi / 2
    lo = iv.mpf(0)
    hi = iv.mpf(half.a)
    for _ in range(PREC_T - 10):                 # largest lo with sin(lo) <= lower end of z
        md = (lo + hi) / 2
        md = iv.mpf(md.a)
        if iv.sin(md).b <= z.a:
            lo = md
        else:
            hi = md
    low = lo
    lo = iv.mpf(0)
    hi = iv.mpf(half.b)
    upper = iv.mpf(half.b)                       # arcsin <= pi/2
    for _ in range(PREC_T - 10):                 # smallest hi with sin(hi) >= upper end of z
        md = (lo + hi) / 2
        md = iv.mpf(md.b)
        if md.b < half.a and iv.sin(md).a >= z.b:
            hi = md
            upper = md
        else:
            lo = md
    return iv.mpf([low.a, upper.b])


def quarter_iv(x, y, r2):
    """enclosure of the area of {0 <= u <= x, 0 <= v <= y, u^2 + v^2 <= r2}; r2 > 0"""
    zero = iv.mpf(0)
    r = iv.sqrt(r2)
    xx = ivmin(x, r)
    yy = ivmin(y, r)
    u0 = ivmin(iv.sqrt(ivmax(r2 - yy * yy, zero)), xx)

    def prim(t):
        z = ivmin(ivmax(t / r, zero), iv.mpf(1))
        return (t * iv.sqrt(ivmax(r2 - t * t, zero)) + r2 * asin_bis(z)) / 2
    return u0 * yy + prim(xx) - prim(u0)


class Law:
    """spur law recomputed from the definition"""

    def __init__(self, h, Ng, Ny, ke, c0, step, K):
        self.h, self.Ng, self.Ny, self.ke, self.K = h, Ng, Ny, ke, K
        hI = iv.mpf(h)
        self.hI = hI
        self.gam = [fr(Fraction(c0) + j * Fraction(step)) for j in range(K + 1)]
        g1 = gap_subclasses(h, Ng, 1, 0)                 # one sub-class per class: (1, mean, second moment)
        self.gm = [g1[a][0][1] for a in range(Ng)]
        self.gv = [g1[a][0][2] - g1[a][0][1] * g1[a][0][1] for a in range(Ng)]
        self.q = [-iv.log(fr(Fraction(Ng - a, Ng))) / hI for a in range(Ng)]
        self.cache = {}

    def direction(self, b):
        if b < self.ke:
            return -1
        if b >= self.Ny - self.ke:
            return 1
        return 0

    def law(self, cs, b):
        """lists R_J, S_J (J = 0..K) for the gap classes cs of the pieces and the height class b"""
        key = (tuple(cs), b)
        if key in self.cache:
            return self.cache[key]
        hI = self.hI
        zero = iv.mpf(0)
        dl = hI / self.Ny
        mid = (iv.mpf(b) + iv.mpf(1) / 2) * dl
        tau2 = dl * dl / 12
        o = mid if self.direction(b) < 0 else hI - mid
        R = [zero]
        S = [zero]
        for J in range(1, self.K + 1):
            ar = zero
            m = zero
            v = zero
            for c in cs:
                r2 = self.gam[J] * self.gam[J] / 4 - v - tau2
                if c > 0 and r2.b > 0:
                    if not r2.a > 0:
                        raise ArithmeticError('radius not resolved')
                    x1, x2, y1, y2 = m, m + self.q[c], o, o + hI
                    a4 = (quarter_iv(x2, y2, r2) - quarter_iv(x1, y2, r2) - quarter_iv(x2, y1, r2)
                          + quarter_iv(x1, y1, r2))
                    ar = ar + ivmax(a4, zero)
                m = m + self.gm[c]
                v = v + self.gv[c]
            Rj = 1 - iv.exp(-ar)
            R.append(Rj)
            S.append(S[-1] + (Rj - R[-2]) * self.gam[J])
        self.cache[key] = (R, S)
        return R, S


def check(rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, c0, step, K, table, rng):
    iv.prec = PREC_T
    h = math.sqrt(h2)
    cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    A = ua.build(rule, w, spos=spos)
    sp = uc.make_spur(cls, w, spos, emax, ke, c0, step, K)
    pb = ue.Problem(A, cls, sp)
    if table == 'converged':
        V, info = ue.value_iteration(pb, tol=1e-13, maxsweeps=500)
    elif table == 'converged32':
        V, info = ue.value_iteration(pb, tol=1e-13, maxsweeps=500)
        V = V.astype(np.float32)
    else:
        V = rng.uniform(0.0, 2.0, size=(pb.NC, pb.F))
    g_up, _ = ue.verified_pass(pb, V)
    iv.prec = PREC_T
    gsub = gap_subclasses(h, Ng, sub, tail)
    law = Law(h, Ng, Ny, ke, c0, step, K)
    cache = {}
    pw = fr(Fraction(1, Ng)) * fr(Fraction(1, Ny))

    def encode(g, y):                       # g[1..w-1], y[1..w]
        c = y[w]
        for k in range(w - 1, 0, -1):
            c = (c * Ng + g[k]) * Ny + y[k]
        return c
    worst_hi = None
    worst_lo = None
    nstates = 0
    nspur_terms = 0
    for f in range(A['F']):
        f2 = int(A['spur_to'][f])
        for gt in itertools.product(range(Ng), repeat=w - 1):
            for yt in itertools.product(range(Ny), repeat=w):
                g = (None,) + gt             # g[k], k = 1..w-1
                y = (None,) + yt             # y[k], k = 1..w
                c = encode(g, y)
                acc = iv.mpf(0)
                for a in range(Ng):
                    for b in range(Ny):
                        gam = (a,) + gt          # gam[k] = class of the gap between the present points k, k+1
                        eta = (b,) + yt          # eta[k] = height class of the present point k
                        cn = encode((None, a) + gt[:w - 2], (None, b) + yt[:w - 1])

                        def best_of(ff):
                            best = None
                            for (es, f3) in A['choices'][ff]:
                                cost = iv.mpf(0)
                                for (i, j) in es:
                                    cost += edge_cost(h, Ny, sub, gsub, list(gam[i:j]), eta[i], eta[j], cache)
                                val = cost + iv.mpf(float(V[cn, f3]))
                                best = val if best is None else ivmin(best, val)
                            return best
                        term = best_of(f)
                        dr = law.direction(eta[spos])
                        if f2 >= 0 and dr != 0:
                            Bv = best_of(f2)
                            e = 0
                            while e < emax and law.direction(eta[spos - 1 - e]) != dr:
                                e += 1
                            cs = [gam[spos - 1 - i] for i in range(e + 1)]
                            R, S = law.law(cs, eta[spos])
                            Av = term
                            for J in range(1, K + 1):
                                cand = (1 - R[J]) * Av + R[J] * Bv + S[J]
                                term = ivmin(term, cand)
                            nspur_terms += 1
                        acc += pw * term
                r = acc - iv.mpf(float(V[c, f]))
                hi = mpmath.mpf(r._mpi_[1])
                lo = mpmath.mpf(r._mpi_[0])
                worst_hi = hi if worst_hi is None else max(worst_hi, hi)
                worst_lo = lo if worst_lo is None else max(worst_lo, lo)
                nstates += 1
    assert nstates == pb.nstates
    ok = (worst_hi <= mpmath.mpf(g_up)) and (mpmath.mpf(g_up) - worst_lo < mpmath.mpf(10) ** -12)
    print('%-5s w=%d %dx%d h2=%.2f sub=%d tail=%d spos=%d emax=%d ke=%d K=%d table=%-11s states=%d terms with a '
          'spur=%d  interval max r* = %s  engine verified g = %.17g  g - max r* = %s  %s'
          % (rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, K, table, nstates, nspur_terms,
             mpmath.nstr(worst_hi, 17), g_up, mpmath.nstr(mpmath.mpf(g_up) - worst_hi, 3), 'OK' if ok else 'FAIL'),
          flush=True)
    return ok


def main():
    rng = np.random.default_rng(271828)
    t0 = time.time()
    allok = True
    cases = [('late', 2, 4, 4, 3.5, 2, 4, 1, 0, 1, '0.2', '0.35', 6),
             ('late', 2, 4, 4, 5.0, 1, 0, 1, 0, 2, '0.1', '0.3', 7),
             ('late', 3, 3, 4, 4.25, 2, 4, 2, 1, 2, '0.2', '0.4', 6),
             ('late', 3, 2, 3, 5.0, 1, 0, 3, 2, 1, '0.3', '0.5', 4),
             ('late', 4, 2, 2, 4.5, 2, 3, 3, 2, 1, '0.4', '0.5', 5),
             ('early', 3, 2, 4, 5.0, 1, 0, 1, 0, 2, '0.2', '0.4', 5),
             ('free', 3, 2, 2, 4.0, 1, 3, 2, 1, 1, '0.4', '0.4', 5)]
    for (rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, c0, step, K) in cases:
        for table in ('converged', 'random'):
            allok = check(rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, c0, step, K, table, rng) and allok
    allok = check('late', 3, 3, 4, 4.25, 2, 4, 2, 1, 2, '0.2', '0.4', 6, 'converged32', rng) and allok
    print('RESULT:', 'the interval re-check confirms the certificate inequality with spurs in all cases'
          if allok else 'FAILURE', ' (%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
