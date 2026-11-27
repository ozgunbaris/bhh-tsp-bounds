"""
test_cert_iv.py  (test (e))

Independent slow re-check of the certificate inequality with mpmath interval arithmetic, for every state of
small cases with w = 2 and Ng = Ny = 4.

What is independent of the engine and of ub_classes.py:
  * the class moments are computed from the antiderivatives
        E[G 1{L<=G<U}]   = (L + 1/h) e^{-hL} - (U + 1/h) e^{-hU},
        E[G^2 1{L<=G<U}] = (L^2 + 2L/h + 2/h^2) e^{-hL} - (U^2 + 2U/h + 2/h^2) e^{-hU},
    (ub_classes.py uses the closed forms for mean and variance in terms of the class width);
  * the cost bound of every edge is evaluated directly from the definition, sub-class by sub-class, in
    interval arithmetic (no tables);
  * the transitions of the three rules for w = 2 are written out by hand below and are compared with the tables
    of ub_automaton.py;
  * the state index of the table V is recomputed from the documented convention
        V[(y2*Ng + g1)*Ny + y1, f],  next state ((y1*Ng + a)*Ny + b, f').
The table V itself comes from the engine (it is the object that is certified) or is random.

For every state s the test computes an interval for
    r(s) = sum_{a,b} p_a pi_b min_choices [ cost + V(next) ] - V(s)
and reports max_s (upper end).  This number must be <= the verified bound g of the engine, and close to it.
"""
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

iv.prec = 120

# transitions for w = 2, written by hand.  Present points: 0 = new point, 1 = newer window point, 2 = older
# window point.  Frontier labels: first letter = window position 1 (newest), second = position 2.
HAND = {
    'early': {'MC': [((), 'IM'), (((0, 1),), 'MC')],
              'IM': [(((0, 1), (0, 2)), 'CM')],
              'CM': [(((0, 2),), 'MC')]},
    'late': {'IM': [(((0, 2),), 'MI'), (((1, 2),), 'IM')],
             'MI': [(((0, 2), (1, 2)), 'MC')],
             'MC': [((), 'IM')]},
    'free': {'CM': [(((0, 2),), 'MC')],
             'IM': [(((0, 2),), 'MI'), (((1, 2),), 'IM'), (((0, 1), (0, 2)), 'CM'), (((0, 1), (1, 2)), 'MC')],
             'MC': [((), 'IM'), (((0, 1),), 'MC')],
             'MI': [(((0, 2), (1, 2)), 'MC')]},
}


def fr(x):
    x = Fraction(x)
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def gap_subclasses(h, Ng, m, T):
    """for every gap class: list of (conditional probability, mean, second moment) of its sub-classes"""
    hI = iv.mpf(h)
    out = []
    for a in range(Ng):
        sa = fr(Fraction(Ng - a, Ng))
        sb = fr(Fraction(Ng - a - 1, Ng))
        if a == Ng - 1 and T > 0:
            ss = [sa * fr(Fraction(T - j, T) ** 3) for j in range(T)] + [iv.mpf(0)]
            last_unbounded = True
        else:
            ss = [sa - (sa - sb) * fr(Fraction(i, m)) for i in range(m)] + [sb]
            last_unbounded = (a == Ng - 1)
        subs = []
        n = len(ss) - 1
        for i in range(n):
            L = -iv.log(ss[i]) / hI
            A1 = (L + 1 / hI) * ss[i]
            A2 = (L * L + 2 * L / hI + 2 / (hI * hI)) * ss[i]
            if i == n - 1 and last_unbounded:
                B1 = iv.mpf(0)
                B2 = iv.mpf(0)
            else:
                U = -iv.log(ss[i + 1]) / hI
                B1 = (U + 1 / hI) * ss[i + 1]
                B2 = (U * U + 2 * U / hI + 2 / (hI * hI)) * ss[i + 1]
            p = ss[i] - ss[i + 1]
            subs.append((p / (sa - sb), (A1 - B1) / p, (A2 - B2) / p))
        out.append(subs)
    return out


def edge_cost(h, Ny, m, gsub, gaps, yb, yb2, cache):
    """interval for the cost bound of an edge that spans the gap classes `gaps` between heights of the classes
    yb and yb2: sum over sub-classes of prob * sqrt(E[S^2] + E[D^2]) with the moments of the sub-classes"""
    key = (tuple(sorted(gaps)), min(yb, yb2), max(yb, yb2))
    if key in cache:
        return cache[key]
    hI = iv.mpf(h)
    dsub = hI / iv.mpf(Ny * m)                 # width of a height sub-interval
    # all combinations of gap sub-classes: (probability, E[S^2])
    combos = [(iv.mpf(1), iv.mpf(0), iv.mpf(0))]     # (prob, sum of means, sum of variances)
    for c in gaps:
        new = []
        for (pr, sm, sv) in combos:
            for (wc, m1, m2) in gsub[c]:
                new.append((pr * wc, sm + m1, sv + (m2 - m1 * m1)))
        combos = new
    tot = iv.mpf(0)
    for u in range(m):
        for v in range(m):
            # midpoints of the sub-intervals: (yb*m + u + 1/2)*dsub and (yb2*m + v + 1/2)*dsub
            dmid = iv.mpf(abs((yb * m + u) - (yb2 * m + v))) * dsub
            ed2 = dmid * dmid + 2 * dsub * dsub / 12
            for (pr, sm, sv) in combos:
                tot += pr * iv.sqrt(sm * sm + sv + ed2) / iv.mpf(m * m)
    cache[key] = tot
    return tot


def check_case(rule, h2, sub, tail, table, rng):
    Ng = Ny = 4
    w = 2
    h = math.sqrt(h2)
    cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    A = ua.build(rule, w)
    names = [ua.label_str(s) for s in A['states']]
    # the hand-written transitions agree with the tables
    hand = HAND[rule]
    assert sorted(names) == sorted(hand.keys()), (names, hand.keys())
    for f, nm in enumerate(names):
        tab = sorted((tuple(sorted(es)), names[t]) for (es, t) in A['choices'][f])
        hw = sorted((tuple(sorted(es)), nxt) for (es, nxt) in hand[nm])
        assert tab == hw, (rule, nm, tab, hw)
    pb = ue.Problem(A, cls)
    if table == 'converged':
        V, info = ue.value_iteration(pb, tol=1e-13, maxsweeps=500)
    elif table == 'converged32':
        V, info = ue.value_iteration(pb, tol=1e-13, maxsweeps=500)
        V = V.astype(np.float32)
    else:
        V = rng.uniform(0.0, 2.0, size=(pb.NC, pb.F))
    g_up, _ = ue.verified_pass(pb, V)
    rmin_f, rmax_f = ue.float_pass(pb, V)
    # independent interval evaluation
    gsub = gap_subclasses(h, Ng, sub, tail)
    cache = {}
    fidx = {nm: k for k, nm in enumerate(names)}
    P = Ng * Ny
    pw = fr(Fraction(1, Ng)) * fr(Fraction(1, Ny))
    worst_hi = None
    worst_lo = None
    nstates = 0
    for nm in names:
        f = fidx[nm]
        for y2 in range(Ny):
            for g1 in range(Ng):
                for y1 in range(Ny):
                    c = (y2 * Ng + g1) * Ny + y1
                    acc = iv.mpf(0)
                    for a in range(Ng):
                        for b in range(Ny):
                            hgt = {0: b, 1: y1, 2: y2}
                            best = None
                            for (es, nxt) in hand[nm]:
                                cost = iv.mpf(0)
                                for (i, j) in es:
                                    gaps = [a] if (i, j) == (0, 1) else ([a, g1] if (i, j) == (0, 2) else [g1])
                                    cost += edge_cost(h, Ny, sub, gsub, gaps, hgt[i], hgt[j], cache)
                                cn = (y1 * Ng + a) * Ny + b
                                val = cost + iv.mpf(float(V[cn, fidx[nxt]]))
                                best = val if best is None else iv.mpf([min(best.a, val.a), min(best.b, val.b)])
                            acc += pw * best
                    r = acc - iv.mpf(float(V[c, f]))
                    hi = mpmath.mpf(r._mpi_[1])
                    lo = mpmath.mpf(r._mpi_[0])
                    worst_hi = hi if worst_hi is None else max(worst_hi, hi)
                    worst_lo = lo if worst_lo is None else max(worst_lo, lo)
                    nstates += 1
    ok = (worst_hi <= mpmath.mpf(g_up)) and (mpmath.mpf(g_up) - worst_lo < mpmath.mpf(10) ** -12)
    print('%-5s h2=%.2f sub=%d tail=%d table=%-11s states=%d  interval max r = %s  engine verified g = %.17g  '
          'g - max r = %s  %s' % (rule, h2, sub, tail, table, nstates, mpmath.nstr(worst_hi, 17), g_up,
                                  mpmath.nstr(mpmath.mpf(g_up) - worst_hi, 3), 'OK' if ok else 'FAIL'), flush=True)
    return ok


def check_general(rule, w, Ng, Ny, h2, sub, tail, table, rng):
    """
    Same re-check for a general window w on a small grid.  The transitions are taken from ub_automaton.py
    (they are validated by test (a)); everything else is recomputed from the definitions:
      state index   c = encode(y_w, g_{w-1}, y_{w-1}, ..., g_1, y_1), table entry V[c, f];
      next state    classes (a, g_1, .., g_{w-2}; b, y_1, .., y_{w-1});
      edge (i, j)   of present points (0 = new point, k = window position k): gap classes gamma_i..gamma_{j-1},
                    height classes eta_i, eta_j, with gamma_0 = a, gamma_k = g_k, eta_0 = b, eta_k = y_k.
    """
    h = math.sqrt(h2)
    cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    A = ua.build(rule, w)
    pb = ue.Problem(A, cls)
    if table == 'converged':
        V, info = ue.value_iteration(pb, tol=1e-13, maxsweeps=500)
    else:
        V = rng.uniform(0.0, 2.0, size=(pb.NC, pb.F))
    g_up, _ = ue.verified_pass(pb, V)
    gsub = gap_subclasses(h, Ng, sub, tail)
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
    import itertools
    for f in range(A['F']):
        for gt in itertools.product(range(Ng), repeat=w - 1):
            for yt in itertools.product(range(Ny), repeat=w):
                g = (None,) + gt             # g[k], k = 1..w-1
                y = (None,) + yt             # y[k], k = 1..w
                c = encode(g, y)
                acc = iv.mpf(0)
                for a in range(Ng):
                    for b in range(Ny):
                        gam = (a,) + gt
                        eta = (b,) + yt
                        g2 = (None, a) + gt[:w - 2]
                        y2 = (None, b) + yt[:w - 1]
                        cn = encode(g2, y2)
                        best = None
                        for (es, f2) in A['choices'][f]:
                            cost = iv.mpf(0)
                            for (i, j) in es:
                                cost += edge_cost(h, Ny, sub, gsub, list(gam[i:j]), eta[i], eta[j], cache)
                            val = cost + iv.mpf(float(V[cn, f2]))
                            best = val if best is None else iv.mpf([min(best.a, val.a), min(best.b, val.b)])
                        acc += pw * best
                r = acc - iv.mpf(float(V[c, f]))
                hi = mpmath.mpf(r._mpi_[1])
                lo = mpmath.mpf(r._mpi_[0])
                worst_hi = hi if worst_hi is None else max(worst_hi, hi)
                worst_lo = lo if worst_lo is None else max(worst_lo, lo)
                nstates += 1
    assert nstates == pb.nstates
    ok = (worst_hi <= mpmath.mpf(g_up)) and (mpmath.mpf(g_up) - worst_lo < mpmath.mpf(10) ** -12)
    print('%-5s w=%d %dx%d h2=%.2f sub=%d tail=%d table=%-9s states=%d  interval max r = %s  engine verified g = '
          '%.17g  g - max r = %s  %s' % (rule, w, Ng, Ny, h2, sub, tail, table, nstates, mpmath.nstr(worst_hi, 17),
                                        g_up, mpmath.nstr(mpmath.mpf(g_up) - worst_hi, 3), 'OK' if ok else 'FAIL'),
          flush=True)
    return ok


def main():
    rng = np.random.default_rng(99)
    allok = True
    t0 = time.time()
    for rule in ('early', 'late', 'free'):
        for (h2, sub, tail) in ((3.0, 1, 0), (4.0, 2, 4)):
            for table in ('converged', 'random'):
                allok = check_case(rule, h2, sub, tail, table, rng) and allok
    allok = check_case('late', 3.0, 2, 0, 'converged32', rng) and allok
    print('general window, transitions from ub_automaton.py:')
    for (rule, w, Ng, Ny, h2, sub, tail) in (('late', 2, 4, 4, 3.5, 2, 4), ('late', 3, 3, 3, 4.25, 2, 4),
                                             ('early', 3, 2, 3, 5.0, 1, 0), ('free', 3, 2, 2, 4.0, 1, 3),
                                             ('late', 4, 2, 2, 4.5, 2, 3), ('early', 4, 2, 2, 5.0, 1, 0)):
        for table in ('converged', 'random'):
            allok = check_general(rule, w, Ng, Ny, h2, sub, tail, table, rng) and allok
    print('RESULT:', 'the interval re-check confirms the certificate inequality in all cases' if allok else 'FAILURE',
          ' (%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
