"""
test_w1.py  (test (b))

Window w = 1: the path visits the points of the strip in order of x.
 (1) The verified value of the engine equals the direct sum over classes
         sum_a p_a sum_{b,b'} pi_b pi_b' sqrt(m_a^2 + v_a + (mid_b - mid_b')^2 + var_b + var_b'),
     computed here independently with mpmath (30 digits) from other formulas for the class moments
     (E[G] and E[G^2] of the truncated exponential law from the antiderivatives).
 (2) At h = sqrt(3) the value tends, when the grid is refined, to
         E sqrt(G^2 + (Y - Y')^2) = int_0^inf h e^{-hx} int_0^h 2(h-d)/h^2 sqrt(x^2+d^2) dd dx,
     which is 0.92116 (the constant of Beardwood, Halton and Hammersley for the strip method).
"""
import math
import sys
import time

import mpmath
import numpy as np
from mpmath import mp, mpf

import ub_automaton as ua
import ub_classes as uc
import ub_engine as ue

mp.dps = 30


def direct_sum(h, Ng, Ny):
    """independent evaluation for the grid 'eq' (equal probabilities, equal widths), no sub-classes"""
    hm = mpf(h)
    s = [mpf(Ng - a) / Ng for a in range(Ng)] + [mpf(0)]
    q = [-mpmath.log(x) / hm for x in s[:Ng]]
    tot = mpf(0)
    delta = hm / Ny
    for a in range(Ng):
        L = q[a]
        if a == Ng - 1:
            p = s[a]
            e1 = (L + 1 / hm) * s[a]
            e2 = (L * L + 2 * L / hm + 2 / hm ** 2) * s[a]
        else:
            U = q[a + 1]
            p = s[a] - s[a + 1]
            e1 = (L + 1 / hm) * s[a] - (U + 1 / hm) * s[a + 1]
            e2 = (L * L + 2 * L / hm + 2 / hm ** 2) * s[a] - (U * U + 2 * U / hm + 2 / hm ** 2) * s[a + 1]
        m = e1 / p
        second = e2 / p                       # E[G^2 | class] = m^2 + v
        inner = mpf(0)
        for k in range(-(Ny - 1), Ny):        # difference of class indices, multiplicity Ny - |k|
            inner += (Ny - abs(k)) * mpmath.sqrt(second + (k * delta) ** 2 + 2 * delta ** 2 / 12)
        tot += p * inner / Ny ** 2
    return tot


def exact_value(h):
    hm = mpf(h)
    f = lambda x: hm * mpmath.exp(-hm * x) * mpmath.quad(lambda d: 2 * (hm - d) / hm ** 2 * mpmath.sqrt(x * x + d * d), [0, hm])
    return mpmath.quad(f, [0, 1 / hm, 4 / hm, 12 / hm, 40 / hm, mpmath.inf])


def engine_value(h, Ng, Ny, sub, tail, rule='late'):
    cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    A = ua.build(rule, 1)
    pb = ue.Problem(A, cls)
    V, info = ue.value_iteration(pb, tol=1e-13, maxsweeps=200)
    g_up, _ = ue.verified_pass(pb, V)
    rmin, rmax = ue.float_pass(pb, V)
    return g_up, rmin, rmax, info['sweeps']


def main():
    allok = True
    print('(1) engine with w = 1 against the direct sum over classes (no sub-classes)')
    for (h2, Ng, Ny) in ((3.0, 8, 8), (3.0, 16, 12), (4.5, 5, 7), (2.0, 32, 32)):
        h = math.sqrt(h2)
        d = direct_sum(h, Ng, Ny)
        for rule in ('early', 'late'):
            g_up, rmin, rmax, sw = engine_value(h, Ng, Ny, 1, 0, rule)
            diff = mpf(g_up) - d
            ok = (diff >= 0) and (diff < mpf(10) ** -12)
            allok = allok and ok
            print('  h2=%.1f Ng=%2d Ny=%2d rule=%-5s direct sum=%s  verified g=%.15f  g - sum=%s  %s'
                  % (h2, Ng, Ny, rule, mpmath.nstr(d, 17), g_up, mpmath.nstr(diff, 3), 'OK' if ok else 'FAIL'), flush=True)
    h = math.sqrt(3.0)
    ex = exact_value(h)
    print('(2) refinement at h = sqrt(3):  E sqrt(G^2 + (Y-Y\')^2) = %s  (quadrature)' % mpmath.nstr(ex, 12))
    ok2 = abs(ex - mpf('0.92116')) < mpf('0.00001')
    allok = allok and ok2
    print('    the quadrature value rounds to 0.92116: %s' % ok2)
    prev = None
    e4 = None
    for N in (4, 8, 16, 32, 64, 128):
        g1, _, _, _ = engine_value(h, N, N, 1, 0)
        g4, _, _, _ = engine_value(h, N, N, 4, 32)
        e1 = mpf(g1) - ex
        e4 = mpf(g4) - ex
        ok = (e1 > 0) and (e4 > 0) and (e4 <= e1) and (prev is None or e1 < prev)
        prev = e1
        allok = allok and ok
        print('  N=%3d  no sub-classes: g=%.10f (g - limit = %s)   sub=4, tail=32: g=%.10f (g - limit = %s)  %s'
              % (N, g1, mpmath.nstr(e1, 3), g4, mpmath.nstr(e4, 3), 'OK' if ok else 'FAIL'), flush=True)
    ok3 = (prev < mpf('1e-3')) and (e4 < mpf('1e-5'))
    allok = allok and ok3
    print('    distance to the limit at N = 128: below 1e-3 without sub-classes and below 1e-5 with them: %s' % ok3)
    print('    (without sub-classes the distance decreases like 1/N, because the unbounded last gap class keeps the')
    print('     variance 1/h^2 and has probability 1/N)')
    print('RESULT:', 'w = 1 reproduces the direct sum and tends to 0.92116' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
