"""
test_moments.py  (independent check of the upper bound)

Checks the enclosures of the class data of classes_check.py against numerical integration with mpmath
(30 digits): for every sub-class and every class of a grid, the conditional mean and variance of an exponential
variable with rate h given the interval, computed as integrals of x h e^{-hx} and x^2 h e^{-hx}; the
conditional probabilities omega; the class probabilities p_a.  This tests the formulas of Lemma 'Moments of a
truncated exponential law' and of the grids, not only their evaluation.

usage: python3 test_moments.py <h2> <Ng> <Ny> <m> <T>
"""
import sys
from fractions import Fraction as Fr

import mpmath

import classes_check as CC


def mp(fr):
    return mpmath.mpf(fr.numerator) / fr.denominator


def moments_quad(H, s, s2):
    """mean and variance of G ~ Exp(H) given s2 < e^{-H G} <= s, by quadrature"""
    q = -mpmath.log(mp(s)) / H
    q2 = mpmath.inf if s2 == 0 else -mpmath.log(mp(s2)) / H
    dens = lambda x: H * mpmath.exp(-H * x)
    p = mpmath.quad(dens, [q, q2])
    m1 = mpmath.quad(lambda x: x * dens(x), [q, q2]) / p
    m2 = mpmath.quad(lambda x: x * x * dens(x), [q, q2]) / p
    return p, m1, m2 - m1 * m1


def main():
    h2, Ng, Ny, m, T = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    mpmath.mp.dps = 30
    cl = CC.Classes(h2, Ng, Ny, m, T)
    H = mp(Fr(cl.h))
    bad = 0
    n = 0
    tol = mpmath.mpf(10) ** -25

    def inside(enc, ref):
        lo, hi = mp(enc.frac_lo()), mp(enc.frac_hi())
        return lo - tol * (1 + abs(ref)) <= ref <= hi + tol * (1 + abs(ref))

    for a in range(Ng):
        s = cl.ssub[a]
        pa_ref = moments_quad(H, cl.S[a], cl.S[a + 1])[0]
        if abs(mp(cl.p[a]) - pa_ref) > tol:
            bad += 1
            print('p_a differs', a)
        for i in range(len(s) - 1):
            p, mu, var = moments_quad(H, s[i], s[i + 1])
            n += 1
            if abs(mp(cl.omega[a][i]) - p / pa_ref) > tol:
                bad += 1
                print('omega differs', a, i)
            if not inside(cl.mu_sub[a][i], mu) or not inside(cl.var_sub[a][i], var):
                bad += 1
                print('sub-class moment outside its enclosure', a, i, mpmath.nstr(mu, 20), mpmath.nstr(var, 20))
        p, mu, var = moments_quad(H, cl.S[a], cl.S[a + 1])
        if not inside(cl.mu_cls[a], mu) or not inside(cl.var_cls[a], var):
            bad += 1
            print('class moment outside its enclosure', a)
        if a > 0:
            qa = -mpmath.log(mp(cl.S[a])) / H
            if not inside(cl.q_cls[a], qa):
                bad += 1
                print('class boundary outside its enclosure', a)
    print('grid h2=%s %dx%d m=%d T=%d: %d sub-classes, %d classes, failures %d' % (h2, Ng, Ny, m, T, n, Ng, bad))
    print('ALL PASS' if bad == 0 else 'SOME FAILED')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
