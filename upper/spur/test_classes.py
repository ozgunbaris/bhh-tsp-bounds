"""
test_classes.py  (test (d))

Class probabilities, means and variances of ub_classes.py against numerical integration (mpmath.quad, 40
digits), for several grids and strip heights, for the classes and for the sub-classes.  Also checks:
  * the enclosures are narrow (width below 1e-13 relative),
  * the class probabilities sum to 1 and the class means average to 1/h,
  * the conditional probabilities of the sub-classes sum to 1, and the moments of the sub-classes reproduce the
    class mean and the class variance (law of total variance).
"""
import math
import sys

import mpmath
import numpy as np
from mpmath import mp, mpf

import ub_classes as uc

mp.dps = 40


def lohi(x):
    return mpmath.mpf(x._mpi_[0]), mpmath.mpf(x._mpi_[1])


def moments_quad(h, L, U):
    """probability, mean, variance of the exponential law with rate h restricted to [L, U) by quadrature"""
    f0 = lambda x: h * mpmath.exp(-h * x)
    if U is None:
        pts = [L, L + 5 / h, L + 20 / h, mpmath.inf]
    else:
        pts = [L, U]
    p = mpmath.quad(f0, pts)
    m1 = mpmath.quad(lambda x: x * f0(x), pts) / p
    m2 = mpmath.quad(lambda x: (x - m1) ** 2 * f0(x), pts) / p
    return p, m1, m2


def check(name, val, lo, hi, tol=mpf(10) ** -25):
    ok = (lo - tol <= val <= hi + tol)
    return ok, max(abs(val - lo), abs(val - hi))


def main():
    cases = [(3.0, 8, 8, 'eq', 'eq', 1, 0), (3.0, 8, 8, 'eq', 'eq', 4, 32), (4.25, 12, 6, 'eq', 'eq', 3, 24),
             (5.0, 5, 4, 'pow:1.5', 'eq', 2, 5), (2.0, 6, 5, 'uni:2.5', 'list:0.1,0.35,0.5,0.8', 2, 0),
             (3.7, 4, 3, 'list:0.2,0.9,2.2', 'eq', 3, 7), (4.0, 16, 16, 'eq', 'eq', 2, 16)]
    allok = True
    worst = mpf(0)
    for (h2, Ng, Ny, gg, yg, sub, tail) in cases:
        h = math.sqrt(h2)
        c = uc.make_classes(h, Ng, Ny, gg, yg, sub=sub, tail=tail)
        I = c['iv']
        hm = mpf(h)
        nchk = 0
        ok_case = True
        # classes
        for a in range(Ng):
            Llo, Lhi = lohi(I['q'][a])
            L = (Llo + Lhi) / 2
            U = None if a == Ng - 1 else sum(lohi(I['q'][a + 1])) / 2
            p, m1, m2 = moments_quad(hm, L, U)
            for (nm, val, lo, hi) in (('p', p, c['pg_lo'][a], c['pg_up'][a]), ('mean', m1, c['gm_lo'][a], c['gm_up'][a]),
                                      ('var', m2, c['gv_lo'][a], c['gv_up'][a])):
                # the true value lies in [lo, hi]; the quadrature is accurate to about 1e-30
                ok = (mpf(float(lo)) - mpf(10) ** -25 <= val <= mpf(float(hi)) + mpf(10) ** -25)
                wid = (hi - lo) / (1.0 + abs(hi))
                dev = max(abs(val - mpf(float(lo))), abs(val - mpf(float(hi))))
                worst = max(worst, dev)
                nchk += 1
                if not (ok and wid <= 1e-13 and dev < mpf(10) ** -12):
                    ok_case = False
                    print('   FAIL class', a, nm, val, lo, hi)
        # sub-classes of the gaps: boundaries from the survival values
        for a in range(Ng):
            n = int(c['nsg'][a])
            sa = sum(lohi(I['s'][a])) / 2
            sb = sum(lohi(I['s'][a + 1])) / 2
            if a == Ng - 1 and tail > 0:
                ss = [sa * (mpf(tail - j) / tail) ** 3 for j in range(tail + 1)]
            else:
                ss = [sa - (sa - sb) * mpf(i) / n for i in range(n + 1)]
            tot_w = mpf(0)
            mean_mix = mpf(0)
            second = mpf(0)
            for i in range(n):
                L = -mpmath.log(ss[i]) / hm
                U = None if ss[i + 1] == 0 else -mpmath.log(ss[i + 1]) / hm
                p, m1, m2 = moments_quad(hm, L, U)
                wcond = p / (sa - sb)
                for (nm, val, lo, hi) in (('w', wcond, c['gsw_lo'][a, i], c['gsw_up'][a, i]),
                                          ('mean', m1, c['gsm_lo'][a, i], c['gsm_up'][a, i]),
                                          ('var', m2, c['gsv_lo'][a, i], c['gsv_up'][a, i])):
                    ok = (mpf(float(lo)) - mpf(10) ** -25 <= val <= mpf(float(hi)) + mpf(10) ** -25)
                    dev = max(abs(val - mpf(float(lo))), abs(val - mpf(float(hi))))
                    worst = max(worst, dev)
                    nchk += 1
                    if not (ok and dev < mpf(10) ** -12):
                        ok_case = False
                        print('   FAIL sub-class', a, i, nm, val, lo, hi)
                tot_w += mpf(float(c['gsw_up'][a, i]))
                mean_mix += mpf(float(c['gsw_up'][a, i])) * mpf(float(c['gsm_up'][a, i]))
                second += mpf(float(c['gsw_up'][a, i])) * (mpf(float(c['gsv_up'][a, i])) + mpf(float(c['gsm_up'][a, i])) ** 2)
            var_mix = second - mean_mix ** 2
            if not (abs(tot_w - 1) < 1e-12 and abs(mean_mix - mpf(float(c['gm_up'][a]))) < 1e-12
                    and abs(var_mix - mpf(float(c['gv_up'][a]))) < 1e-12):
                ok_case = False
                print('   FAIL mixture of sub-classes', a, tot_w, mean_mix, c['gm_up'][a], var_mix, c['gv_up'][a])
        # heights
        for b in range(Ny):
            t0 = sum(lohi(I['t'][b])) / 2
            t1 = sum(lohi(I['t'][b + 1])) / 2
            p = mpmath.quad(lambda y: 1 / hm, [t0, t1])
            m1 = mpmath.quad(lambda y: y / hm, [t0, t1]) / p
            m2 = mpmath.quad(lambda y: (y - m1) ** 2 / hm, [t0, t1]) / p
            for (nm, val, lo, hi) in (('p', p, c['py_lo'][b], c['py_up'][b]), ('mid', m1, c['ym_lo'][b], c['ym_up'][b]),
                                      ('var', m2, c['yv_lo'][b], c['yv_up'][b])):
                ok = (mpf(float(lo)) - mpf(10) ** -25 <= val <= mpf(float(hi)) + mpf(10) ** -25)
                dev = max(abs(val - mpf(float(lo))), abs(val - mpf(float(hi))))
                worst = max(worst, dev)
                nchk += 1
                if not (ok and dev < mpf(10) ** -12):
                    ok_case = False
                    print('   FAIL height class', b, nm, val, lo, hi)
            for i in range(sub):
                u0 = t0 + (t1 - t0) * mpf(i) / sub
                u1 = t0 + (t1 - t0) * mpf(i + 1) / sub
                mid = mpmath.quad(lambda y: y, [u0, u1]) / (u1 - u0)
                var = mpmath.quad(lambda y: (y - mid) ** 2, [u0, u1]) / (u1 - u0)
                dev = abs(var - mpf(float(c['yvs_up'][b, i])))
                for b2 in range(Ny):
                    v0 = sum(lohi(I['t'][b2])) / 2
                    v1 = sum(lohi(I['t'][b2 + 1])) / 2
                    for j in range(sub):
                        mid2 = v0 + (v1 - v0) * (mpf(2 * j + 1) / (2 * sub))
                        dev = max(dev, abs(abs(mid - mid2) - mpf(float(c['dms_up'][b, i, b2, j]))))
                        nchk += 1
                worst = max(worst, dev)
                if not dev < mpf(10) ** -12:
                    ok_case = False
                    print('   FAIL height sub-interval', b, i, dev)
        sp = float(np.sum(c['pg_up']))
        sm = float(np.sum(c['pg_up'] * c['gm_up']))
        if not (abs(sp - 1.0) < 1e-12 and abs(sm - 1.0 / h) < 1e-12 and abs(float(np.sum(c['py_up'])) - 1.0) < 1e-12):
            ok_case = False
            print('   FAIL totals', sp, sm)
        allok = allok and ok_case
        print('h2=%.2f Ng=%d Ny=%d ggrid=%s ygrid=%s sub=%d tail=%d: %d comparisons with quadrature, %s'
              % (h2, Ng, Ny, gg, yg, sub, tail, nchk, 'OK' if ok_case else 'FAIL'), flush=True)
    print('largest |quadrature - enclosure end| = %s' % mpmath.nstr(worst, 5))
    print('RESULT:', 'all class moments agree with numerical integration' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
