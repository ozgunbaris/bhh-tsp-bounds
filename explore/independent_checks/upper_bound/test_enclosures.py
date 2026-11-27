"""
test_enclosures.py  (independent check of the upper bound)

Compares the enclosures of ivfix.py with mpmath values on random rational inputs.
Reference: mpmath at 40 significant digits (the level the plan asks for) and again at 110 digits.
A test passes when the reference lies in the enclosure, widened by the relative error of the reference
(10^-38 at 40 digits, 10^-108 at 110 digits), and when the enclosure is narrower than 10^-80 relative.

usage: python3 test_enclosures.py [n_per_function] [seed]
"""
import random
import sys
from fractions import Fraction

import mpmath

import ivfix as F


def rnd_frac(rng, lo, hi):
    """random rational in [lo, hi] with a random denominator, so that most inputs are not dyadic"""
    d = rng.randint(1, 10 ** 6)
    n = rng.randint(int(lo * d), int(hi * d))
    return Fraction(n, d)


def mp_of(fr):
    return mpmath.mpf(fr.numerator) / mpmath.mpf(fr.denominator)


def check(name, enc, fref, x, dps, results, need_narrow=True):
    with mpmath.workdps(dps + 10):
        v = fref(mp_of(x))
        lo = mp_of(enc.frac_lo())
        hi = mp_of(enc.frac_hi())
        tol = abs(v) * mpmath.mpf(10) ** (-(dps - 2)) + mpmath.mpf(10) ** (-(dps + 5))
        ok = (lo - tol <= v <= hi + tol)
        width = hi - lo
        narrow = width <= abs(v) * mpmath.mpf(10) ** -80 + mpmath.mpf(10) ** -85
    r = results.setdefault(name, [0, 0, 0])
    r[0] += 1
    r[1] += (not ok)
    r[2] += (need_narrow and not narrow)
    if not ok:
        print('FAIL', name, 'dps', dps, 'x =', float(x), 'ref', mpmath.nstr(v, 30), 'enc', enc)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    results = {}
    for dps in (40, 110):
        for _ in range(n):
            x = rnd_frac(rng, -30, 30)
            xi = F.Iv.exact(x)
            # the enclosure of the input is [lo, hi]; test the function at both ends of it
            for V in (xi.lo, xi.hi):
                pt = Fraction(V, F.SCALE)
                check('exp', F.exp_iv(F.Iv(V, V)), mpmath.exp, pt, dps, results)
            x = rnd_frac(rng, 1e-6, 200)
            if x <= 0:
                continue
            check('log_exact', F.log_exact(x), mpmath.log, x, dps, results)
            V = F.Iv.exact(x).hi
            check('log', F.log_iv(F.Iv(V, V)), mpmath.log, Fraction(V, F.SCALE), dps, results)
            x = rnd_frac(rng, 0, 60)
            V = F.Iv.exact(x).lo
            check('atan', F.atan_iv(F.Iv(V, V)), mpmath.atan, Fraction(V, F.SCALE), dps, results)
            x = rnd_frac(rng, 0, 1)
            V = F.Iv.exact(x).lo
            check('asin', F.asin_iv(F.Iv(V, V)), mpmath.asin, Fraction(V, F.SCALE), dps, results)
            x = rnd_frac(rng, 0, 100)
            V = F.Iv.exact(x).hi
            check('sqrt', F.Iv(V, V).sqrt(), mpmath.sqrt, Fraction(V, F.SCALE), dps, results)
        # special points
        # near x = 1 the enclosure of asin is only about 2^-160 wide (square-root behaviour), so no width test there
        for V in (0, F.SCALE, F.SCALE - 1, F.SCALE // 2, (F.SCALE * 7071067811865476) // 10 ** 16):
            check('asin_edge', F.asin_iv(F.Iv(V, V)), mpmath.asin, Fraction(V, F.SCALE), dps, results, need_narrow=False)
        for V in (1, F.SCALE, F.SCALE + 1, 10 ** 6 * F.SCALE):
            check('atan', F.atan_iv(F.Iv(V, V)), mpmath.atan, Fraction(V, F.SCALE), dps, results)
        for V in (-40 * F.SCALE, -F.SCALE, 0, F.SCALE // 8, 40 * F.SCALE):
            check('exp', F.exp_iv(F.Iv(V, V)), mpmath.exp, Fraction(V, F.SCALE), dps, results)
        with mpmath.workdps(dps + 10):
            pi_ref = +mpmath.pi
        enc = F.pi_iv()
        with mpmath.workdps(dps + 10):
            okpi = mp_of(enc.frac_lo()) - mpmath.mpf(10) ** (-dps + 2) <= pi_ref <= mp_of(enc.frac_hi()) + mpmath.mpf(10) ** (-dps + 2)
        r = results.setdefault('pi', [0, 0, 0])
        r[0] += 1
        r[1] += (not okpi)
        # ln 2
        check('ln2', F.ln2_iv(), lambda t: mpmath.log(2), Fraction(2), dps, results)
    # interval arithmetic: products and quotients of random intervals against exact rationals
    bad = 0
    for _ in range(n):
        a = rnd_frac(rng, -50, 50)
        b = rnd_frac(rng, 0.001, 50)
        A, B = F.Iv.exact(a), F.Iv.exact(b)
        for val, enc in ((a * b, A * B), (a / b, A / B), (a + b, A + B), (a - b, A - B), (a * a, A.sqr())):
            if not (enc.frac_lo() <= val <= enc.frac_hi()):
                bad += 1
    results['arith'] = [5 * n, bad, 0]
    allok = True
    for k, (cnt, fail, wide) in sorted(results.items()):
        print('%-10s cases %6d  outside %d  too wide %d' % (k, cnt, fail, wide))
        allok &= (fail == 0 and wide == 0)
    print('ALL PASS' if allok else 'SOME FAILED')
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
