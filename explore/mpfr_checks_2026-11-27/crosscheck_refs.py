"""
Checks of the references of mpfr_ref.py and of the constants of the enclosures.

A. The closed forms of Gamma(n + 1/2, z) of mpfr_ref.Ref.gamma_half (with MPFR erfc, and with the elementary bounds
   of erfc for sqrt(z) > 6.5) against MPFR's own incomplete gamma function gamma_inc at 256 bits, for 608 values
   of z in [0, 2000]: the two enclosures must overlap.  The same for Gamma(3, x), for P(Poisson(x) <= m) = Gamma(m+1, x)/m!, for the closed form
   of tail_upper, int_a^inf e^{-pi s^2}(1 + pi s^2) ds = (Gamma(1/2, pi a^2) + Gamma(3/2, pi a^2)) / (2 sqrt(pi)),
   and for U^-(n+1/2) against MPFR's pow.
B. The elementary bounds of erfc for x > 6.5 against MPFR erfc.
C. The constants: PI_LO, PI_HI, SQRT2_HALF_HI (verified.py), HALF_PI_LO/HI, TWO_PI_LO/HI, DMAX, GDER and
   gamma_complete (verified_deg.py), the constant U2lo of verified_g4j.area_cell, against MPFR with directed rounding.
D. The smallest argument above which verified.atan_lo returns 0 (information on its range of use).

Usage:  nice -n 15 python3 -B crosscheck_refs.py      Output: logs/crosscheck_refs.log
"""
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
LOG = os.path.join(HERE, "logs", "crosscheck_refs.log")

import gmpy2                      # noqa: E402
from gmpy2 import mpfr            # noqa: E402
import mpfr_ref as R              # noqa: E402


def log(msg):
    line = time.strftime("%H:%M:%S ") + msg
    print(line, flush=True)
    with open(LOG, "a") as f:
        f.write(line + "\n")


def overlap(a, b):
    return a[0] <= b[1] and b[0] <= a[1]


def main():
    os.makedirs(os.path.dirname(LOG), exist_ok=True)
    rnd = random.Random(20261127)
    ref = R.Ref(256)
    D, U = ref.D, ref.U
    log("crosscheck start; gmpy2 %s, %s" % (gmpy2.version(), gmpy2.mpfr_version()))
    # ---------------------------------------------------------------- A. incomplete gamma closed forms
    # MPFR's gamma_inc takes 14 ms at z = 1000 and 34 ms at z = 2000 (256 bits), so z stays below 2000 here
    zs = [0.0, 1e-300, 1e-20, 36.0, 42.25, 42.250000000000014, 700.0, 1999.0] + \
         [math.exp(rnd.uniform(math.log(1e-8), math.log(2000.0))) for _ in range(300)] + \
         [rnd.uniform(0.0, 50.0) for _ in range(300)]
    bad = 0; n = 0; wmax = 0.0
    t0 = time.time()
    for z in zs:
        Z = mpfr(z)
        for exact in (False, True):
            g = ref.gamma_half(Z, 9, exact=exact)
            for k in range(10):
                s = mpfr(k) + mpfr(0.5)
                gi = (D.gamma_inc(s, Z), U.gamma_inc(s, Z))
                n += 1
                if not overlap(g[k], gi):
                    bad += 1
                    log("  A MISMATCH z=%r s=%s exact=%s mine=[%s, %s] gamma_inc=[%s, %s]" % (z, s, exact, g[k][0], g[k][1], gi[0], gi[1]))
                if g[k][1] > 0:
                    wmax = max(wmax, float((g[k][1] - g[k][0]) / g[k][1]))
    log("A. Gamma(n+1/2, z), n = 0..9, closed form against gamma_inc: %d comparisons, %d without overlap; largest "
        "relative width of the closed form %.3g; %.0f s" % (n, bad, wmax, time.time() - t0))
    bad = 0; n = 0
    for z in zs:
        Z = mpfr(z)
        g = ref.gamma3(Z)
        gi = (D.gamma_inc(mpfr(3), Z), U.gamma_inc(mpfr(3), Z))
        n += 1
        bad += not overlap(g, gi)
    log("A. Gamma(3, x): %d comparisons, %d without overlap" % (n, bad))
    bad = 0; n = 0
    for _ in range(600):
        mm = rnd.randrange(0, 3)
        x = rnd.choice([rnd.uniform(0, 400), math.exp(rnd.uniform(-20, 7))])
        p = ref.poisson_cdf(mm, x)
        fac = math.factorial(mm)
        X = mpfr(x)
        gi = (D.div(D.gamma_inc(mpfr(mm + 1), X), fac), U.div(U.gamma_inc(mpfr(mm + 1), X), fac))
        n += 1
        if not overlap(p, gi):
            bad += 1
            log("  A Poisson MISMATCH m=%d x=%r" % (mm, x))
    log("A. P(Poisson(x) <= m), m = 0..2: %d comparisons with Gamma(m+1, x)/m!, %d without overlap" % (n, bad))
    bad = 0; n = 0
    for _ in range(600):
        a = rnd.choice([rnd.uniform(0.14, 11.3), math.exp(rnd.uniform(-10, 2.5))])
        tl = ref.tail3(a)
        A = mpfr(a)
        pa2 = (D.mul(ref.pi[0], A * A), U.mul(ref.pi[1], A * A))
        g12 = (D.gamma_inc(mpfr(0.5), pa2[1]), U.gamma_inc(mpfr(0.5), pa2[0]))      # Gamma(s, x) decreases in x
        g32 = (D.gamma_inc(mpfr(1.5), pa2[1]), U.gamma_inc(mpfr(1.5), pa2[0]))
        tw = (D.div(D.add(g12[0], g32[0]), U.mul(2, ref.spi[1])), U.div(U.add(g12[1], g32[1]), D.mul(2, ref.spi[0])))
        n += 1
        if not overlap(tl, tw):
            bad += 1
            log("  A tail MISMATCH a=%r mine=[%s,%s] gamma_inc=[%s,%s]" % (a, tl[0], tl[1], tw[0], tw[1]))
    log("A. closed form of tail_upper against (Gamma(1/2, pi a^2) + Gamma(3/2, pi a^2))/(2 sqrt pi): %d comparisons, "
        "%d without overlap" % (n, bad))
    bad = 0; n = 0
    for _ in range(2000):
        u = math.exp(rnd.uniform(math.log(1e-40), math.log(1e40)))
        Uv = mpfr(u)
        for k in (2, 3, 4, 5):
            p = ref.pow_neg(Uv, k)
            e = -(mpfr(k) + mpfr(0.5))
            q = (D.pow(Uv, e), U.pow(Uv, e))
            n += 1
            bad += not overlap(p, q)
    log("A. U^-(n+1/2), n = 2..5, against MPFR pow: %d comparisons, %d without overlap" % (n, bad))
    # ---------------------------------------------------------------- B. erfc bounds for large arguments
    bad = 0; n = 0; wmax = 0.0
    t0 = time.time()
    xs = [6.5000000000000009, 7.0, 40.0, 4300.0] + [rnd.uniform(6.5, 40.0) for _ in range(150)] + \
         [math.exp(rnd.uniform(math.log(6.5), math.log(5000.0))) for _ in range(150)]
    for x in xs:
        X = mpfr(x)
        b = ref.erfc_bounds_large(X, X)
        e = (D.erfc(X), U.erfc(X))
        n += 1
        if not (b[0] <= e[0] and e[1] <= b[1]):
            bad += 1
            log("  B erfc MISMATCH x=%r bounds=[%s, %s] erfc=[%s, %s]" % (x, b[0], b[1], e[0], e[1]))
        wmax = max(wmax, float((b[1] - b[0]) / b[1]))
    log("B. elementary bounds of erfc(x), 6.5 < x <= 4300: %d arguments, %d with MPFR erfc outside the bounds; largest "
        "relative width of the bounds %.3g (at x just above 6.5); %.0f s" % (n, bad, wmax, time.time() - t0))
    # ---------------------------------------------------------------- C. constants
    import prod_calls as P
    import numpy as np
    V, VD, VG = P.V, P.VD, P.VG
    pi = ref.pi
    rows = []

    def chk(name, value, lo=None, hi=None):
        """value must be <= lo (a lower bound of the exact constant) or >= hi (an upper bound)"""
        if lo is not None:
            ok = mpfr(value) <= lo
            rows.append((name, value, 'lower', ok))
        if hi is not None:
            ok = mpfr(value) >= hi
            rows.append((name, value, 'upper', ok))
    chk('verified.PI_LO', V.PI_LO, lo=pi[0]); chk('verified.PI_HI', V.PI_HI, hi=pi[1])
    chk('verified.SQRT2_HALF_HI', V.SQRT2_HALF_HI, hi=U.sqrt(mpfr(0.5)))
    chk('verified_deg.HALF_PI_LO', VD.HALF_PI_LO, lo=D.div(pi[0], 2)); chk('verified_deg.HALF_PI_HI', VD.HALF_PI_HI, hi=U.div(pi[1], 2))
    chk('verified_deg.TWO_PI_LO', VD.TWO_PI_LO, lo=D.mul(pi[0], 2)); chk('verified_deg.TWO_PI_HI', VD.TWO_PI_HI, hi=U.mul(pi[1], 2))
    e1 = ref.e1
    for M in range(7):
        p = mpfr(M) + mpfr(2.5)
        # sup_z z^p e^{-z} = (p/e)^p, increasing in p/e: upper bound from the lower bound of e
        val = U.pow(U.div(p, e1[0]), p)
        chk('verified_deg.DMAX[%d] >= ((M+5/2)/e)^(M+5/2)' % M, float(VD.DMAX[M]), hi=val)
    gmax = max(U.mul(U.gamma(mpfr(M) + mpfr(4.5)), U.pow(mpfr(3), -(mpfr(M) + mpfr(4.5)))) for M in range(7))
    chk('verified_deg.GDER >= max_M Gamma(M+9/2) 3^-(M+9/2) (= %.6f)' % float(gmax), VD.GDER, hi=gmax)
    lo7 = np.zeros(7); hi7 = np.zeros(7)
    VD.gamma_complete(lo7, hi7)
    for M in range(7):
        g = (D.gamma(mpfr(M) + mpfr(3.5)), U.gamma(mpfr(M) + mpfr(3.5)))
        chk('verified_deg.gamma_complete lo[%d]' % M, float(lo7[M]), lo=g[0])
        chk('verified_deg.gamma_complete hi[%d]' % M, float(hi7[M]), hi=g[1])
    dn = lambda x: float(np.nextafter(x, -np.inf))
    U2lo = dn(dn(dn(4.0 * V.PI_LO) / 3.0) + 0.5 * dn(math.sqrt(3.0)))         # the expression of verified_g4j.area_cell
    chk('verified_g4j.area_cell U2lo <= 4 pi/3 + sqrt(3)/2', U2lo, lo=D.add(D.div(D.mul(4, pi[0]), 3), D.div(D.sqrt(mpfr(3)), 2)))
    nbad = sum(1 for r in rows if not r[3])
    for r in rows:
        log("C. %-62s %-24r %s bound: %s" % (r[0], r[1], r[2], 'holds' if r[3] else 'FAILS'))
    log("C. %d constant checks, %d fail" % (len(rows), nbad))
    # ---------------------------------------------------------------- D. range of verified.atan_lo
    lo, hi = 1.0, 1e300
    for _ in range(2000):
        mid = math.exp(0.5 * (math.log(lo) + math.log(hi)))      # geometric mean without overflow
        if not (lo < mid < hi):
            break
        if V.atan_lo(mid) > 0.0:
            lo = mid
        else:
            hi = mid
        if hi / lo < 1 + 1e-15:
            break
    zero_above = [V.atan_lo(x) for x in (hi, hi * 10, 1e200, 1e300)]
    log("D. verified.atan_lo(z) > 0 up to z = %.6g and 0 from z = %.6g on (z*z overflows; values above: %s); the runs "
        "call it with z <= 2^27 = %.3g" % (lo, hi, zero_above, 2.0 ** 27))
    log("crosscheck end")


if __name__ == "__main__":
    main()
