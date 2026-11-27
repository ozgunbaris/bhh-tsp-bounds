"""
Test of the enclosures of the arctangent, the arccosine, the direction angle and the incomplete gamma functions
of verified_deg.py against 40-digit values of mpmath.

For every argument the script checks  lower bound <= value <= upper bound  in exact rational arithmetic on the
40-digit value, and it records the largest width.  Arguments: random doubles, doubles next to the end points of
the ranges, and the arguments at which the routines change their branch.

Usage: python3 test_elementary.py n seed
"""
import sys
import math
import numpy as np
import mpmath as mp
import verified_deg as V

mp.mp.dps = 40


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 11
    rng = np.random.default_rng(seed)
    bad = 0
    # ---- arctangent
    zs = np.concatenate([10.0 ** rng.uniform(-12, 12, n), rng.uniform(0, 2, n), [0.0, 5e-324, 1e-300, 0.0625,
                         np.nextafter(0.0625, 1), 0.25, 1.0, 1e100, 1.0000001e100, 1e200, 1e308]])
    wmax = 0.0
    for z in zs:
        z = float(z)
        lo = V.atan_lo(z); hi = V.atan_hi(z)
        t = mp.atan(mp.mpf(z))
        if not (mp.mpf(lo) <= t <= mp.mpf(hi)):
            bad += 1
            print('atan', z, lo, hi, t)
        if z < 1e100:
            wmax = max(wmax, (hi - lo) / max(float(t), 1e-300))
    print('arctangent: %d arguments, largest relative width for arguments below 1e100: %.3e' % (len(zs), wmax))
    # ---- arccosine
    vs = np.concatenate([rng.uniform(-1, 1, n), 1.0 - 10.0 ** rng.uniform(-16, 0, n), -1.0 + 10.0 ** rng.uniform(-16, 0, n),
                         [-1.0, 1.0, 0.0, np.nextafter(1.0, 0), np.nextafter(-1.0, 0), -1.5, 1.5]])
    wmax = 0.0
    for v in vs:
        v = float(v)
        lo = V.acos_lo(v); hi = V.acos_hi(v)
        t = mp.acos(mp.mpf(min(1.0, max(-1.0, v))))
        if not (mp.mpf(lo) <= t <= mp.mpf(hi)):
            bad += 1
            print('acos', v, lo, hi, t)
        wmax = max(wmax, hi - lo)
    print('arccosine: %d arguments, largest width %.3e' % (len(vs), wmax))
    # ---- direction angle
    out = np.zeros(2)
    wmax = 0.0
    m = 0
    for it in range(n):
        dx = float(rng.standard_normal()) * 10.0 ** rng.integers(-3, 3)
        dy = float(rng.standard_normal()) * 10.0 ** rng.integers(-3, 3)
        if it % 7 == 0:
            dx = 0.0
        if it % 11 == 0:
            dy = 0.0
        if dx == 0.0 and dy == 0.0:
            continue
        sx = int(dx > 0) - int(dx < 0); sy = int(dy > 0) - int(dy < 0)
        ok = V.direction(dx, dx, dy, dy, sx, sy, out)
        if not ok:
            bad += 1
            print('direction failed', dx, dy)
            continue
        t = mp.atan2(mp.mpf(dy), mp.mpf(dx))
        if t < 0:
            t += 2 * mp.pi
        # the enclosure may represent the angle 0 as 2 pi
        if not (mp.mpf(out[0]) <= t <= mp.mpf(out[1])) and not (mp.mpf(out[0]) <= t + 2 * mp.pi <= mp.mpf(out[1])):
            bad += 1
            print('direction', dx, dy, out, t)
        wmax = max(wmax, out[1] - out[0])
        m += 1
    print('direction angle: %d vectors, largest width %.3e' % (m, wmax))
    # ---- incomplete gamma functions
    lo = np.zeros(7); hi = np.zeros(7)
    wrel = 0.0
    zs = np.concatenate([rng.uniform(0, 40, n // 10), 10.0 ** rng.uniform(-8, 2.8, n // 10), [0.0, 700.0, 701.0, 1e-300]])
    for z in zs:
        z = float(z)
        V.gamma_seq_both(z, lo, hi)
        for M in range(7):
            t = mp.gammainc(mp.mpf(7) / 2 + M, mp.mpf(z))
            if not (mp.mpf(lo[M]) <= t <= mp.mpf(hi[M])):
                bad += 1
                print('gamma', z, M, lo[M], hi[M], t)
            if z <= 16.0:
                wrel = max(wrel, (hi[M] - lo[M]) / float(t))
    V.gamma_complete(lo, hi)
    for M in range(7):
        t = mp.gamma(mp.mpf(7) / 2 + M)
        if not (mp.mpf(lo[M]) <= t <= mp.mpf(hi[M])):
            bad += 1
            print('gamma complete', M)
    print('incomplete gamma functions: %d arguments, 7 orders each, largest relative width for arguments up to 16: %.3e'
          % (len(zs), wrel))
    # ---- size integrals
    glo = np.zeros(7); ghi = np.zeros(7); ta = np.zeros(7); tb = np.zeros(7); tc = np.zeros(7); td = np.zeros(7)
    for M in range(7):
        if not (mp.mpf(float(V.DMAX[M])) >= ((mp.mpf(M) + mp.mpf(5) / 2) / mp.e) ** (mp.mpf(M) + mp.mpf(5) / 2)):
            bad += 1
            print('DMAX', M)
        if not (mp.mpf(V.GDER) >= mp.gamma(mp.mpf(M) + mp.mpf(9) / 2) / mp.mpf(3) ** (mp.mpf(M) + mp.mpf(9) / 2)):
            bad += 1
            print('GDER', M)
    wrel = 0.0
    wrel_g = [0.0]
    cnt = 0
    for it in range(n // 20):
        U = float(rng.uniform(3.2, 12.0))
        Uw = float(10.0 ** rng.uniform(-15, -3))
        D0 = float(rng.uniform(0.05, 2.5))
        D1 = D0 * float(rng.uniform(1.01, 3.0)) if it % 3 else 1e300
        V.g_bounds(U, U + Uw, 1, D0, D1, glo, ghi, ta, tb, tc, td)
        for M in range(7):
            s_ = mp.mpf(7) / 2 + M
            for Ux in (mp.mpf(U), mp.mpf(U + Uw)):
                t = Ux ** (-s_) * (mp.gammainc(s_, Ux * mp.mpf(D0) ** 2) - (mp.gammainc(s_, Ux * mp.mpf(D1) ** 2) if D1 < 1e300 else 0))
                if not (mp.mpf(glo[M]) <= t <= mp.mpf(ghi[M])):
                    bad += 1
                    print('g_bounds', U, Uw, D0, D1, M, glo[M], ghi[M], t)
                if Uw < 1e-12 and t > 0:
                    wrel_g[0] = max(wrel_g[0], float((mp.mpf(ghi[M]) - mp.mpf(glo[M])) / t))
        cnt += 1
        V.g_bounds(U, U + Uw, 0, 0.0, 1e300, glo, ghi, ta, tb, tc, td)
        for M in range(7):
            s_ = mp.mpf(7) / 2 + M
            for Ux in (mp.mpf(U), mp.mpf(U + Uw)):
                t = Ux ** (-s_) * mp.gamma(s_)
                if not (mp.mpf(glo[M]) <= t <= mp.mpf(ghi[M])):
                    bad += 1
                    print('g_bounds complete', U, M)
    print('size integrals: %d parameter sets, both modes, 7 orders each; largest relative width of a bin integral for '
          'union widths below 1e-12: %.3e' % (cnt, wrel_g[0]))
    print('invalid bounds: %d' % bad)
    print('RESULT: %s' % ('PASS' if bad == 0 else 'FAIL'))
    sys.exit(0 if bad == 0 else 1)


if __name__ == '__main__':
    main()
