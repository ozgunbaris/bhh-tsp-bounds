"""
Reviewer's test of the elementary enclosures of verified_deg.py against 40-digit values (mpmath).
Usage: python3 rev_elem.py <module dir> <n> [seed]
Prints one line per group with the number of arguments and the number of violated bounds.
"""
import sys, os
moddir = sys.argv[1]
n = int(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 771
sys.path.insert(0, moddir)
import numpy as np
import mpmath as mp
import verified_deg as V
mp.mp.dps = 40
rng = np.random.default_rng(seed)
nxt = np.nextafter
bad_total = 0


def report(name, cnt, bad, extra=''):
    global bad_total
    bad_total += bad
    print('%-28s arguments %7d  violations %d %s' % (name, cnt, bad, extra), flush=True)


# ---------------------------------------------------------------- arctangent
zs = [0.0, 5e-324, 1e-323, 2.2250738585072014e-308, 1e-300, 1e-160, 1e-155, 1e-154, 0.0625, nxt(0.0625, 1), nxt(0.0625, 0),
      0.0626, 0.25, 1.0, 1e100, nxt(1e100, 0), nxt(1e100, np.inf), 1e154, 1.4e154, 1e200, 1.7976931348623157e308, np.inf]
# arguments whose halvings end next to the threshold 1/16: tan(2^k * 1/16) and neighbours
for k in range(1, 5):
    t = float(mp.tan(mp.mpf(2) ** k / 16)) if 2 ** k / 16 < 1.57 else None
    if t:
        x = t
        for _ in range(40):
            zs.append(x); x = float(nxt(x, 0))
        x = t
        for _ in range(40):
            x = float(nxt(x, np.inf)); zs.append(x)
zs = np.concatenate([zs, 10.0 ** rng.uniform(-320, 308, n), 10.0 ** rng.uniform(-8, 3, n), rng.uniform(0, 0.13, n),
                     rng.uniform(0, 4, n), 2.0 ** rng.integers(-60, 60, 2000) * rng.integers(1, 9, 2000)])
bad = 0; wmax = 0.0; tight_lo = 1e9; tight_hi = 1e9
for z in zs:
    z = float(z)
    lo = V.atan_lo(z); hi = V.atan_hi(z)
    t = mp.atan(mp.mpf(z)) if z < np.inf else mp.pi / 2
    if not (mp.mpf(lo) <= t <= mp.mpf(hi)):
        bad += 1
        if bad <= 5:
            print('  atan violation', repr(z), repr(lo), repr(hi), mp.nstr(t, 25))
    if 1e-3 < z < 1e3:
        u = float(np.spacing(float(t)))
        tight_lo = min(tight_lo, float((t - mp.mpf(lo)) / u)); tight_hi = min(tight_hi, float((mp.mpf(hi) - t) / u))
        wmax = max(wmax, (hi - lo) / u)
report('arctangent', len(zs), bad, '(distance of the bounds from the value, in ulp: smallest %.3f below, %.3f above; largest width %.0f ulp)' % (tight_lo, tight_hi, wmax))

# ---------------------------------------------------------------- arccosine
vs = [-1.0, 1.0, 0.0, nxt(1.0, 0), nxt(-1.0, 0), nxt(1.0, 2), nxt(-1.0, -2), -1.5, 1.5, 1e300, -1e300, 5e-324, -5e-324, np.inf, -np.inf]
x = 1.0
for _ in range(200):
    x = float(nxt(x, 0)); vs.append(x); vs.append(-x)
vs = np.concatenate([vs, rng.uniform(-1, 1, n), 1.0 - 10.0 ** rng.uniform(-17, 0, n), -1.0 + 10.0 ** rng.uniform(-17, 0, n),
                     rng.uniform(-1e-3, 1e-3, n // 4), 10.0 ** rng.uniform(-300, 0, n // 4)])
bad = 0; tight_lo = 1e9; tight_hi = 1e9; wmax = 0
for v in vs:
    v = float(v)
    lo = V.acos_lo(v); hi = V.acos_hi(v)
    t = mp.acos(mp.mpf(min(1.0, max(-1.0, v))))
    if not (mp.mpf(lo) <= t <= mp.mpf(hi)):
        bad += 1
        if bad <= 5:
            print('  acos violation', repr(v), repr(lo), repr(hi), mp.nstr(t, 25))
    if -0.999 < v < 0.999:
        u = float(np.spacing(float(t)))
        tight_lo = min(tight_lo, float((t - mp.mpf(lo)) / u)); tight_hi = min(tight_hi, float((mp.mpf(hi) - t) / u))
        wmax = max(wmax, (hi - lo) / u)
report('arccosine', len(vs), bad, '(smallest distance %.3f ulp below, %.3f ulp above; largest width %.0f ulp for |v| < 0.999)' % (tight_lo, tight_hi, wmax))

# ---------------------------------------------------------------- direction angle (interval arguments)
out = np.zeros(2)
bad = 0; cnt = 0; fail = 0
for it in range(n // 2):
    dx = float(rng.standard_normal()) * 10.0 ** rng.integers(-6, 4)
    dy = float(rng.standard_normal()) * 10.0 ** rng.integers(-6, 4)
    if it % 7 == 0:
        dx = 0.0
    if it % 11 == 0:
        dy = 0.0
    if it % 13 == 0:
        dy = dx if it % 2 else -dx
    if dx == 0.0 and dy == 0.0:
        continue
    sx = int(dx > 0) - int(dx < 0); sy = int(dy > 0) - int(dy < 0)
    if sx == 0:
        xl = xh = 0.0
    else:
        xl = float(nxt(dx, -np.inf)); xh = float(nxt(dx, np.inf))
    if sy == 0:
        yl = yh = 0.0
    else:
        yl = float(nxt(dy, -np.inf)); yh = float(nxt(dy, np.inf))
    ok = V.direction(xl, xh, yl, yh, sx, sy, out)
    if not ok:
        fail += 1
        continue
    cnt += 1
    for (px, py) in ((dx, dy), (xl, yl), (xl, yh), (xh, yl), (xh, yh)):
        t = mp.atan2(mp.mpf(py), mp.mpf(px))
        if t < 0:
            t += 2 * mp.pi
        if not (mp.mpf(out[0]) <= t <= mp.mpf(out[1])) and not (mp.mpf(out[0]) <= t + 2 * mp.pi <= mp.mpf(out[1])):
            bad += 1
            if bad <= 5:
                print('  direction violation', dx, dy, out, mp.nstr(t, 25))
report('direction angle', cnt, bad, '(%d calls returned no enclosure)' % fail)

# ---------------------------------------------------------------- incomplete gamma
lo = np.zeros(7); hi = np.zeros(7)
zs = [0.0, 5e-324, 1e-320, 1e-300, 1e-200, 1e-100, 1e-20, 36.0, nxt(36.0, 0), nxt(36.0, 99), 700.0, nxt(700.0, 0), nxt(700.0, 999), 701.0,
      745.0, 746.0, 1e3, 1e5, 1e8, 1e11, 1e13, 0.75, 1.25, 1.75, 0.25]
for q in (0.25, 0.75, 1.25, 1.75, 2.25, 2.75, 3.25):       # arguments at which the stopping rule 2z <= (2n+3)/2 changes
    for d in (-1, 0, 1):
        zs.append(float(nxt(q, q + d)) if d else q)
zs = np.concatenate([zs, rng.uniform(0, 40, n // 8), rng.uniform(30, 40, n // 40), rng.uniform(36, 720, n // 20), 10.0 ** rng.uniform(-30, 3.2, n // 8),
                     10.0 ** rng.uniform(-320, -30, n // 40)])
bad = 0; relw = 0.0
for z in zs:
    z = float(z)
    V.gamma_seq_both(z, lo, hi)
    for M in range(7):
        t = mp.gammainc(mp.mpf(7) / 2 + M, mp.mpf(z))
        if not (mp.mpf(lo[M]) <= t <= mp.mpf(hi[M])) or not np.isfinite(hi[M]) or np.isnan(lo[M]):
            bad += 1
            if bad <= 8:
                print('  gamma violation z=%r M=%d lo=%r hi=%r true=%s' % (z, M, lo[M], hi[M], mp.nstr(t, 25)))
        if z <= 10:
            relw = max(relw, (hi[M] - lo[M]) / float(t))
report('incomplete gamma', len(zs) * 7, bad, '(largest relative width for z <= 10: %.2e)' % relw)
V.gamma_complete(lo, hi)
bad = sum(0 if mp.mpf(lo[M]) <= mp.gamma(mp.mpf(7) / 2 + M) <= mp.mpf(hi[M]) else 1 for M in range(7))
report('complete gamma', 7, bad)
bad = 0
for M in range(7):
    s = mp.mpf(M) + mp.mpf(5) / 2
    if not (mp.mpf(float(V.DMAX[M])) >= (s / mp.e) ** s):
        bad += 1
    if not (mp.mpf(V.GDER) >= mp.gamma(mp.mpf(M) + mp.mpf(9) / 2) / mp.mpf(3) ** (mp.mpf(M) + mp.mpf(9) / 2)):
        bad += 1
report('constants DMAX, GDER', 14, bad)

# ---------------------------------------------------------------- size integrals
glo = np.zeros(7); ghi = np.zeros(7); ta = np.zeros(7); tb = np.zeros(7); tc = np.zeros(7); td = np.zeros(7)
bad = 0; cnt = 0; zero_lo = 0
def Gtrue(M, U, D0, D1):
    s_ = mp.mpf(7) / 2 + M
    v = mp.gammainc(s_, U * mp.mpf(D0) ** 2)
    if D1 < 1e300:
        v -= mp.gammainc(s_, U * mp.mpf(D1) ** 2)
    return U ** (-s_) * v
for it in range(n // 10):
    U = float(rng.uniform(3.1415926535897931, 30.0)) if it % 5 else float(V.PI_LO)
    Uw = float(10.0 ** rng.uniform(-16, -2)) if it % 4 else 0.0
    Uh = U + Uw
    mode = it % 3
    if mode == 0:       # bins as in pair_cell_value
        kappa = 0.54; c = -0.08
        ts = float(rng.choice([0.04, 0.02, 0.01, 0.005, 0.001, 2e-6]))
        b = int(rng.integers(1, 400))
        D0 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * b) * ts)))
        D1 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * (b - 1)) * ts))) if b > 1 else 1e300
    elif mode == 1:
        D0 = float(10.0 ** rng.uniform(-4, 1.5))
        D1 = D0 * float(1 + 10.0 ** rng.uniform(-12, 1)) if it % 2 else 1e300
    else:
        D0 = float(rng.uniform(0.05, 3.0))
        D1 = D0 * float(rng.uniform(1.0000001, 3.0))
    V.g_bounds(U, Uh, 1, D0, D1, glo, ghi, ta, tb, tc, td)
    cnt += 1
    for M in range(7):
        for Ux in (mp.mpf(U), mp.mpf(Uh), (mp.mpf(U) + mp.mpf(Uh)) / 2):
            t = Gtrue(M, Ux, D0, D1)
            if not (mp.mpf(glo[M]) <= t <= mp.mpf(ghi[M])) or np.isnan(glo[M]) or np.isnan(ghi[M]):
                bad += 1
                if bad <= 8:
                    print('  g_bounds violation', U, Uw, D0, D1, M, glo[M], ghi[M], mp.nstr(t, 20))
        if glo[M] == 0.0:
            zero_lo += 1
    V.g_bounds(U, Uh, 0, 0.0, 1e300, glo, ghi, ta, tb, tc, td)
    for M in range(7):
        s_ = mp.mpf(7) / 2 + M
        for Ux in (mp.mpf(U), mp.mpf(Uh)):
            t = Ux ** (-s_) * mp.gamma(s_)
            if not (mp.mpf(glo[M]) <= t <= mp.mpf(ghi[M])):
                bad += 1
                if bad <= 8:
                    print('  g_bounds (complete) violation', U, Uw, M)
report('size integrals', cnt, bad, '(%d lower bounds equal to 0)' % zero_lo)

# ---------------------------------------------------------------- base routines (cert_copy), spot check
bad = 0; cnt = 0
for x in np.concatenate([[0.0, 1e-300, 0.125, 700.0, nxt(700.0, 999), 1e4], rng.uniform(0, 720, n // 4), 10.0 ** rng.uniform(-20, 2.8, n // 4)]):
    x = float(x)
    l, h_ = V.expneg(x)
    t = mp.exp(-mp.mpf(x))
    cnt += 1
    if not (mp.mpf(l) <= t <= mp.mpf(h_)):
        bad += 1
report('expneg (cert_copy)', cnt, bad)
bad = 0; cnt = 0
for U in np.concatenate([[3.0, V.PI_LO, V.PI_HI], rng.uniform(3, 60, n // 4)]):
    U = float(U)
    t = mp.mpf(U) ** (-mp.mpf(7) / 2)
    cnt += 1
    if not (mp.mpf(V.pow_m72_lo(U)) <= t <= mp.mpf(V.pow_m72_hi(U))):
        bad += 1
report('pow_m72 (cert_copy)', cnt, bad)
print('TOTAL VIOLATIONS %d' % bad_total)
