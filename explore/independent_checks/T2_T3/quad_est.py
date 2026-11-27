"""
Quadrature estimates (not verified, no bound) of T2 and T3 from the exact integrands of exact_mp.py:
    T = 4 pi kappa int_D int_0^zmax F(z, zeta) dzeta dz.
Coordinates: xi = u^2 / 2 with u in [0, 1] (removes the square-root behaviour of the height of D at xi = 0),
eta = t * sqrt(1 - (1 - xi)^2) with t in [0, 1]; zeta on the pieces [0, 0.05, 0.15, 0.3, 0.45, zmax].
Gauss-Legendre with n nodes per coordinate (per zeta piece).

    python3 quad_est.py T2|T3 <n>
"""
import sys, time, math
from mpmath import mp, mpf
import exact_mp as E

fam, n = sys.argv[1], int(sys.argv[2])
mp.dps = 30
E.RTOL = mpf(10) ** -9
zmax = mpf('0.575') if fam == "T2" else mpf('0.5')
zpieces = [mpf(0), mpf('0.05'), mpf('0.15'), mpf('0.3'), mpf('0.45'), zmax]
xs, ws = E.gl_nodes(n)
t0 = time.time()
tot = mpf(0)
tot_hi = mpf(0)
for u, wu in zip(xs, ws):
    xi = u * u / 2
    jx = u                                   # d xi / d u
    hgt = mp.sqrt(1 - (1 - xi) ** 2)
    for t, wt in zip(xs, ws):
        eta = t * hgt
        jt = hgt
        for a, b in zip(zpieces[:-1], zpieces[1:]):
            for s, wz in zip(xs, ws):
                zeta = a + (b - a) * s
                w = wu * wt * wz * (b - a) * jx * jt
                if fam == "T2":
                    v = E.F2(xi, eta, zeta, n=10)[0]
                    tot += w * v
                else:
                    vh = E.F3hi(xi, eta, zeta, n=10)[0]
                    vl = E.F3lo(xi, eta, zeta, n=10)[0]
                    tot += w * (vh + vl)
                    tot_hi += w * vh
    print(f"u={float(u):.4f} done, {time.time() - t0:.0f} s", flush=True)
K = 4 * mp.pi * E.KAPPA
print(f"{fam} quadrature estimate with n={n}: {mp.nstr(K * tot, 12)}" +
      (f"  (high part {mp.nstr(K * tot_hi, 12)}, low part {mp.nstr(K * (tot - tot_hi), 12)})" if fam == "T3" else "") +
      f"  [{time.time() - t0:.0f} s]", flush=True)
