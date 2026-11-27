"""
Tests of the size integral of exact_mp.py.
(1) gamma_half(p, x) = Gamma(p/2, x) against mpmath.gammainc at 40 digits for p = 7, 9, 11, 13 and x from 1e-3 to 5e4.
(2) F(z, zeta) with the closed form I_p against int_{r_min}^{r_min+6} 2 r^4 P_r dr, P_r from mode ('R', r),
    by Gauss-Legendre quadrature in r.
"""
from mpmath import mp, mpf
import exact_mp as E

mp.dps = 40
worst = mpf(0)
for p in (7, 9, 11, 13):
    for x in ('0.001', '0.3', '1', '7.5', '42', '310', '2000', '50000'):
        a = E.gamma_half(p, mpf(x))
        b = mp.gammainc(mpf(p) / 2, mpf(x))
        worst = max(worst, abs(a - b) / b)
print("gamma_half vs mpmath.gammainc at 40 digits: largest relative difference", mp.nstr(worst, 3))

mp.dps = 30
E.RTOL = mpf(10) ** -12
for (xi, eta, zeta) in ((0.3, 0.5, 0.1), (0.12, 0.3, 0.05), (0.45, 0.7, 0.2)):
    rmin = -E.C / (2 * E.KAPPA * mpf(zeta))
    tri = E.Tri(xi, eta)
    for name, fk in (("F2", E.F2_k), ("F3hi", E.F3hi_k), ("F3lo", E.F3lo_k)):
        k = 1
        closed = fk(tri, k, zeta, E.Size('I', rmin), 10)[0]
        # Gauss-Legendre in r on [rmin, rmin + 6] (24 nodes on each of 4 pieces); the integrand at rmin + 6 is
        # below exp(-30) times its largest value because every union area exceeds 1
        xs, ws = E.gl_nodes(24)
        num = mpf(0)
        edges = [rmin, rmin + mpf('0.75'), rmin + 2, rmin + mpf('3.5'), rmin + 6]
        for a, b in zip(edges[:-1], edges[1:]):
            for s, w in zip(xs, ws):
                r = a + (b - a) * s
                num += w * (b - a) * 2 * r ** 4 * fk(tri, k, zeta, E.Size('R', r), 10)[0]
        print(f"z=({xi},{eta}) zeta={zeta} {name} k=2: closed form {mp.nstr(closed, 15)}  r-quadrature {mp.nstr(num, 15)}"
              f"  rel diff {mp.nstr((closed - num) / closed if closed else 0, 3)}", flush=True)
