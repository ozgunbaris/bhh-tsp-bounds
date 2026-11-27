"""
Tests of the routines in verified_ext.py against exact or high-precision values.
  1. Gamma(7/2, z), I7 and the r = 0 versions against mpmath
  2. covering half-angles and triangle angles: lower bound <= true value <= upper bound
  3. free_area_lo <= exact area of the open-vertex disk outside the other two disks (all z of a cell)
  4. ring_in_lo <= area of the ring inside the open-vertex disk and outside the far disk (numerical quadrature)
  5. psi2_cell <= exact integrand of T2' at random points of random cells (float quadrature of f2_proto)
"""
import math, random
import numpy as np
import mpmath as mp
from verified import PI_LO, PI_HI, cov_angle_hi, angle_hi, H_lo, up, dn, SQRT2_HALF_HI
from verified_ext import (gamma72_lo, gamma72_hi, I7_lo, I7_hi, H_hi0, cov_angle_lo, angle_lo, free_area_lo,
                          ring_in_lo, cell_geometry, psi2_cell)
from certificate import lens, union3
from f2_proto import term_k, half_angle, arc_inter

mp.mp.dps = 30
random.seed(5)
rng = np.random.default_rng(5)

# 1. incomplete gamma
for _ in range(4000):
    z = random.choice([0.0, random.uniform(0, 1), random.uniform(0, 60), 10 ** random.uniform(-12, 0)])
    tr = mp.gammainc(mp.mpf(3.5), mp.mpf(z))
    assert mp.mpf(gamma72_lo(z)) <= tr <= mp.mpf(gamma72_hi(z)), z
    assert gamma72_hi(z) - gamma72_lo(z) < 1e-10, z
    U = random.uniform(0.5, 300); r = random.choice([0.0, random.uniform(0, 3)])
    t7 = mp.mpf(U) ** mp.mpf(-3.5) * mp.gammainc(mp.mpf(3.5), mp.mpf(U) * mp.mpf(r) ** 2)
    assert mp.mpf(I7_lo(U, r)) <= t7 <= mp.mpf(I7_hi(U, r)), (U, r)
    t5 = mp.mpf(U) ** mp.mpf(-2.5) * mp.gammainc(mp.mpf(2.5), mp.mpf(U) * mp.mpf(r) ** 2)
    assert mp.mpf(H_lo(U, r)) <= t5 <= mp.mpf(H_hi0(U, r)), (U, r)
print("1. Gamma(7/2), I7 and H at r = 0: bounds valid on 4000 inputs")

# 2. angles
def true_half(l, rho, B):
    arg = (l * l + rho * rho - B * B) / (2 * l * rho)
    return 0.0 if arg >= 1 else (math.pi if arg <= -1 else math.acos(arg))
worst = 0.0
for _ in range(60000):
    l0 = random.uniform(0.05, 1.2); w = random.choice([0.0, random.uniform(0, 0.03)])
    l_lo, l_hi = l0, l0 + w
    rho = random.uniform(0.01, 4.0); B = random.uniform(0.05, 4.0)
    lo = cov_angle_lo(l_lo, l_hi, rho, B); hi = cov_angle_hi(l_lo, l_hi, rho, B)
    for t in range(4):
        l = l_lo + (l_hi - l_lo) * random.random()
        tr = true_half(l, rho, B)
        assert lo <= tr + 1e-13 and tr <= hi + 1e-13, (l_lo, l_hi, rho, B, lo, tr, hi)
    if w == 0.0:
        worst = max(worst, hi - lo)
print(f"2a. covering half-angle bounds valid on 60000 inputs (largest gap for exact sides {worst:.1e})")
for _ in range(20000):
    a = random.uniform(0.1, 1.2); b = random.uniform(0.1, 1.2); o = random.uniform(abs(a - b) + 1e-3, a + b - 1e-3)
    tr = math.acos((a * a + b * b - o * o) / (2 * a * b))
    e = 1e-15
    lo = angle_lo(a * (1 - e), a * (1 + e), b * (1 - e), b * (1 + e), o * (1 - e), o * (1 + e))
    hi = angle_hi(a * (1 - e), a * (1 + e), b * (1 - e), b * (1 + e), o * (1 - e), o * (1 + e))
    assert lo <= tr <= hi and hi - lo < 1e-6, (a, b, o, lo, tr, hi)
print("2b. triangle angle bounds valid on 20000 inputs")

# helpers for cells
def geometry(xc, yc, delta):
    Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); mm = np.zeros(3); mlo = np.zeros(3); oh = np.zeros(3); ol = np.zeros(3)
    cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, oh, ol)
    return Llo, Lhi, mm, mlo, oh, ol

def random_cell(kxy):
    n_xy = 1 << kxy; h = 0.5 / n_xy
    while True:
        ix = random.randrange(0, n_xy); ie = random.randrange(0, int(0.8660254 / h) + 1)
        x0 = ix * h; x1 = x0 + h; e0 = ie * h; e1 = e0 + h
        if x1 <= 0.5 and (1 - x0) ** 2 + e1 ** 2 <= 1.0:
            return 0.5 * (x0 + x1), 0.5 * (e0 + e1), h

def tri(zx, zy):
    X = np.array([0.0, 1.0, zx]); Y = np.array([0.0, 0.0, zy]); lam = np.zeros((3, 3))
    for a in range(3):
        for b in range(3):
            lam[a, b] = math.hypot(X[a] - X[b], Y[a] - Y[b])
    return X, Y, lam

def interior_angle(lam, v):
    j = (v + 1) % 3; k = (v + 2) % 3
    return math.acos(min(1.0, max(-1.0, (lam[v, j] ** 2 + lam[v, k] ** 2 - lam[j, k] ** 2) / (2 * lam[v, j] * lam[v, k]))))

# 2c. angle bounds of a cell contain the angles of all triangles of the cell
for _ in range(3000):
    xc, yc, h = random_cell(random.choice([4, 5, 6]))
    delta = up(h * SQRT2_HALF_HI)
    Llo, Lhi, mm, mlo, oh, ol = geometry(xc, yc, delta)
    for t in range(6):
        zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
        X, Y, lam = tri(zx, zy)
        for v in range(3):
            w = interior_angle(lam, v)
            assert ol[v] <= w + 1e-13 and w <= oh[v] + 1e-13, (xc, yc, v, ol[v], w, oh[v])
            for u in range(3):
                if u != v:
                    assert Llo[v, u] <= lam[v, u] <= Lhi[v, u]
print("2c. side and angle bounds of 3000 cells contain the values at random points of the cells")

# 3. free area
ratios = []
for _ in range(4000):
    xc, yc, h = random_cell(random.choice([4, 5, 6]))
    delta = up(h * SQRT2_HALF_HI)
    Llo, Lhi, mm, mlo, oh, ol = geometry(xc, yc, delta)
    k = random.randrange(3)
    f, e = ((1, 2), (0, 2), (1, 0))[k]
    xe = mm[e] + random.uniform(0, 1.2); xf = mm[f] + random.uniform(0, 1.2)
    lb = free_area_lo(Llo[k, e], Lhi[k, e], xe, Llo[k, f], Lhi[k, f], xf, oh[k], mlo[k], random.choice([12, 24, 48]))
    for t in range(4):
        zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
        X, Y, lam = tri(zx, zy)
        muk = max(lam[k, e], lam[k, f])
        rad = [0.0, 0.0, 0.0]; rad[e] = xe; rad[f] = xf; rad[k] = muk
        U3 = union3(rad[0], rad[1], rad[2], zx, zy)
        U2 = math.pi * xe * xe + math.pi * xf * xf - lens(xe, xf, lam[e, f])
        ex = U3 - U2
        assert lb <= ex + 1e-11, (xc, yc, k, xe, xf, lb, ex)
        if ex > 1e-3:
            ratios.append(lb / ex)
print(f"3. free_area_lo <= exact free area on 4000 cells (mean ratio {np.mean(ratios):.3f} where the area exceeds 0.001)")

# 4. ring inside the open-vertex disk
def ring_exact(s_in, s_out, lam, e, f, k, b, muk, n=400):
    om = interior_angle(lam, e)
    tot = 0.0
    for i in range(n):
        rho = s_in + (s_out - s_in) * (i + 0.5) / n
        pf = half_angle(lam[e, f], rho, b); pk = half_angle(lam[e, k], rho, muk)
        tot += rho * (2 * pk - arc_inter(pf, pk, om)) * (s_out - s_in) / n
    return tot
cnt = 0; ratios = []
for _ in range(4000):
    xc, yc, h = random_cell(random.choice([4, 5, 6]))
    delta = up(h * SQRT2_HALF_HI)
    Llo, Lhi, mm, mlo, oh, ol = geometry(xc, yc, delta)
    k = random.randrange(3)
    f, e = ((1, 2), (0, 2), (1, 0))[k]
    s_in = mm[e] + random.uniform(0, 1.0); s_out = s_in + random.choice([0.002, 0.01, 0.05])
    b = mm[f] + random.uniform(0, 1.0)
    pf = cov_angle_hi(Llo[e, f], Lhi[e, f], s_in, b)
    lb = ring_in_lo(s_in, s_out, Llo[e, k], Lhi[e, k], mlo[k], pf, ol[e], oh[e])
    for t in range(3):
        zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
        X, Y, lam = tri(zx, zy)
        muk = max(lam[k, e], lam[k, f])
        ex = ring_exact(s_in, s_out, lam, e, f, k, b, muk)
        assert lb <= ex * (1 + 1e-6) + 1e-12, (xc, yc, k, s_in, s_out, b, lb, ex)
        if ex > 1e-5:
            ratios.append(lb / ex)
    cnt += 1
print(f"4. ring_in_lo <= exact ring area on {cnt} cells (mean ratio {np.mean(ratios):.3f} where the area exceeds 1e-5)")

# 5. cell values against the exact integrand
gx, gw = np.polynomial.legendre.leggauss(16)
for (kappa, c) in [(0.5, 0.0), (0.515, -0.03), (0.555, -0.12)]:
    ratios = []; ncell = 0
    for _ in range(1500):
        kxy = random.choice([5, 6, 7])
        xc, yc, h = random_cell(kxy)
        delta = up(h * SQRT2_HALF_HI)
        Llo, Lhi, mm, mlo, oh, ol = geometry(xc, yc, delta)
        z0 = random.choice([0.0, random.uniform(0, 0.3)]); z1 = z0 + random.choice([0.00125, 0.0025, 0.005])
        rad = np.zeros(3)
        v = psi2_cell(kappa, c, xc, yc, delta, z0, z1, random.choice([0.0025, 0.005, 0.01]), 1000, 48, Llo, Lhi, mm, mlo, oh, ol, rad)
        ncell += 1
        for t in range(3):
            zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
            zeta = z0 + (z1 - z0) * random.random()
            if zeta <= 0.0:
                zeta = 1e-9
            X, Y, lam = tri(zx, zy)
            ex = sum(term_k(k, zeta, X, Y, lam, kappa, c, gx, gw, 16) for k in range(3))
            # the reference quadrature has a relative error of up to 1e-4 at kinks of the integrand
            assert v <= ex * (1 + 2e-4) + 1e-12, (kappa, c, xc, yc, z0, z1, v, ex)
            if ex > 1e-4:
                ratios.append(v / ex)
    print(f"5. kappa={kappa} c={c}: psi2_cell <= exact integrand at 3 points of each of {ncell} cells (mean ratio {np.mean(ratios):.3f}, min {np.min(ratios):.3f})")
print("all tests passed")
