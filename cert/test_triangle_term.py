"""Tests of the routines used by T_lower (sharper triangle term) against exact or high-precision values."""
import math, random
import mpmath as mp
from verified import (gamma52_lo, gamma52_hi, H_lo, H_hi, cov_angle_hi, arcs_union_hi, angle_hi,
                      union3_upper_fast, PI_HI, PI_LO)
from certificate import union3

mp.mp.dps = 30
random.seed(11)

# 1. incomplete gamma and H
for _ in range(3000):
    z = random.choice([random.uniform(0, 1), random.uniform(0, 40)])
    tr = mp.gammainc(mp.mpf(2.5), mp.mpf(z))
    assert mp.mpf(gamma52_lo(z)) <= tr <= mp.mpf(gamma52_hi(z)), z
    assert gamma52_hi(z) - gamma52_lo(z) < 1e-11
    U = random.uniform(1, 200); r = random.uniform(0.01, 3)
    Ht = mp.mpf(U) ** mp.mpf(-2.5) * mp.gammainc(mp.mpf(2.5), mp.mpf(U) * mp.mpf(r) ** 2)
    assert mp.mpf(H_lo(U, r)) <= Ht <= mp.mpf(H_hi(U, r)), (U, r)
print("gamma52 and H bounds valid")

# 2. covering half-angle: circle |z - v| = rho, disk of radius B centred at distance l
def true_half_angle(l, rho, B):
    arg = (l * l + rho * rho - B * B) / (2 * l * rho)
    return 0.0 if arg >= 1 else (math.pi if arg <= -1 else math.acos(arg))
for _ in range(20000):
    l0 = random.uniform(0.01, 1.2); l1 = l0 + random.uniform(0, 0.02)
    rho = random.uniform(0.3, 5); B = random.uniform(0.3, 6)
    ub = cov_angle_hi(l0, l1, rho, B)
    for _ in range(5):
        l = random.uniform(l0, l1)
        assert ub >= true_half_angle(l, rho, B) - 1e-15, (l0, l1, rho, B)
print("cov_angle_hi valid")

# 3. union of two arcs (brute force on a fine angular grid)
for _ in range(2000):
    fp = random.uniform(0, math.pi); fq = random.uniform(0, math.pi); om = random.uniform(0, math.pi)
    N = 20000
    cnt = 0
    for i in range(N):
        th = -math.pi + 2 * math.pi * (i + 0.5) / N
        d1 = abs(th); d2 = abs((th - om + math.pi) % (2 * math.pi) - math.pi)
        if d1 <= fp or d2 <= fq:
            cnt += 1
    true = 2 * math.pi * cnt / N
    assert arcs_union_hi(fp, fq, om) >= true - 2 * math.pi * 2 / N, (fp, fq, om, arcs_union_hi(fp, fq, om), true)
print("arcs_union_hi valid")

# 4. angle bound
for _ in range(20000):
    a = random.uniform(0.05, 1.2); b = random.uniform(0.05, 1.2)
    o = random.uniform(abs(a - b) + 1e-6, a + b - 1e-6)
    tr = math.acos(max(-1, min(1, (a * a + b * b - o * o) / (2 * a * b))))
    assert angle_hi(a, a, b, b, o, o) >= tr - 1e-13
print("angle_hi valid")

# 5. ring-area lower bound versus exact ring area (difference of union areas), triangles in the domain D
worst = 0.0; n_pos = 0
for _ in range(20000):
    eta = random.uniform(0.01, 0.86); xi = random.uniform(1 - math.sqrt(1 - eta * eta), 0.5)
    P = [(0.0, 0.0), (1.0, 0.0), (xi, eta)]
    L = [[math.dist(P[i], P[j]) for j in range(3)] for i in range(3)]
    v = random.randrange(3); p = (v + 1) % 3; q = (v + 2) % 3
    mm = [max(L[i][(i + 1) % 3], L[i][(i + 2) % 3]) for i in range(3)]
    s = random.uniform(mm[v], mm[v] + 2.0); s_prev = s + random.uniform(0.001, 0.05)
    Bp = random.uniform(max(mm[p], s - 0.5), s + 1.5); Bq = random.uniform(max(mm[q], s - 0.5), s + 1.5)
    rad = [0.0, 0.0, 0.0]; rad[v] = s; rad[p] = Bp; rad[q] = Bq
    U0 = union3(rad[0], rad[1], rad[2], xi, eta)
    rad[v] = s_prev
    U1 = union3(rad[0], rad[1], rad[2], xi, eta)
    exact = U1 - U0
    fp = cov_angle_hi(L[v][p], L[v][p], s, Bp); fq = cov_angle_hi(L[v][q], L[v][q], s, Bq)
    om = angle_hi(L[v][p], L[v][p], L[v][q], L[v][q], L[p][q], L[p][q])
    th = 2 * PI_LO - arcs_union_hi(fp, fq, om)
    lb = 0.5 * (s_prev * s_prev - s * s) * th if th > 0 else 0.0
    assert lb <= exact + 1e-9, (xi, eta, v, s, s_prev, Bp, Bq, lb, exact)
    if exact > 1e-9:
        n_pos += 1; worst = max(worst, (exact - lb) / exact)
print(f"ring-area lower bound valid in all cases ({n_pos} with positive area); largest relative shortfall {worst:.3f}")

# 6. padded strip bound for the union of three disks
for _ in range(3000):
    eta = random.uniform(0, 0.86); xi = random.uniform(1 - math.sqrt(1 - eta * eta), 0.5)
    r = [random.uniform(0.5, 8) for _ in range(3)]
    assert union3_upper_fast(r[0], r[1], r[2], xi, eta, 1000) >= union3(r[0], r[1], r[2], xi, eta)
print("union3_upper_fast valid")
