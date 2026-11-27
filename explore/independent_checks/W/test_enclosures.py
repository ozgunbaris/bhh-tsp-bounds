"""
Enclosure tests of wind_core.py against mpmath (50 digits):
  exp (tind_core.exp_neg), arccosine (tind_core.acos_pt), lens area (lens_lo), union of three disks (u3_upper,
  with its case), the area bound of coarse cells against the exact union of the four disks of shapes of the cell,
  K (K_lo) against eq. (J6) and the size integral, U^{-7/2}, grid points, distance intervals, the constants
  |B_0 u B_1|, pi and pi^{3/2}.
usage: python3 -I -B test_enclosures.py <seed> <scale>   (scale 1: about 2 minutes)
"""
import math
import os
import random
import sys
import time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import mpmath as mp
import wind_core as C
import run_w as RW
import wref_mp as W

mp.mp.dps = 50
seed = int(sys.argv[1])
scale = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
rng = random.Random(seed)
fails = 0
t_start = time.time()


def report(name, n, worst, extra=""):
    print(f"{name}: {n} cases, failures so far {fails}, {worst} {extra}", flush=True)


# constants
c01 = 4 * mp.pi / 3 + mp.sqrt(3) / 2
if not (mp.mpf(C.C01_LO) <= c01):
    fails += 1
pi_ok = Fraction(C.PI_LO) <= Fraction(mp.nstr(mp.pi, 45)) and mp.mpf(C.PI_HI) >= mp.pi and mp.mpf(C.PI_LO) <= mp.pi
p32 = RW.pi32_lower()
with mp.workdps(100):
    p32mp = mp.mpf(p32.numerator) / p32.denominator
    p32_ok = p32mp <= mp.pi ** mp.mpf(1.5) and mp.pi ** mp.mpf(1.5) - p32mp < mp.mpf(10) ** -58
if not (pi_ok and p32_ok):
    fails += 1
print(f"constants: |B0 u B1| lower {C.C01_LO!r} (exact - lower = {mp.nstr(c01 - C.C01_LO, 3)}), pi bounds ok {pi_ok}, "
      f"pi^(3/2) lower ok {p32_ok}")

# exp
m = int(4000 * scale)
worst = 0.0
for _ in range(m):
    x = rng.choice([rng.random() * 1e-3, rng.random(), rng.random() * 50, rng.random() * 800])
    x = float(x)
    lo, hi = C.exp_neg(x, x)
    ex = mp.e ** (-mp.mpf(x))
    if not (mp.mpf(lo) <= ex <= mp.mpf(hi)):
        fails += 1
        print("FAIL exp", x, lo, hi)
    if x < 700 and ex > 0:
        worst = max(worst, float((mp.mpf(hi) - mp.mpf(lo)) / ex))
report("exp_neg", m, f"largest relative width {worst:.3e}")

# arccosine
worst = 0.0
for _ in range(m):
    x = float(rng.uniform(-1, 1))
    lo, hi = C.acos_pt(x)
    ex = mp.acos(mp.mpf(x))
    if not (mp.mpf(lo) <= ex <= mp.mpf(hi)):
        fails += 1
        print("FAIL acos", x, lo, hi)
    worst = max(worst, float(mp.mpf(hi) - mp.mpf(lo)))
report("acos_pt", m, f"largest width {worst:.3e}")

# grid points and distance intervals
for _ in range(m):
    N = rng.choice([8, 40, 100, 400, 800, 1600])
    i = rng.randrange(-N, N + 1)
    lo, hi = C.gpt(i, N)
    if not (Fraction(lo) <= Fraction(i, N) <= Fraction(hi)):
        fails += 1
        print("FAIL grid point", i, N)
lo5 = np.empty(5)
hi5 = np.empty(5)
for _ in range(m // 4):
    N = rng.choice([8, 40, 100, 400])
    I, J, K, L = rng.randrange(N), rng.randrange(-N, N), rng.randrange(N), rng.randrange(-N, N)
    C.fine_intervals(N, I, J, K, L, lo5, hi5)
    ivx = W.cell_intervals(N, I, J, K, L)
    for e in range(5):
        exlo = ivx[e][0]
        exhi = ivx[e][1]
        if not (mp.mpf(lo5[e]) <= exlo and (exhi <= mp.mpf(hi5[e]) or hi5[e] == 1.0)):
            fails += 1
            print("FAIL distance interval", N, I, J, K, L, e)
report("grid points and distance intervals", m + m // 4, "")

# lens area
worst = 0.0
nlens = int(3000 * scale)
for t in range(nlens):
    s_ = float(rng.uniform(0.3, 1.2))
    u_ = s_ if t % 5 == 0 else float(rng.uniform(0.3, 1.2))
    kind = t % 4
    if kind == 0:
        rho = float(rng.uniform(0, s_ + u_ + 0.1))
    elif kind == 1:
        rho = float(abs(s_ - u_) * (1 + rng.uniform(-1e-12, 1e-12)))
    elif kind == 2:
        rho = 0.0
    else:
        rho = float((s_ + u_) * (1 + rng.uniform(-1e-12, 1e-12)))
    lo = C.lens_lo(s_, u_, rho)
    ex = W.lens_area(s_, u_, rho)
    if mp.mpf(lo) > ex:
        fails += 1
        print("FAIL lens", s_, u_, rho, lo, ex)
    if ex > 1e-3:
        worst = max(worst, float((ex - lo) / ex))
report("lens_lo", nlens, f"largest relative loss {worst:.3e} (exact area > 1e-3)")

# union of three disks: B(o,1), B(e1,1), B((X,Y),R) with the centre in the lens, as in the area bound
nun = int(250 * scale)
worst = 0.0
cases = [0] * 6
for t in range(nun):
    while True:
        X = rng.uniform(0, 0.5)
        Y = rng.uniform(1e-3, 0.87)
        if X * X + Y * Y <= 1 and (X - 1) ** 2 + Y * Y <= 1:
            break
    own = max(math.hypot(X, Y), math.hypot(X - 1, Y))
    R = float(min(1.0, own + rng.uniform(0, 0.6))) + rng.choice([0.0, 0.0, 0.007, 0.0035])
    st = np.zeros(6, dtype=np.int64)
    hi = C.u3_upper(float(X), float(Y), float(R), st)
    ex = W.union_area([(0, 0, 1), (1, 0, 1), (X, Y, R)])
    for u in range(6):
        cases[u] += int(st[u])
    if mp.mpf(hi) < ex:
        fails += 1
        print("FAIL union below exact", X, Y, R, hi, ex, list(st))
    worst = max(worst, float((mp.mpf(hi) - ex) / ex))
report("u3_upper", nun, f"largest relative excess {worst:.3e}", f"cases [one, two, C, L, G, none] {cases}")

# area bound of coarse cells against U_4 at shapes of the cell
ncc = int(60 * scale)
worst = 0.0
nshape = 0
for t in range(ncc):
    n = rng.choice([8, 20, 40, 100, 200])
    ids, lst = C.square_table(n, 4, 4 * n)
    t1 = rng.randrange(lst.shape[0])
    t2 = rng.randrange(lst.shape[0])
    i, j, k, l = int(lst[t1, 0]), int(lst[t1, 1]), int(lst[t2, 0]), int(lst[t2, 1])
    info = np.zeros(8)
    kappa, c = 0.54, -0.08
    edges = RW.edges_geom(0.12, 2.0, 1.03)
    omkl, omkh = RW.exact_minus(1.0, kappa)
    tkl, tkh = RW.exact_minus(2.0 * kappa, 1.0)
    splus, sminus, w01l, w01h, t0, ed = RW.level_arrays(kappa, c, edges, 1)
    val, MF = C.single_fine(n, 1, 4, i, j, k, l, 0, 0, 0, 0, kappa, omkl, omkh, tkl, tkh, splus, sminus, w01l,
                            w01h, t0, 1, ed, info)
    Ub = info[1]
    if Ub == 0.0:
        continue
    for _ in range(3):
        v = (mp.mpf(i + rng.random()) / n, mp.mpf(j + rng.random()) / n)
        z = (mp.mpf(k + rng.random()) / n, mp.mpf(l + rng.random()) / n)
        if not W.in_D4(v, z):
            continue
        pt = W.point_terms(kappa, 0, v, z)
        l0v, l1v, l0z, l1z, lvz = pt["lam"]
        U4 = W.union_area([(0, 0, 1), (1, 0, 1), (v[0], v[1], max(l0v, l1v, lvz)), (z[0], z[1], max(l0z, l1z, lvz))])
        nshape += 1
        if U4 > mp.mpf(Ub):
            fails += 1
            print("FAIL area bound below U_4", (n, i, j, k, l), Ub, U4)
        worst = max(worst, float((mp.mpf(Ub) - U4) / U4))
report("area bound of coarse cells", nshape, f"largest relative excess over U_4 at sampled shapes {worst:.3e}")

# K and U^{-7/2}
nk = int(1500 * scale)
worst = 0.0
for t in range(nk):
    U = float(rng.uniform(4.5, 8.0))
    r0 = float(rng.uniform(0.05, 2.5))
    r1 = float(r0 * rng.choice([1.015, 1.03, 1.2]))
    xl0, xh0, el0, eh0 = C.edge_data(U, r0)
    xl1, xh1, el1, eh1 = C.edge_data(U, r1)
    kv = C.K_lo(U, r0, r1, xh0, el0, xl1, eh1, el1)
    Kx, I6 = W.K_exact(U, r0, r1)
    if not (mp.mpf(kv) <= Kx <= I6):
        fails += 1
        print("FAIL K", U, r0, r1, kv, Kx, I6)
    if Kx > 1e-200:
        worst = max(worst, float((Kx - kv) / Kx))
    pm = C.pow_m72_lo(U)
    if mp.mpf(pm) > mp.mpf(U) ** mp.mpf(-3.5):
        fails += 1
        print("FAIL U^-7/2", U)
report("K_lo and pow_m72_lo", nk, f"largest relative loss of K {worst:.3e}")
print(f"failures {fails} [{time.time() - t_start:.0f} s]")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
