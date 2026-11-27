"""
Tests of the enclosures of jind.py against mpmath with 40 digits.

Every reference value must lie inside the enclosure (lo <= ref <= hi); the script also prints the largest
width of each enclosure.  Inputs are random with a fixed seed, plus special and near-degenerate cases.
usage: python3 test_enclosures.py [n]      (n random inputs per routine, default 20000)
"""
import sys, math, time
import numpy as np
import mpmath as mp
from decimal import Decimal
import jind as J

mp.mp.dps = 40
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = np.random.default_rng(20261125)
fails = []


def check(name, ok, info):
    if not ok:
        fails.append((name, info))
        if len(fails) < 30:
            print("FAIL", name, info, flush=True)


def lens_mp(S, T, R):
    S, T, R = mp.mpf(S), mp.mpf(T), mp.mpf(R)
    if S == 0 or T == 0:
        return mp.mpf(0)
    if R >= S + T:
        return mp.mpf(0)
    if R <= abs(S - T):
        return mp.pi * min(S, T) ** 2
    x1 = (R * R + S * S - T * T) / (2 * R * S)
    x2 = (R * R + T * T - S * S) / (2 * R * T)
    h = (S + T - R) * (R + S - T) * (R - S + T) * (R + S + T)
    return S * S * mp.acos(x1) + T * T * mp.acos(x2) - mp.sqrt(h) / 2


t0 = time.time()
# ---------------- constants ----------------
check("pi", mp.mpf(J.PI_LO) < mp.pi < mp.mpf(J.PI_HI), (J.PI_LO, J.PI_HI))
check("pi/2", mp.mpf(J.PIH_LO) < mp.pi / 2 < mp.mpf(J.PIH_HI), (J.PIH_LO, J.PIH_HI))
check("ln2", mp.mpf(J.C1) + mp.mpf(J.C2_LO) <= mp.log(2) <= mp.mpf(J.C1) + mp.mpf(J.C2_HI), None)
check("e700", mp.exp(-700) < mp.mpf(J.E700_HI), None)
check("700 > 304 ln10 exactly", mp.mpf(700) > 304 * mp.log(10), None)
for idx in range(J.TE_LO.size):
    q = mp.mpf(idx - J.JOFF) / 128
    v = mp.exp(-q)
    check("TE", mp.mpf(J.TE_LO[idx]) <= v <= mp.mpf(J.TE_HI[idx]) and J.TE_HI[idx] <= math.nextafter(J.TE_LO[idx], 2.0), idx)
for kk in range(33):
    v = mp.atan(mp.mpf(kk) / 32)
    check("TA", mp.mpf(J.TA_LO[kk]) <= v <= mp.mpf(J.TA_HI[kk]), kk)
for nm, lo, hi, q in [("1/3", J.INV3_LO, J.INV3_HI, 3), ("1/5", J.INV5_LO, J.INV5_HI, 5), ("1/6", J.INV6_LO, J.INV6_HI, 6),
                      ("1/7", J.INV7_LO, J.INV7_HI, 7), ("1/9", J.INV9_LO, J.INV9_HI, 9)]:
    check(nm, mp.mpf(lo) < mp.mpf(1) / q < mp.mpf(hi), None)
with mp.workdps(100):      # the decimal enclosures have 60 digits, so their references need more than 40
    check("pi decimal", mp.mpf(str(J.PI_D[0])) < mp.pi < mp.mpf(str(J.PI_D[1])), None)
    check("e^-1 decimal", mp.mpf(str(J.E1_D[0])) <= mp.exp(-1) <= mp.mpf(str(J.E1_D[1])), None)
print(f"constants checked ({time.time() - t0:.1f} s)", flush=True)

# ---------------- numbers of Lemma 5.2 (tail rho > 6 below 1e-20 for kappa <= 0.61) ----------------
xm = 9 + mp.sqrt(99)
fmax = (1 + xm + xm ** 2 / 2) * mp.exp(-xm / 10)
check("Lemma 5.2: max of (1+x+x^2/2)e^{-x/10} below 30", fmax < 30, float(fmax))
check("Lemma 5.2: maximizer", abs(mp.diff(lambda x: (1 + x + x ** 2 / 2) * mp.exp(-x / 10), xm)) < mp.mpf('1e-30'), None)
for kap in [0.61, 0.6047, 0.555, 0.54, 0.5]:
    g = mp.mpf('0.9') * mp.pi / (4 * mp.mpf(kap) ** 2)
    tb = 400 * mp.mpf(kap) ** 2 / 3 * mp.exp(-36 * g) / (12 * g)
    check("Lemma 5.2: tail bound below 1e-20", tb < mp.mpf('1e-20'), (kap, float(tb)))
    if kap == 0.61:
        print(f"Lemma 5.2 tail bound at kappa = 0.61: {mp.nstr(tb, 4)}", flush=True)

# ---------------- exp(-x) ----------------
xs = np.concatenate([rng.uniform(0, 1, N // 4), rng.uniform(0, 60, N // 4), rng.uniform(0, 705, N // 4),
                     10 ** rng.uniform(-20, math.log10(700), N // 4),
                     np.array([0.0, 5e-324, 1e-300, 2.0 ** -60, math.log(2), 2 * math.log(2), 700.0, 699.9999999999999,
                               700.0000000000001, 745.0, 1000.0])])
wmax = 0.0
for x in xs:
    x = float(x)
    lo, hi = J.expm_lo(x), J.expm_hi(x)
    e = mp.exp(-mp.mpf(x))
    check("exp", mp.mpf(lo) <= e <= mp.mpf(hi), x)
    if x <= 700:
        wmax = max(wmax, float((mp.mpf(hi) - mp.mpf(lo)) / e))
print(f"exp: {xs.size} inputs, largest relative width for x <= 700: {wmax:.3g}", flush=True)

# ---------------- arctan ----------------
ws = np.concatenate([rng.uniform(0, 1, N // 2), 10 ** rng.uniform(-15, 15, N // 2),
                     np.array([0.0, 5e-324, 1e-300, 1 / 64, 1 / 32, 0.5, 1 - 2 ** -53, 1.0, 1 + 2 ** -52, 1e300, math.inf])])
wmax = 0.0
for w in ws:
    w = float(w)
    lo, hi = J.atan_lo(w), J.atan_hi(w)
    a = mp.pi / 2 if math.isinf(w) else mp.atan(mp.mpf(w))
    check("atan", mp.mpf(lo) <= a <= mp.mpf(hi), w)
    wmax = max(wmax, hi - lo)
print(f"atan: {ws.size} inputs, largest absolute width {wmax:.3g}", flush=True)

# ---------------- angle(P, Q) = arctan sqrt(P/Q) ----------------
wmax = 0.0
for _ in range(N):
    P = float(10 ** rng.uniform(-30, 5))
    Q = float(10 ** rng.uniform(-30, 5))
    if rng.random() < 0.1:
        Q = P * float(1 + rng.uniform(-1e-12, 1e-12))
    lo, hi = J.angle_lo(P, Q), J.angle_hi(P, Q)
    a = mp.atan(mp.sqrt(mp.mpf(P) / mp.mpf(Q)))
    check("angle", mp.mpf(lo) <= a <= mp.mpf(hi), (P, Q))
    wmax = max(wmax, hi - lo)
check("angle P=0", J.angle_lo(0.0, 1.0) == 0.0 and J.angle_hi(0.0, 1.0) == 0.0, None)
check("angle Q=0", J.angle_lo(1.0, 0.0) <= mp.pi / 2 <= J.angle_hi(1.0, 0.0), None)
print(f"angle: {N} inputs, largest absolute width {wmax:.3g}", flush=True)


# ---------------- lens and difference areas ----------------
def rand_conf():
    u = rng.random()
    S = float(rng.uniform(0, 12)); T = float(rng.uniform(0, 12))
    if u < 0.35:
        R = float(rng.uniform(0, S + T + 1))
    elif u < 0.55:     # near internal tangency
        R = abs(S - T) * float(1 + rng.choice([-1, 1]) * 10 ** rng.uniform(-16, -1))
    elif u < 0.7:      # near external tangency
        R = (S + T) * float(1 + rng.choice([-1, 1]) * 10 ** rng.uniform(-16, -1))
    elif u < 0.8:      # equal radii, small distance
        T = S; R = float(10 ** rng.uniform(-8, 0)) * S
    elif u < 0.85:     # tiny distance
        R = float(10 ** rng.uniform(-12, -4))
    elif u < 0.9:      # exact internal tangency: R = |S - T| exactly (Sterbenz)
        T = S * float(rng.uniform(0.5, 1.0)); R = S - T
    else:              # one radius tiny or zero
        T = float(rng.choice([0.0, 10 ** rng.uniform(-10, -1)])); R = float(rng.uniform(0, 12))
    return S, T, abs(R)


wmax = 0.0
wreg = 0.0
for _ in range(N):
    S, T, R = rand_conf()
    if rng.random() < 0.5:
        S, T = T, S
    ref = lens_mp(S, T, R)
    lo, hi = J.lens_lo(S, T, R), J.lens_hi(S, T, R)
    check("lens", mp.mpf(lo) <= ref <= mp.mpf(hi), (S, T, R, lo, float(ref), hi))
    d = mp.pi * mp.mpf(S) ** 2 - ref
    dlo, dhi = J.dif_lo(S, T, R), J.dif_hi(S, T, R)
    check("dif", mp.mpf(dlo) <= d <= mp.mpf(dhi), (S, T, R, dlo, float(d), dhi))
    wmax = max(wmax, hi - lo, dhi - dlo)
    if min(S, T) > 0.05 and abs(R - abs(S - T)) > 1e-6 * (S + T) and abs(R - S - T) > 1e-6 * (S + T):
        wreg = max(wreg, hi - lo, dhi - dlo)
for S, T, R in [(1.0, 1.0, 0.0), (1.0, 2.0, 0.0), (2.0, 1.0, 1.0), (1.0, 2.0, 1.0), (1.0, 2.0, 3.0), (0.0, 1.0, 0.5),
                (1.0, 1.0, 2.0), (3.0, 4.0, 5.0), (5e-324, 1.0, 0.5)]:
    ref = lens_mp(S, T, R)
    check("lens special", J.lens_lo(S, T, R) <= ref <= J.lens_hi(S, T, R), (S, T, R))
    d = mp.pi * mp.mpf(S) ** 2 - ref
    check("dif special", J.dif_lo(S, T, R) <= d <= J.dif_hi(S, T, R), (S, T, R))
print(f"lens and difference: {N} configurations, largest absolute width {wmax:.3g}; "
      f"{wreg:.3g} for configurations at relative distance above 1e-6 from tangency", flush=True)


# ---------------- Theta (decimal) ----------------
def theta_mp(k, a):
    a = mp.mpf(a)
    if k == 3:
        return mp.mpf(3) / 4 * mp.erfc(mp.sqrt(mp.pi) * a) + a / 2 * mp.exp(-mp.pi * a * a)
    return mp.erfc(mp.sqrt(mp.pi) * a) / 2


wmax = 0.0
avals = list(rng.uniform(0, 12, 300)) + list(rng.uniform(3.8, 4.2, 100)) + [0.0, 0.148, 1.0, 3.989, 3.99, 4.0, 11.26]
for k in (3, 2):
    for a in avals:
        a = float(a)
        A = Decimal(a)
        lo, hi = J.theta_bracket(k, A, A)
        with mp.workdps(100):
            ref = theta_mp(k, a)
            check("theta", mp.mpf(str(lo)) <= ref <= mp.mpf(str(hi)), (k, a))
            wmax = max(wmax, float(mp.mpf(str(hi)) - mp.mpf(str(lo))))
print(f"Theta: {2 * len(avals)} inputs, largest absolute width {wmax:.3g}", flush=True)
for y in [0, 0.5, 1, 50.0001, 77.7, 123.456, 400.25]:
    Y = Decimal(y)
    lo, hi = J.dexpm(Y, False), J.dexpm(Y, True)
    with mp.workdps(100):
        check("dexpm", mp.mpf(str(lo)) <= mp.exp(-mp.mpf(y)) <= mp.mpf(str(hi)), y)


# ---------------- cell values against the exact corner formulas ----------------
def G_mp(k, A12, A1, A2, n1, n2):
    tot = mp.mpf(0)
    for m in range(k):
        if n1 - m < 0 or n2 - m < 0:
            continue
        q1 = sum(A1 ** l / mp.factorial(l) for l in range(n1 - m + 1))
        q2 = sum(A2 ** l / mp.factorial(l) for l in range(n2 - m + 1))
        tot += A12 ** m / mp.factorial(m) * q1 * q2
    return mp.exp(-(A12 + A1 + A2)) * tot


def G_point(k, s, t, rho):
    lam = lens_mp(s, t, rho)
    A1 = max(mp.pi * mp.mpf(s) ** 2 - lam, 0)
    A2 = max(mp.pi * mp.mpf(t) ** 2 - lam, 0)
    n1 = k - 1 - (1 if s > rho else 0)
    n2 = k - 1 - (1 if t > rho else 0)
    return G_mp(k, lam, A1, A2, n1, n2)


ncell = N // 4
wcell = 0.0
wpar = None
for it in range(ncell):
    k = 3 if it % 4 else 2
    kappa = float(rng.choice([0.54, 0.555, 0.5, 0.6047]))
    c = float(rng.choice([-0.08, -0.12, 0.0, -0.0764]))
    kexp = int(rng.integers(2, 17))
    M = 3 << kexp; K = 1 << (kexp + 1)
    i = int(rng.integers(1, M + 1)); j = int(rng.integers(1, K + 1))
    if rng.random() < 0.5:     # cells near rho <= 2, where the integrand is not small
        i = int(rng.integers(1, max(2, M // 3) + 1))
    r0, r1 = (i - 1) * (6.0 / M), i * (6.0 / M)
    sg0, sg1 = (j - 1) / K, j / K
    sm, sp, tm, tp = J.cell_box(kappa, c, r0, r1, sg0, sg1)
    gu = J.cell_upper(k, sm, sp, tm, tp, r0, r1)
    gl = J.cell_lower(k, sm, sp, tm, tp, r0, r1)
    # exact corner formulas at the box corners (doubles)
    lam12 = lens_mp(sm, tm, r1)
    A1 = max(mp.pi * mp.mpf(sm) ** 2 - lens_mp(sm, tp, r0), 0)
    A2 = max(mp.pi * mp.mpf(tm) ** 2 - lens_mp(sp, tm, r0), 0)
    gbar = G_mp(k, lam12, A1, A2, k - 1 - (sm > r1), k - 1 - (tm > r1))
    check("cell upper >= exact corner value", mp.mpf(gu) >= gbar, (k, kappa, c, kexp, i, j, gu, float(gbar)))
    lamL = lens_mp(sp, tp, r0)
    A1L = mp.pi * mp.mpf(sp) ** 2 - lens_mp(sp, tm, r1)
    A2L = mp.pi * mp.mpf(tp) ** 2 - lens_mp(sm, tp, r1)
    gund = G_mp(k, lamL, A1L, A2L, k - 1 - (sp > r0), k - 1 - (tp > r0))
    check("cell lower <= exact corner value", mp.mpf(gl) <= gund, (k, kappa, c, kexp, i, j, gl, float(gund)))
    if gbar > 1e-30:
        ex = float((mp.mpf(gu) - gbar) / gbar)
        if ex > wcell:
            wcell = ex; wpar = (k, kappa, c, kexp, i, j, gu, float(gbar))
    # random points of the cell: the exact integrand lies between the two cell values
    a = lambda r: (mp.mpf(r) - mp.mpf(c)) / mp.mpf(kappa)
    for _ in range(2):
        rr = mp.mpf(r0) + (mp.mpf(r1) - mp.mpf(r0)) * mp.mpf(float(rng.random()))
        ss = mp.mpf(sg0) + (mp.mpf(sg1) - mp.mpf(sg0)) * mp.mpf(float(rng.random()))
        gp = G_point(k, a(rr) * ss, a(rr) * (1 - ss), rr)
        check("point in cell", mp.mpf(gl) <= gp <= mp.mpf(gu), (k, kappa, c, kexp, i, j, gl, float(gp), gu))
print(f"cells: {ncell} random cells, largest relative excess of the cell upper value over the exact corner value "
      f"{wcell:.3g} (cells with corner value above 1e-30), at {wpar}", flush=True)

print(f"{len(fails)} failures, {time.time() - t0:.0f} s")
sys.exit(1 if fails else 0)
