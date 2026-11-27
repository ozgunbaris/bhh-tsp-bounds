"""Tests of the outward-rounded elementary functions against high-precision values (mpmath)."""
import math, random
import numpy as np
import mpmath as mp
from verified import expneg, atan_lo, atan_hi, acos_lo, acos_hi, erf_series, erfc_lo, erfc_hi, lens_bounds, union3_upper, gamma52_lo, Q_hi, G_upper, tail_upper
from certificate import lens, union3, Gsurv, gamma52

mp.mp.dps = 40
random.seed(1)
worst = {}
def chk(name, lo, hi, true, tol):
    assert mp.mpf(lo) <= true <= mp.mpf(hi), (name, lo, hi, true)
    w = float(mp.mpf(hi) - mp.mpf(lo))
    worst[name] = max(worst.get(name, 0.0), w / max(1e-300, abs(float(true))) if tol == "rel" else w)

for _ in range(20000):
    x = random.choice([random.uniform(0, 1), random.uniform(0, 50), random.uniform(0, 700), 10 ** random.uniform(-12, 0)])
    lo, hi = expneg(x)
    chk("expneg", lo, hi, mp.e ** (-mp.mpf(x)), "rel")
    z = random.choice([random.uniform(0, 0.3), random.uniform(0, 5), 10 ** random.uniform(-8, 8)])
    chk("atan", atan_lo(z), atan_hi(z), mp.atan(mp.mpf(z)), "rel")
    v = random.choice([random.uniform(-1, 1), 1 - 10 ** random.uniform(-15, 0), -1 + 10 ** random.uniform(-15, 0)])
    chk("acos", acos_lo(v), acos_hi(v), mp.acos(mp.mpf(v)), "abs")
    xx = random.uniform(0, 6)
    lo, hi = erf_series(xx)
    chk("erf", lo, hi, mp.erf(mp.mpf(xx)), "abs")
    chk("erfc", erfc_lo(xx), erfc_hi(xx), mp.erfc(mp.mpf(xx)), "abs")
print("elementary functions: all enclosures valid; worst widths:", worst)

def lens_mp(s, t, rho):
    s, t, rho = mp.mpf(s), mp.mpf(t), mp.mpf(rho)
    if rho >= s + t: return mp.mpf(0)
    if rho <= abs(s - t): return mp.pi * min(s, t) ** 2
    c1 = (rho ** 2 + s ** 2 - t ** 2) / (2 * rho * s); c2 = (rho ** 2 + t ** 2 - s ** 2) / (2 * rho * t)
    K = (-rho + s + t) * (rho + s - t) * (rho - s + t) * (rho + s + t)
    return s ** 2 * mp.acos(c1) + t ** 2 * mp.acos(c2) - mp.sqrt(K) / 2
wl = 0.0
for _ in range(20000):
    s = random.uniform(0, 4); t = random.uniform(0, 4)
    mode = random.random()
    if mode < 0.6: rho = random.uniform(0, 6)
    elif mode < 0.8: rho = (s + t) * (1 + random.uniform(-1e-9, 1e-9))
    else: rho = abs(s - t) * (1 + random.uniform(-1e-9, 1e-9))
    lo, hi = lens_bounds(s, t, rho)
    tr = lens_mp(s, t, rho)
    assert mp.mpf(lo) <= tr <= mp.mpf(hi), (s, t, rho, lo, hi, tr)
    wl = max(wl, hi - lo)
print("lens_bounds valid; worst width", wl)

# union of three disks: strip upper bound vs arc formula
wu = 0.0
for _ in range(300):
    eta = random.uniform(0, 0.86); xi = random.uniform(1 - math.sqrt(1 - eta * eta), 0.5)
    tau = random.uniform(1, 4); d = random.uniform(0, 0.01)
    ub = union3_upper(tau, tau, tau + d, xi, eta, 2000)
    ex = union3(tau, tau, tau + d, xi, eta)
    assert ub >= ex * (1 - 1e-12), (xi, eta, tau, ub, ex)
    wu = max(wu, ub / ex - 1)
print("union3_upper >= arc formula; worst relative excess with 2000 strips:", wu)

# arc formula vs independent Monte Carlo area (sanity of the formula itself)
rng = np.random.default_rng(0)
for _ in range(5):
    eta = random.uniform(0.05, 0.86); xi = random.uniform(1 - math.sqrt(1 - eta * eta), 0.5)
    r = [random.uniform(1, 2) for _ in range(3)]
    ex = union3(r[0], r[1], r[2], xi, eta)
    P = rng.uniform(-3, 4, size=(2_000_000, 2))
    ins = ((P[:, 0]) ** 2 + P[:, 1] ** 2 <= r[0] ** 2) | ((P[:, 0] - 1) ** 2 + P[:, 1] ** 2 <= r[1] ** 2) | ((P[:, 0] - xi) ** 2 + (P[:, 1] - eta) ** 2 <= r[2] ** 2)
    print(f"  union3 arc formula {ex:.4f}  Monte Carlo {ins.mean()*49:.4f}")

# gamma52
for _ in range(2000):
    z = random.choice([random.uniform(0, 1), random.uniform(0, 30)])
    tr = mp.gammainc(mp.mpf(2.5), mp.mpf(z))
    lo = gamma52_lo(z)
    assert mp.mpf(lo) <= tr and float(tr) - lo < 1e-12 * max(1.0, float(tr)), (z, lo, tr)
print("gamma52_lo valid")

# G_upper at a degenerate cell equals the float value (up to rounding) and is above it
wg = 0.0
for _ in range(20000):
    k = random.choice([2, 3])
    s = random.uniform(0, 4); t = random.uniform(0, 4); rho = random.uniform(0.01, 5)
    g = Gsurv(s, t, rho, k)
    gu = G_upper(k, s, s, t, t, rho, rho)
    assert gu >= g - 1e-13, (k, s, t, rho, g, gu)
    wg = max(wg, gu - g)
print("G_upper (point cells) >= float value; worst excess", wg)
for a in [0.2, 0.5, 1.0, 2.0, 3.0]:
    t3 = mp.quad(lambda s: mp.e ** (-mp.pi * s * s) * (1 + mp.pi * s * s), [a, mp.inf])
    t2 = mp.quad(lambda s: mp.e ** (-mp.pi * s * s), [a, mp.inf])
    assert tail_upper(3, a) >= t3 and tail_upper(3, a) - float(t3) < 1e-13
    assert tail_upper(2, a) >= t2 and tail_upper(2, a) - float(t2) < 1e-13
print("tail_upper valid")
