# Lemma "power" of the draft: numeric tests of (a) and of the two inequalities of (b).
import sys, time
import numpy as np
from unionlib import green_area, power_area, grid_area

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
NREP = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
t0 = time.time()


def cfg_random(n):
    sc = rng.choice([0.3, 1.0, 3.0])
    return rng.random(n) * sc, rng.random(n) * sc, rng.uniform(0.05, 1.5, n)


def cfg_draft(n):
    """Disks of the draft: B(o,1), B((1,0), r3) and disks at points of the unit disk."""
    cx = np.zeros(n)
    cy = np.zeros(n)
    r = np.ones(n)
    for j in range(1, n):
        if j == 1:
            cx[j], cy[j] = 1.0, 0.0
        else:
            rr = np.sqrt(rng.random())
            th = 2 * np.pi * rng.random()
            cx[j], cy[j] = rr * np.cos(th), rr * np.sin(th)
        r[j] = rng.uniform(0.02, 2.6)
    return cx, cy, r


def cfg_nested(n):
    cx, cy, r = cfg_random(n)
    j = rng.integers(1, n)
    cx[j] = cx[0] + 0.3 * r[0] * rng.standard_normal()
    cy[j] = cy[0] + 0.3 * r[0] * rng.standard_normal()
    r[j] = r[0] * rng.uniform(0.1, 1.2)
    return cx, cy, r


# ---- (a) generic configurations
for name, gen in (("random", cfg_random), ("draft", cfg_draft), ("nested", cfg_nested)):
    for n in (2, 3, 4, 5, 6):
        worst = 0.0
        worst_s = 0.0
        worst_g = 0.0
        ng = 0
        for rep in range(NREP // 15):
            cx, cy, r = gen(n)
            a_ref = green_area(cx, cy, r, n)
            a_pow = power_area(cx, cy, r, n, False)
            a_str = power_area(cx, cy, r, n, True)
            worst = max(worst, abs(a_pow - a_ref))
            worst_s = max(worst_s, abs(a_str - a_ref))
            if rep % 400 == 0:
                worst_g = max(worst_g, abs(grid_area(cx, cy, r, n, 1500) - a_ref) / a_ref)
                ng += 1
        print("(a) %-7s n=%d: %6d configurations, max |power - arcs| = %.2e (>=), %.2e (>); grid count on %d of them: max relative difference %.1e" % (
            name, n, NREP // 15, worst, worst_s, ng, worst_g), flush=True)

# ---- (b) degenerate configurations with integer data (all quantities of the formula are exact in doubles
#      up to the square roots of ell and the arc measures)
print("(b) circles through the two points (0, +-12): centres (a,0), radii sqrt(a^2+144)")
fam = [(-35, 37), (-16, 20), (-9, 15), (-5, 13), (5, 13), (9, 15), (16, 20), (35, 37)]
import itertools
nbad_ge = 0
nbad_gt = 0
ncase = 0
maxgap_ge = 0.0
maxgap_gt = 0.0
for n in (3, 4, 5):
    for sub in itertools.combinations(fam, n):
        for extra in (0, 1):
            cs = [(float(a), 0.0, float(rad)) for a, rad in sub]
            if extra:
                cs.append((rng.uniform(-20, 20), rng.uniform(-20, 20), rng.uniform(3, 25)))
            cx = np.array([c[0] for c in cs])
            cy = np.array([c[1] for c in cs])
            r = np.array([c[2] for c in cs])
            m = len(cs)
            a_ref = green_area(cx, cy, r, m)
            a_ge = power_area(cx, cy, r, m, False)
            a_gt = power_area(cx, cy, r, m, True)
            ncase += 1
            if a_ge < a_ref - 1e-9:
                nbad_ge += 1
            if a_gt > a_ref + 1e-9:
                nbad_gt += 1
            maxgap_ge = max(maxgap_ge, a_ge - a_ref)
            maxgap_gt = max(maxgap_gt, a_ref - a_gt)
print("    %d configurations: right side(>=) below the area in %d, right side(>) above the area in %d; largest gaps %.3f and %.3f" % (
    ncase, nbad_ge, nbad_gt, maxgap_ge, maxgap_gt))

print("(b) collinear centres, random radii with one radius set so that g_ik = g_im (when possible)")
nbad_ge = nbad_gt = ncase = neq = 0
for rep in range(NREP // 4):
    n = int(rng.integers(3, 6))
    a = np.sort(rng.integers(-12, 13, n)).astype(float)
    if np.unique(a).size < n:
        continue
    r = rng.integers(1, 16, n).astype(float)
    # choose r_m so that f_m - f_0 vanishes on g_01:  x0 = radical line of 0 and 1
    x0 = ((a[1] ** 2 - r[1] ** 2) - (a[0] ** 2 - r[0] ** 2)) / (2 * (a[1] - a[0]))
    m = int(rng.integers(2, n))
    rm2 = a[m] ** 2 - 2 * a[m] * x0 + 2 * a[0] * x0 - a[0] ** 2 + r[0] ** 2
    if rm2 <= 0:
        continue
    r[m] = np.sqrt(rm2)
    cx = a
    cy = np.zeros(n)
    a_ref = green_area(cx, cy, r, n)
    a_ge = power_area(cx, cy, r, n, False)
    a_gt = power_area(cx, cy, r, n, True)
    ncase += 1
    if a_ge < a_ref - 1e-7:
        nbad_ge += 1
    if a_gt > a_ref + 1e-7:
        nbad_gt += 1
    if abs(a_ge - a_gt) > 1e-7:
        neq += 1
print("    %d configurations (%d with different values of the two versions): (>=) below the area in %d, (>) above the area in %d" % (ncase, neq, nbad_ge, nbad_gt))

# ---- near-degenerate: the same family with perturbed radii; the hypothesis of (a) holds
print("near-degenerate: circles through (0,+-12) with one radius changed by eps")
for eps in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12):
    worst = 0.0
    for sub in itertools.combinations(fam, 3):
        for sgn in (-1, 1):
            for which in range(3):
                cx = np.array([float(s[0]) for s in sub])
                cy = np.zeros(3)
                r = np.array([float(s[1]) for s in sub])
                r[which] += sgn * eps
                worst = max(worst, abs(power_area(cx, cy, r, 3, False) - green_area(cx, cy, r, 3)))
    print("    eps = %.0e: max |power - arcs| = %.3e" % (eps, worst))
print("seconds %.1f" % (time.time() - t0))
