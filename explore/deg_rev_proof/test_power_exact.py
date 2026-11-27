# Lemma "power" (b) on exactly degenerate configurations: centres at integers of the first axis, squared radii
# rational, one squared radius chosen so that the lines g_01 and g_0m coincide.  The decisions f_m >= f_i and
# f_m > f_i on the lines g_ik use exact rational arithmetic; lengths and arcs use doubles.
import sys, time
from fractions import Fraction as F
import numpy as np
from unionlib import green_area, _uncovered

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
NREP = int(sys.argv[2]) if len(sys.argv) > 2 else 40000


def power_exact(a, r2, strict):
    """a: integer abscissas (Fractions), r2: squared radii (Fractions).  Right side of (power)."""
    n = len(a)
    cx = np.array([float(x) for x in a])
    cy = np.zeros(n)
    r = np.array([float(x) ** 0.5 for x in r2])
    lo = np.empty(2 * n + 3)
    hi = np.empty(2 * n + 3)
    area = 0.0
    for i in range(n):
        ng = _uncovered(i, cx, cy, r, n, lo, hi)
        for q in range(ng):
            area += 0.5 * float(r2[i]) * (hi[q] - lo[q])
    for i in range(n):
        for k in range(i + 1, n):
            d = abs(a[k] - a[i])
            sg = 1 if a[k] > a[i] else -1
            t = (d * d + r2[i] - r2[k]) / (2 * d)
            l2 = r2[i] - t * t
            if l2 <= 0:
                continue
            xb = a[i] + sg * t
            ok = True
            for m in range(n):
                if m == i or m == k:
                    continue
                A = (xb - a[m]) ** 2 - r2[m] - (t * t - r2[i])  # f_m - f_i on the line, a constant
                if A < 0 or (strict and A == 0):
                    ok = False
            if ok:
                area += 0.5 * float(d) * 2.0 * float(l2) ** 0.5
    return area


t0 = time.time()
ncase = ndeg = bad_ge = bad_gt = 0
gap_ge = gap_gt = 0.0
for rep in range(NREP):
    n = int(rng.integers(3, 6))
    a = sorted(set(int(x) for x in rng.integers(-12, 13, n)))
    if len(a) < n:
        continue
    order = rng.permutation(n)
    a = [F(a[j]) for j in order]
    r2 = [F(int(x)) ** 2 for x in rng.integers(1, 16, n)]
    x0 = ((a[1] ** 2 - r2[1]) - (a[0] ** 2 - r2[0])) / (2 * (a[1] - a[0]))
    h2 = r2[0] - (x0 - a[0]) ** 2          # squared half-length of the common chord
    # give every further disk the same radical line with probability 0.7
    for m in range(2, n):
        if rng.random() < 0.7:
            v = (x0 - a[m]) ** 2 + h2
            if v > 0:
                r2[m] = v
    cx = np.array([float(x) for x in a])
    cy = np.zeros(n)
    r = np.array([float(x) ** 0.5 for x in r2])
    ref = green_area(cx, cy, r, n)
    ge = power_exact(a, r2, False)
    gt = power_exact(a, r2, True)
    ncase += 1
    if abs(ge - gt) > 1e-9:
        ndeg += 1
    if ge < ref - 1e-8:
        bad_ge += 1
    if gt > ref + 1e-8:
        bad_gt += 1
    gap_ge = max(gap_ge, ge - ref)
    gap_gt = max(gap_gt, ref - gt)
print("%d configurations, %d with different values of the two versions (chord present and lines coincide)" % (ncase, ndeg))
print("right side with >= below the area: %d;  right side with > above the area: %d" % (bad_ge, bad_gt))
print("largest right side(>=) - area: %.4f;  largest area - right side(>): %.4f;  seconds %.1f" % (gap_ge, gap_gt, time.time() - t0))
