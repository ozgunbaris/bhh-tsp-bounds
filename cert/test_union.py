"""
Tests of verified_union.union3_upper_exact.
  1. Against the floating-point boundary-arc formula certificate.union3 on random configurations of the kind that
     occur in the triangle computations (every radius at least the distances to the other two centres) and on
     general configurations: the bound must be at least the exact area and, outside the fallback case, close to it.
  2. Against a high-precision evaluation (mpmath) of the same boundary-arc formula on a sample.
  3. The bound is compared with the strip bound union3_upper_fast.
"""
import math, random
import numpy as np
import mpmath as mp
from verified import union3_upper_fast
from verified_union import union3_upper_exact, union_geometry
from certificate import union3

random.seed(12)
names = ["one disk", "two disks", "circle covered", "lens inside", "generic", "fallback"]

def mp_union(r, cx, cy):
    """boundary-arc formula with 30 digits (same case logic as certificate.union3)"""
    mp.mp.dps = 30
    X = [mp.mpf(0), mp.mpf(1), mp.mpf(cx)]; Y = [mp.mpf(0), mp.mpf(0), mp.mpf(cy)]; R = [mp.mpf(v) for v in r]
    area = mp.mpf(0); twopi = 2 * mp.pi
    for i in range(3):
        ints = []; full = False
        for j in range(3):
            if j == i: continue
            dx = X[j] - X[i]; dy = Y[j] - Y[i]; d = mp.sqrt(dx * dx + dy * dy)
            if d >= R[i] + R[j]: continue
            if d + R[i] <= R[j]: full = True; continue
            if d + R[j] <= R[i]: continue
            phi = mp.acos((d * d + R[i] ** 2 - R[j] ** 2) / (2 * d * R[i]))
            ang = mp.atan2(dy, dx)
            a0 = (ang - phi) % twopi; a1 = a0 + 2 * phi
            if a1 <= twopi: ints.append((a0, a1))
            else: ints.append((a0, twopi)); ints.append((mp.mpf(0), a1 - twopi))
        if full: continue
        ints.sort()
        cur = mp.mpf(0)
        for (a0, a1) in ints + [(twopi, twopi)]:
            if a0 > cur:
                al, be = cur, a0
                area += (R[i] ** 2 * (be - al) + X[i] * R[i] * (mp.sin(be) - mp.sin(al)) - Y[i] * R[i] * (mp.cos(be) - mp.cos(al))) / 2
            cur = max(cur, a1)
    return area

def sample(kind):
    # centre in the domain D: eta >= 0, xi <= 1/2, |z - (1,0)| <= 1
    while True:
        cx = random.uniform(0.0, 0.5); cy = random.uniform(0.004, 0.87)
        if (1 - cx) ** 2 + cy ** 2 <= 1.0:
            break
    l13 = math.hypot(cx, cy); l23 = math.hypot(cx - 1, cy)
    mu = [1.0, 1.0, max(l13, l23)]
    if kind == 0:      # as in the triangle computations: radii at least the longer side at the vertex
        r = [mu[i] + random.choice([0.0, random.uniform(0, 0.3), random.uniform(0, 2.0), random.uniform(0, 6.0)]) for i in range(3)]
    elif kind == 1:    # comparable radii
        b = random.uniform(0.6, 3.0); r = [b * random.uniform(0.8, 1.25) for _ in range(3)]
    else:              # arbitrary radii
        r = [random.uniform(0.05, 3.0) for _ in range(3)]
    return r, cx, cy

geo = np.zeros(16)
for kind, label in ((0, "radii as in the computations"), (1, "comparable radii"), (2, "arbitrary radii")):
    stats = np.zeros(6)
    worst_rel = 0.0; nfb = 0; viol = 0; n = 200000
    gain = []
    for _ in range(n):
        r, cx, cy = sample(kind)
        union_geometry(cx, cy, geo)
        before = stats[5]
        ub = union3_upper_exact(r[0], r[1], r[2], cx, cy, geo, 1000, stats)
        ex = union3(r[0], r[1], r[2], cx, cy)
        fallback = stats[5] > before
        if ub < ex * (1 - 1e-12):
            viol += 1
            if viol <= 5:
                print("   VIOLATION", r, cx, cy, ub, ex)
        if not fallback:
            worst_rel = max(worst_rel, (ub - ex) / ex)
            st = union3_upper_fast(r[0], r[1], r[2], cx, cy, 1000)
            gain.append((st - ub) / ex)
    print(f"{label}: {n} cases, violations {viol}, largest relative excess outside fallback {worst_rel:.2e}, "
          f"mean relative excess of the strip bound {np.mean(gain):.2e}")
    print("   cases: " + ", ".join(f"{names[i]} {stats[i]/n:.3f}" for i in range(6)))

# high-precision check on a sample
stats = np.zeros(6); worst = mp.mpf(0); cnt = 0
for _ in range(3000):
    r, cx, cy = sample(random.choice([0, 0, 1]))
    union_geometry(cx, cy, geo)
    before = stats[5]
    ub = union3_upper_exact(r[0], r[1], r[2], cx, cy, geo, 1000, stats)
    if stats[5] > before:
        continue
    ex = mp_union(r, cx, cy)
    assert mp.mpf(ub) >= ex, (r, cx, cy, ub, ex)
    worst = max(worst, (mp.mpf(ub) - ex) / ex); cnt += 1
print(f"high precision: bound >= exact area in {cnt} cases; largest relative excess {mp.nstr(worst, 3)}")
