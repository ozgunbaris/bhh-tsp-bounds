"""
Test (a): the new enclosures of cert_copy/verified_ext_u3.py against mpmath, and the routine union3_both_exact.

  1. Gamma(9/2, z), Gamma(11/2, z): lower bound <= mpmath value <= upper bound, 6000 inputs.
  2. I9, I11 and the closed forms for rmin = 0: lower bound <= mpmath value <= upper bound, 6000 inputs.
     Monotone use: the lower bound at (U, r) must hold at (U', r') with U' <= U, r' <= r, and the upper bound at
     (U', r') with U' >= U, r' >= r.
  3. union3_both_exact:
     (i)   the upper bound equals verified_union.union3_upper_exact bit for bit whenever a case is certified;
     (ii)  lower bound <= float area (exact_j2.union_n) <= upper bound up to a relative 1e-12, 200000 configurations
           of each of three kinds;
     (iii) lower bound <= area with 30 digits (mpmath, boundary arcs) <= upper bound, 3000 configurations.

usage: python3 test_u3_enclosures.py
"""
import sys, os, math, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_copy"))
import numpy as np
import mpmath as mp
from verified_ext_u3 import (gamma92_lo, gamma92_hi, gamma112_lo, gamma112_hi, I9_lo, I9_hi, I9c_lo, I9c_hi,
                             I11_lo, I11_hi, I11c_lo, I11c_hi, pow_m92_lo, pow_m92_hi, pow_m112_lo, pow_m112_hi,
                             union3_both_exact, union2_lo, disk_lo)
from verified_union import union3_upper_exact, union_geometry, union2_hi
from exact_j2 import union_n

mp.mp.dps = 40
random.seed(20261123)

# ---------------------------------------------------------------- 1. incomplete gamma functions
worst = [0.0, 0.0]
n1 = 6000
for it in range(n1):
    z = random.choice([0.0, random.uniform(0, 1), random.uniform(0, 60), random.uniform(0, 400), 10 ** random.uniform(-14, 0)])
    for idx, (s, lo, hi) in enumerate(((4.5, gamma92_lo, gamma92_hi), (5.5, gamma112_lo, gamma112_hi))):
        tr = mp.gammainc(mp.mpf(s), mp.mpf(z))
        a = lo(z); b = hi(z)
        assert mp.mpf(a) <= tr <= mp.mpf(b), (s, z, a, tr, b)
        assert a >= 0.0
        if tr > mp.mpf(10) ** -280:
            worst[idx] = max(worst[idx], float((mp.mpf(b) - mp.mpf(a)) / tr))
print(f"1. Gamma(9/2, z) and Gamma(11/2, z): bounds valid on {n1} inputs; largest relative width {worst[0]:.1e} and {worst[1]:.1e}")

# ---------------------------------------------------------------- 2. I9 and I11
n2 = 6000
wI = 0.0
for it in range(n2):
    U = random.choice([random.uniform(0.5, 300), random.uniform(3.0, 30.0), 10 ** random.uniform(-3, 3)])
    r = random.choice([0.0, random.uniform(0, 3), random.uniform(0, 0.5)])
    mU = mp.mpf(U); mr = mp.mpf(r)
    for s, lo, hi, clo, chi, plo, phi in ((4.5, I9_lo, I9_hi, I9c_lo, I9c_hi, pow_m92_lo, pow_m92_hi),
                                          (5.5, I11_lo, I11_hi, I11c_lo, I11c_hi, pow_m112_lo, pow_m112_hi)):
        tr = mU ** (-mp.mpf(s)) * mp.gammainc(mp.mpf(s), mU * mr * mr)
        a = lo(U, r); b = hi(U, r)
        assert mp.mpf(a) <= tr <= mp.mpf(b), (s, U, r, a, tr, b)
        wI = max(wI, float((mp.mpf(b) - mp.mpf(a)) / tr)) if tr > mp.mpf(10) ** -250 else wI
        assert mp.mpf(plo(U)) <= mU ** (-mp.mpf(s)) <= mp.mpf(phi(U)), (s, U)
        tr0 = mU ** (-mp.mpf(s)) * mp.gamma(mp.mpf(s))
        assert mp.mpf(clo(U)) <= tr0 <= mp.mpf(chi(U)), (s, U)
        assert (mp.mpf(chi(U)) - mp.mpf(clo(U))) / tr0 < mp.mpf(10) ** -13
        # monotone use
        U2 = U * random.uniform(0.5, 1.0); r2 = r * random.uniform(0.0, 1.0)
        tr2 = mp.mpf(U2) ** (-mp.mpf(s)) * mp.gammainc(mp.mpf(s), mp.mpf(U2) * mp.mpf(r2) ** 2)
        assert mp.mpf(a) <= tr2, (s, U, r, U2, r2)
        U3 = U * random.uniform(1.0, 2.0); r3 = r * random.uniform(1.0, 2.0)
        tr3 = mp.mpf(U3) ** (-mp.mpf(s)) * mp.gammainc(mp.mpf(s), mp.mpf(U3) * mp.mpf(r3) ** 2)
        assert tr3 <= mp.mpf(b), (s, U, r, U3, r3)
# inputs below the guard for the upper bounds
for U in (0.0, 1e-300, 1e-100, 1e-41):
    assert I9_hi(U, 0.3) == np.inf and I9c_hi(U) == np.inf and I11_hi(U, 0.3) == np.inf and I11c_hi(U) == np.inf
for U in (1e-39, 1e-30, 1e-10):
    for s, hi, chi in ((4.5, I9_hi, I9c_hi), (5.5, I11_hi, I11c_hi)):
        tr = mp.mpf(U) ** (-mp.mpf(s)) * mp.gamma(mp.mpf(s))
        assert tr <= mp.mpf(chi(U)) and tr <= mp.mpf(hi(U, 0.0)), (s, U)
print(f"2. I9, I11, the closed forms for rmin = 0 and the powers of U: bounds valid on {n2} inputs "
      f"(largest relative width of [I_lo, I_hi] {wI:.1e}); guard for small U checked")

# ---------------------------------------------------------------- 3. union of three disks
names = ["one disk", "two disks", "circle covered", "lens inside", "generic", "not certified"]

def sample(kind):
    while True:
        cx = random.uniform(0.0, 0.5)
        cy = random.uniform(0.004, 0.87)
        if (1 - cx) ** 2 + cy ** 2 <= 1.0:
            break
    l13 = math.hypot(cx, cy); l23 = math.hypot(cx - 1, cy)
    mu = [1.0, 1.0, max(l13, l23)]
    if kind == 0:      # radii at least the longer side at the vertex (closed vertices)
        r = [mu[i] + random.choice([0.0, random.uniform(0, 0.3), random.uniform(0, 2.0), random.uniform(0, 6.0)]) for i in range(3)]
    elif kind == 1:    # comparable radii
        b = random.uniform(0.6, 3.0); r = [b * random.uniform(0.8, 1.25) for _ in range(3)]
    elif kind == 2:    # arbitrary radii
        r = [random.uniform(0.05, 3.0) for _ in range(3)]
    else:              # as in this computation: two large radii and a smaller disk at the third (open) vertex
        k = random.randrange(3)
        r = [mu[i] + random.choice([0.0, random.uniform(0, 0.3), random.uniform(0, 1.5)]) for i in range(3)]
        r[k] = random.uniform(0.02, 1.0) * mu[k]
    return r, cx, cy

def mp_union(r, cx, cy):
    """boundary-arc formula with 30 digits"""
    mp.mp.dps = 30
    X = [mp.mpf(0), mp.mpf(1), mp.mpf(cx)]; Y = [mp.mpf(0), mp.mpf(0), mp.mpf(cy)]; R = [mp.mpf(v) for v in r]
    area = mp.mpf(0); twopi = 2 * mp.pi
    for i in range(3):
        ints = []; full = False
        for j in range(3):
            if j == i:
                continue
            dx = X[j] - X[i]; dy = Y[j] - Y[i]; d = mp.sqrt(dx * dx + dy * dy)
            if d >= R[i] + R[j]:
                continue
            if d + R[i] <= R[j]:
                full = True; continue
            if d + R[j] <= R[i]:
                continue
            phi = mp.acos((d * d + R[i] ** 2 - R[j] ** 2) / (2 * d * R[i]))
            ang = mp.atan2(dy, dx)
            a0 = (ang - phi) % twopi; a1 = a0 + 2 * phi
            if a1 <= twopi:
                ints.append((a0, a1))
            else:
                ints.append((a0, twopi)); ints.append((mp.mpf(0), a1 - twopi))
        if full:
            continue
        ints.sort()
        cur = mp.mpf(0)
        for (a0, a1) in ints + [(twopi, twopi)]:
            if a0 > cur:
                al, be = cur, a0
                area += (R[i] ** 2 * (be - al) + X[i] * R[i] * (mp.sin(be) - mp.sin(al)) - Y[i] * R[i] * (mp.cos(be) - mp.cos(al))) / 2
            cur = max(cur, a1)
    return area

geo = np.zeros(16); out = np.zeros(2); ex3 = np.zeros(3)
X = np.zeros(3); Y = np.zeros(3); R = np.zeros(3)
for kind, label in ((0, "radii of closed vertices"), (1, "comparable radii"), (2, "arbitrary radii"), (3, "two large disks and a smaller disk")):
    cnt = np.zeros(6); n = 200000
    viol = 0; mism = 0; wgap = 0.0; wlo = 0.0; whi = 0.0
    for _ in range(n):
        r, cx, cy = sample(kind)
        union_geometry(cx, cy, geo)
        cs = union3_both_exact(r[0], r[1], r[2], cx, cy, geo, out)
        cnt[cs] += 1
        stats = np.zeros(6)
        ub = union3_upper_exact(r[0], r[1], r[2], cx, cy, geo, 1000, stats)
        old_case = int(np.argmax(stats))
        if old_case != cs:
            mism += 1
        if cs == 5:
            assert out[0] == -1.0 and out[1] == -1.0
            continue
        if out[1] != ub:
            mism += 1
        X[0] = 0.0; X[1] = 1.0; X[2] = cx; Y[0] = 0.0; Y[1] = 0.0; Y[2] = cy; R[0] = r[0]; R[1] = r[1]; R[2] = r[2]
        ex = union_n(X, Y, R, 3, ex3)
        if out[0] > ex * (1 + 1e-12) or out[1] < ex * (1 - 1e-12) or out[0] > out[1]:
            viol += 1
            if viol <= 5:
                print("   VIOLATION", r, cx, cy, out[0], ex, out[1])
        wgap = max(wgap, (out[1] - out[0]) / ex)
        wlo = max(wlo, (ex - out[0]) / ex); whi = max(whi, (out[1] - ex) / ex)
    print(f"3. {label}: {n} configurations, violations {viol}, differences from union3_upper_exact {mism}, "
          f"largest relative width {wgap:.1e} (lower side {wlo:.1e}, upper side {whi:.1e})")
    print("      cases: " + ", ".join(f"{names[i]} {int(cnt[i])}" for i in range(6)))
    assert viol == 0 and mism == 0

worst = mp.mpf(0); cnt = 0
for _ in range(3000):
    r, cx, cy = sample(random.choice([0, 3, 3, 1]))
    union_geometry(cx, cy, geo)
    cs = union3_both_exact(r[0], r[1], r[2], cx, cy, geo, out)
    if cs == 5:
        continue
    ex = mp_union(r, cx, cy)
    assert mp.mpf(out[0]) <= ex <= mp.mpf(out[1]), (r, cx, cy, out[0], ex, out[1])
    worst = max(worst, (mp.mpf(out[1]) - mp.mpf(out[0])) / ex); cnt += 1
print(f"3. high precision: lower bound <= area with 30 digits <= upper bound in {cnt} certified configurations; "
      f"largest relative width {mp.nstr(worst, 3)}")

# two disks and one disk
for _ in range(20000):
    ra = random.uniform(0.05, 3.0); rb = random.uniform(0.05, 3.0); l = random.uniform(0.01, 4.0)
    X[0] = 0.0; Y[0] = 0.0; X[1] = l; Y[1] = 0.0; R[0] = ra; R[1] = rb
    ex = union_n(X, Y, R, 2, ex3)
    lo = union2_lo(ra, rb, l * (1 - 1e-12)); hi = union2_hi(ra, rb, l * (1 + 1e-12))
    assert lo <= ex * (1 + 1e-13) and ex * (1 - 1e-13) <= hi and hi - lo < 1e-9 * ex + 1e-9, (ra, rb, l, lo, ex, hi)
    assert disk_lo(ra) <= math.pi * ra * ra * (1 + 1e-15) and disk_lo(ra) > math.pi * ra * ra * (1 - 1e-14)
print("3. union2_lo <= float area <= union2_hi on 20000 pairs of disks")
print("all tests passed")
