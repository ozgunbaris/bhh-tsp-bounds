"""
Tests of the interval routines of cell_iv.py against mpmath at 40 digits (point functions) and against the exact
areas of geom_mp.py at random points of a cell (lemma bounds).  Each test reports the number of failures, i.e.
enclosures that do not contain the 40-digit value, or lower bounds that exceed an exact area.

    python3 test_iv.py
"""
import random, math
from mpmath import mp, mpf, iv
import cell_iv as CI
from geom_mp import union_info

rng = random.Random(11)


def contains(x, v):
    return mpf(x.a) <= v <= mpf(x.b)


# --- point functions at 40 digits
mp.dps = 40
fail = 0; wmax = mpf(0)
for _ in range(400):
    y = mpf(10) ** rng.uniform(-3, math.log10(300))
    e = CI.erfc_iv(y)
    v = mp.erfc(y)
    fail += not contains(e, v)
    wmax = max(wmax, (mpf(e.b) - mpf(e.a)) / v)
print(f"erfc_iv: 400 arguments in [1e-3, 300]: {fail} failures, largest relative width {mp.nstr(wmax, 3)}")
fail = 0; wmax = mpf(0)
for _ in range(300):
    p = rng.choice([7, 9, 11])
    x = mpf(10) ** rng.uniform(-2, 4.8)
    g = CI.gamma_half_iv(p, x)
    v = mp.gammainc(mpf(p) / 2, x)
    fail += not contains(g, v)
    wmax = max(wmax, (mpf(g.b) - mpf(g.a)) / v)
print(f"gamma_half_iv: 300 cases p in (7,9,11), x in [1e-2, 6e4]: {fail} failures, largest relative width {mp.nstr(wmax, 3)}")
fail = 0
for _ in range(300):
    p = rng.choice([7, 9, 11]); U = mpf(rng.uniform(0.5, 12)); r = mpf(10) ** rng.uniform(-1, 2.1)
    v = mp.gammainc(mpf(p) / 2, U * r * r) / U ** (mpf(p) / 2)
    fail += not (CI.I_lo(p, U, r) <= v <= CI.I_hi(p, U, r))
print(f"I_lo <= I_p <= I_hi: 300 cases: {fail} failures")
mp.dps = 60
fail = 0; wmax = mpf(0)
for _ in range(3000):
    x = mpf(rng.uniform(-1, 1)) if rng.random() < 0.8 else mpf(rng.choice([-1, 1])) * (1 - mpf(10) ** rng.uniform(-30, -1))
    a = CI.acos_iv(iv.mpf(x)); v = mp.acos(x)
    fail += not contains(a, v); wmax = max(wmax, mpf(a.b) - mpf(a.a))
print(f"acos_iv: 3000 arguments in [-1, 1] (600 within 1e-30 to 1e-1 of +-1): {fail} failures at 60 digits, largest width {mp.nstr(wmax, 3)}")
fail = 0
for _ in range(3000):
    z = mpf(rng.choice([1, -1])) * mpf(10) ** rng.uniform(-8, 8)
    fail += not contains(CI.atan_pt(z), mp.atan(z))
print(f"atan_pt: 3000 arguments with |z| in [1e-8, 1e8]: {fail} failures at 60 digits")
fail = 0
for _ in range(3000):
    y = rng.uniform(-2, 2); x = rng.uniform(-2, 2)
    if abs(y) < 1e-3 and abs(x) < 1e-3:
        continue
    fail += not contains(CI.atan2_iv(iv.mpf(y), iv.mpf(x)), mp.atan2(mpf(y), mpf(x)))
print(f"atan2_iv: 3000 random points: {fail} failures at 60 digits")
mp.dps = 40

# --- union areas against geom_mp at 40 digits
fail = 0; wmax = mpf(0); nfb0 = CI.STATS["union_fallback"]
for _ in range(1500):
    xc = rng.uniform(0.0, 0.5); yc = rng.uniform(1e-3, 0.86)
    T = CI.TriIV(xc, yc)
    rad = [mpf(rng.choice([0.0, rng.uniform(0.01, 2.2), rng.uniform(0.01, 2.2)])) for _ in range(3)]
    if sum(1 for r in rad if r > 0) == 0:
        continue
    u = CI.union_iv(T, rad)
    v, _ = union_info([(mpf(0), mpf(0), rad[0]), (mpf(1), mpf(0), rad[1]), (mpf(xc), mpf(yc), rad[2])])
    fail += not contains(u, v)
    if v > 0:
        wmax = max(wmax, (mpf(u.b) - mpf(u.a)) / v)
print(f"union_iv vs geom_mp.union_info: 1500 configurations: {fail} failures, largest relative width "
      f"{mp.nstr(wmax, 3)}, fallbacks {CI.STATS['union_fallback'] - nfb0}")

# --- lemma bounds of a cell against exact areas at random points of the square
mp.dps = 30
fail_free = fail_ring = fail_rin = 0; nfree = nring = nrin = 0
for it in range(60):
    h = 2.0 ** -rng.choice([5, 7, 9])
    while True:
        ix = rng.randrange(0, int(0.5 / h)); ie = rng.randrange(0, int(0.86 / h))
        x0, x1, e0, e1 = ix * h, (ix + 1) * h, ie * h, (ie + 1) * h
        if x1 <= 0.5 and (1 - x0) ** 2 + e1 ** 2 <= 1:
            break
    cell = CI.Cell(0.5 * (x0 + x1), 0.5 * (e0 + e1), h)
    k = rng.randrange(3)
    e, f = cell.roles[k]
    x = mpf(cell.muh[e]) + mpf(rng.uniform(0, 1.2))
    y = mpf(cell.muh[f]) + mpf(rng.uniform(0, 1.2))
    rho0 = max(mpf(0), x - cell.Lh[k][e], y - cell.Lh[k][f])
    rend = cell.mul[k]
    lam = CI.ring_sum_lo(cell, k, e, f, x, y, rho0, rend, 48) if rho0 < rend else mpf(0)
    s2 = mpf(cell.muh[e]) + mpf(rng.uniform(0.05, 1.0)); s1 = s2 - mpf(rng.uniform(0.005, 0.05))
    b = mpf(cell.muh[f]) + mpf(rng.uniform(0, 1.0))
    dl = CI.ring_lemma_lo(cell, e, f, b, k, cell.muh[k], s1, s2)
    dli = CI.ringin_lo(cell, e, f, k, s1, s2, b, cell.mul[k])
    for _ in range(25):
        zx = mpf(rng.uniform(x0, x1)); zy = mpf(rng.uniform(e0, e1))
        V = [(mpf(0), mpf(0)), (mpf(1), mpf(0)), (zx, zy)]

        def U(rads):
            return union_info([(V[i][0], V[i][1], rads[i]) for i in range(3)])[0]
        # free area of B(v_k, rend) outside B(v_e, x) u B(v_f, y)
        r = [mpf(0)] * 3; r[e], r[f] = x, y
        r2 = list(r); r2[k] = rend
        exact = U(r2) - U(r)
        nfree += 1; fail_free += lam > exact + mpf(10) ** -25
        # ring at v_e between s1 and s2 outside B(v_f, b) u B(v_k, mu_k(z))
        muk = max(math.hypot(float(V[k][0] - V[j][0]), float(V[k][1] - V[j][1])) for j in range(3) if j != k)
        muk = max(mp.sqrt((V[k][0] - V[j][0]) ** 2 + (V[k][1] - V[j][1]) ** 2) for j in range(3) if j != k)
        ra = [mpf(0)] * 3; ra[f], ra[k] = b, muk
        rb = list(ra); rb[e] = s2
        rc = list(ra); rc[e] = s1
        exact_ring = U(rb) - U(rc)
        nring += 1; fail_ring += dl > exact_ring + mpf(10) ** -25
        # ring at v_e inside B(v_k, mu_k(z)) and outside B(v_f, b)
        rd = [mpf(0)] * 3; rd[f] = b
        re_ = list(rd); re_[e] = s2
        rf = list(rd); rf[e] = s1
        exact_in = (U(re_) - U(rf)) - exact_ring
        nrin += 1; fail_rin += dli > exact_in + mpf(10) ** -25
print(f"ring sums (Lemma 8.12) vs exact free areas at random points of 60 cells: {nfree} cases, {fail_free} failures")
print(f"ring bound (Lemma 8.7) vs exact ring areas: {nring} cases, {fail_ring} failures")
print(f"ring-in bound (Lemma 8.14) vs exact areas: {nrin} cases, {fail_rin} failures")
print("union fallbacks in all tests:", CI.STATS["union_fallback"], "of", CI.STATS["union_calls"], "calls")
