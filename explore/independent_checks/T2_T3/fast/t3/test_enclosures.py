"""
Tests of the enclosures of t3_core.py against mpmath (40 or more digits).  Every enclosure must contain the mpmath
value; the script reports failures and the largest relative widths.

  python3 test_enclosures.py [n]        (n random cases per test, default 4000)

Tested: the table of atan(j/16) and the double-double constants pi, pi/2; atan_lo/atan_hi, atan2_iv; Gamma(9/2, x),
Gamma(11/2, x), I_9, I_11; pair_geom (half chord, R cos phi, phi) against mpmath; free_angle against a direct
evaluation of the measure; lam_hat (area of B(v_k, rho) outside two disks) against the exact union areas of
geom_mp.py (Uhat_3 - Uhat_2, Green's formula over exposed arcs at 40 digits) in configurations drawn as in
Proposition prop:cells3 (vertex zhat in D, radii at v_e and v_f at least the distances to v_k); union3 (upper end)
and ring_lo (Lemma lem:ring) against geom_mp.
"""
import os
import sys
import math
import random

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))      # T2_T3: geom_mp.py
import numpy as np                    # noqa: E402
import mpmath as mpm                  # noqa: E402
from mpmath import mp, mpf            # noqa: E402
import t3_core as C                   # noqa: E402
import t3_cells as TC                 # noqa: E402
from geom_mp import union_info         # noqa: E402

mp.dps = 40
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
rng = random.Random(20261126)
FAILS = []


def chk(name, lo, hi, ref, widths=None, scale=None):
    ok = mpf(lo) <= ref <= mpf(hi)
    if not ok:
        FAILS.append(name)
        if len(FAILS) <= 20:
            print("FAIL", name, repr(lo), repr(hi), mp.nstr(ref, 30), flush=True)
    if widths is not None:
        den = abs(ref) if scale is None else scale
        if den > 0:
            widths.append(float((mpf(hi) - mpf(lo)) / den))


# ------------------------------------------------------------------------- constants
for j in range(17):
    ref = mpm.atan(mpf(j) / 16)
    H = mpf(float(C.ATAB_H[j]))
    chk(f"table {j}", C.ATAB_LD[j], C.ATAB_LU[j], ref - H)
chk("pi dd", C.PI_LD, C.PI_LU, mp.pi - mpf(C.PI_H))
chk("pi/2 dd", C.PIH_LD, C.PIH_LU, mp.pi / 2 - mpf(C.PIH_H))
for n, (lo, hi) in ((3, (C.R3_LO, C.R3_HI)), (5, (C.R5_LO, C.R5_HI)), (7, (C.R7_LO, C.R7_HI)),
                    (9, (C.R9_LO, C.R9_HI)), (11, (C.R11_LO, C.R11_HI)), (13, (C.R13_LO, C.R13_HI))):
    chk(f"1/{n}", lo, hi, mpf(1) / n)
chk("PI_LO < pi", C.PI_LO, C.PI_HI, mp.pi)
assert mpf(1.05) > mpf('1.05') and mpm.asin(mpf('0.5')) <= mpf('1.05') * mpf('0.5')
print(f"constants: {len(FAILS)} failures", flush=True)

# ------------------------------------------------------------------------- arctangent
w = []
special = [0.0, 5e-324, 1e-300, 1e-20, 1e-8, 1 / 64, 1 / 32, float(np.nextafter(1 / 32, 0)), 0.03125 * 3,
           0.5, 15 / 16, 31 / 32, 1.0, float(np.nextafter(1.0, 2)), 1.0 + 1e-12, 2.0, 16.0, 1e8, 1e300]
zs = special + [rng.random() for _ in range(N)] + [10 ** rng.uniform(-12, 12) for _ in range(N)] + \
     [j / 32 + rng.uniform(-1e-14, 1e-14) for j in range(1, 33) for _ in range(20)]
for z in zs:
    z = abs(z)
    lo, hi = C.atan_lo(z), C.atan_hi(z)
    chk(f"atan {z!r}", lo, hi, mpm.atan(mpf(z)), w if z >= 1e-290 else None)
lo, hi = C.atan_lo(np.inf), C.atan_hi(np.inf)
chk("atan inf", lo, hi, mp.pi / 2)
print(f"atan: {len(zs) + 1} arguments, {len(FAILS)} failures so far, largest relative width {max(w):.3e}, "
      f"median {np.median(w):.3e}", flush=True)

w = []
for i in range(N):
    s = abs(rng.uniform(-1, 2)) * 10 ** rng.uniform(-3, 1)
    t = rng.uniform(-2, 2) * 10 ** rng.uniform(-3, 1)
    if i % 7 == 0:
        s = 0.0
    if i % 11 == 0:
        t = 0.0
    ds = s * 1e-15 * rng.random()
    dt = abs(t) * 1e-15 * rng.random()
    slo, shi = max(s - ds, 0.0), s + ds
    tlo, thi = t - dt, t + dt
    lo, hi = C.atan2_iv(slo, shi, tlo, thi)
    pts = [(slo, tlo), (slo, thi), (shi, tlo), (shi, thi), (s, t)]
    for (a, b) in pts:
        if a == 0.0 and b == 0.0:
            continue
        chk(f"atan2 ({a!r},{b!r})", lo, hi, mpm.atan2(mpf(a), mpf(b)))
    if s > 0 and ds == 0.0 and dt == 0.0:
        w.append((hi - lo) / float(mpm.atan2(mpf(s), mpf(t))))
    elif s > 0:
        ref = mpm.atan2(mpf(s), mpf(t))
        w.append(float((mpf(hi) - mpf(lo)) / ref))
print(f"atan2_iv: {N} boxes, {len(FAILS)} failures so far, largest relative width {max(w):.3e}", flush=True)

# ------------------------------------------------------------------------- incomplete gamma, I9, I11
wg9, wg11, wi = [], [], []
xs = [0.0, 1e-300, 1e-10, 0.5, 3.999999, 4.0, 4.000001, 36.0, 599.0, 650.0, 699.999, 700.0, 701.0, 1e4] + \
     [10 ** rng.uniform(-6, 2.845) for _ in range(N)]
for x in xs:
    l9, l11 = C.gam9_11(x, 0)
    u9, u11 = C.gam9_11(x, 1)
    r9 = mpm.gammainc(mpf(9) / 2, mpf(x))
    r11 = mpm.gammainc(mpf(11) / 2, mpf(x))
    chk(f"G9 {x!r}", l9, u9, r9, wg9 if x < 700 else None)
    chk(f"G11 {x!r}", l11, u11, r11, wg11 if x < 700 else None)
for i in range(N):
    U = 10 ** rng.uniform(-0.5, 1.5)
    r = 0.0 if i % 13 == 0 else 10 ** rng.uniform(-1, 2)
    xr = mpf(U) * mpf(r) ** 2
    ref9 = mpm.gammainc(mpf(9) / 2, xr) / mpf(U) ** (mpf(9) / 2)
    ref11 = mpm.gammainc(mpf(11) / 2, xr) / mpf(U) ** (mpf(11) / 2)
    lo, hi = C.I9_lo(U, r), C.I9_hi(U, r)
    chk(f"I9 {U!r} {r!r}", lo, hi, ref9, wi if ref9 > mpf(10) ** -250 else None)
    lo, hi = C.I11_lo(U, r), C.I11_hi(U, r)
    chk(f"I11 {U!r} {r!r}", lo, hi, ref11)
print(f"Gamma(9/2), Gamma(11/2): {len(xs)} arguments, I9/I11: {N} cases, {len(FAILS)} failures so far; largest "
      f"relative widths (x < 700) {max(wg9):.3e}, {max(wg11):.3e}; I9 (values above 1e-250) {max(wi):.3e}", flush=True)

# ------------------------------------------------------------------------- pair_geom
wphi = []
for i in range(N):
    RC = 10 ** rng.uniform(-1.5, 0.4)
    RD = 10 ** rng.uniform(-1.5, 0.4)
    mode = i % 4
    if mode == 0:
        l = 1.0
        llo = lhi = l2lo = l2hi = 1.0
        L = mpf(1)
    else:
        X, Y = rng.random() * 0.5, rng.random() * 0.9 + 1e-3
        X = round(X * 2 ** 12) / 2 ** 12
        Y = round(Y * 2 ** 12) / 2 ** 12 + 2 ** -13
        a2 = X * X + Y * Y
        llo, lhi = float(np.nextafter(math.sqrt(a2), 0)), float(np.nextafter(math.sqrt(a2), 2))
        l2lo = l2hi = a2
        L = mp.sqrt(mpf(X) ** 2 + mpf(Y) ** 2)
    if mode == 3:          # near tangency
        RD = float(RC + float(L) + rng.uniform(-1e-9, 1e-9))
    r = C.pair_geom(RC, RD, llo, lhi, l2lo, l2hi)
    rc, rd = mpf(RC), mpf(RD)
    cross = abs(rc - rd) < L < rc + rd
    if cross:
        tC = (rc ** 2 - rd ** 2 + L ** 2) / (2 * L)
        tD = (rd ** 2 - rc ** 2 + L ** 2) / (2 * L)
        s = mp.sqrt(rc ** 2 - tC ** 2)
        phC = mpm.atan2(s, tC)
        phD = mpm.atan2(s, tD)
    else:
        s = mpf(0)
        phC = mp.pi if L + rc <= rd else mpf(0)
        phD = mp.pi if L + rd <= rc else mpf(0)
        tC = rc * mpm.cos(phC)
        tD = rd * mpm.cos(phD)
    chk(f"pair s {RC!r} {RD!r} {float(L)!r}", r[0], r[1], s)
    chk(f"pair tC {RC!r} {RD!r}", r[2], r[3], tC)
    chk(f"pair tD {RC!r} {RD!r}", r[4], r[5], tD)
    chk(f"pair phiC {RC!r} {RD!r} {float(L)!r}", r[6], r[7], phC, wphi if (cross and mode != 3) else None, mpf(1))
    chk(f"pair phiD {RC!r} {RD!r}", r[8], r[9], phD)
print(f"pair_geom: {N} pairs, {len(FAILS)} failures so far, largest absolute width of phi {max(wphi):.3e}", flush=True)

# ------------------------------------------------------------------------- free_angle
wf = []
for i in range(N):
    a, b, wv = rng.uniform(0, math.pi), rng.uniform(0, math.pi), rng.uniform(0, math.pi)
    if i % 5 == 0:
        a = math.pi
    if i % 7 == 0:
        b = 0.0
    eps = 1e-15
    lo, hi = C.free_angle(max(a - eps, 0.0), a + eps, max(b - eps, 0.0), b + eps, max(wv - eps, 0.0), wv + eps)
    A, B, W = mpf(a), mpf(b), mpf(wv)
    near = max(mpf(0), min(A, W + B) - max(-A, W - B))
    far = max(mpf(0), A + B + W - 2 * mp.pi)
    ref = 2 * mp.pi - 2 * A - 2 * B + near + far
    # independent value: measure of [0, 2 pi) outside both arcs by sampling the circle at 200000 points is too coarse;
    # use the interval complement directly
    pieces = [((-A) % (2 * mp.pi), 2 * A), ((W - B) % (2 * mp.pi), 2 * B)]
    cov = []
    for (st, ln) in pieces:
        if ln >= 2 * mp.pi:
            cov = [(mpf(0), 2 * mp.pi)]
            break
        en = st + ln
        if en <= 2 * mp.pi:
            cov.append((st, en))
        else:
            cov.append((st, 2 * mp.pi))
            cov.append((mpf(0), en - 2 * mp.pi))
    cov.sort()
    tot = mpf(0)
    cur = None
    for (s0, e0) in cov:
        if cur is None or s0 > cur[1]:
            if cur is not None:
                tot += cur[1] - cur[0]
            cur = [s0, e0]
        else:
            cur[1] = max(cur[1], e0)
    if cur is not None:
        tot += cur[1] - cur[0]
    ref2 = 2 * mp.pi - tot
    if abs(ref - ref2) > mpf(10) ** -30:
        FAILS.append("free_angle formula")
        print("FORMULA", a, b, wv, ref, ref2)
    # the enclosure is for the box of arguments; the centre value must lie inside
    chk(f"free_angle {a!r} {b!r} {wv!r}", lo, hi, ref2, wf, mpf(1))
print(f"free_angle: {N} cases, {len(FAILS)} failures so far, largest absolute width {max(wf):.3e}", flush=True)


# ------------------------------------------------------------------------- lam_hat, union3, ring_lo
def random_square(kxy):
    h = 2.0 ** -(kxy + 1)
    sq = random_square.cache.get(kxy)
    if sq is None:
        sq = TC.squares_inside(h)
        random_square.cache[kxy] = sq
    ix, ie = sq[rng.randrange(len(sq))]
    return int(ix), int(ie), h


random_square.cache = {}
wl, wl_abs, wu = [], [], []
nlam = 0
Llo = np.empty((3, 3)); Lhi = np.empty((3, 3)); muh = np.empty(3); mul = np.empty(3)
omh = np.empty(3); oml = np.empty(3); kg = np.empty((3, C.NKG))
for i in range(N):
    ix, ie, h = random_square(rng.choice((3, 5, 8, 9)))
    X, Y, delta = TC.square_data(ix, ie, h, Llo, Lhi, muh, mul, omh, oml, kg)
    k = i % 3
    e, f = TC.ROLE_E[k], TC.ROLE_F[k]
    verts = [(mpf(0), mpf(0)), (mpf(1), mpf(0)), (mpf(X), mpf(Y))]
    lE = mp.sqrt((verts[e][0] - verts[k][0]) ** 2 + (verts[e][1] - verts[k][1]) ** 2)
    lF = mp.sqrt((verts[f][0] - verts[k][0]) ** 2 + (verts[f][1] - verts[k][1]) ** 2)
    # radii as in (vii): x >= mu_hi_e, y >= mu_hi_f (then RE >= l_E, RF >= l_F)
    x = muh[e] + rng.random() * rng.choice((0.0, 0.01, 0.3, 1.0))
    y = muh[f] + rng.random() * rng.choice((0.0, 0.01, 0.3, 1.0))
    RE = float(np.nextafter(x + delta, np.inf))
    RF = float(np.nextafter(y + delta, np.inf)) if k == 2 else y
    pg = C.pair_geom(RE, RF, kg[k, 8], kg[k, 9], kg[k, 10], kg[k, 11])
    rad2 = [mpf(0)] * 3
    rad2[e], rad2[f] = mpf(RE), mpf(RF)
    U2, _ = union_info([(verts[j][0], verts[j][1], rad2[j]) for j in range(3)])
    for rep in range(3):
        rho = rng.uniform(0.0, 1.05) if rep < 2 else float(min(float(lE), 1.0)) * rng.random()
        lo, hi = C.lam_hat(rho, RE, RF, kg[k], pg)
        rad3 = list(rad2)
        rad3[k] = mpf(rho)
        U3, _ = union_info([(verts[j][0], verts[j][1], rad3[j]) for j in range(3)])
        ref = U3 - U2
        chk(f"lam_hat k={k} X={X!r} Y={Y!r} RE={RE!r} RF={RF!r} rho={rho!r}", lo, hi, ref)
        nlam += 1
        wl_abs.append(hi - lo)
        if ref > mpf(10) ** -6:
            wl.append(float((mpf(hi) - mpf(lo)) / ref))
    # union of (vi): radii s, b, theta at v_e, v_f, v_k with the radius at v3 increased by delta
    s_ = muh[e] + rng.random()
    b_ = muh[f] + rng.random()
    th = Lhi[k, e] + rng.random() * 0.3
    g = C.make_geo(X, Y)
    cnt = np.zeros(TC.NCNT, dtype=np.int64)
    uhi = TC.union_hi(k, s_, b_, th, delta, g, cnt)
    rr = [mpf(0)] * 3
    rr[e], rr[f], rr[k] = mpf(s_), mpf(b_), mpf(th)
    rr[2] = mpf(float(np.nextafter(float(rr[2]) + delta, np.inf)))
    Uex, _ = union_info([(verts[j][0], verts[j][1], rr[j]) for j in range(3)])
    chk(f"union_hi k={k}", 0.0, uhi, Uex)
    wu.append(float((mpf(uhi) - Uex) / Uex))
    # ring_lo at v_e: radii s < sp, disks B(v_f, b_), B(v_k, th); exact ring area at the centre zhat and at a corner
    sp = s_ + 0.04
    dl = C.ring_lo(s_, sp, Llo[e, f], Lhi[e, f], b_, Llo[e, k], Lhi[e, k], th, omh[e])
    for (zx, zy) in ((X, Y), (X - h / 2, Y + h / 2), (X + h / 2, Y - h / 2)):
        vv = [(mpf(0), mpf(0)), (mpf(1), mpf(0)), (mpf(zx), mpf(zy))]
        rin = [mpf(0)] * 3
        rin[e] = mpf(s_)
        rin[f], rin[k] = mpf(b_), mpf(th)
        A_in, _ = union_info([(vv[j][0], vv[j][1], rin[j]) for j in range(3)])
        rin[e] = mpf(sp)
        A_out, _ = union_info([(vv[j][0], vv[j][1], rin[j]) for j in range(3)])
        if not (0.0 <= dl and mpf(dl) <= A_out - A_in):
            FAILS.append("ring_lo")
            print("FAIL ring_lo", k, X, Y, s_, b_, th, dl, A_out - A_in)
print(f"lam_hat: {nlam} cases, union_hi: {N}, ring_lo: {3 * N}; {len(FAILS)} failures so far; lam_hat largest "
      f"absolute width {max(wl_abs):.3e} (median {np.median(wl_abs):.3e}), relative width for areas above 1e-6 "
      f"{max(wl):.3e} (median {np.median(wl):.3e}); union_hi relative excess median {np.median(wu):.3e}, "
      f"max {max(wu):.3e}", flush=True)
print("ALL PASS" if not FAILS else f"FAILURES: {len(FAILS)}", flush=True)
sys.exit(0 if not FAILS else 1)
