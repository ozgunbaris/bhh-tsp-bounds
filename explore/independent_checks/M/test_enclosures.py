"""
Enclosure tests of mind_core.py against mpmath (50 digits) and exact rational arithmetic.

  1. exp_neg_lo/hi: lo <= e^{-x} <= hi for x uniform in [0, 1], log-uniform in [1e-12, 700] and edge values.
  2. gamma_inc_lo/hi (gamma_test): Gamma(7/2 + n, x), n = 0..7, x log-uniform in [1e-6, 900] and both sides of the
     switch x = 8, against mpmath.gammainc.
  3. g_test: the size integrals G_n(U) for U in [pi, 40] and the bins of size_bins(0.54, -0.08, 0.005) (kind 1 and
     2) and of c = 0 (kind 0), against 2 int D^{6+2n} e^{-D^2 U} dD from mpmath.gammainc; the upper bound is
     compared with G_n at U and the lower bound too (the test interface evaluates both at the same U).
  4. atan2_iv for random dyadic vectors (all quadrants, axes), against mpmath.atan2.
  5. acos_lo/hi (reused from t2_core.py) for c uniform in [-1, 1] and near -1, 0, 1.
  6. union_test: |B(o,1) u B_1 u B_2 u B_3| (all 7 masks) for random configurations with dyadic centres, against
     union_info of explore/independent_checks/T2_T3/geom_mp.py (Green's formula, 40 digits; an independent method).
     Configurations: general; concentric sites 1 and 2; nested disks; disks inside B(o,1); a disk containing
     B(o,1); equal radii; near-tangent pairs.
  7. msum_test: the sums c_n over M(k) against exact enumeration in rational arithmetic (both directions).
  8. union_test in exactly degenerate configurations, where the hypothesis of Lemma lem:power (a) fails and part (b)
     is needed (review MW-fast): coaxal circles through (0, +-1) and (+-1, 0) (B((c, 0), r) and B((0, c), r) with
     r^2 = 1 + c^2), disks tangent to B(o,1) or to each other, and circles through the point (1, 0) of the unit
     circle; all triples and all 7 masks, then random triples with perturbations of a few times 2^-40.  Reference:
     the strip integral of ref_areas.py (quadrature of the lengths of the vertical chords; independent of Green's
     formula).  The script also counts, for information, the unions where union_info disagrees with the strip
     integral by more than 1e-25 (the full-cover test of geom_mp.py, see ref_areas.py).
Each part prints the number of cases, the number of failed enclosures and the largest relative width.  Part 6 uses
the guarded union_info of ref_areas.uarea.  The script prints ALL PASS and exits with code 0, or FAIL and exits with
code 1.

usage: python3 test_enclosures.py <n> <seed>    (n cases per part; about 3 minutes for n = 4000)
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np
from mpmath import mp, mpf

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.normpath(os.path.join(HERE, "..", "T2_T3")))
import mind_core as C            # noqa: E402
from geom_mp import union_info  # noqa: E402
from ref_areas import strip_area, uarea, STATS as ASTATS  # noqa: E402

mp.dps = 50
FAIL = 0


def check(name, lo, hi, v, widths, rel=True):
    global FAIL
    lo_m, hi_m = mpf(lo), mpf(hi)
    if not (lo_m <= v <= hi_m):
        FAIL += 1
        print(f"FAIL {name}: [{lo!r}, {hi!r}] does not contain {mp.nstr(v, 25)}")
        return
    if v != 0:
        widths.append(float((hi_m - lo_m) / abs(v)) if rel else float(hi_m - lo_m))


def part_exp(rng, n):
    w = []
    xs = list(rng.random(n)) + list(np.exp(rng.uniform(math.log(1e-12), math.log(700.0), n)))
    xs += [0.0, 5e-324, 1e-300, 0.0108, 0.0109, 0.0110, math.log(2) / 64, 1.0, 700.0, 699.999]
    for x in xs:
        x = float(x)
        check(f"exp {x!r}", C.exp_neg_lo(x), C.exp_neg_hi(x), mp.exp(-mpf(x)), w)
    print(f"1 exp_neg: {len(xs)} arguments, failures so far {FAIL}, max relative width {max(w):.3e}")


def part_gamma(rng, n):
    w = []
    out = np.zeros(16)
    xs = list(np.exp(rng.uniform(math.log(1e-6), math.log(900.0), n))) + list(rng.uniform(7.0, 9.0, n // 4))
    xs += [0.0, 8.0, float(np.nextafter(8.0, 9.0)), 1e-300, 64.0, 144.0, 700.0, 701.0]
    for x in xs:
        x = float(x)
        C.gamma_test(x, 7, out)
        for k in range(8):
            a = mpf(k) + mpf(7) / 2
            v = mp.gammainc(a, mpf(x)) if x > 0 else mp.gamma(a)
            if x > 700 and v < mpf(10) ** -250:
                # the program uses e^{-x} <= 1e-304 above 700; only the enclosure property is tested
                check(f"gamma n={k} x={x!r}", out[k], out[8 + k], v, [], rel=False)
                continue
            check(f"gamma n={k} x={x!r}", out[k], out[8 + k], v, w)
    print(f"2 gamma_inc: {len(xs)} arguments x 8 orders, failures so far {FAIL}, max relative width {max(w):.3e}")


def part_g(rng, n):
    w = []
    out = np.zeros(16)
    BT, BD, NB, kind = C.size_bins(0.54, -0.08, 0.005)
    K, Cc, T = Fraction(0.54), Fraction(-0.08), Fraction(0.005)
    Db = [None] + [C.floor_double(-Cc / (2 * K * b * T)) for b in range(1, NB + 1)]
    cnt = 0
    for it in range(n):
        U = float(rng.uniform(math.pi, 40.0))
        if it % 10 == 0:
            kd, b = 0, 0
        else:
            b = int(rng.integers(1, NB + 1))
            kd = 1 if b == 1 else 2
        if kd == 0:
            C.g_test(U, 0, 0.0, 0.0, 0.0, 0.0, 7, out)
        else:
            C.g_test(U, kd, BD[b, 0], BD[b, 1], BD[b, 2], BD[b, 3], 7, out)
        for k in range(8):
            a = mpf(k) + mpf(7) / 2
            Um = mpf(U)
            if kd == 0:
                v = mp.gamma(a) * Um ** (-a)
            else:
                D0 = mpf(Db[b])
                g0 = mp.gammainc(a, Um * D0 * D0)
                g1 = mpf(0) if kd == 1 else mp.gammainc(a, Um * mpf(Db[b - 1]) ** 2)
                v = Um ** (-a) * (g0 - g1)
            if v < mpf(10) ** -280:
                check(f"G n={k} U={U!r} b={b}", out[k], out[8 + k], v, [], rel=False)
            else:
                check(f"G n={k} U={U!r} b={b}", out[k], out[8 + k], v, w)
            cnt += 1
    print(f"3 size integrals: {cnt} cases, failures so far {FAIL}, max relative width {max(w):.3e}")


def part_atan2(rng, n):
    w = []
    for it in range(n):
        vx = float(rng.integers(-2 ** 20, 2 ** 20)) / 2 ** 18
        vy = float(rng.integers(-2 ** 20, 2 ** 20)) / 2 ** 18
        if it % 50 == 0:
            vy = 0.0
        if it % 50 == 1:
            vx = 0.0
        if vx == 0.0 and vy == 0.0:
            continue
        lo, hi = C.atan2_iv(vx, vy)
        check(f"atan2 {vx!r},{vy!r}", lo, hi, mp.atan2(mpf(vy), mpf(vx)), w)
    print(f"4 atan2_iv: {n} vectors, failures so far {FAIL}, max relative width {max(w):.3e}")


def part_acos(rng, n):
    w = []
    cs = list(rng.uniform(-1, 1, n)) + list(1 - np.exp(rng.uniform(-36, -1, n // 4)))
    cs += list(-1 + np.exp(rng.uniform(-36, -1, n // 4))) + list(rng.uniform(-1e-6, 1e-6, n // 8)) + [-1.0, 0.0, 1.0]
    for c in cs:
        c = float(c)
        check(f"acos {c!r}", C.acos_lo(c), C.acos_hi(c), mp.acos(mpf(c)), w, rel=False)
    print(f"5 acos_lo/hi: {len(cs)} arguments, failures so far {FAIL}, max absolute width {max(w):.3e}")


def rand_config(rng, kind):
    """three disks (centres dyadic multiples of 2^-12 in [-2, 2]^2, radii) by configuration kind"""
    q = 2.0 ** -12
    cx = np.zeros(4)
    cy = np.zeros(4)
    r = np.zeros(4)
    while True:
        for j in range(1, 4):
            cx[j] = float(rng.integers(-2 ** 13, 2 ** 13)) * q
            cy[j] = float(rng.integers(-2 ** 13, 2 ** 13)) * q
            r[j] = float(rng.uniform(0.02, 2.5))
        if kind == 1:
            cx[2], cy[2] = cx[1], cy[1]
        if kind == 2:
            d = math.hypot(cx[2] - cx[1], cy[2] - cy[1])
            r[1] = d + r[2] + float(rng.uniform(0, 0.2))      # disk 2 inside disk 1
        if kind == 3:
            for j in range(1, 4):
                rr = math.hypot(cx[j], cy[j])
                if rr < 1:
                    r[j] = (1 - rr) * float(rng.uniform(0.1, 1.0))
        if kind == 4:
            r[3] = math.hypot(cx[3], cy[3]) + 1 + float(rng.uniform(0, 0.5))
        if kind == 5:
            r[2] = r[1]
        if kind == 6:
            d = math.hypot(cx[2] - cx[1], cy[2] - cy[1])
            r[2] = abs(d - r[1]) * (1 + float(rng.uniform(-1e-9, 1e-9)))
        pts = [(0.0, 0.0)] + [(cx[j], cy[j]) for j in range(1, 4)]
        ok = all(pts[a] != pts[b] for a in range(4) for b in range(a + 1, 4) if not (kind == 1 and (a, b) == (1, 2)))
        if ok and all(r[j] > 0 for j in range(1, 4)):
            return cx, cy, r


def part_union(rng, n):
    w = []
    cnt = 0
    for it in range(n):
        kind = it % 7
        cx, cy, r = rand_config(rng, kind)
        for mask in range(1, 8):
            lo, hi = C.union_test(cx, cy, r, mask)
            disks = [(mpf(0), mpf(0), mpf(1))] + [(mpf(cx[j]), mpf(cy[j]), mpf(r[j])) for j in range(1, 4)
                                                   if (mask >> (j - 1)) & 1]
            v = uarea(disks)
            check(f"union kind={kind} mask={mask} c={list(zip(cx[1:], cy[1:]))} r={list(r[1:])}", lo, hi, v, w)
            cnt += 1
    print(f"6 union_test: {cnt} unions, failures so far {FAIL}, max relative width {max(w):.3e}, "
          f"median {float(np.median(w)):.3e}; reference areas from the strip integral (guard): {ASTATS['guard']}")


TS = [frozenset(t) for r in (1, 2, 3) for t in itertools.combinations((0, 1, 2), r)]
ORDER = [frozenset({0}), frozenset({1}), frozenset({2}), frozenset({0, 1}), frozenset({0, 2}), frozenset({1, 2}),
         frozenset({0, 1, 2})]


def part_msum(rng, n):
    global FAIL
    out = np.zeros(7)
    for it in range(n):
        k = [int(x) for x in rng.integers(0, 3, 3)]
        A = np.array([float(x) if rng.random() < 0.8 else 0.0 for x in rng.uniform(0, 4, 7)])
        exact = [Fraction(0)] * 7
        for vals in itertools.product(range(3), repeat=7):
            if any(sum(v for v, T in zip(vals, ORDER) if j in T) > k[j] for j in range(3)):
                continue
            term = Fraction(1)
            for v, a in zip(vals, A):
                if v:
                    term *= Fraction(float(a)) ** v / math.factorial(v)
            exact[sum(vals)] += term
        for d in (-1, 1):
            C.msum_test(k[0], k[1], k[2], A, d, out)
            for m in range(7):
                if (d < 0 and Fraction(float(out[m])) > exact[m]) or (d > 0 and Fraction(float(out[m])) < exact[m]):
                    FAIL += 1
                    print(f"FAIL msum k={k} A={list(A)} d={d} n={m}: {out[m]!r} vs {float(exact[m])!r}")
    print(f"7 msum: {n} cases x 2 directions, failures so far {FAIL}")


DEGEN = []
for _c, _r in ((0.75, 1.25), (-0.75, 1.25), (1.875, 2.125), (-1.875, 2.125), (3.9375, 4.0625)):
    DEGEN.append(("coaxal", _c, 0.0, _r))
    DEGEN.append(("coaxal", 0.0, _c, _r))
for (_x, _y, _r) in ((2.0, 0.0, 1.0), (0.5, 0.0, 0.5), (-0.25, 0.0, 1.25), (1.5, 0.0, 0.5), (1.0, 1.0, 1.0),
                     (0.0, -1.5, 0.5)):
    DEGEN.append(("tangent", _x, _y, _r))
for (_x, _y, _r) in ((1.0, 0.5, 0.5), (1.0, -0.25, 0.25), (1.375, 0.5, 0.625), (0.625, -0.5, 0.625),
                     (1.75, 0.0, 0.75)):
    DEGEN.append(("through (1,0)", _x, _y, _r))
DEGEN = list({(d[1], d[2], d[3]): d for d in DEGEN}.values())


def part_degenerate(rng, n):
    """union_test on exactly degenerate configurations against the strip integral"""
    global FAIL
    for (kind, x, y, r) in DEGEN:
        if kind == "coaxal":
            assert x * x + y * y + 1 == r * r
        if kind == "through (1,0)":
            assert (1 - x) ** 2 + y * y == r * r
    w = []
    cnt = 0
    green_off = 0
    cases = [(sel, 0) for sel in itertools.combinations(DEGEN, 3)]
    cases += [(tuple(DEGEN[i] for i in rng.choice(len(DEGEN), 3, replace=False)), 1) for _ in range(n)]
    for (sel, pert) in cases:
        cx = np.zeros(4)
        cy = np.zeros(4)
        r = np.zeros(4)
        for j, d in enumerate(sel, start=1):
            cx[j] = d[1] + (float(rng.integers(-4, 5)) * 2.0 ** -40 if pert else 0.0)
            cy[j] = d[2] + (float(rng.integers(-4, 5)) * 2.0 ** -40 if pert else 0.0)
            r[j] = d[3] + (float(rng.integers(-4, 5)) * 2.0 ** -40 if pert else 0.0)
        pts = [(0.0, 0.0)] + [(cx[j], cy[j]) for j in range(1, 4)]
        if len(set(pts)) < 4:
            continue
        for mask in range(1, 8):
            lo, hi = C.union_test(cx, cy, r, mask)
            disks = [(0.0, 0.0, 1.0)] + [(cx[j], cy[j], r[j]) for j in range(1, 4) if (mask >> (j - 1)) & 1]
            v = strip_area(disks)
            if abs(union_info([(mpf(a), mpf(b), mpf(c)) for (a, b, c) in disks])[0] - v) > mpf(10) ** -25:
                green_off += 1
            check(f"degenerate union mask={mask} disks={disks[1:]}", lo, hi, v, w)
            cnt += 1
    print(f"8 degenerate unions: {cnt} unions, failures so far {FAIL}, max relative width {max(w):.3e}, median "
          f"{float(np.median(w)):.3e}; union_info differs from the strip integral in {green_off} (information)")


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261126
    rng = np.random.default_rng(seed)
    t0 = time.time()
    part_exp(rng, n)
    part_gamma(rng, n // 4)
    part_g(rng, n // 4)
    part_atan2(rng, n)
    part_acos(rng, n)
    part_union(rng, n // 4)
    part_msum(rng, n // 20)
    part_degenerate(rng, n // 8)
    print(f"failures {FAIL}; {time.time() - t0:.0f} s")
    print("ALL PASS" if FAIL == 0 else "FAIL")
    sys.exit(0 if FAIL == 0 else 1)
