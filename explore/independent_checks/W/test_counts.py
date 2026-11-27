"""
Tests of the counting parts of wind_core.py:
 (1) volume count M_F of Lemma cellvol against an exact test of the corners of the sub-squares in rational
     arithmetic (a square lies in a disk exactly when its four corners do; the largest distance between two squares
     is attained at corners);
 (2) orbits: on small grids every orbit of the cells with gap < 1 under the eight maps of Lemma sym4, found by direct
     enumeration, contains exactly one cell with orbit(...) = representative, and its size equals orbit(...) size;
 (3) the orbit-weighted sum of run_units (run_w.compute) equals the sum over all cells of run_all_cells (no symmetry) up to rounding,
     and the volume counts are equal.
usage: python3 -I -B test_counts.py <seed>
"""
import os
import random
import sys
import time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import numba
import wind_core as C
import run_w as R

numba.set_parallel_chunksize(1)
rng = random.Random(int(sys.argv[1]))
fails = 0
t0 = time.time()


def in_lens_exact(X, Y, Ns):
    for (a, b) in ((X, Y), (X + 1, Y), (X, Y + 1), (X + 1, Y + 1)):
        x, y = Fraction(a, Ns), Fraction(b, Ns)
        if x * x + y * y > 1 or (x - 1) * (x - 1) + y * y > 1:
            return False
    return True


def far2(X, Y, X2, Y2, Ns):
    best = 0
    for (a, b) in ((X, Y), (X + 1, Y), (X, Y + 1), (X + 1, Y + 1)):
        for (c, d) in ((X2, Y2), (X2 + 1, Y2), (X2, Y2 + 1), (X2 + 1, Y2 + 1)):
            best = max(best, Fraction(a - c, Ns) ** 2 + Fraction(b - d, Ns) ** 2)
    return best


ncmp = 0
for _ in range(3000):
    N = rng.choice([8, 16, 40, 100, 400])
    s = rng.choice([1, 2, 3, 4])
    Ns = N * s
    I, J, K, L = rng.randrange(N), rng.randrange(-N, N), rng.randrange(N), rng.randrange(-N, N)
    mv = sum(1 << (a * s + b) for a in range(s) for b in range(s) if C.lens_sub(I * s + a, J * s + b, Ns))
    mz = sum(1 << (a * s + b) for a in range(s) for b in range(s) if C.lens_sub(K * s + a, L * s + b, Ns))
    M = C.pair_count(I, J, K, L, s, Ns, mv, mz)
    Mx = 0
    for a in range(s):
        for b in range(s):
            X, Y = I * s + a, J * s + b
            if not in_lens_exact(X, Y, Ns):
                continue
            for c in range(s):
                for d in range(s):
                    X2, Y2 = K * s + c, L * s + d
                    if in_lens_exact(X2, Y2, Ns) and far2(X, Y, X2, Y2, Ns) <= 1:
                        Mx += 1
    ncmp += 1
    if M != Mx:
        fails += 1
        print("FAIL M_F", N, s, I, J, K, L, M, Mx)
print(f"(1) volume counts: {ncmp} fine cells, failures {fails}")

for (n, q, s) in ((4, 1, 1), (5, 1, 2), (6, 2, 1), (7, 1, 1), (8, 1, 2), (9, 1, 1)):
    ids, lst = C.square_table(n, q * s, n * q * s)
    cells = set()
    for t1 in range(lst.shape[0]):
        for t2 in range(lst.shape[0]):
            i, j, k, l = int(lst[t1, 0]), int(lst[t1, 1]), int(lst[t2, 0]), int(lst[t2, 1])
            di, dj = max(0, abs(i - k) - 1), max(0, abs(j - l) - 1)
            if di * di + dj * dj < n * n:
                cells.add((i, j, k, l))
    seen = set()
    norb = 0
    for cell in sorted(cells):
        if cell in seen:
            continue
        orb = set()
        stack = [cell]
        while stack:
            x = stack.pop()
            if x in orb:
                continue
            orb.add(x)
            i, j, k, l = x
            stack += [(k, l, i, j), (i, -1 - j, k, -1 - l), (n - 1 - i, j, n - 1 - k, l)]
        if not orb <= cells:
            fails += 1
            print("FAIL orbit leaves the cell set", n, cell)
        seen |= orb
        norb += 1
        reps = [x for x in orb if C.orbit(n, *x)[0]]
        if len(reps) != 1 or C.orbit(n, *reps[0])[1] != len(orb) or reps[0] != min(orb):
            fails += 1
            print("FAIL orbit", n, sorted(orb), reps)
    print(f"(2) n={n} q={q} s={s}: {len(cells)} cells, {norb} orbits, failures so far {fails}")

for (kappa, c, n, q, s, eg) in ((0.5, 0.0, 8, 2, 2, None), (0.54, -0.08, 8, 2, 2, (0.12, 2.0, 1.03)),
                                (0.54, -0.08, 12, 1, 2, (0.08, 2.5, 1.015)), (0.5, 0.0, 16, 1, 2, None),
                                (0.52, -0.03, 10, 2, 1, (0.12, 2.0, 1.03))):
    edges = None if eg is None else R.edges_geom(*eg)
    rmode = 0 if edges is None else 1
    r = R.compute(kappa, c, n, q, s, edges)
    omkl, omkh = R.exact_minus(1.0, kappa)
    tkl, tkh = R.exact_minus(2.0 * kappa, 1.0)
    splus, sminus, w01l, w01h, tt0, ed = R.level_arrays(kappa, c, edges, rmode)
    N, Ns = n * q, n * q * s
    ids, lst = C.square_table(n, q * s, Ns)
    ust = np.zeros(6, dtype=np.int64)
    geom, Uown, Rown = C.prep_squares(n, lst, rmode, ust)
    rect, lam, mask = C.fine_table(N, s, Ns)
    out = np.zeros(3)
    C.run_all_cells(n, q, s, kappa, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, tt0, rmode, ed, ids, lst, geom,
                    Uown, Rown, rect, lam, mask, out)
    sym = r["total"]
    full = Fraction(float(out[0]))
    rel = float((sym - full) / full) if full else 0.0
    # both sums round every addition down: each of the int(out[1]) additions of the full sum and each addition of the
    # symmetric sum loses at most one unit in the last place of its running total (2^-52 relative)
    tol = 4.0 * (int(out[1]) + r["coarse_cells"]) * 2.0 ** -52
    ok = abs(rel) <= tol and int(out[2]) == r["volume_count"]
    if not ok:
        fails += 1
    print(f"(3) kappa={kappa} c={c} n={n} q={q} s={s}: symmetric sum {float(sym)!r}, full sum {float(full)!r}, "
          f"relative {rel:.2e} (limit {tol:.1e}); volume counts {r['volume_count']} and {int(out[2])}; cells {int(out[1])}; "
          f"{'ok' if ok else 'FAIL'}")
print(f"failures {fails} [{time.time() - t0:.0f} s]")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
