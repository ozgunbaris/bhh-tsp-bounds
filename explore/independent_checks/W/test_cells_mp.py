"""
Tests of the cell bound of wind_core.py against the mpmath reference wref_mp.py (written from the statements):

 (1) bound: for random fine cells with M_F > 0 of random grids and every size interval (or every 7th), the double
     bound Dlow**_{F,t} of wind_core is at most the reference bound of Lemma cellD minus the joint-lemma term,
     evaluated with exact grid points at 50 digits (selections enumerated literally), and close to it;
 (2) validity: at random shapes (v, z) of the fine cell inside D_4 and at sizes r of the interval (both ends and
     one random size), the exact Delta**(-c/r; v, z) of the definitions is at least the reference bound, and it is
     nonnegative (Lemma "Local maximum").
usage: python3 -I -B test_cells_mp.py <ncells> <seed> <points per cell>
"""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import mpmath as mp
import wind_core as C
import run_w as R
import wref_mp as W

ncells, seed, npts = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
GRIDS = [(8, 1, 4), (10, 2, 2), (12, 3, 1), (20, 1, 4), (20, 2, 2), (40, 2, 2), (100, 4, 2), (200, 2, 2), (100, 1, 4),
         (16, 4, 1)]
PARS = [(0.5, 0.0, None), (0.54, -0.08, (0.08, 2.5, 1.015)), (0.54, -0.08, (0.12, 2.0, 1.03)),
        (0.52, -0.03, (0.12, 2.0, 1.03))]
t_start = time.time()
fails = 0
n_terms = 0
n_pos = 0
max_gap_rel = 0.0
max_gap_abs = 0.0
n_points = 0
n_point_cmp = 0
min_slack = mp.inf
lo = np.empty(5)
hi = np.empty(5)
aux = np.empty(14)
done = 0
tries = 0
while done < ncells:
    tries += 1
    n, q, s = rng.choice(GRIDS)
    kappa, c, eg = rng.choice(PARS)
    edges = None if eg is None else R.edges_geom(*eg)
    rmode = 0 if edges is None else 1
    N = n * q
    Ns = N * s
    ids, lst = C.square_table(n, q * s, Ns)
    t1 = rng.randrange(lst.shape[0])
    t2 = rng.randrange(lst.shape[0])
    i, j = int(lst[t1, 0]), int(lst[t1, 1])
    k, l = int(lst[t2, 0]), int(lst[t2, 1])
    I, J = q * i + rng.randrange(q), q * j + rng.randrange(q)
    K, L = q * k + rng.randrange(q), q * l + rng.randrange(q)
    mv = sum(1 << (a * s + b) for a in range(s) for b in range(s) if C.lens_sub(I * s + a, J * s + b, Ns))
    mz = sum(1 << (a * s + b) for a in range(s) for b in range(s) if C.lens_sub(K * s + a, L * s + b, Ns))
    MF = C.pair_count(I, J, K, L, s, Ns, mv, mz)
    if MF == 0:
        continue
    done += 1
    omkl, omkh = R.exact_minus(1.0, kappa)
    tkl, tkh = R.exact_minus(2.0 * kappa, 1.0)
    splus, sminus, w01l, w01h, t0, ed = R.level_arrays(kappa, c, edges, rmode)
    C.fine_intervals(N, I, J, K, L, lo, hi)
    out = np.zeros(len(splus))
    C.fine_terms(lo, hi, kappa, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, out, aux)
    iv = W.cell_intervals(N, I, J, K, L)
    # the double intervals must contain the exact ones
    for e in range(5):
        if not (lo[e] <= iv[e][0] and iv[e][1] <= hi[e]):
            fails += 1
            print("FAIL interval", e, (n, q, s, I, J, K, L), lo[e], hi[e], iv[e])
    step = 1 if (done % 5 == 0 or rmode == 0) else 7
    ts = list(range(0, len(splus), step))
    if rmode == 1:
        ts += [len(splus) - 1]
    refs = {}
    for t in sorted(set(ts)):
        if rmode == 0 or c == 0.0:
            sp = sm = mp.mpf(0)
        else:
            sp = mp.mpf(-c) / mp.mpf(float(ed[t]))
            sm = mp.mpf(-c) / mp.mpf(float(ed[t + 1]))
        ref, det = W.cell_bound(kappa, iv, sp, sm)
        refs[t] = ref
        n_terms += 1
        mine = out[t]
        if mine > 0:
            n_pos += 1
        if mp.mpf(mine) > ref:
            fails += 1
            print("FAIL bound above reference", (kappa, c, n, q, s, I, J, K, L, t), mine, mp.nstr(ref, 20))
        gap = ref - mp.mpf(mine)
        max_gap_abs = max(max_gap_abs, float(gap))
        if ref > 1e-6:
            max_gap_rel = max(max_gap_rel, float(gap / ref))
    # points of the cell inside D_4
    got = 0
    for _ in range(npts * 6):
        if got >= npts:
            break
        v = (mp.mpf(I + rng.random()) / N, mp.mpf(J + rng.random()) / N)
        z = (mp.mpf(K + rng.random()) / N, mp.mpf(L + rng.random()) / N)
        if not W.in_D4(v, z):
            continue
        got += 1
        n_points += 1
        for t, ref in refs.items():
            if rmode == 0:
                sizes = [None]
            else:
                r0, r1 = mp.mpf(float(ed[t])), mp.mpf(float(ed[t + 1]))
                sizes = [r0, r1, r0 + (r1 - r0) * mp.mpf(rng.random())]
            for r in sizes:
                lev = mp.mpf(0) if (r is None or c == 0.0) else mp.mpf(-c) / r
                pt = W.point_terms(kappa, lev, v, z)
                n_point_cmp += 1
                if pt["Dss"] < -mp.mpf(10) ** -40:
                    fails += 1
                    print("FAIL Delta** negative", pt["Dss"])
                slack = pt["Dss"] - ref
                if slack < min_slack:
                    min_slack = slack
                if slack < -mp.mpf(10) ** -40:
                    fails += 1
                    print("FAIL reference bound above Delta** at a point", (kappa, c, n, q, s, I, J, K, L, t),
                          mp.nstr(ref, 20), mp.nstr(pt["Dss"], 20))
print(f"cells {done} (tries {tries}), interval terms {n_terms} ({n_pos} positive), largest reference - double "
      f"{max_gap_abs:.3e} absolute, {max_gap_rel:.3e} relative (reference > 1e-6); points {n_points}, point "
      f"comparisons {n_point_cmp}, smallest Delta** - reference bound {mp.nstr(min_slack, 6)}; failures {fails} "
      f"[{time.time() - t_start:.0f} s]")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
