"""
Comparison of the independent program with the production routines of cert/verified_g4j.py, which are called
through their interfaces only (prod_iface.py).  Every value comparison is two-sided with the limit 2e-7 of the job
acceptance (accept_w.py): a value of this program more than 2e-7 relative above production may be an invalid bound,
and one more than 2e-7 relative below production shows that the two programs do not compute the same bound.

 (a) whole sums and counters: for every grid of the given JSON-lines files written by prod_batch.py (production
     V4_core through its interface), run_w.compute on the same grid; the counters coarse_cells, positive, fine_cells,
     the volume count and the six union counters must be equal, and |W_indep - W_prod| <= 2e-7 W_prod must hold in
     exact arithmetic; the relative difference (W_indep - W_prod) / W_prod is printed.
 (b) single fine cells: for all fine cells of small grids, single_fine of wind_core against production single_cell:
     equal volume counts, equal radii R_v, R_z, the same cells with a positive value, and for those cells the cell
     values and the area bounds within 2e-7 relative of production in both directions.
 (c) random fine cells of the production grids (n, q, s) = (100, 4, 2) and (200, 2, 2) with the size grid 0.08, 2.5,
     1.015 and of (100, 4, 2) with 0.12, 2.0, 1.03: the same comparison as (b) for NC cells each (default 3000).
usage: python3 -I -B test_compare_prod.py [--cells NC] [--seed S] [--parts abc] <prod jsonl> [<prod jsonl> ...]
       --parts: the parts to run (default abc; for example --parts a for the whole sums only)
"""
import json
import os
import sys
import time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import numba
import wind_core as C
import run_w as R
from prod_iface import prod_cell, prod_edges

numba.set_parallel_chunksize(1)
LIMIT = Fraction(2, 10 ** 7)
LIMIT_F = 2e-7                 # the same limit for the cell comparisons in doubles (their rounding is below 1e-15)
args = sys.argv[1:]
NC = 3000
SEED = 1
PARTS = "abc"
if "--cells" in args:
    k = args.index("--cells")
    NC = int(args[k + 1])
    del args[k:k + 2]
if "--seed" in args:
    k = args.index("--seed")
    SEED = int(args[k + 1])
    del args[k:k + 2]
if "--parts" in args:
    k = args.index("--parts")
    PARTS = args[k + 1]
    del args[k:k + 2]


def outside(xs):
    """number of relative differences outside [-2e-7, 2e-7]"""
    return sum(1 for x in xs if not abs(x) <= LIMIT_F)


fails = 0
t0 = time.time()
rels = []
print(f"parts {PARTS}; limit 2e-7 relative on both sides")
if "a" in PARTS:
    print("(a) whole sums")
for path in (args if "a" in PARTS else []):
    for line in open(path):
        rec = json.loads(line)
        f = rec["spec"].split(",")
        edges = R.edges_geom(float(f[5]), float(f[6]), float(f[7])) if len(f) > 5 else None
        if edges is not None:
            pe = prod_edges(float(f[5]), float(f[6]), float(f[7]))
            if [float(x) for x in pe] != [float(x) for x in edges]:
                fails += 1
                print("FAIL size edges differ from production r_grid_geom", rec["spec"])
        r = R.compute(rec["kappa"], rec["c"], rec["n"], rec["q"], rec["s"], edges)
        mine = [r["coarse_cells"], r["positive"], r["fine_cells"], r["volume_count"]] + r["union_cases"]
        pinfo = rec["info"]
        pv = float.fromhex(rec["value_hex"])
        same = mine == pinfo
        if pv > 0:
            rel = (r["W"] - Fraction(pv)) / Fraction(pv)
            relf = float(rel)
            rels.append(relf)
            okv = abs(rel) <= LIMIT
        else:
            relf = float("nan")
            okv = r["W"] == 0 and r["positive"] == 0
        if not (same and okv):
            fails += 1
        print(f"  {rec['spec']}: counters {'equal' if same else 'DIFFERENT mine ' + str(mine) + ' prod ' + str(pinfo)}; "
              f"W_indep {r['W_double']!r} W_prod {pv!r} relative {relf:.3e}{'' if same and okv else ' FAIL'}", flush=True)
if rels:
    print(f"  grids with a positive value: {len(rels)}, relative difference from {min(rels):.3e} to {max(rels):.3e}")

if "b" in PARTS:
    print("(b) single fine cells")
for (kappa, c, n, q, s, eg) in (((0.5, 0.0, 8, 1, 4, None), (0.54, -0.08, 8, 2, 2, (0.12, 2.0, 1.03)),
                                 (0.54, -0.08, 10, 1, 2, (0.08, 2.5, 1.015))) if "b" in PARTS else ()):
    edges = None if eg is None else R.edges_geom(*eg)
    pe = None if eg is None else prod_edges(*eg)
    rmode = 0 if edges is None else 1
    omkl, omkh = R.exact_minus(1.0, kappa)
    tkl, tkh = R.exact_minus(2.0 * kappa, 1.0)
    splus, sminus, w01l, w01h, tt0, ed = R.level_arrays(kappa, c, edges, rmode)
    ids, lst = C.square_table(n, q * s, n * q * s)
    info = np.zeros(8)
    ncell = 0
    nval = 0
    nMF = 0
    nR = 0
    vrel = []
    urel = []
    for t in range(lst.shape[0]):
        i, j = int(lst[t, 0]), int(lst[t, 1])
        if not (2 * i <= n - 1 and j <= -1):
            continue
        for k in range(i, n - i):
            for l in range(-n, n):
                if ids[k, l + n] < 0:
                    continue
                di, dj = max(0, abs(i - k) - 1), max(0, abs(j - l) - 1)
                if di * di + dj * dj >= n * n or not C.orbit(n, i, j, k, l)[0]:
                    continue
                for a in range(q):
                    for b in range(q):
                        for a2 in range(q):
                            for b2 in range(q):
                                v, MF = C.single_fine(n, q, s, i, j, k, l, a, b, a2, b2, kappa, omkl, omkh, tkl, tkh,
                                                      splus, sminus, w01l, w01h, tt0, rmode, ed, info)
                                pv, pN, pd = prod_cell(kappa, c, n, q, s, i, j, k, l, a, b, a2, b2, pe)
                                ncell += 1
                                if MF != pN:
                                    nMF += 1
                                if v > 0 or pv > 0:
                                    nval += 1
                                    if (v > 0) != (pv > 0):
                                        fails += 1
                                        print("  FAIL one value positive, the other not", (i, j, k, l, a, b, a2, b2), v, pv)
                                        continue
                                    vrel.append((v - pv) / pv)
                                    urel.append((info[1] - pd[3]) / pd[3])
                                    if info[2] != pd[4] or info[3] != pd[5]:
                                        nR += 1
    nv, nu = outside(vrel), outside(urel)
    if nMF or nR or nv or nu:
        fails += 1
    print(f"  kappa={kappa} c={c} n={n} q={q} s={s}: {ncell} fine cells, volume counts different {nMF}, cells with a "
          f"value {nval}, radii different {nR}; cell value (mine - prod)/prod from {min(vrel):.3e} to {max(vrel):.3e}; "
          f"area bound (mine - prod)/prod from {min(urel):.3e} to {max(urel):.3e}; outside +-2e-7: {nv} cell values, "
          f"{nu} area bounds{' FAIL' if nMF or nR or nv or nu else ''}", flush=True)
if "c" in PARTS:
    print("(c) random fine cells of the production grids")
import random
rng = random.Random(SEED)
for (n, q, s, eg) in (((100, 4, 2, (0.08, 2.5, 1.015)), (200, 2, 2, (0.08, 2.5, 1.015)),
                       (100, 4, 2, (0.12, 2.0, 1.03))) if "c" in PARTS else ()):
    kappa, c = 0.54, -0.08
    edges = R.edges_geom(*eg)
    pe = prod_edges(*eg)
    omkl, omkh = R.exact_minus(1.0, kappa)
    tkl, tkh = R.exact_minus(2.0 * kappa, 1.0)
    splus, sminus, w01l, w01h, tt0, ed = R.level_arrays(kappa, c, edges, 1)
    ids, lst = C.square_table(n, q * s, n * q * s)
    rows = [t for t in range(lst.shape[0]) if 2 * lst[t, 0] <= n - 1 and lst[t, 1] <= -1]
    info = np.zeros(8)
    got = 0
    nMF = nR = npos = 0
    vrel = []
    urel = []
    while got < NC:
        t = rng.choice(rows)
        i, j = int(lst[t, 0]), int(lst[t, 1])
        k = rng.randrange(i, n - i)
        l = rng.randrange(-n, n)
        if ids[k, l + n] < 0:
            continue
        di, dj = max(0, abs(i - k) - 1), max(0, abs(j - l) - 1)
        if di * di + dj * dj >= n * n or not C.orbit(n, i, j, k, l)[0]:
            continue
        a, b, a2, b2 = rng.randrange(q), rng.randrange(q), rng.randrange(q), rng.randrange(q)
        v, MF = C.single_fine(n, q, s, i, j, k, l, a, b, a2, b2, kappa, omkl, omkh, tkl, tkh, splus, sminus, w01l,
                              w01h, tt0, 1, ed, info)
        if MF == 0:
            continue
        got += 1
        pv, pN, pd = prod_cell(kappa, c, n, q, s, i, j, k, l, a, b, a2, b2, pe)
        if MF != pN:
            nMF += 1
        if v > 0 or pv > 0:
            if (v > 0) != (pv > 0):
                fails += 1
                print("  FAIL one value positive, the other not", (n, q, s, i, j, k, l, a, b, a2, b2), v, pv)
                continue
            npos += 1
            vrel.append((v - pv) / pv)
            urel.append((info[1] - pd[3]) / pd[3])
            if info[2] != pd[4] or info[3] != pd[5]:
                nR += 1
    nv, nu = outside(vrel), outside(urel)
    if nMF or nR or nv or nu:
        fails += 1
    print(f"  n={n} q={q} s={s} edges {eg}: {got} fine cells with M_F > 0, volume counts different {nMF}, radii "
          f"different {nR}, {npos} with a value; cell value (mine - prod)/prod from {min(vrel):.3e} to "
          f"{max(vrel):.3e} (median {sorted(vrel)[len(vrel) // 2]:.3e}); area bound from {min(urel):.3e} to "
          f"{max(urel):.3e}; outside +-2e-7: {nv} cell values, {nu} area bounds"
          f"{' FAIL' if nMF or nR or nv or nu else ''}", flush=True)
print(f"failures {fails} [{time.time() - t0:.0f} s]")
print("PASS" if fails == 0 else "FAIL")
sys.exit(1 if fails else 0)
