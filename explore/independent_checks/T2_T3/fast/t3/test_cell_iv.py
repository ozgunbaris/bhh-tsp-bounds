"""
Per-cell comparison of the independent fast T3 cell bounds (t3_cells.one_cell, doubles with nextafter) with the
interval recomputation ../../cell_iv.py (mpmath interval arithmetic at 113 bits, Proposition prop:cells3 with choice
(B)), and with the production cell values (../../prod_cells.py), on random cells of the final grid
(h = 2^-9, level cells [0.00125 i, 0.00125 (i+1)], i = 1..399, d = 0.04, d_theta = 0.005).

  python3 test_cell_iv.py <ncells> <seed> <out.jsonl> [<extra cells .jsonl of test_prod_cells.py> <nextra>]

cell_iv.psi3_cell returns the lower end of its interval sum, whose width is of the order 1e-30 relative.  Both programs
evaluate the same numbers of the proposition; the fast program rounds the bin edges, thresholds, strip ends, delta
and all areas to doubles, so its value should not exceed the interval value.  The extra cells are those with the
largest ratio independent/production in a run of test_prod_cells.py.
"""
import os
import sys
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))      # T2_T3: cell_iv.py, prod_cells.py
import numpy as np                     # noqa: E402
from mpmath import mpf, mp             # noqa: E402
import t3_cells as TC                  # noqa: E402
import cell_iv as CI                   # noqa: E402
from prod_cells import CellEval, squares, GRIDS   # noqa: E402

ncells, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
extra = []
if len(sys.argv) > 5:
    recs = [json.loads(l) for l in open(sys.argv[4])]

    def score(r):
        best = 0.0
        for part in ("high", "low"):
            pv, mv = float.fromhex(r[part][0]), float.fromhex(r[part][1])
            if pv > 0 and mv > 0:
                best = max(best, mv / pv - 1.0)
        return best
    recs.sort(key=score, reverse=True)
    extra = [(r["isq"], r["iz"]) for r in recs[:int(sys.argv[5])]]
rng = np.random.default_rng(seed)
p = GRIDS["T3"]
sq = squares(p["kxy"])
ze = p["zeta_edges"]
h = 0.5 / (1 << p["kxy"])
ev = CellEval("T3")
cells = list(extra)
seen = set(cells)
while len(cells) < len(extra) + ncells:
    c = (int(rng.integers(len(sq))), int(rng.integers(1, len(ze) - 1)))
    if c not in seen:
        seen.add(c)
        cells.append(c)
fo = open(out, "w")
t0 = time.time()
stats = {"high": [], "low": []}
above = {"high": [], "low": []}
for n, (isq, iz) in enumerate(cells):
    ix, ie, x0, x1, e0, e1 = sq[isq]
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    ev.set_square(x0, x1, e0, e1)
    cell = CI.Cell(0.5 * (x0 + x1), 0.5 * (e0 + e1), h)
    nfb, nA = CI.STATS["union_fallback"], CI.STATS["choiceA"]
    rec = {"isq": isq, "ix": ix, "ie": ie, "iz": iz, "extra": n < len(extra)}
    for part, code in (("high", 0), ("low", 1)):
        mv, cnt = TC.one_cell(code, ix, ie, h, z0, z1, 0.54, -0.08, 0.04, 0.005)
        pv = float(ev.value(iz, part))
        iv = CI.psi3_cell(cell, z0, z1, part)
        rec[part] = {"fast": float.hex(float(mv)), "prod": float.hex(pv), "iv": mp.nstr(iv, 30)}
        if iv > 0:
            d = (iv - mpf(float(mv))) / iv
            stats[part].append(float(d))
            if float(mv) > iv:
                above[part].append((isq, iz, float(d)))
        elif float(mv) > 0:
            above[part].append((isq, iz, float("-inf")))
    rec["union_fallbacks"] = CI.STATS["union_fallback"] - nfb
    rec["choiceA"] = CI.STATS["choiceA"] - nA
    fo.write(json.dumps(rec) + "\n")
    fo.flush()
    if (n + 1) % 25 == 0:
        print(f"{n + 1}/{len(cells)} cells, {time.time() - t0:.0f} s", flush=True)
fo.close()
print(f"{len(cells)} cells ({len(extra)} extra cells with the largest ratio to production, {ncells} random, seed {seed}); "
      f"{time.time() - t0:.0f} s; cell_iv union fallbacks {CI.STATS['union_fallback']}, choice (A) {CI.STATS['choiceA']}",
      flush=True)
for part in ("high", "low"):
    r = np.array(stats[part])
    q = np.percentile(r, [0, 1, 10, 50, 90, 99, 100]) if r.size else [float("nan")] * 7
    print(f"[{part}] cells with interval value > 0: {r.size}; (interval - fast)/interval: min {q[0]:.3e}, 1% {q[1]:.3e}, "
          f"10% {q[2]:.3e}, median {q[3]:.3e}, 90% {q[4]:.3e}, 99% {q[5]:.3e}, max {q[6]:.3e}; "
          f"fast value above the interval value: {len(above[part])} {above[part][:10]}", flush=True)
