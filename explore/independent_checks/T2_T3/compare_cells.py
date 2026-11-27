"""
Independent rigorous recomputation of whole cells (cell_iv.py, mpmath interval arithmetic) for random cells of the
final grid of T2 or T3, compared with the production cell values (prod_cells.py) and with the exact integrand
(exact_mp.py) at one random point and the 8 corners of each cell.

    python3 compare_cells.py T2|T3 <ncells> <seed> <outfile.jsonl>

Cells are drawn uniformly among the cells whose production value is positive (cells with value 0 are skipped and
counted).  Output: one JSON line per cell with the production value(s), the interval value(s) and the smallest exact
value over the points.
"""
import sys, json, time
import numpy as np
from mpmath import mp, mpf
import exact_mp as E
import cell_iv as CI
from prod_cells import CellEval, squares, GRIDS

grid, ncells, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rng = np.random.default_rng(seed)
sq = squares(GRIDS[grid]["kxy"])
ze = GRIDS[grid]["zeta_edges"]
nz = len(ze) - 1
h = 0.5 / (1 << GRIDS[grid]["kxy"])
ev = CellEval(grid)
fo = open(out, "w")
done = skipped = 0
t0 = time.time()
seen = set()
while done < ncells:
    isq = int(rng.integers(len(sq))); iz = int(rng.integers(1, nz))
    if (isq, iz) in seen:
        continue
    seen.add((isq, iz))
    ix, ie, x0, x1, e0, e1 = sq[isq]
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    ev.set_square(x0, x1, e0, e1)
    if grid == "T2":
        prod = {"T2": float(ev.value(iz))}
    else:
        prod = {"hi": float(ev.value(iz, "high")), "lo": float(ev.value(iz, "low"))}
    if max(prod.values()) <= 0:
        skipped += 1
        continue
    t1 = time.time()
    cell = CI.Cell(0.5 * (x0 + x1), 0.5 * (e0 + e1), h)
    nfb = CI.STATS["union_fallback"]; nA = CI.STATS["choiceA"]
    if grid == "T2":
        mine = {"T2": CI.psi2_cell(cell, z0, z1)}
    else:
        mine = {"hi": CI.psi3_cell(cell, z0, z1, "high"), "lo": CI.psi3_cell(cell, z0, z1, "low")}
    t_iv = time.time() - t1
    pts = [(x0 + (x1 - x0) * rng.random(), e0 + (e1 - e0) * rng.random(), z0 + (z1 - z0) * rng.random())]
    eps = 1e-9
    for a in (x0 + eps * (x1 - x0), x1 - eps * (x1 - x0)):
        for b in (e0 + eps * (e1 - e0), e1 - eps * (e1 - e0)):
            for zz in (z0 + eps * (z1 - z0), z1 - eps * (z1 - z0)):
                pts.append((a, b, zz))
    mp.dps = 30
    E.RTOL = mpf(10) ** -10
    Fmin = {}
    for fam, fn in ((("T2", E.F2),) if grid == "T2" else (("hi", E.F3hi), ("lo", E.F3lo))):
        vals = [fn(*p, n=10) for p in pts]
        j = min(range(len(vals)), key=lambda q: vals[q][0])
        Fmin[fam] = [mp.nstr(vals[j][0], 20), mp.nstr(vals[j][1], 3)]
    rec = {"isq": isq, "ix": ix, "ie": ie, "iz": iz, "z0": z0, "z1": z1,
           "prod": {k: float.hex(v) for k, v in prod.items()},
           "iv": {k: mp.nstr(v, 25) for k, v in mine.items()},
           "Fmin": Fmin, "seconds_iv": round(t_iv, 2),
           "union_fallbacks": CI.STATS["union_fallback"] - nfb, "choiceA": CI.STATS["choiceA"] - nA}
    fo.write(json.dumps(rec) + "\n"); fo.flush()
    done += 1
    rat = {k: float(mine[k] / mpf(prod[k])) if prod[k] > 0 else None for k in prod}
    print(f"{done} cell iz={iz} ix={ix} ie={ie}: iv/production {rat}  iv {t_iv:.1f} s  total {time.time() - t0:.0f} s",
          flush=True)
print(f"done: {done} cells, {skipped} cells with production value 0 skipped", flush=True)
