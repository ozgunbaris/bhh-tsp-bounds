"""
Sample-point audit of the production cells of T2 or T3.

For random cells (square Z of the production enumeration, zeta cell [z0, z1] with z0 > 0) the script computes the
production cell value (prod_cells.py, archived production code) and the exact integrand of exact_mp.py (mpmath,
30 digits) at random points of Z x [z0, z1] and, for the first cells, at the 8 corners moved inward by 1e-9 of the
cell size.  A production value is a lower bound of the exact integrand at every point of its cell, so a value above
the exact integrand at a sampled point (beyond the quadrature error estimate) is an error.

    python3 audit.py T2|T3 <ncells> <seed> <npts> <ncorner_cells> <outfile.jsonl> [<start> [<stop>]]

With <start>, the cells with index below start are skipped (their random points are still drawn, so that the
random sequence and therefore the cells and points of the remaining cells are those of the run without start).
With <stop>, the run ends before the cell with index stop.

Each output line (JSON) holds the cell indices and edges, the production values as Python repr and hex strings, and
for every point (xi, eta, zeta) the exact values (20 significant digits), their quadrature error estimates and the
values per open vertex.  summarize.py reads the file.
"""
import sys, json, time, math
import numpy as np
from mpmath import mp, mpf
import exact_mp as E
from prod_cells import CellEval, squares, GRIDS

grid, ncells, seed, npts, ncorner, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), \
    int(sys.argv[5]), sys.argv[6]
start = int(sys.argv[7]) if len(sys.argv) > 7 else 0
stop = int(sys.argv[8]) if len(sys.argv) > 8 else ncells
assert grid in ("T2", "T3")
mp.dps = 30
E.RTOL = mpf(10) ** -10
NGL = 10
rng = np.random.default_rng(seed)
sq = squares(GRIDS[grid]["kxy"])
ze = GRIDS[grid]["zeta_edges"]
nz = len(ze) - 1
print(f"{grid}: {len(sq)} squares, {nz} zeta cells ({nz - 1} used), {len(sq) * (nz - 1)} used cells", flush=True)
picked = set()
cells = []
while len(cells) < ncells:
    isq = int(rng.integers(len(sq)))
    iz = int(rng.integers(1, nz))
    if (isq, iz) in picked:
        continue
    picked.add((isq, iz))
    cells.append((isq, iz))
ev = CellEval(grid)
t0 = time.time()
fo = open(out, "w")
for n, (isq, iz) in enumerate(cells):
    if n >= stop:
        break
    ix, ie, x0, x1, e0, e1 = sq[isq]
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    if n >= start:
        ev.set_square(x0, x1, e0, e1)
        if grid == "T2":
            prod = {"T2": float(ev.value(iz))}
        else:
            prod = {"hi": float(ev.value(iz, "high")), "lo": float(ev.value(iz, "low"))}
    pts = []
    for _ in range(npts):
        pts.append((x0 + (x1 - x0) * rng.random(), e0 + (e1 - e0) * rng.random(), z0 + (z1 - z0) * rng.random(), "r"))
    if n < start:
        continue
    if n < ncorner:
        eps = 1e-9
        for a in (x0 + eps * (x1 - x0), x1 - eps * (x1 - x0)):
            for b in (e0 + eps * (e1 - e0), e1 - eps * (e1 - e0)):
                for zz in (z0 + eps * (z1 - z0), z1 - eps * (z1 - z0)):
                    pts.append((a, b, zz, "c"))
    rec = {"isq": isq, "ix": ix, "ie": ie, "iz": iz, "x0": x0, "x1": x1, "e0": e0, "e1": e1, "z0": z0, "z1": z1,
           "prod": {k: [repr(v), float.hex(v)] for k, v in prod.items()}, "pts": []}
    for (xi, eta, zeta, kind) in pts:
        pr = {"xi": xi, "eta": eta, "zeta": zeta, "kind": kind}
        fams = (("T2", E.F2),) if grid == "T2" else (("hi", E.F3hi), ("lo", E.F3lo))
        for name, fn in fams:
            v, er, per_k = fn(xi, eta, zeta, n=NGL)
            pr[name] = [mp.nstr(v, 20), mp.nstr(er, 3), [mp.nstr(q, 12) for q in per_k]]
        rec["pts"].append(pr)
    fo.write(json.dumps(rec) + "\n")
    if (n + 1) % 200 == 0 or n + 1 == min(len(cells), stop):
        fo.flush()
        el = time.time() - t0
        print(f"{n + 1} cells, {el:.0f} s, {el / (n + 1 - start):.3f} s per cell", flush=True)
fo.close()
print("done", flush=True)
