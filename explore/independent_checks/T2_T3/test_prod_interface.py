"""
Check of the call interface used in prod_cells.py: on small grids the sum 4 pi kappa sum h^2 (z1 - z0) v of the single
cell values (plain double sum) must agree with the production top-level routines T2p_lower_u2, T3j_lower_u and
T3j_low_lower_u (directed-rounding sum) up to rounding, and the square counts must match the paper (321,296 squares
for h = 2^-10 and 80,142 for h = 2^-9).
"""
import math, time
import numpy as np
import prod_cells as P

for kxy, want in ((9, 321296), (8, 80142)):
    print("h = 2^-%d: %d squares (paper: %d)" % (kxy + 1, len(P.squares(kxy)), want), flush=True)
for grid, kxy, edges in (("T2", 3, np.array([i * 0.05 for i in range(0, 12)])),
                         ("T3", 3, np.array([i * 0.05 for i in range(0, 11)]))):
    ev = P.CellEval(grid)
    ev.p = dict(ev.p); ev.p["kxy"] = kxy; ev.p["zeta_edges"] = edges
    ev.h = 0.5 / (1 << kxy); ev.delta = P.up(ev.h * P.SQRT2_HALF_HI)
    parts = [None] if grid == "T2" else ["high", "low"]
    for part in parts:
        s = 0.0
        for (ix, ie, x0, x1, e0, e1) in P.squares(kxy):
            ev.set_square(x0, x1, e0, e1)
            for iz in range(len(edges) - 1):
                s += ev.h * ev.h * (edges[iz + 1] - edges[iz]) * ev.value(iz, part)
        mine = 4 * math.pi * P.KAPPA * s
        p = ev.p
        if grid == "T2":
            ref = P.T2p_lower_u2(P.KAPPA, P.C, 2.0, kxy, edges, p["dstep"], p["nstrip"], p["nring"], p["umode"])
        elif part == "high":
            ref = P.T3j_lower_u(P.KAPPA, P.C, kxy, edges, p["dstep"], p["dbin"], p["nstrip"], p["nring"], p["umode"])
        else:
            ref = P.T3j_low_lower_u(P.KAPPA, P.C, kxy, edges, p["dstep"], p["dbin"], p["nstrip"], p["nring"], p["umode"])
        print(f"{grid} {part or ''} kxy={kxy}: cell sum {mine!r}  production routine {ref!r}  rel diff {(mine - ref) / ref:.2e}",
              flush=True)
