"""
Per-cell comparison of t2_core.psi2_cell (doubles) with the interval values of cell_iv.py on random cells of the final
grid (h = 2^-10, level cells [i 0.000625, (i+1) 0.000625], i = 1 .. 919, d = 0.02, n_rho = 192).

For every cell: the double value v of t2_core.py, the interval [lo, hi] of iv_two_sided.py (the expressions of
Proposition prop:cells2 at the data of cell_iv.py, enclosed from both sides at 113 bits).  Required: v <= hi.
Reported: the relative distance (lo - v) / lo.  For the first n_check cells cell_iv.psi2_cell itself is also called,
and its value must equal lo up to 1e-25 relative.  Cells are drawn uniformly from all squares and level cells;
cells with v = 0 are counted, and for them hi must also be 0 or v <= hi holds trivially.

usage: python3 test_cell_iv.py <n_positive_cells> <seed> <out.jsonl> [n_check]
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                     # noqa: E402
from mpmath import mp, mpf             # noqa: E402
import t2_core as C                    # noqa: E402
import cell_iv as CI                   # noqa: E402
import iv_two_sided as V               # noqa: E402

npos, seed, outname = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
ncheck = int(sys.argv[4]) if len(sys.argv) > 4 else 40
rng = np.random.default_rng(seed)
h = 2.0 ** -10
corners = C.squares(9)
ze = C.zeta_edges(0.000625, 0.575)
KAPPA, CC, D, NR = 0.54, -0.08, 0.02, 192
cnt = np.zeros(C.NCNT, dtype=np.int64)
fo = open(outname, "w")
done = zeros = viol = mism = 0
rel = []
t0 = time.time()
seen = set()
while done < npos:
    q = int(rng.integers(len(corners)))
    iz = int(rng.integers(1, len(ze) - 1))
    if (q, iz) in seen:
        continue
    seen.add((q, iz))
    ix, ie = (int(x) for x in corners[q])
    sq = C.square_row(ix, ie, h)
    z0, z1 = float(ze[iz]), float(ze[iz + 1])
    v = C.psi2_cell(KAPPA, CC, sq, z0, z1, D, NR, cnt)
    cell = CI.Cell(0.5 * (ix * h + (ix + 1) * h), 0.5 * (ie * h + (ie + 1) * h), h)
    t1 = time.time()
    lo, hi = V.psi2_cell_2s(cell, z0, z1, mpf(D), NR)
    t_iv = time.time() - t1
    rec = {"ix": ix, "ie": ie, "iz": iz, "z0": z0, "z1": z1, "mine": float(v).hex(),
           "iv_lo": mp.nstr(lo, 30), "iv_hi": mp.nstr(hi, 30), "seconds": round(t_iv, 2)}
    if done < ncheck and v > 0:
        ref = CI.psi2_cell(cell, z0, z1)
        rec["cell_iv"] = mp.nstr(ref, 30)
        if not (abs(ref - lo) <= mpf(10) ** -25 * max(abs(lo), mpf(10) ** -300)):
            mism += 1
    if mpf(v) > hi:
        viol += 1
        rec["violation"] = True
    if v > 0:
        r = float((lo - mpf(v)) / lo) if lo > 0 else None
        rec["rel_below_lo"] = r
        rel.append(r)
        done += 1
        if done % 25 == 0:
            print(f"{done} positive cells, {zeros} cells with value 0, violations {viol}, "
                  f"cell_iv mismatches {mism}, {time.time() - t0:.0f} s", flush=True)
    else:
        zeros += 1
        rec["zero"] = True
    fo.write(json.dumps(rec) + "\n")
    fo.flush()
rel = sorted(x for x in rel if x is not None)
print(f"cells with a positive double value: {done}; cells with value 0: {zeros} (of which hi > 0: see file)")
print(f"double value above the upper end of the interval value: {viol}")
print(f"interval lower end different from cell_iv.psi2_cell (first {ncheck} positive cells): {mism}")
print(f"relative distance (lo - v)/lo: min {rel[0]:.3e}, median {rel[len(rel) // 2]:.3e}, max {rel[-1]:.3e}; "
      f"cells with v > lo: {sum(1 for x in rel if x < 0)}")
print(f"total {time.time() - t0:.0f} s")
print("CELL_IV TEST PASS" if viol == 0 and mism == 0 else "CELL_IV TEST FAIL")
