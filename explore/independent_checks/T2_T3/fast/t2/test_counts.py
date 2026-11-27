"""
Counts of squares, level cells and cells of t2_core.py compared with the production enumeration and logs.

  - squares: t2_core.squares (exact integer test) against prod_cells.squares (the loop conditions of the production
    routines, through the extracted archive prod_t3/) for kxy = 2 .. 9, as sets of corners; the paper states
    321,296 squares for h = 2^-10 (Section 8.7, "Grids");
  - level edges: t2_core.zeta_edges(0.000625, 0.575) against the production grid builder uniform_grid (called
    through prod_cells) bit for bit; cluster_log.txt line 8 states zeta_cells=920, first edge 0.0, last edge 0.575000;
    the paper states that 919 cells are used;
  - cells: 321,296 x 919 = 295,271,024.

usage: python3 test_counts.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                     # noqa: E402
import t2_core as C                    # noqa: E402
import prod_cells as P                 # noqa: E402

ok = True
for kxy in range(2, 10):
    mine = C.squares(kxy)
    h = 0.5 / (1 << kxy)
    prod = P.squares(kxy)
    ps = set((int(round(x0 / h)), int(round(e0 / h))) for (ix, ie, x0, x1, e0, e1) in prod)
    ms = set((int(a), int(b)) for a, b in mine)
    eq = ps == ms
    ok = ok and eq
    print(f"kxy={kxy} h=2^-{kxy + 1}: squares mine {len(ms)}, production enumeration {len(ps)}, equal sets {eq}")
paper = 321296
n9 = len(C.squares(9))
print(f"h=2^-10: {n9} squares (paper {paper}): {'equal' if n9 == paper else 'DIFFERENT'}")
ok = ok and n9 == paper
ze = C.zeta_edges(0.000625, 0.575)
zp = P.uniform_grid(0.000625, 0.575)
same = len(ze) == len(zp) and all(float(a).hex() == float(b).hex() for a, b in zip(ze, zp))
print(f"zeta edges: {len(ze) - 1} cells, first edge {float(ze[0])!r}, last edge {float(ze[-1])!r} "
      f"(log: zeta_cells=920, last edge 0.575000); production grid builder gives the same doubles: {same}")
ok = ok and same and len(ze) - 1 == 920 and f"{ze[-1]:.6f}" == "0.575000"
used = sum(1 for i in range(len(ze) - 1) if ze[i] > 0.0)
print(f"level cells used (c < 0): {used} (paper 919); cells {n9 * used} (expected 295271024)")
ok = ok and used == 919 and n9 * used == 295271024
print("COUNTS EQUAL" if ok else "COUNTS DIFFERENT")
if not ok:
    raise SystemExit(1)
