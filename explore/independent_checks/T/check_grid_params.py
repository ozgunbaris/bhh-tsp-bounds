"""Square counts of the grids of Section 8.7 and the zeta edges compared with the production grid builder
(cert/verified.py, function zeta_grid, called only for its output)."""
import sys, os
import numpy as np
import tind_cells as TC
for k in (7, 8, 9, 10):
    h = 2.0 ** -k
    print(f"h=2^-{k}: squares inside D {len(TC.squares_inside(h))}, squares meeting D {len(TC.squares_meeting(h))}")
ze = TC.zeta_edges(0.00075, 1.001, 5.5)
isplit = int(np.searchsorted(ze, 1.0))
print(f"final grid: {len(ze) - 1} cells, last edge {ze[-1]!r}, split edge index {isplit}, zeta {ze[isplit]!r}, "
      f"cells below {isplit}, above {len(ze) - 1 - isplit}")
sys.path.insert(0, os.path.abspath("../../../cert"))
from verified import zeta_grid
for args in ((0.00075, 1.001, 5.5), (0.02, 1.03, 5.5), (0.05, 1.05, 3.0), (0.003, 1.004, 6.0), (0.0015, 1.002, 5.5)):
    a = TC.zeta_edges(*args)
    b = zeta_grid(*args)
    print(args, "edges", len(a), "identical to production grid:", len(a) == len(b) and bool(np.all(a == b)))
