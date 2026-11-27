"""Total of the production routine T3_lower_u (umode 1, exact unions) on one grid, called only for its value.
With a split, the two parts are called as in cert/run_ext_u.py (edges up to the first edge >= zsplit with kxy_f,
the rest with kxy_c) and added with a downward step.
usage: python3 run_prod_grid.py <kappa> <c> <kxy> <zf> <zg> <zm> <d> <nstrip> [<kxy_coarse> <zsplit>]"""
import sys, time
import numpy as np
import prod_harness as PH
import tind_cells as TC
kappa, c, kxy = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
zf, zg, zm, d, ns = float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]), int(sys.argv[8])
ze = TC.zeta_edges(zf, zg, zm)
t0 = time.time()
if len(sys.argv) > 9:
    kc, zs = int(sys.argv[9]), float(sys.argv[10])
    isplit = int(np.searchsorted(ze, zs))
    a = PH.prod_total(kappa, c, kxy, ze[:isplit + 1].copy(), d, ns, 1)
    b = PH.prod_total(kappa, c, kc, ze[isplit:].copy(), d, ns, 1)
    v = float(np.nextafter(a + b, -np.inf))
    desc = f"h=2^-{kxy + 1} below edge {ze[isplit]!r} ({isplit} cells, part {a!r}), h=2^-{kc + 1} above ({len(ze) - 1 - isplit} cells, part {b!r})"
else:
    v = PH.prod_total(kappa, c, kxy, ze, d, ns, 1)
    desc = f"h=2^-{kxy + 1}"
print(f"PRODUCTION T3_lower_u umode=1 kappa={kappa!r} c={c!r} {desc} zeta=({zf},{zg},{zm}) cells {len(ze) - 1} "
      f"d={d} strips={ns}: {v!r} = {float(v).hex()}, seconds {time.time() - t0:.0f}", flush=True)
