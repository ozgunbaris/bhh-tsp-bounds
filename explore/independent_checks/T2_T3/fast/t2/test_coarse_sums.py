"""
Whole sums of T2 on coarse grids: run_t2.run (t2_core.py) against the production top-level routine T2p_lower_u2
(called through prod_cells.py, extracted job archive prod_t3/, arguments of the logged run: ce = 2, nstrip = 1000,
umode 1) on the same grids, with the same d = 0.02 and n_rho = 192 as the final grid.

usage: python3 test_coarse_sums.py <kxy>:<zeta_step>:<zeta_max> [...]
Each grid has squares of side 2^-(kxy+1) and the level edges i * zeta_step up to the first edge >= zeta_max.
Prints both values, their difference and the run times on this machine.
"""
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numba                           # noqa: E402
import run_t2 as R                     # noqa: E402
import t2_core as C                    # noqa: E402
import prod_cells as P                 # noqa: E402

KAPPA, CC, D, NR = 0.54, -0.08, 0.02, 192
print(f"threads {numba.get_num_threads()}", flush=True)
for spec in sys.argv[1:]:
    kxy, zs, zm = spec.split(":")
    kxy, zs, zm = int(kxy), float(zs), float(zm)
    ze = C.zeta_edges(zs, zm)
    assert all(float(a) == float(b) for a, b in zip(ze, P.uniform_grid(zs, zm)))
    t0 = time.time()
    prod = P.T2p_lower_u2(KAPPA, CC, 2.0, kxy, ze, D, 1000, NR, 1)
    tp = time.time() - t0
    opts = {"levels": None, "chunk": 1000, "blocks": 256, "per_level": False, "label": f"coarse {spec}",
            "expect": None}
    tot, v, ls, cnt, tm = R.run(KAPPA, CC, kxy, zs, zm, D, NR, opts, out=lambda s: print("   " + s, flush=True))
    diff = tot - Fraction(prod)
    print(f"COARSE kxy={kxy} h=2^-{kxy + 1} squares={len(C.squares(kxy))} zeta_step={zs!r} zeta_cells={len(ze) - 1}: "
          f"t2_core {C.decimal_down(tot)} ({v.hex()}), production T2p_lower_u2 {prod!r} ({prod.hex()}), "
          f"t2_core - production = {float(diff):.4e} (relative {float(diff / Fraction(prod)):.3e}); "
          f"seconds: t2_core {tm:.1f}, production {tp:.1f}", flush=True)
