"""
Lower bound for the sharper triangle term (closed triples); appends the result to results/verified_log.txt
   python3 run_T.py <kappa> <c> <kxy> <zeta_first> <zeta_growth> <zeta_max> <dleg> <nstrip>
"""
import sys, time
from verified import T_lower, zeta_grid
kappa = float(sys.argv[1]); c = float(sys.argv[2]); kxy = int(sys.argv[3])
zf = float(sys.argv[4]); zg = float(sys.argv[5]); zm = float(sys.argv[6]); dleg = float(sys.argv[7]); nstrip = int(sys.argv[8])
assert zm <= 6.1, "the padded union-area routine assumes radii of at most 8, which needs zeta <= 6.1"
ze = zeta_grid(zf, zg, zm)
t0 = time.time()
v = T_lower(kappa, c, kxy, ze, dleg, nstrip)
line = f"T_lower kappa={kappa!r} c={c!r} h=2^-{kxy+1} zeta_cells={len(ze)-1} (first {zf}, growth {zg}, max {zm}) dleg={dleg} strips={nstrip} value={v!r} seconds={time.time()-t0:.0f}"
print(line, flush=True)
with open("results/verified_log.txt", "a") as f:
    f.write(line + "\n")
