"""
Runs one piece of the verified computation for the extended bound and appends the result to results/verified_log.txt

  python3 run_ext.py J   <kappa> <c> <kexp>
  python3 run_ext.py T3  <kappa> <c> <kxy> <zeta_first> <zeta_growth> <zeta_max> <dleg> <nstrip>
  python3 run_ext.py T2p <kappa> <c> <kxy> <zeta_step> <zeta_max> <dstep> <nstrip> <nring>
"""
import sys, time
from verified import J_upper, zeta_grid
from verified_ext import T3_lower, T2p_lower, uniform_grid

what = sys.argv[1]; kappa = float(sys.argv[2]); c = float(sys.argv[3])
assert 0.0 < kappa < 1.0 and c <= 0.0
t0 = time.time()
if what == "J":
    kexp = int(sys.argv[4])
    assert kexp >= 1
    assert kappa <= 0.61, "the bound for the part rho > 6 is proved for kappa <= 0.61"
    v = J_upper(kappa, c, 3, kexp)
    line = f"J_upper k=3 kappa={kappa!r} c={c!r} grid={3*(1<<kexp)}x{1<<(kexp+1)} value={v!r} seconds={time.time()-t0:.0f}"
elif what == "T3":
    kxy = int(sys.argv[4]); zf = float(sys.argv[5]); zg = float(sys.argv[6]); zm = float(sys.argv[7]); dleg = float(sys.argv[8]); nstrip = int(sys.argv[9])
    assert kxy >= 2 and zf > 0.0 and zg >= 1.0 and dleg > 0.0 and nstrip >= 1
    ze = zeta_grid(zf, zg, zm)
    # the padded union-area routine assumes radii of at most 8; the largest radius is below zeta + 1/kappa + 0.1
    assert ze[-1] + 1.0 / kappa + 0.1 <= 8.0, "zeta range too large for the padded union-area routine"
    v = T3_lower(kappa, c, kxy, ze, dleg, nstrip)
    line = (f"T3_lower kappa={kappa!r} c={c!r} h=2^-{kxy+1} zeta_cells={len(ze)-1} (first {zf}, growth {zg}, last edge {ze[-1]:.6f}) "
            f"dleg={dleg} strips={nstrip} value={v!r} seconds={time.time()-t0:.0f}")
else:
    kxy = int(sys.argv[4]); zs = float(sys.argv[5]); zm = float(sys.argv[6]); dstep = float(sys.argv[7]); nstrip = int(sys.argv[8]); nring = int(sys.argv[9])
    assert kxy >= 2 and zs > 0.0 and dstep > 0.0 and nstrip >= 1 and nring >= 1
    ze = uniform_grid(zs, zm)
    # largest radius: 4 zeta + 1/kappa + 0.1
    assert 4.0 * ze[-1] + 1.0 / kappa + 0.1 <= 8.0, "zeta range too large for the padded union-area routine"
    v = T2p_lower(kappa, c, kxy, ze, dstep, nstrip, nring)
    line = (f"T2p_lower kappa={kappa!r} c={c!r} h=2^-{kxy+1} zeta_cells={len(ze)-1} (step {zs}, last edge {ze[-1]:.6f}) "
            f"dstep={dstep} strips={nstrip} rings={nring} value={v!r} seconds={time.time()-t0:.0f}")
print(line, flush=True)
with open("results/verified_log.txt", "a") as f:
    f.write(line + "\n")
