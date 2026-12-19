"""What gbox, ha_minus and ha_plus of the archived vp_tables.py return on constructed boxes with
shi = nextafter(r3lo, -inf) (bit distance 1, the condition of Section 6.2a of the v3 note) and with shi two doubles below
r3lo (bit distance 2), for the arcs R2, G2, B2 at t = 0.01.  Also prints acos_lo(nan) and acos_hi(nan).
Usage: nice -n 15 python3 -I lin3_probe_gbox.py SRC, where SRC is a directory extracted and checked by lin3_box_enum.py.
Sure/possible half-widths: 10.0 = whole circle (FULL), -1.0 = empty (EMPTY).  Each enclosure is compared with the
range of gamma sampled on a grid of the box (plain float64)."""
import os, sys, math
src = sys.argv[1]
vp = os.path.join(src, 'gap2', 'verified_proto')
os.environ['NUMBA_CACHE_DIR'] = os.path.join(vp, 'numba_cache')
os.environ['NUMBA_NUM_THREADS'] = '1'
sys.dont_write_bytecode = True
sys.path.insert(0, vp)
import numpy as np
import vp_tables as VP
from verified import acos_lo, acos_hi
print('acos_lo(nan) =', acos_lo(np.nan), ' acos_hi(nan) =', acos_hi(np.nan))


def sampled_gamma(u, args, r3lo, r3hi, slo, shi, n=41):
    """range of gamma = (rho^2 + r^2 - R^2)/(2 rho r), rho = u + r3, r = r3 - s, R = R0 + R1 r3 + R2 s, over an
    n x n grid of the box plus the corner (r3lo, shi), coefficients at both ends of their intervals; points with
    r <= 0 in float are skipped.  Plain float64: a reference for the order of magnitude, not a proof."""
    R0l, R0h, R1l, R1h, R2l, R2h = args
    lo, hi = math.inf, -math.inf
    pts = [(r3lo + (r3hi - r3lo) * i / (n - 1), slo + (shi - slo) * j / (n - 1)) for i in range(n) for j in range(n)]
    pts.append((r3lo, shi))
    for r3, s in pts:
        rho = u + r3
        r = r3 - s
        if not (r > 0.0 and rho > 0.0):
            continue
        for R0 in (R0l, R0h):
            for R1 in (R1l, R1h):
                for R2 in (R2l, R2h):
                    R = R0 + R1 * r3 + R2 * s
                    g = (rho * rho + r * r - R * R) / (2.0 * rho * r)
                    lo = min(lo, g)
                    hi = max(hi, g)
    return lo, hi


t = 0.01
ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h = VP.level_consts(t)
for r3lo in (0.05, 0.3, 1.0):
    r3hi = r3lo + 0.005
    for gapd in (1, 2):
        shi = r3lo
        for _ in range(gapd):
            shi = np.nextafter(shi, -np.inf)
        slo = shi - 0.005
        valid = np.nextafter(r3lo - shi, -np.inf) > 0
        l3 = VP.lin3(0.0, 1.0, -1.0, r3lo, r3hi, slo, shi)
        for u in (0.0, 0.05, 0.5):
            ul = np.nextafter(u / VP.KAPPA, -np.inf); uh = np.nextafter(u / VP.KAPPA, np.inf)
            U0l = np.nextafter(np.nextafter(u + ctl, -np.inf) / VP.KAPPA, -np.inf)
            U0h = np.nextafter(np.nextafter(u + cth, np.inf) / VP.KAPPA, np.inf)
            out = []
            for name, args in (('R2', (ul, uh, 0.0, 0.0, ikl, ikh)), ('G2', (U0l, U0h, k1l, k1h, 0.0, 0.0)),
                               ('B2', (w0l, w0h, k1l, k1h, -ikh, -ikl))):
                gmn, gmx, Rm, f = VP.gbox(u, 1.0, 0.0, 0.0, 1.0, -1.0, *args, r3lo, r3hi, slo, shi)
                tmn, tmx = sampled_gamma(u, args, r3lo, r3hi, slo, shi)
                ok = gmn <= tmn and gmx >= tmx
                out.append('%s gmin %.3g gmax %.3g sure %s poss %s [sampled %.3g %.3g: %s]'
                           % (name, gmn, gmx, VP.ha_minus(gmx, Rm), VP.ha_plus(gmn), tmn, tmx,
                              'encloses' if ok else 'DOES NOT ENCLOSE'))
            print('r3lo %g dist %d valid %s lin3 r2 lo %r | u %g | %s' % (r3lo, gapd, valid, l3[0], u, '; '.join(out)))
