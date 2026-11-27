"""
Float quadrature of the exact formula for E[M] (draft_section_degree.tex, Proposition "exact formula").

Form A (c = 0 only, five variables zeta, xi1, xi2; the size D is integrated in closed form):
    E[M] = (pi kappa / 2) int_0^zmax dzeta int int_{B x B} W(zeta, xi1, xi2) dxi1 dxi2,   zmax = min(1/2, (3 kappa - 1)/(2 kappa)).
Form B (c <= 0, six variables D, x, xi1, xi2):
    E[M] = E[ (1/2) int_0^xmax P(2M > x | Q, B(o,D) empty) dx ],   D with density pi^3 D^5 exp(-pi D^2),
    xi1, xi2 uniform in the unit disk, xmax = min(kappa D + c/2, (3 kappa - 1) D + c).
The integrals are quasi-Monte Carlo sums over scrambled Sobol points; the error estimate is the standard error
over independent scramblings.

Usage: python3 quad_M.py kappa c form log2n nscr seed      (form = A or B)
"""
import sys
import time
import math
import numpy as np
from scipy.stats import qmc
from scipy.special import gammaincinv
import numba
import deg_float as F


def main():
    kappa = float(sys.argv[1]); c = float(sys.argv[2]); form = sys.argv[3]
    log2n = int(sys.argv[4]); nscr = int(sys.argv[5]); seed = int(sys.argv[6])
    n = 1 << log2n
    vals = []
    share = []
    t0 = time.time()
    for s in range(nscr):
        if form == 'A':
            if c != 0.0:
                raise SystemExit('Form A requires c = 0')
            zmax = min(0.5, (3.0 * kappa - 1.0) / (2.0 * kappa))
            u = qmc.Sobol(5, scramble=True, seed=seed + s).random(n)
            x1, y1 = F.disk_points(u[:, 0], u[:, 1])
            x2, y2 = F.disk_points(u[:, 2], u[:, 3])
            xi = np.stack([x1, y1, x2, y2], axis=1)
            res = np.zeros(n)
            F.form_a_batch(kappa, xi, u[:, 4] * zmax, res)
            vals.append(0.5 * math.pi * kappa * zmax * math.pi ** 2 * res.mean())
        else:
            u = qmc.Sobol(6, scramble=True, seed=seed + s).random(n)
            x1, y1 = F.disk_points(u[:, 0], u[:, 1])
            x2, y2 = F.disk_points(u[:, 2], u[:, 3])
            xi = np.stack([x1, y1, x2, y2], axis=1)
            D = np.sqrt(gammaincinv(3.0, np.clip(u[:, 4], 1e-300, 1.0 - 1e-16)) / math.pi)
            res = np.zeros(n)
            F.form_b_batch(kappa, c, xi, D, u[:, 5], res)
            vals.append(res.mean())
        share.append(float(np.mean(res != 0.0)))
        print('  scrambling %d: %.8f  (%.0f s)' % (s, vals[-1], time.time() - t0), flush=True)
    v = np.array(vals)
    print('Form %s, kappa %g, c %g, %d scramblings of 2^%d Sobol points, seed %d, threads %d'
          % (form, kappa, c, nscr, log2n, seed, numba.get_num_threads()))
    print('E[M] = %.7f +- %.7f   (share of points with a nonzero integrand %.4f)'
          % (v.mean(), v.std(ddof=1) / math.sqrt(nscr) if nscr > 1 else float('nan'), np.mean(share)))


if __name__ == '__main__':
    main()
