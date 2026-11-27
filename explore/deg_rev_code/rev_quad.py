"""
Reviewer's Monte Carlo quadrature of the exact formula (Mformula) of the draft, in ordinary floating point, with
the reviewer's own areas (rev_geom.py, intersections of disks).  It checks the normalisation of the formula
against the simulation of the definition (rev_sim.py).

  Mbar = (pi kappa / 2) int_0^{1/2} deta int_B int_B dxi1 dxi2 int_0^inf 2 D^6 p dD.
Samples: eta uniform on [0, 1/2], xi1 and xi2 uniform on the unit disk.  For c = 0 the integral over D is the
closed form.  For c < 0 the size D has the density f(D) = 2 pi^(7/2) D^6 exp(-pi D^2) / Gamma(7/2), and the
sample value is 2 D^6 p / f(D).

Usage: python3 rev_quad.py kappa c nsamples seed
"""
import sys, math, time
import numpy as np
import rev_geom as R
F = R.FL
kappa = float(sys.argv[1]); c = float(sys.argv[2]); N = int(sys.argv[3]); seed = int(sys.argv[4])
rng = np.random.default_rng(seed)
G72 = math.gamma(3.5)
vals = np.zeros(N)
t0 = time.time()
nz = 0
for s in range(N):
    eta = 0.5 * rng.random()
    r1 = math.sqrt(rng.random()); t1 = 2 * math.pi * rng.random()
    r2 = math.sqrt(rng.random()); t2 = 2 * math.pi * rng.random()
    a1 = (r1 * math.cos(t1), r1 * math.sin(t1)); a2 = (r2 * math.cos(t2), r2 * math.sin(t2))
    if c == 0.0:
        v, P = R.psi(kappa, a1, a2, 0.0, eta, 0.0, 0, None, F)
    else:
        D = math.sqrt(rng.gamma(3.5) / math.pi)
        t = -c / (kappa * D)
        P = R.cell_params(kappa, a1, a2, 0.0, eta, t, F)
        if not P['usable']:
            v = 0.0
        else:
            def gfun(U, D=D):
                e = math.exp(-D * D * (U - math.pi))
                return [e * D ** (2 * n) for n in range(7)]
            pc = R.signed_sum(P['a'], P['r'], P['rbar'], P['k'], P['kbar'], gfun, F)     # p exp(pi D^2)
            v = max(pc, 0.0) * G72 / math.pi ** 3.5
    vals[s] = v
    nz += v > 0
vol = 0.5 * math.pi * math.pi
est = (math.pi * kappa / 2) * vol * vals.mean()
se = (math.pi * kappa / 2) * vol * vals.std(ddof=1) / math.sqrt(N)
print('kappa=%r c=%r: quadrature of the exact formula %.6f +- %.6f (%d samples, %.1f%% nonzero, %.0f s)' % (kappa, c, est, se, N, 100 * nz / N, time.time() - t0))
