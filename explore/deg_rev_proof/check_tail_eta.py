# Part of the integral (Mformula) with eta >= 0.3 (c = 0, closed form in D), and the constant of Remark "Mrounding"(d).
import math, numpy as np
from numba import njit, prange
from scipy.stats import qmc
from quad_formula import inner, OFF, ML, GAM

@njit(parallel=True)
def part(pts, kap, e0, e1, OFF, ML, GAM):
    s = 0.0
    for q in prange(pts.shape[0]):
        eta = e0 + (e1 - e0) * pts[q, 0]
        r1 = np.sqrt(pts[q, 1]); a1 = 2 * np.pi * pts[q, 2]; r2 = np.sqrt(pts[q, 3]); a2 = 2 * np.pi * pts[q, 4]
        s += inner(eta, r1 * np.cos(a1), r1 * np.sin(a1), r2 * np.cos(a2), r2 * np.sin(a2), kap, 0.0, 1.0, True, OFF, ML, GAM)
    return s / pts.shape[0]

kap = 0.5
for e0, e1 in ((0.0, 0.3), (0.3, 0.5), (0.25, 0.5)):
    v = []
    for rep in range(4):
        pts = qmc.Sobol(5, scramble=True, seed=99 + rep).random_base2(20)
        v.append(np.pi * kap / 2 * (e1 - e0) * np.pi ** 2 * part(pts, kap, e0, e1, OFF, ML, GAM))
    print("eta in [%.2f, %.2f]: %.3e +- %.1e" % (e0, e1, np.mean(v), np.std(v, ddof=1) / 2))
print("Gamma(n+9/2) 3^(-n-9/2), n = 0..6:", ["%.4f" % (math.gamma(n + 4.5) * 3.0 ** (-n - 4.5)) for n in range(7)])
