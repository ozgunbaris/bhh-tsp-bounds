"""
Values of single production cells, from the source archive of the job bhh-t3-c08 (extracted by extract_archives.py
into prod_t3/, SHA-256 dab185a4..., byte-identical to cert/ and, for the T2 files, to the archive of bhh-c08-fine).

Only the call interface of the production routines is used, as the loops of T2p_lower_u2, T3j_lower_u and
T3j_low_lower_u call them:
    cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om_hi, om_lo);  union_geometry(xc, yc, geo)
    psi2_cell_u2(kappa, c, ce, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad,
                 umode, geo, stats)
    psi3j_cell_u / psi3j_low_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, nstrip, nring, Llo, Lhi, mm, mlo,
                 om_hi, om_lo, rad, umode, geo, stats)
with the arguments of the logged runs (cert/results/cluster_log.txt):
    T2: ce=2.0, kappa=0.54, c=-0.08, h=2^-10, zeta edges i*0.000625 (i=0..920), dstep=0.02, nstrip=1000, nring=192, umode=1
    T3: kappa=0.54, c=-0.08, h=2^-9, zeta edges i*0.00125 (i=0..400), dstep=0.04, dbin=0.005, nstrip=1000, nring=48, umode=2
A cell value is the per-cell sum over k before the weight h^2 (zeta_l - zeta_{l-1}) and the factor 4 pi kappa.
The Numba cache goes to numba_cache/ in this folder, so nothing is written to cert/.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))
os.environ.setdefault("NUMBA_NUM_THREADS", "2")
sys.path.insert(0, os.path.join(HERE, "prod_t3"))
import numpy as np
from verified import up, SQRT2_HALF_HI                     # noqa: E402  (production rounding helpers, used only
from verified_ext import cell_geometry, uniform_grid       #  to reproduce the production cell enumeration)
from verified_union import union_geometry
from verified_ext_u2 import psi2_cell_u2, T2p_lower_u2
from verified_ext_u3 import psi3j_cell_u, psi3j_low_cell_u, T3j_lower_u, T3j_low_lower_u

KAPPA = 0.54
C = -0.08
GRIDS = {
    "T2": dict(kxy=9, zeta_edges=uniform_grid(0.000625, 0.575), dstep=0.02, nstrip=1000, nring=192, umode=1),
    "T3": dict(kxy=8, zeta_edges=np.array([i * 0.00125 for i in range(0, 401)]), dstep=0.04, dbin=0.005,
               nstrip=1000, nring=48, umode=2),
}


def squares(kxy):
    """The squares of the production loops: list of (ix, ie, x0, x1, e0, e1) in the order of the loops."""
    n_xy = 1 << kxy
    h = 0.5 / n_xy
    n_eta = int(0.8660254037844387 / h) + 1
    out = []
    for ie in range(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            out.append((ix, ie, x0, x1, e0, e1))
    return out


class CellEval:
    def __init__(self, grid):
        self.grid = grid
        self.p = GRIDS[grid]
        self.h = 0.5 / (1 << self.p["kxy"])
        self.delta = up(self.h * SQRT2_HALF_HI)
        self.rad = np.zeros(3); self.geo = np.zeros(16); self.stats = np.zeros(6)
        self.mm = np.zeros(3); self.mlo = np.zeros(3); self.om_hi = np.zeros(3); self.om_lo = np.zeros(3)
        self.Llo = np.zeros((3, 3)); self.Lhi = np.zeros((3, 3))
        self._sq = None

    def set_square(self, x0, x1, e0, e1):
        xc = 0.5 * (x0 + x1)
        yc = 0.5 * (e0 + e1)
        self.xc, self.yc = xc, yc
        cell_geometry(xc, yc, self.delta, self.Llo, self.Lhi, self.mm, self.mlo, self.om_hi, self.om_lo)
        if self.p["umode"] >= 1:
            union_geometry(xc, yc, self.geo)
        self._sq = (x0, x1, e0, e1)

    def value(self, iz, part=None):
        """Cell value for the zeta cell iz of the current square; part 'high' or 'low' for T3."""
        p = self.p
        z0 = p["zeta_edges"][iz]
        z1 = p["zeta_edges"][iz + 1]
        if self.grid == "T2":
            return psi2_cell_u2(KAPPA, C, 2.0, self.xc, self.yc, self.delta, z0, z1, p["dstep"], p["nstrip"], p["nring"],
                                self.Llo, self.Lhi, self.mm, self.mlo, self.om_hi, self.om_lo, self.rad, p["umode"],
                                self.geo, self.stats)
        fn = psi3j_cell_u if part == "high" else psi3j_low_cell_u
        return fn(KAPPA, C, self.xc, self.yc, self.delta, z0, z1, p["dstep"], p["dbin"], p["nstrip"], p["nring"],
                  self.Llo, self.Lhi, self.mm, self.mlo, self.om_hi, self.om_lo, self.rad, p["umode"], self.geo,
                  self.stats)
