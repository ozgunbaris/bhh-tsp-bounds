"""
Test (c): the cell routines of cert_copy/verified_ext_u3.py against the exact inner integrand.

For random cells of the shape domain D, random cells of zeta and random discretisation parameters, the value of
  psi3j_cell_u      (high part, d_3(q) >= n_q), for the union modes 0, 1 and 2, and of
  psi3j_low_cell_u  (low part, d_3(q) < n_q, quadrants only), for the union modes 0, 1 and 2,
must not exceed the exact inner integrand at any point (z, zeta) of the cell.  The exact integrand comes from
exact_j2.phi_point (float, exact areas, adaptive Simpson rule in delta), which shares no code with the cell
routines.  The strip sums of the reference are extrapolated from the strip widths 0.004 and 0.002 (the error of
the middle rule is of second order; ref_accuracy.log gives the measured accuracy).
  high part: cell value <= sum over k of (quadrants + strips of the part nu < delta < mu and of the atom)
  low part : cell value <= sum over k of the quadrants of the part delta < nu
Tolerance: relative 2e-4 and absolute 1e-13 (accuracy of the reference).

usage: python3 test_u3_cell.py <kappa> <c> [number of cells] [seed]
"""
import sys, os, math, random, time
_root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..")   # review copy: final cert files, exact_j2 from explore/j2_impl
sys.path[:0] = [os.path.abspath(os.path.join(_root, "cert")), os.path.abspath(os.path.join(_root, "explore", "j2_impl"))]
import numpy as np
from verified import up, SQRT2_HALF_HI
from verified_ext import cell_geometry
from verified_union import union_geometry
from verified_ext_u3 import psi3j_cell_u, psi3j_low_cell_u
from exact_j2 import phi_point

kappa = float(sys.argv[1]); c = float(sys.argv[2])
ncells = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 7
random.seed(seed)
REL = 2e-4; ABS = 1e-13

def random_cell(kxy):
    n_xy = 1 << kxy; h = 0.5 / n_xy
    while True:
        ix = random.randrange(0, n_xy); ie = random.randrange(0, int(0.8660254 / h) + 1)
        x0 = ix * h; x1 = x0 + h; e1 = (ie + 1) * h
        if x1 <= 0.5 and (1 - x0) ** 2 + e1 ** 2 <= 1.0:
            return 0.5 * (x0 + x1), (ie + 0.5) * h, h

def exact_point(zx, zy, zeta):
    """(high part, quadrants of the low part, low part with strips) summed over the three open vertices"""
    r4 = np.zeros(6); r2 = np.zeros(6)
    hi = 0.0; lowq = 0.0; lowall = 0.0
    for k in range(3):
        phi_point(zx, zy, zeta, kappa, c, k, 0.004, 1e-6, r4)
        if r4[1] != 0.0 or r4[3] != 0.0 or r4[5] != 0.0:
            phi_point(zx, zy, zeta, kappa, c, k, 0.002, 1e-6, r2)
            strips_hi = (4.0 * (r2[1] + r2[3]) - (r4[1] + r4[3])) / 3.0
            strips_lo = (4.0 * r2[5] - r4[5]) / 3.0
            hi += r2[0] + r2[2] + strips_hi
            lowq += r2[4]; lowall += r2[4] + strips_lo
        else:
            hi += r4[0] + r4[2]
            lowq += r4[4]; lowall += r4[4]
    return hi, lowq, lowall

Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); mm = np.zeros(3); mlo = np.zeros(3); oh = np.zeros(3); ol = np.zeros(3)
geo = np.zeros(16); stats = np.zeros(6); rad = np.zeros(3)
ratios = {0: [], 1: [], 2: []}; ratios_low = {0: [], 1: [], 2: []}
worst = {0: 0.0, 1: 0.0, 2: 0.0}; worst_low = {0: 0.0, 1: 0.0, 2: 0.0}
npts = 0; nzero = 0; nmode_order = 0
t0 = time.time()
for it in range(ncells):
    kxy = random.choice([5, 6, 7, 8])
    xc, yc, h = random_cell(kxy)
    delta = up(h * SQRT2_HALF_HI)
    cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, oh, ol)
    union_geometry(xc, yc, geo)
    z0 = random.choice([0.0, random.uniform(0.0, 0.05), random.uniform(0.0, 0.15), random.uniform(0.0, 0.35)])
    if c < 0.0 and z0 == 0.0:
        z0 = random.uniform(0.002, 0.2)
    z1 = z0 + random.choice([0.00125, 0.0025, 0.005, 0.01])
    dstep = random.choice([0.01, 0.02, 0.04]); dbin = random.choice([0.0025, 0.005, 0.01, 0.02, 0.04])
    nring = random.choice([12, 24, 48])
    v = {}
    for um in (0, 1, 2):
        v[um] = psi3j_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, 1000, nring, Llo, Lhi, mm, mlo, oh, ol, rad, um, geo, stats)
    lw = {}
    for um in (0, 1, 2):
        lw[um] = psi3j_low_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, dbin, 1000, nring, Llo, Lhi, mm, mlo, oh, ol, rad, um, geo, stats)
    if v[1] < v[0]:
        nmode_order += 1
    if max(v.values()) == 0.0 and max(lw.values()) == 0.0:
        nzero += 1
    for t in range(2):
        zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
        zeta = z0 + (z1 - z0) * random.random()
        if t == 1 and random.random() < 0.5:
            # a corner of the cell and the lower end of the zeta cell (smallest thresholds in zeta)
            zx = xc + 0.5 * h * random.choice([-1, 1]); zy = yc + 0.5 * h * random.choice([-1, 1]); zeta = z0
        if zeta <= 0.0:
            zeta = 1e-9
        hi, lowq, lowall = exact_point(zx, zy, zeta)
        npts += 1
        for um in (0, 1, 2):
            assert v[um] <= hi * (1 + REL) + ABS, ("high part", um, kappa, c, xc, yc, h, z0, z1, dstep, dbin, nring, zx, zy, zeta, v[um], hi)
            if hi > 1e-6:
                ratios[um].append(v[um] / hi); worst[um] = max(worst[um], v[um] / hi)
        for um in (0, 1, 2):
            assert lw[um] <= lowq * (1 + REL) + ABS, ("low part", um, kappa, c, xc, yc, h, z0, z1, dstep, dbin, nring, zx, zy, zeta, lw[um], lowq)
            if lowq > 1e-7:
                ratios_low[um].append(lw[um] / lowq); worst_low[um] = max(worst_low[um], lw[um] / lowq)
    if (it + 1) % 250 == 0:
        print(f"   {it+1} cells done [{time.time()-t0:.0f}s]", flush=True)
print(f"kappa={kappa} c={c} seed={seed}: {ncells} random cells, {npts} points; every cell value is at most the exact integrand "
      f"(relative tolerance {REL}, absolute {ABS})")
print(f"   cells with value 0 in all modes: {nzero};  cells where umode 1 is below umode 0: {nmode_order}")
for um in (0, 1, 2):
    a = np.array(ratios[um])
    print(f"   high part, umode {um}: ratio cell value / exact integrand where the integrand exceeds 1e-6: "
          f"mean {a.mean():.4f}, median {np.median(a):.4f}, max {a.max():.6f} ({len(a)} points)")
for um in (0, 1, 2):
    a = np.array(ratios_low[um])
    print(f"   low part,  umode {um}: ratio cell value / exact quadrant part where it exceeds 1e-7: "
          f"mean {a.mean():.4f}, median {np.median(a):.4f}, max {a.max():.6f} ({len(a)} points)")
print(f"   time {time.time()-t0:.0f}s")
print("all tests passed")
