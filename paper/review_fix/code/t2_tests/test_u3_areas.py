"""
Test (b): the free-area bounds of cert_copy/verified_ext_u3.py against exact areas on random cells.

For a random cell of the shape domain, a random open vertex k, random radii (xe, xf) at the closed vertices (at
least the upper bounds of the longer sides, as in the cell routine), a random ring (ra, rb] around v_k and a
random shift sigma >= 0, the script compares, at random points z of the cell,
   ring_free_lo                      with the exact area of the ring (ra + sigma, rb + sigma] outside the two disks,
   free_exact_LR (L and R)           with the exact areas of B(v_k, ra) and of the shifted ring outside the two disks,
   free_LR for umode 1 and umode 2   with the same exact areas,
   free_LR with rho_in = 0           with the exact area of B(v_k, rb) outside the two disks.
Exact areas: differences of union areas from exact_j2.union_n (float, Green's formula).
Every bound must be at most the exact value plus 1e-11.

usage: python3 test_u3_areas.py [number of cells]
"""
import sys, os, math, random
_root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..")   # review copy: final cert files, exact_j2 from explore/j2_impl
sys.path[:0] = [os.path.abspath(os.path.join(_root, "cert")), os.path.abspath(os.path.join(_root, "explore", "j2_impl"))]
import numpy as np
from verified import up, SQRT2_HALF_HI
from verified_ext import cell_geometry
from verified_union import union_geometry
from verified_ext_u3 import ring_free_lo, free_exact_LR, free_LR
from exact_j2 import union_n

ncells = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
random.seed(4711)
TOL = 1e-11

def random_cell(kxy):
    n_xy = 1 << kxy; h = 0.5 / n_xy
    while True:
        ix = random.randrange(0, n_xy); ie = random.randrange(0, int(0.8660254 / h) + 1)
        x0 = ix * h; x1 = x0 + h; e1 = (ie + 1) * h
        if x1 <= 0.5 and (1 - x0) ** 2 + e1 ** 2 <= 1.0:
            return 0.5 * (x0 + x1), (ie + 0.5) * h, h

X = np.zeros(3); Y = np.zeros(3); R = np.zeros(3); ex3 = np.zeros(3)
def exact_areas(zx, zy, k, e, f, xe, xf, rin, rout):
    """exact areas of B(v_k, rin) and of the ring (rin, rout] outside B(v_e, xe) u B(v_f, xf) for the triangle with third vertex (zx, zy)"""
    PX = (0.0, 1.0, zx); PY = (0.0, 0.0, zy)
    X[0] = PX[e]; Y[0] = PY[e]; R[0] = xe
    X[1] = PX[f]; Y[1] = PY[f]; R[1] = xf
    X[2] = PX[k]; Y[2] = PY[k]
    U2 = union_n(X, Y, R, 2, ex3)
    R[2] = rout; Uo = union_n(X, Y, R, 3, ex3)
    if rin > 0.0:
        R[2] = rin; Ui = union_n(X, Y, R, 3, ex3)
    else:
        Ui = U2
    return Ui - U2, Uo - Ui

Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); mm = np.zeros(3); mlo = np.zeros(3); oh = np.zeros(3); ol = np.zeros(3)
geo = np.zeros(16); rad = np.zeros(3); wk = np.zeros(2); res = np.zeros(2)
nfail_cert = 0; ncert = 0
ratio_ring = []; ratio_exL = []; ratio_exR = []; ratio_rL = []; ratio_rR = []; ratio_disk1 = []; ratio_disk2 = []
npts = 0
for it in range(ncells):
    kxy = random.choice([4, 5, 6, 7, 8])
    xc, yc, h = random_cell(kxy)
    delta = up(h * SQRT2_HALF_HI)
    cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, oh, ol)
    union_geometry(xc, yc, geo)
    k = random.randrange(3)
    f, e = ((1, 2), (0, 2), (1, 0))[k]
    xe = mm[e] + random.choice([0.0, random.uniform(0, 0.1), random.uniform(0, 0.5), random.uniform(0, 1.2)])
    xf = mm[f] + random.choice([0.0, random.uniform(0, 0.1), random.uniform(0, 0.5), random.uniform(0, 1.2)])
    # ring around v_k: mostly where the free area is positive (beyond the start radius of the free region)
    start = max(xe - Llo[k, e], xf - Llo[k, f], 0.0)
    top = mlo[k] * random.choice([1.0, random.uniform(0.3, 1.0)])
    if random.random() < 0.7 and start < top:
        rb = random.uniform(start, top) if random.random() < 0.8 else top
    else:
        rb = random.uniform(0.05, 1.0) * mlo[k]
    width = random.choice([0.0025, 0.005, 0.01, 0.02, 0.04, 0.1])
    ra = rb - width
    if ra <= 0.0:
        ra = 0.5 * rb
    sigma = random.choice([0.0, 0.0, random.uniform(0, 2 * delta), random.uniform(0, 0.1)])
    nsub = random.choice([1, 2, 4, 8]); nring = random.choice([12, 24, 48, 96])
    rf = ring_free_lo(Llo[k, e], Lhi[k, e], xe, Llo[k, f], Lhi[k, f], xf, oh[k], ra, rb, nsub)
    okx = free_exact_LR(k, e, f, xe, xf, ra, rb, delta, xc, yc, geo, rad, wk, res)
    exL = res[0]; exR = res[1]
    if okx:
        ncert += 1
    else:
        nfail_cert += 1
    free_LR(1, k, e, f, xe, xf, ra, rb, delta, xc, yc, geo, Llo, Lhi, oh, nring, rad, wk, res)
    r1L = res[0]; r1R = res[1]
    free_LR(2, k, e, f, xe, xf, ra, rb, delta, xc, yc, geo, Llo, Lhi, oh, nring, rad, wk, res)
    r2L = res[0]; r2R = res[1]
    free_LR(1, k, e, f, xe, xf, 0.0, rb, delta, xc, yc, geo, Llo, Lhi, oh, nring, rad, wk, res)
    d1 = res[1]; assert res[0] == 0.0
    free_LR(2, k, e, f, xe, xf, 0.0, rb, delta, xc, yc, geo, Llo, Lhi, oh, nring, rad, wk, res)
    d2 = res[1]; assert res[0] == 0.0
    for t in range(4):
        zx = xc + h * (random.random() - 0.5); zy = yc + h * (random.random() - 0.5)
        if t == 3:        # a corner of the cell
            zx = xc + 0.5 * h * random.choice([-1, 1]); zy = yc + 0.5 * h * random.choice([-1, 1])
        Lx, Rx = exact_areas(zx, zy, k, e, f, xe, xf, ra + sigma, rb + sigma)
        L0, _ = exact_areas(zx, zy, k, e, f, xe, xf, ra, rb)
        D0, _ = exact_areas(zx, zy, k, e, f, xe, xf, rb, rb + 1.0)          # disk of radius rb
        npts += 1
        assert rf <= Rx + TOL, ("ring_free_lo", xc, yc, h, k, xe, xf, ra, rb, sigma, rf, Rx)
        assert r1R <= Rx + TOL and r2R <= Rx + TOL, ("free_LR ring", xc, yc, h, k, xe, xf, ra, rb, sigma, r1R, r2R, Rx)
        assert r1L <= L0 + TOL and r2L <= L0 + TOL, ("free_LR disk", xc, yc, h, k, xe, xf, ra, rb, r1L, r2L, L0)
        assert d1 <= D0 + TOL and d2 <= D0 + TOL, ("free_LR bin 0", xc, yc, h, k, xe, xf, rb, d1, d2, D0)
        if okx:
            assert exL <= L0 + TOL and exR <= Rx + TOL, ("free_exact_LR", xc, yc, h, k, xe, xf, ra, rb, sigma, exL, L0, exR, Rx)
        if t == 0 and sigma == 0.0:
            if Rx > 1e-4:
                ratio_ring.append(rf / Rx); ratio_rR.append(r1R / Rx)
                if okx:
                    ratio_exR.append(exR / Rx)
            if L0 > 1e-3:
                ratio_rL.append(r1L / L0)
                if okx:
                    ratio_exL.append(exL / L0)
            if D0 > 1e-3:
                ratio_disk1.append(d1 / D0); ratio_disk2.append(d2 / D0)
print(f"{ncells} random cells, {npts} points: every bound is at most the exact area plus {TOL}")
print(f"   free_exact_LR certified in {ncert} cells, not certified in {nfail_cert} cells")
def st(a):
    a = np.array(a)
    return f"mean {a.mean():.4f}, min {a.min():.4f}, max {a.max():.6f} ({len(a)} cases)" if len(a) else "no cases"
print("   ratio bound / exact at the first point (shift 0):")
print(f"      ring_free_lo, ring area above 1e-4          : {st(ratio_ring)}")
print(f"      free_LR umode 1, ring (4 sub-rings)         : {st(ratio_rR)}")
print(f"      free_exact_LR, ring                         : {st(ratio_exR)}")
print(f"      free_LR umode 1, disk B(v_k, ra) above 1e-3 : {st(ratio_rL)}")
print(f"      free_exact_LR, disk B(v_k, ra)              : {st(ratio_exL)}")
print(f"      free_LR umode 1, disk B(v_k, rb) (bin 0)    : {st(ratio_disk1)}")
print(f"      free_LR umode 2, disk B(v_k, rb) (bin 0)    : {st(ratio_disk2)}")
print("all tests passed")
