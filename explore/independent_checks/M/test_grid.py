"""
Grid enumeration of the independent program against production.

  1. The list of squares: mind_core.disk_cells_list(k) (exact integer arithmetic, written from item "w(A)" of
     Proposition prop:Mcells: weight h^2 for a square inside the unit disk, otherwise (h/8)^2 times the number of its
     64 small squares inside the disk; squares of the upper half plane; order y outer, x inner) against
     cert/verified_deg.disk_cells(k) (interface only) for k = 2..8: the same number of squares, the same centres in
     the same order (exact double equality) and the same weights (exact double equality).
  2. The level edges and the production ranges: mind_core.level_edges(0.005, 0.3) equals the edges that
     cert/run_deg.py builds (i * 0.005, i = 0..60, i1 = 60), and the 16 ranges of bhh_deg_c08.nomad cover
     0..6527 without gaps or overlaps.
  3. The size bins: tbar_b >= -c/(kappa D_b) and D_b <= -c/(2 kappa b tstep) in exact rational arithmetic, D_b
     decreasing, and the last bin has tbar > 2.05 (no cell is usable for tbar >= 2, because r_3 >= 2 eta + 1/kappa -
     1 + tbar and rbar_3 <= 1 + 1/kappa - 2 eta, since beta_3 <= rho_3 = 1).
  4. Event counts: for small grids the numbers of cell events of the independent program equal production's
     (M_lower through its interface): (0.54, -0.08) with h = 2^-3 and steps 0.005/0.005, h = 2^-4 with steps
     0.02/0.02 on first squares 0..39, and (0.5, 0) with h = 2^-4, step 0.01.
  5. The weights that the sums use (review MW-fast finding 1): for k = 2..6 the array WGT of mind_core.build_rows
     equals, exactly, production's weights and the weights of the definition computed here by corner tests in
     integer arithmetic (h^2 if the four corners of the square lie in the closed unit disk, else (h/8)^2 times the
     number of the 64 small squares whose four corners lie in it); the rows 2i and 2i+1 of build_rows carry the
     centre of square i and its mirror image, and delta equals the smallest double >= h sqrt(2)/2.
Prints ALL PASS and exits with code 0, or FAIL (n) and exits with code 1.
"""
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.environ.get("BHH_CERT_DIR") or os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
sys.path.insert(0, HERE)
sys.path.insert(1, CERT)
import numba                     # noqa: E402
import mind_core as C            # noqa: E402
import verified_deg as P         # noqa: E402  (production, interface only)

CUTS = [0, 230, 529, 877, 1166, 1499, 1750, 2031, 2316, 2629, 2948, 3297, 3690, 4065, 4561, 5223, 6528]
bad = 0
t0 = time.time()
for k in range(2, 9):
    cx, cy, cn = C.disk_cells_list(k)
    px, py, pw = P.disk_cells(k)[:3]
    h2 = 2.0 ** (-2 * k)
    w = cn.astype(float) * h2 / 64.0
    same = (len(cx) == len(px) and np.array_equal(cx, px) and np.array_equal(cy, py) and np.array_equal(w, pw))
    full = int(np.sum(cn == 64))
    print(f"k={k}: independent {len(cx)} squares ({full} inside the disk), production {len(px)}: "
          f"{'centres, order and weights equal' if same else 'DIFFERENT'}")
    bad += not same
eta, deta = C.level_edges(0.005, 0.3)
prod_edges = np.array([i * 0.005 for i in range(0, 61)])
ok = np.array_equal(eta, prod_edges) and all(Fraction(float(deta[l])) == Fraction(float(eta[l])) - Fraction(float(eta[l - 1]))
                                               for l in range(1, 61))
print(f"level edges: {len(eta) - 1} cells, last edge {eta[-1]!r}, equal to run_deg.py's edges and exact widths: {ok}")
bad += not ok
cover = all(CUTS[i] < CUTS[i + 1] for i in range(16)) and CUTS[0] == 0 and CUTS[-1] == 6528
print(f"production ranges: 16 ranges, contiguous cover of 0..6527: {cover}")
bad += not cover
BT, BD, NB, kind = C.size_bins(0.54, -0.08, 0.005)
K, Cc, T = Fraction(0.54), Fraction(-0.08), Fraction(0.005)
okb = True
prev = None
for b in range(1, NB + 1):
    Db = C.floor_double(-Cc / (2 * K * b * T))
    okb &= Fraction(Db) <= -Cc / (2 * K * b * T) and Fraction(float(BT[b])) >= -Cc / (K * Fraction(Db))
    okb &= Fraction(float(BD[b, 0])) >= Fraction(Db) ** 2 >= Fraction(float(BD[b, 1]))
    if prev is not None:
        okb &= Db < prev and Fraction(float(BD[b, 2])) >= Fraction(prev) ** 2 >= Fraction(float(BD[b, 3]))
    prev = Db
okb &= float(BT[NB]) > 2.05 and float(BT[NB - 1]) <= 2.05
print(f"size bins: {NB} bins, tbar_1 = {BT[1]!r}, tbar_last = {BT[NB]!r}, D_1 = {np.sqrt(BD[1, 1])!r}: "
      f"bounds hold in exact arithmetic: {okb}")
bad += not okb
numba.set_parallel_chunksize(1)
for (kappa, c, k, zs, ts, ia0, ia1) in ((0.54, -0.08, 3, 0.005, 0.005, 0, -1), (0.54, -0.08, 4, 0.02, 0.02, 0, 40),
                                        (0.5, 0.0, 4, 0.01, 0.0, 0, -1)):
    G = C.Grid(kappa, c, k, zs, 0.3, ts)
    a1 = G.n if ia1 < 0 else ia1
    items, OUT, OCNT = G.run(ia0, a1)
    st = np.zeros(4)
    P.M_lower(kappa, c, k, G.ETA, ts, ia0, ia1, st)
    e_m, e_p = int(OCNT[:, 0].sum()), int(st[0])
    print(f"events kappa={kappa} c={c} h=2^-{k} steps {zs}/{ts} first squares {ia0}..{a1 - 1}: independent {e_m}, "
          f"production {e_p}: {'equal' if e_m == e_p else 'DIFFERENT'}; positive {int(OCNT[:, 1].sum())} / "
          f"{int(st[1])}")
    bad += e_m != e_p


def corner_weights(k):
    """weights of the definition for the squares of the upper half plane, in the order j outer, i inner"""
    N = 1 << k
    M = 8 * N
    out = []
    for j in range(0, N):
        for i in range(-N, N):
            if all(u * u + v * v <= N * N for u in (i, i + 1) for v in (j, j + 1)):
                cnt = 64
            else:
                cnt = sum(1 for u in range(8 * i, 8 * i + 8) for v in range(8 * j, 8 * j + 8)
                          if all(x * x + y * y <= M * M for x in (u, u + 1) for y in (v, v + 1)))
            if cnt:
                out.append(((2 * i + 1) / (2.0 * N), (2 * j + 1) / (2.0 * N), Fraction(cnt, 64 * N * N)))
    return out


for k in range(2, 7):
    SQ, WGT, CN, dl = C.build_rows(k, 0.54)
    pw = P.disk_cells(k)[2]
    ref = corner_weights(k)
    okw = okc = len(ref) == len(WGT) == len(pw)
    if okw:
        okw = all(Fraction(float(WGT[i])) == ref[i][2] == Fraction(float(pw[i])) for i in range(len(ref)))
        okc = all(SQ[2 * i, 0] == ref[i][0] and SQ[2 * i, 1] == ref[i][1] and SQ[2 * i + 1, 0] == ref[i][0]
                  and SQ[2 * i + 1, 1] == -ref[i][1] for i in range(len(ref)))
    h = Fraction(1, 2 ** k)
    okd = Fraction(dl) ** 2 >= h * h / 2 > Fraction(float(np.nextafter(dl, -np.inf))) ** 2
    print(f"k={k}: build_rows weights of {len(WGT)} squares equal to the definition and to production: {okw}; "
          f"rows 2i, 2i+1 hold the centre and its mirror image: {okc}; delta {dl!r} smallest double >= h sqrt(2)/2: "
          f"{okd}")
    bad += (not okw) + (not okc) + (not okd)
print(f"{time.time() - t0:.0f} s")
print("ALL PASS" if bad == 0 else f"FAIL ({bad})")
sys.exit(0 if bad == 0 else 1)
