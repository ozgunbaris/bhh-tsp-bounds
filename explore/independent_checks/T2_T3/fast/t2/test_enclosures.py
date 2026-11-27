"""
Enclosure tests of t2_core.py against mpmath (40 digits) and against exact areas (geom_mp.union_info, 30 digits).

Part A, elementary functions at double points:
  atan table (each entry the adjacent doubles of the 50-digit value), the rational lower bound of pi, atan01_hi/lo,
  acos_hi/lo (uniform arguments, arguments within 1e-12 of -1, 0, 1), psi_hi/psi_lo against the exact maximum and
  minimum of psi(s; l, b) over l in [llo, lhi] (endpoints and the critical point l = sqrt(s^2 - b^2)), omega_hi
  against the exact Omega, I7 lower and upper bounds (tind_core.I52_72) against mpmath.gammainc.
Part B, the data of Proposition prop:cells2 on random cells of the final grid (h = 2^-10, level cells of width
  0.000625, d = 0.02, n_rho = 192): for the quadrant and a random strip of a random open vertex k, the bounds
  free_area_lo (Lemma lem:free), ring_lo (Lemma lem:ring), ringin_lo (Lemma lem:ringin) must be at most the exact
  areas, and union_hi at least the exact union area, for the triangles (0,0), (1,0), z at random points z of the
  square and at its four corners (sides and the radius mu_k from z itself).

usage: python3 test_enclosures.py [n_points] [n_cells]
"""
import math
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
import numpy as np                        # noqa: E402
from mpmath import mp, mpf                # noqa: E402
import t2_core as C                       # noqa: E402
import geom_mp as G                       # noqa: E402

NPT = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
NCELL = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
mp.dps = 40
rng = np.random.default_rng(20261126)
fails = {}
widths = {}


def note(name, ok, width=None):
    if not ok:
        fails[name] = fails.get(name, 0) + 1
    if width is not None:
        widths[name] = max(widths.get(name, 0.0), width)


t00 = time.time()
# ------------------------------------------------------------------------------------------------ Part A
for j in range(129):
    v = mp.atan(mpf(j) / 128)
    lo, hi = float(C.ATAN_LO[j]), float(C.ATAN_HI[j])
    adj = (lo == hi and mpf(lo) == v) or (float(np.nextafter(lo, np.inf)) == hi)
    note("atan table", mpf(lo) <= v <= mpf(hi) and adj)
pi40 = mp.pi
note("pi lower bound", mpf(C.PI_LO_FRAC.numerator) / C.PI_LO_FRAC.denominator < pi40 and
     pi40 - mpf(C.PI_LO_FRAC.numerator) / C.PI_LO_FRAC.denominator < mpf(10) ** -39)
note("pi doubles", mpf(C.PI_LO) < pi40 < mpf(C.PI_HI))

qs = list(rng.uniform(0, 1, NPT)) + [j / 128 for j in range(129)] + [(j + 0.5) / 128 for j in range(128)] + \
     [1.0, 1.0 + 2.0 ** -45, 1e-300, 1e-17, 2.0 ** -9]
for q in qs:
    lo, hi = C.atan01_lo(q), C.atan01_hi(q)
    v = mp.atan(mpf(q))
    note("atan01", mpf(lo) <= v <= mpf(hi), float((mpf(hi) - mpf(lo)) / v) if v > 0 else 0.0)

cs = list(rng.uniform(-1, 1, NPT)) + list(1 - 10 ** rng.uniform(-16, -1, NPT // 10)) + \
     list(-1 + 10 ** rng.uniform(-16, -1, NPT // 10)) + list(10 ** rng.uniform(-300, -1, NPT // 10)) + \
     list(-10 ** rng.uniform(-300, -1, NPT // 10)) + [0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 1.5, -1.5]
for c in cs:
    lo, hi = C.acos_lo(c), C.acos_hi(c)
    v = mp.acos(max(mpf(-1), min(mpf(1), mpf(c))))
    note("acos", mpf(lo) <= v <= mpf(hi), float((mpf(hi) - mpf(lo)) / v) if v > 0 else 0.0)


def psi_exact(s, l, b):
    if s == 0:
        return mp.pi
    x = (s * s + l * l - b * b) / (2 * s * l)
    return mp.acos(max(mpf(-1), min(mpf(1), x)))


for i in range(NPT // 2):
    s = float(10 ** rng.uniform(-3, 0.6))
    l0 = float(rng.uniform(0.3, 1.05))
    wl = float(10 ** rng.uniform(-5, -0.5)) if i % 3 else 0.0
    l1 = l0 + wl
    b = float(rng.uniform(0.2, 3.6)) if i % 4 else s * float(rng.uniform(0.98, 1.02))
    S, L0, L1, Bm = mpf(s), mpf(l0), mpf(l1), mpf(b)
    cand = [L0, L1]
    if s >= b:
        lc = mp.sqrt(S * S - Bm * Bm)
        if L0 < lc < L1:
            cand.append(lc)
    vals = [psi_exact(S, l, Bm) for l in cand]
    ph = C.psi_hi(s, l0, l1, b)
    pl = C.psi_lo(s, l0, l1, b)
    note("psi_hi", mpf(ph) >= max(vals))
    note("psi_lo", mpf(pl) <= min(vals))
    if wl == 0.0 and vals[0] > 1e-3:
        widths["psi_hi - psi (point intervals)"] = max(widths.get("psi_hi - psi (point intervals)", 0.0),
                                                       float((mpf(ph) - vals[0]) / vals[0]))


def Omega_exact(p1, p2, w):
    a = 2 * p1 + 2 * p2 - max(mpf(0), p1 + p2 - w)
    return min(2 * mp.pi, max(a, 2 * p1, 2 * p2))


for i in range(NPT // 2):
    p1, p2, w = (float(x) for x in rng.uniform(0, math.pi, 3))
    note("omega_hi", mpf(C.omega_hi(p1, p2, w)) >= Omega_exact(mpf(p1), mpf(p2), mpf(w)))

for i in range(NPT // 4):
    U = float(10 ** rng.uniform(0.4, 1.9))
    r = float(10 ** rng.uniform(-1.0, 1.2)) if i % 5 else float(rng.uniform(0.12, 3.0))
    a, b2, c3, d4 = C.I52_72(U, U, r, r)
    x = mpf(U) * mpf(r) ** 2
    I7 = mpf(U) ** (-mpf(7) / 2) * mp.gammainc(mpf(7) / 2, x)
    note("I7", mpf(c3) <= I7 <= mpf(d4), float((mpf(d4) - mpf(c3)) / I7) if c3 > 0 else None)

print(f"Part A ({time.time() - t00:.0f} s): atan table 129 entries, {len(qs)} atan01, {len(cs)} acos, "
      f"{NPT // 2} psi cases, {NPT // 2} Omega cases, {NPT // 4} I7 cases; failures {sum(fails.values())}", flush=True)
for k in sorted(widths):
    print(f"   largest relative width {k}: {widths[k]:.3e}")

# ------------------------------------------------------------------------------------------------ Part B
mp.dps = 30
t1 = time.time()
h = 2.0 ** -10
corners = C.squares(9)
ze = C.zeta_edges(0.000625, 0.575)
KAPPA, CC, D, NR = 0.54, -0.08, 0.02, 192
omk = float(np.nextafter(1.0 - KAPPA, np.inf))
nB = {"free": 0, "ring": 0, "ringin": 0, "union": 0}
margin = {"free": [], "ring": [], "ringin": [], "union": []}
pos = {"free": 0, "ring": 0, "ringin": 0}


def area(disks):
    return G.union_info([(mpf(a), mpf(b), mpf(r)) for (a, b, r) in disks if r > 0])[0]


for icase in range(NCELL):
    ix, ie = (int(x) for x in corners[int(rng.integers(len(corners)))])
    iz = int(rng.integers(1, len(ze) - 1))
    k = int(rng.integers(3))
    sq = C.square_row(ix, ie, h)
    e, f = C.E_OF[k], C.F_OF[k]
    abar, Af, Ae, s0 = C.thresholds(KAPPA, omk, sq, k, float(ze[iz + 1]))
    strips = []
    sp = s0
    while sp > Ae:
        s, b = C.next_strip(sp, Ae, abar, Af, D)
        strips.append((sp, s, b))
        sp = s
    pef, pek, pfk = C.P_EF[k], C.P_EK[k], C.P_FK[k]
    lek = (sq[3 + pek], sq[6 + pek])
    lfk = (sq[3 + pfk], sq[6 + pfk])
    lef = (sq[3 + pef], sq[6 + pef])
    muh_k, mul_k = sq[9 + k], sq[12 + k]
    # pairs of radii: the quadrant (s0, Af) and one strip
    if strips and icase % 2:
        sp, s, b = strips[int(rng.integers(len(strips)))]
        xe, xf = sp, b
    else:
        sp = s = b = None
        xe, xf = s0, Af
    Lf = C.free_area_lo(lek[0], lek[1], xe, lfk[0], lfk[1], xf, sq[15 + k], mul_k, NR)
    if sp is not None:
        Dj, pf = C.ring_lo(s, sp, lef[0], lef[1], b, lek[0], lek[1], muh_k, sq[15 + e])
        Lr = C.ringin_lo(s, sp, lek[0], lek[1], mul_k, pf, sq[18 + e], sq[15 + e])
        Ub = C.union_hi(sq, e, f, k, s, b, muh_k)
        uradii = (s, b, muh_k)
    else:
        Dj = Lr = None
        Ub = C.union_hi(sq, e, f, k, s0, Af, muh_k)
        uradii = (s0, Af, muh_k)
    x0, y0 = ix * h, ie * h
    pts = [(x0, y0), (x0 + h, y0), (x0, y0 + h), (x0 + h, y0 + h)] + \
          [(x0 + h * float(rng.random()), y0 + h * float(rng.random())) for _ in range(2)]
    for (px, py) in pts:
        cen = [(0.0, 0.0), (1.0, 0.0), (px, py)]
        Z = (mpf(px), mpf(py))
        l13 = mp.sqrt(Z[0] ** 2 + Z[1] ** 2)
        l23 = mp.sqrt((1 - Z[0]) ** 2 + Z[1] ** 2)
        side = {0: mpf(1), 1: l13, 2: l23}
        mu = [max(side[0], side[1]), max(side[0], side[2]), max(side[1], side[2])]

        def disks(rad):
            return [(cen[i][0], cen[i][1], rad[i]) for i in range(3)]

        rad = [0.0, 0.0, 0.0]
        rad[e], rad[f] = xe, xf
        V = area(disks(rad))
        rad3 = list(rad)
        rad3[k] = mu[k]
        Lam = area(disks(rad3)) - V
        nB["free"] += 1
        note("free area <= exact", mpf(Lf) <= Lam)
        if Lf > 0:
            margin["free"].append(float((Lam - mpf(Lf)) / Lam))
        r_u = [0.0, 0.0, 0.0]
        r_u[e], r_u[f], r_u[k] = uradii
        Uex = area(disks(r_u))
        nB["union"] += 1
        note("union_hi >= exact", mpf(Ub) >= Uex)
        margin["union"].append(float((mpf(Ub) - Uex) / Uex))
        if sp is not None:
            ro = [0.0, 0.0, 0.0]
            ro[f], ro[k] = b, muh_k
            ro_out, ro_in = list(ro), list(ro)
            ro_out[e], ro_in[e] = sp, s
            Dex = area(disks(ro_out)) - area(disks(ro_in))
            nB["ring"] += 1
            note("ring area <= exact", mpf(Dj) <= Dex)
            if Dj > 0:
                margin["ring"].append(float((Dex - mpf(Dj)) / Dex))
            rf = [0.0, 0.0, 0.0]
            rf[f] = b
            rf_out, rf_in = list(rf), list(rf)
            rf_out[e], rf_in[e] = sp, s
            rk_out, rk_in = list(rf_out), list(rf_in)
            rk_out[k] = mu[k]
            rk_in[k] = mu[k]
            Rex = (area(disks(rf_out)) - area(disks(rf_in))) - (area(disks(rk_out)) - area(disks(rk_in)))
            nB["ringin"] += 1
            note("ring-in area <= exact", mpf(Lr) <= Rex + mpf(10) ** -25)
            if Lr > 0:
                margin["ringin"].append(float((Rex - mpf(Lr)) / Rex))
    pos["free"] += Lf > 0
    if sp is not None:
        pos["ring"] += Dj > 0
        pos["ringin"] += Lr > 0

print(f"Part B ({time.time() - t1:.0f} s): {NCELL} random cells of the final grid, 6 points each; "
      f"comparisons {nB}; cases with a positive bound {pos}", flush=True)
for k, m in margin.items():
    if m:
        m = sorted(m)
        print(f"   {k}: relative margin (exact - bound)/exact (union: (bound - exact)/exact) min {m[0]:.3e} "
              f"median {m[len(m) // 2]:.3e} max {m[-1]:.3e}")
print("failures:", fails if fails else "none")
print("ALL ENCLOSURES HOLD" if not fails else "ENCLOSURE FAILURES")
if fails:
    raise SystemExit(1)
