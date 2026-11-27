"""
Reference values of single cells in mpmath (40 digits) and a domination test, written from Proposition
prop:Mcells of explore/deg_impl/draft_section_degree.tex, against the cells of mind_core.single_cell.

Part V (values).  For a cell the independent program reports its rounded radii r_j (lower, 0 = no lower disk),
rbar_j (upper) and count limits k_j, kbar_j.  The reference takes these numbers as the definition of the event E'
and computes
    Psi_ref = sum_eps (-1)^|eps| sum_{m in M(k^eps)} prod_T alpha_T^{m_T}/m_T! G_|m|(U_eps)
with
  - union areas u(S) = |B(o,1) u U_{j in S} B_j| from Green's formula over the exposed arcs (union_info of
    explore/independent_checks/T2_T3/geom_mp.py, an independent method; Lemma lem:power is not used), guarded: each
    area is also computed for the configuration rotated by 0.1 radian, and when the two differ by more than 1e-30
    the area of a strip integral written here (mpmath quadrature of the total length of the vertical chords) is used
    and counted (review MW-fast: union_info drops an exposed arc when one covering arc starts within 1e-40 of
    angle 0 and another ends within 1e-40 of 2 pi);
  - the areas alpha_T by Moebius inversion: alpha_T = sum_{V subset T} (-1)^{|T|-|V|} (g([3]) - g([3] \\ V)),
    g(W) = u(W) - pi (a formula different from the one of Remark rem:powercode that mind_core uses),
  - G_n(U) = U^{-n-7/2} (Gamma(n+7/2, U D0^2) - Gamma(n+7/2, U D1^2)) with mpmath.gammainc,
  - M(k) by brute force over all m in {0,1,2}^7.
Checks: (V1) value <= Psi_ref + 1e-30 (the independent value is a lower bound of the exact cell value for its
radii; the 40-digit reference of an empty event can be a negative number of order 1e-44), and no positive value
above a reference of absolute value at most 1e-30; (V2) production's single_cell value <= Psi_ref + 1e-30
(production's radii are at least as wide, see test_prod_cells.py, so its exact value is not larger); the relative
gap (Psi_ref - value)/Psi_ref is printed.

Part D (domination, review MW-fast finding 1).  For each usable cell, the level eta = eta_l (right end of the level
cell) and t = tbar_b (largest t of the bin), the inclusions of the proof of Proposition prop:Mcells are checked in
40-digit arithmetic, for j = 1, 2, 3:
  (D1) sigma_j + |xi_j - a_j| <= r_j when the cell has a lower disk at a_j, else sigma_j <= 0;
  (D2) rbar_j + |xi_j - a_j| <= sigmabar_j;
  (D3) if sigma_j > 0: the number of the points o, xi_i (i != j) within distance sigma_j of xi_j is <= 2 - k_j;
  (D4) the number of these points within distance sigmabar_j of xi_j is >= 2 - kbar_j,
at these points (xi_1, xi_2) (xi_3 = a_3 = (1, 0)):
  (P1) <points per cell> random pairs of points of A_1 and A_2 inside the unit disk;
  (P2) the 16 pairs of corners of A_1 and A_2 (|xi - a| = h sqrt(2)/2, the largest distance in a square);
  (P3) for each of the 12 inequalities, the pair with the smallest margin found by a search on the circles
       |xi_j - a_j| = h sqrt(2)/2 and their centres: 32 equally spaced directions plus the directions to and from
       o, a_3 and the other centre and their normals, then two refinements of +-1 step in 15 steps each; the
       search uses doubles, the selected pairs are checked in 40-digit arithmetic.  The bounds of item (i) and of
       Lemma lem:gradbeta hold for all points within h sqrt(2)/2 of the centres, so the circles are a valid test
       domain (they contain the corners).
Cells: random usable cells (h = 2^-2 .. 2^-7, random squares, mirror images, levels and bins), half of them for
kappa = 0.54, c = -0.08 (bin step 0.005) and half for kappa = 0.5, c = 0.  A usable cell is always kept when it is
count-sensitive (count_sensitive(): a radius lies where a count limit computed from the wrong distance bound would
be violated at some pair of points), and otherwise with probability 1/4, so that about 60 percent of the cells are
count-sensitive instead of 30 percent.
Sensitivity (mutation check M/mutcheck/run_mutants.py with the arguments of run_tests.sh, 2,000 cells): the
review's mutants m09 (Lemma lem:gradbeta without its sqrt 2 terms), m12 (k_j from upper distance bounds) and m13
(kbar_j from lower bounds), which the review's 20 random points missed or caught once in 8,000 points, failed D2 to
D4 in 1,324, 65 and 68 cells.
Prints ALL PASS and exits with code 0 when V1, V2 and D1 to D4 hold everywhere; otherwise FAIL and exit code 1.

usage: python3 test_cell_ref.py <n_cells> <seed> <points per cell>
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np
from mpmath import mp, mpf

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.environ.get("BHH_CERT_DIR") or os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.normpath(os.path.join(HERE, "..", "T2_T3")))
sys.path.insert(2, CERT)
import mind_core as C            # noqa: E402
from ref_areas import uarea, STATS as ASTATS  # noqa: E402
import verified_deg as P         # noqa: E402  (production, interface only)

mp.dps = 40
TOL = mpf(10) ** -30
TS = [frozenset(t) for r in (1, 2, 3) for t in itertools.combinations((0, 1, 2), r)]
STATS = {"zero_pos": 0, "tiny": 0, "noise": 0}
NDIR = 32


# ------------------------------------------------------------------------------------------- the reference value
def families(k):
    """all m: dict T -> m_T in {0,1,2} with sum_{T contains j} m_T <= k_j"""
    out = []
    for vals in itertools.product(range(3), repeat=7):
        if all(sum(v for v, T in zip(vals, TS) if j in T) <= k[j] for j in range(3)):
            out.append(vals)
    return out


FAM = {}


def G(n, U, D0, D1):
    a = mpf(n) + mpf(7) / 2
    g0 = mp.gammainc(a, U * D0 * D0) if D0 > 0 else mp.gamma(a)
    g1 = mpf(0) if D1 == mp.inf else mp.gammainc(a, U * D1 * D1)
    return U ** (-a) * (g0 - g1)


def psi_ref(a1, a2, rl, ru, kl, ku, D0, D1):
    cen = [(mpf(a1[0]), mpf(a1[1])), (mpf(a2[0]), mpf(a2[1])), (mpf(1), mpf(0))]
    tot = mpf(0)
    for eps in range(8):
        k = [ku[j] if (eps >> j) & 1 else kl[j] for j in range(3)]
        if min(k) < 0:
            continue
        rad = [mpf(ru[j]) if (eps >> j) & 1 else mpf(rl[j]) for j in range(3)]
        memo = {}

        def u(W):
            if W not in memo:
                disks = [(mpf(0), mpf(0), mpf(1))] + [(cen[j][0], cen[j][1], rad[j]) for j in W if rad[j] > 0]
                memo[W] = uarea(disks)
            return memo[W]
        full = (0, 1, 2)
        uf = u(full)
        alpha = {}
        for T in TS:
            s = mpf(0)
            Tl = sorted(T)
            for r in range(0, len(Tl) + 1):
                for V in itertools.combinations(Tl, r):
                    Wc = tuple(j for j in full if j not in V)
                    s += (-1) ** (len(Tl) - len(V)) * (uf - u(Wc))
            alpha[T] = s if s > 0 else mpf(0)
        key = tuple(k)
        if key not in FAM:
            FAM[key] = families(key)
        X = mpf(0)
        Gs = {}
        for vals in FAM[key]:
            n = sum(vals)
            if n not in Gs:
                Gs[n] = G(n, uf, D0, D1)
            term = Gs[n]
            for v, T in zip(vals, TS):
                if v:
                    term *= alpha[T] ** v / mp.factorial(v)
            X += term
        tot += X if bin(eps).count("1") % 2 == 0 else -X
    return tot


# ------------------------------------------------------------------------------------------- domination
class Cell:
    def __init__(self, kappa, a1, a2, k, eta, tb, rl, ru, kl, ku):
        self.kappa, self.a1, self.a2, self.k, self.eta, self.tb = kappa, a1, a2, k, eta, tb
        self.rl, self.ru, self.kl, self.ku = rl, ru, kl, ku
        self.h = 2.0 ** -k
        self.dex = self.h * math.sqrt(2) / 2           # double approximation, only for the search
        self.mh = mpf(2) ** (-k)
        self.mdex = self.mh * mp.sqrt(2) / 2           # h sqrt(2)/2 to 40 digits


def check_points(cl, xi):
    """the inclusions D1 to D4 at xi = [(x1, y1), (x2, y2)] (mpf); returns a list of violated names"""
    kap = mpf(cl.kappa)
    et = mpf(cl.eta)
    t = mpf(cl.tb)
    a = [(mpf(cl.a1[0]), mpf(cl.a1[1])), (mpf(cl.a2[0]), mpf(cl.a2[1])), (mpf(1), mpf(0))]
    pts = [xi[0], xi[1], (mpf(1), mpf(0))]
    rho = [mp.sqrt(p[0] ** 2 + p[1] ** 2) for p in pts]
    lam = [[mp.sqrt((pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2) for j in range(3)] for i in range(3)]
    bad = []
    for j in range(3):
        sig = 2 * et + rho[j] / kap - 1 + t
        beta = min(lam[i][j] - rho[i] for i in range(3) if i != j)
        sigb = 1 + beta / kap - 2 * et
        dist = mp.sqrt((pts[j][0] - a[j][0]) ** 2 + (pts[j][1] - a[j][1]) ** 2)
        others = [rho[j]] + [lam[i][j] for i in range(3) if i != j]
        if cl.rl[j] > 0:
            if not (sig + dist <= mpf(cl.rl[j])):
                bad.append(f"D1 j={j + 1}")
        elif not (sig <= 0):
            bad.append(f"D1 j={j + 1}")
        if not (mpf(cl.ru[j]) + dist <= sigb):
            bad.append(f"D2 j={j + 1}")
        if sig > 0 and sum(1 for o in others if o <= sig) > 2 - cl.kl[j]:
            bad.append(f"D3 j={j + 1}")
        if sum(1 for o in others if o <= sigb) < 2 - cl.ku[j]:
            bad.append(f"D4 j={j + 1}")
    return bad


def margins(cl, P1, P2):
    """double margins of the 12 inequalities for all pairs of points P1[i], P2[m] (arrays (n, 2)); shape (12, n1, n2)
    in the order (D1, D2, D3, D4) for j = 1, then j = 2, then j = 3; a margin < 0 means a violation"""
    x1 = P1[:, 0][:, None]
    y1 = P1[:, 1][:, None]
    x2 = P2[:, 0][None, :]
    y2 = P2[:, 1][None, :]
    sh = np.broadcast(x1, x2).shape
    rho1 = np.hypot(x1, y1) + np.zeros(sh)
    rho2 = np.hypot(x2, y2) + np.zeros(sh)
    one = np.ones(sh)
    l12 = np.hypot(x1 - x2, y1 - y2)
    l13 = np.hypot(x1 - 1.0, y1) + np.zeros(sh)
    l23 = np.hypot(x2 - 1.0, y2) + np.zeros(sh)
    d1 = np.hypot(x1 - cl.a1[0], y1 - cl.a1[1]) + np.zeros(sh)
    d2 = np.hypot(x2 - cl.a2[0], y2 - cl.a2[1]) + np.zeros(sh)
    rho = [rho1, rho2, one]
    dist = [d1, d2, np.zeros(sh)]
    beta = [np.minimum(l12 - rho2, l13 - 1.0), np.minimum(l12 - rho1, l23 - 1.0), np.minimum(l13 - rho1, l23 - rho2)]
    others = [np.stack([rho1, l12, l13]), np.stack([rho2, l12, l23]), np.stack([one, l13, l23])]
    out = np.full((12,) + sh, np.inf)
    kap, eta, t = cl.kappa, cl.eta, cl.tb
    for j in range(3):
        sig = 2 * eta + rho[j] / kap - 1 + t
        sigb = 1 + beta[j] / kap - 2 * eta
        out[4 * j] = (cl.rl[j] - sig - dist[j]) if cl.rl[j] > 0 else -sig
        out[4 * j + 1] = sigb - cl.ru[j] - dist[j]
        need = 2 - cl.kl[j]
        if need < 3:
            v = np.sort(others[j] - sig[None], axis=0)[need]
            out[4 * j + 2] = np.where(sig > 0, v, np.inf)
        need = 2 - cl.ku[j]
        if need > 0:
            out[4 * j + 3] = -np.sort(others[j] - sigb[None], axis=0)[need - 1]
    return out


def directions(a, others):
    th = [2 * math.pi * m / NDIR for m in range(NDIR)]
    for (px, py) in others:
        dx, dy = px - a[0], py - a[1]
        if dx == 0.0 and dy == 0.0:
            continue
        t = math.atan2(dy, dx)
        th += [t, t + math.pi, t + math.pi / 2, t - math.pi / 2]
    return np.array(th)


def search(cl):
    """the pairs (th1, th2) (None = the centre) with the smallest margin of each inequality"""
    th1 = directions(cl.a1, [(0.0, 0.0), (1.0, 0.0), cl.a2])
    th2 = directions(cl.a2, [(0.0, 0.0), (1.0, 0.0), cl.a1])

    def pts(a, th):
        P = np.empty((len(th) + 1, 2))
        P[:-1, 0] = a[0] + cl.dex * np.cos(th)
        P[:-1, 1] = a[1] + cl.dex * np.sin(th)
        P[-1] = a
        return P
    Mg = margins(cl, pts(cl.a1, th1), pts(cl.a2, th2))
    found = []
    for q in range(12):
        if not np.isfinite(Mg[q]).any():
            continue
        i, m = np.unravel_index(np.argmin(Mg[q]), Mg[q].shape)
        t1 = th1[i] if i < len(th1) else None
        t2 = th2[m] if m < len(th2) else None
        best = Mg[q][i, m]
        step = 2 * math.pi / NDIR
        for _ in range(2):
            g1 = np.array([t1]) if t1 is None else t1 + np.linspace(-step, step, 15)
            g2 = np.array([t2]) if t2 is None else t2 + np.linspace(-step, step, 15)
            P1 = pts(cl.a1, g1)[:-1] if t1 is not None else np.array([cl.a1])
            P2 = pts(cl.a2, g2)[:-1] if t2 is not None else np.array([cl.a2])
            Mq = margins(cl, P1, P2)[q]
            i2, m2 = np.unravel_index(np.argmin(Mq), Mq.shape)
            if Mq[i2, m2] <= best:
                best = Mq[i2, m2]
                t1 = None if t1 is None else float(g1[i2])
                t2 = None if t2 is None else float(g2[m2])
            step = step / 7
        found.append((q, t1, t2, float(best)))
    return found


def mp_point(cl, a, th):
    if th is None:
        return (mpf(a[0]), mpf(a[1]))
    t = mpf(th)
    return (mpf(a[0]) + cl.mdex * mp.cos(t), mpf(a[1]) + cl.mdex * mp.sin(t))


def domination(rng, cl, npts):
    """returns (number of violated inclusions, number of checked pairs, list of messages)"""
    bad = 0
    msgs = []
    npairs = 0
    h = cl.mh
    # P1: random points of the squares inside the unit disk
    done = 0
    while done < npts:
        xi = []
        for a in (cl.a1, cl.a2):
            x = mpf(a[0]) + (mpf(float(rng.random())) - mpf(1) / 2) * h
            y = mpf(a[1]) + (mpf(float(rng.random())) - mpf(1) / 2) * h
            xi.append((x, y))
        if any(x * x + y * y >= 1 for (x, y) in xi):
            continue
        done += 1
        b = check_points(cl, xi)
        npairs += 1
        if b:
            bad += len(b)
            msgs.append(f"random points {[(float(x), float(y)) for (x, y) in xi]}: {b}")
    # P2: corners
    corners = [(sx * h / 2, sy * h / 2) for sx in (-1, 1) for sy in (-1, 1)]
    for c1 in corners:
        for c2 in corners:
            xi = [(mpf(cl.a1[0]) + c1[0], mpf(cl.a1[1]) + c1[1]), (mpf(cl.a2[0]) + c2[0], mpf(cl.a2[1]) + c2[1])]
            b = check_points(cl, xi)
            npairs += 1
            if b:
                bad += len(b)
                msgs.append(f"corners {[(float(x), float(y)) for (x, y) in xi]}: {b}")
    # P3: searched points on the circles
    for (q, t1, t2, mg) in search(cl):
        xi = [mp_point(cl, cl.a1, t1), mp_point(cl, cl.a2, t2)]
        b = check_points(cl, xi)
        npairs += 1
        if b:
            bad += len(b)
            msgs.append(f"searched pair for inequality {q} (double margin {mg:.3e}) "
                        f"{[(float(x), float(y)) for (x, y) in xi]}: {b}")
    return bad, npairs, msgs


def count_sensitive(cl):
    """True if a count limit of the cell could be wrong in a detectable way: for some site j and one of its three
    distances of item (iv) with lower and upper bounds L < U (value -+ the sum of the two deltas), the lower radius
    satisfies L + delta_j <= r_j < U (a k_j computed from upper bounds would leave out a point that some pair of
    points brings within sigma_j), or the upper radius satisfies L <= rbar_j < U - delta_j (a kbar_j computed from
    lower bounds would count a point that some pair of points keeps outside sigmabar_j).  About 30 percent of the
    usable cells (measured on 2,000 cells)."""
    d = cl.dex
    a = [np.array(cl.a1), np.array(cl.a2), np.array([1.0, 0.0])]
    dl = [d, d, 0.0]
    for j in range(3):
        ds = [(float(np.hypot(*a[j])), dl[j])] + [(float(np.hypot(*(a[i] - a[j]))), dl[i] + dl[j])
                                                  for i in range(3) if i != j]
        for (v, w) in ds:
            if cl.rl[j] > 0 and v - w + dl[j] <= cl.rl[j] < v + w:
                return True
            if v - w <= cl.ru[j] < v + w - dl[j]:
                return True
    return False


# ------------------------------------------------------------------------------------------- main
def main():
    ncell = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261126
    npts = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    rng = np.random.default_rng(seed)
    t0 = time.time()
    worst_gap = 0.0
    nviol = 0
    nprod_viol = 0
    nused = 0
    nbad_dom = 0
    npairs_dom = 0
    nsens = 0
    gaps = []
    for (kappa, c, tstep) in ((0.54, -0.08, 0.005), (0.5, 0.0, 0.0)):
        BT, BD, NB, kind = C.size_bins(kappa, c, tstep)
        grids = {kk: C.disk_cells_list(kk) for kk in range(2, 8)}
        tries = 0
        target = ncell // 2
        got = 0
        while got < target and tries < 400 * target:
            tries += 1
            kk = int(rng.integers(2, 8))
            cx, cy, cn = grids[kk]
            i1 = int(rng.integers(len(cx)))
            i2 = int(rng.integers(len(cx)))
            mir = int(rng.integers(2))
            if rng.random() < 0.05:
                i2 = i1
                mir = 0
            a1 = (float(cx[i1]), float(cy[i1]))
            a2 = (float(cx[i2]), -float(cy[i2]) if mir else float(cy[i2]))
            l = int(rng.integers(1, 61))
            eta = l * 0.005
            if c < 0:
                b = int(rng.integers(1, 70))
                tb = float(BT[b])
                K, Cc, T = Fraction(kappa), Fraction(c), Fraction(tstep)
                D0 = C.floor_double(-Cc / (2 * K * b * T))
                D1 = 1e300 if b == 1 else C.floor_double(-Cc / (2 * K * (b - 1) * T))
            else:
                tb, D0, D1 = 0.0, 0.0, 1e300
            v, info = C.single_cell(kappa, a1, a2, kk, eta, tb, D0, D1)
            if info[12] <= 0:
                continue
            rl = [float(x) for x in info[0:3]]
            ru = [float(x) for x in info[3:6]]
            kl = [int(x) for x in info[6:9]]
            ku = [int(x) for x in info[9:12]]
            cl = Cell(kappa, a1, a2, kk, eta, tb, rl, ru, kl, ku)
            sens = count_sensitive(cl)
            if not sens and rng.random() >= 0.25:
                continue
            got += 1
            nsens += sens
            ref = psi_ref(a1, a2, rl, ru, kl, ku, mpf(D0), mp.inf if D1 >= 1e299 else mpf(D1))
            pinfo = np.zeros(13)
            gmode = 0 if (D0 == 0.0 and D1 >= 1e299) else 1
            vp = float(P.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], 2.0 ** -kk, eta, tb, gmode, D0, D1, pinfo))
            nused += 1
            if mpf(v) > ref + TOL:
                nviol += 1
                print(f"VIOLATION kappa={kappa} k={kk} a1={a1} a2={a2} eta={eta} tb={tb} D0={D0} D1={D1}: "
                      f"value {v!r} > reference {mp.nstr(ref, 20)}")
            if v > 0 and abs(ref) <= TOL:
                if mpf(v) > ref:
                    STATS["zero_pos"] += 1
                    print(f"POSITIVE ABOVE A ZERO REFERENCE kappa={kappa} k={kk} a1={a1} a2={a2} eta={eta} tb={tb} "
                          f"D0={D0} D1={D1}: value {v!r}, reference {mp.nstr(ref, 20)}")
                else:
                    STATS["tiny"] += 1
            if abs(ref) <= TOL and ref != 0:
                STATS["noise"] += 1
            if mpf(vp) > ref + TOL:
                nprod_viol += 1
                print(f"production value above the reference: kappa={kappa} k={kk} a1={a1} a2={a2} eta={eta} "
                      f"tb={tb}: {vp!r} > {mp.nstr(ref, 20)}")
            if ref > 0:
                g = float((ref - mpf(v)) / ref)
                gaps.append((g, float(ref)))
                worst_gap = max(worst_gap, g if v > 0 else 0.0)
            nb, npr, msgs = domination(rng, cl, npts)
            nbad_dom += nb
            npairs_dom += npr
            for m_ in msgs[:3]:
                print(f"DOMINATION kappa={kappa} k={kk} a1={a1} a2={a2} eta={eta} tb={tb} rl={rl} ru={ru} kl={kl} "
                      f"ku={ku}: {m_}")
        print(f"kappa={kappa} c={c}: {got} usable cells from {tries} draws", flush=True)
    pos = [g for (g, r) in gaps if r > 1e-12]
    print(f"cells {nused} ({nsens} count-sensitive): value > reference {nviol}; production value > reference {nprod_viol}; "
          f"domination failures {nbad_dom} in {npairs_dom} pairs of points ({npts} random, 16 corner and up to 12 "
          f"searched pairs per cell); relative gap (ref - value)/ref for cells with ref > 1e-12: max "
          f"{max(pos) if pos else 0:.3e}, median {float(np.median(pos)) if pos else 0:.3e}; {time.time() - t0:.0f} s")
    print(f"cells with a reference of absolute value <= 1e-30: {STATS['noise']} nonzero; positive values below such a "
          f"reference: {STATS['tiny']}; positive values above such a reference: {STATS['zero_pos']}; union areas "
          f"{ASTATS['unions']}, of which {ASTATS['guard']} from the strip integral (rotation guard)")
    ok = nviol == 0 and nbad_dom == 0 and nprod_viol == 0 and STATS["zero_pos"] == 0
    print("ALL PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
