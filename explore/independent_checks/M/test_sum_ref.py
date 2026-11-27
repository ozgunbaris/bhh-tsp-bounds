"""
Whole-sum reference of the independent M program, without production code (review MW-fast, finding 1).

The reference evaluates the sum (eq:Mcells) of Proposition prop:Mcells of explore/deg_impl/draft_section_degree.tex
as it is written there, without the symmetries, work items, stopping rules and memoisation of mind_core.pair_value,
run_item, run_items and Grid:

    S = sum over all ordered pairs (A1, A2) of squares of the full unit disk of
        w(A1) w(A2) sum_{l=1..n_eta} (eta_l - eta_{l-1}) sum_b Psi_{A1,A2,l,b}.

  - Squares and weights of the definition, both half planes, from corner tests in exact integer arithmetic written
    here: w(A) = h^2 if all four corners of A lie in the closed unit disk, else (h/8)^2 times the number of the 64
    squares of side h/8 whose four corners lie in it; squares with w(A) = 0 are left out.
  - Level edges eta_l = l * zstep (the double product, as cert/run_deg.py builds them) with exact rational widths.
  - Size bins written here: D_b = the largest double <= -c/(2 kappa b tstep), tbar_b = the smallest double
    >= -c/(kappa D_b), bin kind 1 ([D_1, inf)) for b = 1 and 2 ([D_b, D_{b-1}]) for b >= 2; they continue beyond the
    last bin of mind_core.size_bins until tbar_b > 2.3.  For c = 0 one bin [0, inf) of kind 0 with tbar = 0.
  - Psi from mind_core.cell_at, one cell per call with fresh work arrays (no memoisation), for EVERY ordered pair,
    EVERY level and EVERY bin (no stopping rule).  test_cell_ref.py compares single cells of cell_at with 40-digit
    values of Psi; this test checks everything that turns cell values into the job's numbers.
  - delta = the smallest double >= h sqrt(2)/2 and q3 = the smallest double >= 1/kappa, written here.
  - The factor pi kappa / 2 with a 50-digit lower bound of pi written here (checked against mpmath).
  Per ordered pair and level the bin sums are enclosed by two doubles with directed rounding; all other sums are
  exact rationals.

Rules (each case prints one line per rule; the script prints ALL PASS or FAIL and exits with code 0 or 1):
  G1 grid data: mind_core.Grid has the reference's squares (centres of the upper half, in its own order), weights
     WGT (exact), delta, q3, level edges, widths DETA_l = the largest double <= width_l, and for b <= NB the
     reference's tbar_b and squared bin ends; NB is the first bin with tbar_b > 2.05.
  G2 classes: the images of the Grid's pairs (first square ia, second square ib >= ia, mirror flag s) under the
     exchange of the squares and the reflection of both partition the set of all ordered pairs; the factor f of a
     pair is the number of its distinct images (4 or 2).
  G3 per pair: Grid.run with item length 1 (one work item per pair) gives the item value V, the event count N and
     the failure count; with R = sum_l width_l sum_{b <= NB} Psi of the same ordered pair (enclosed by [R_lo, R_hi]):
        f w(A1) w(A2) R_lo (1 - eps) <= V <= f w(A1) w(A2) R_hi,   eps = 2 (NB + NL + 4) 2^-52,
     (eps bounds the downward roundings of pair_value and run_item along one pair: at most NB - 1 bin additions,
     the rounding of DETA_l and the product with it, at most NL - 1 level additions and the product with f w w;
     each rounds to nearest and then steps one double down, so it loses at most 1.5 units in the last place of its
     result, at most 1.5 x 2^-52 of a partial sum that is at most the final sum), N equals the reference's number
     of usable cells of the pair, and failures are 0.
  G4 symmetry: every image of a pair has the event count of the pair, and the asymmetry
        A = sum over the pairs of w(A1) w(A2) |f R(pair) - sum over its images R(image)|
     (computed exactly from the enclosures) satisfies A <= TAU_SYM S_lo.  The images give the same radii and count
     limits but not always the same doubles: their union areas are computed from mirrored or exchanged arcs, so the
     cell values differ by rounding (measured: 2.1e-15 to 2.1e-14 of the whole sum).  Each value is a lower bound of
     the same exact Psi, so the difference is at most the gap between the program's bound and Psi.  TAU_SYM = 1e-10
     is about 5,000 times the largest measured asymmetry; A itself (computed exactly) widens G6 and G7, and G3
     compares the Grid with the same ordered pair, so no rule depends on the images being equal.
  G5 no usable cell in the bins beyond the last bin of mind_core (b > NB).
  G6 whole sum: Grid.run with the default item length (the job's path) gives the exact rational total T with
        S_lo (1 - eps) - A <= T <= S_hi + A,
     equal to the total of item length 1 within 1e-20, with the same events and no failures, and Grid.scale(T)
     lies within 1e-39 (relative) of PI_50 kappa T / 2.
  G7 (cases marked end to end): run_mind.py on two ranges of first squares and sum_mind.py on its log, as
     subprocesses: the printed total lies in [PI_50 kappa/2 (S_lo (1 - eps) - A) (1 - 1e-23),
     (PI_50 + 1e-50) kappa/2 (S_hi + A)] (1e-23 covers the 25-digit decimal roundings of the two range values and
     of the total).
  A case with a range a..b of first squares evaluates only the images of the pairs with first squares
  a <= ia < b, and G2, G6 and G7 use the same range.

usage: python3 test_sum_ref.py [quick|full]
  quick: h = 2^-2 and 2^-3 on the whole disk (steps 0.005/0.005, 0.02/0.02, 0.02/0.03 and c = 0; 0.5 minutes);
  full:  also h = 2^-3 with the production steps 0.005/0.005 on the whole disk, the first squares 200..203 of
         h = 2^-4, and the first square 0 of the production grid h = 2^-6 (52,220 ordered pairs; 15 minutes).
"""
import os
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

import numpy as np
from numba import njit, prange

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mind_core as C            # noqa: E402

TAU_SYM = Fraction(1, 10 ** 10)
TMAX_GRID = 2.05            # documented end of the bins of mind_core.size_bins
TMAX_REF = 2.3              # the reference continues the bins to here
PI_50 = Fraction("3.14159265358979323846264338327950288419716939937510")   # pi truncated after 50 decimals
TWO52 = Fraction(1, 2 ** 52)


# ------------------------------------------------------------------------------------------- exact helpers
def dbl_floor(F):
    """largest double <= F"""
    F = Fraction(F)
    x = float(F)
    while Fraction(x) > F:
        x = float(np.nextafter(x, -np.inf))
    while Fraction(float(np.nextafter(x, np.inf))) <= F:
        x = float(np.nextafter(x, np.inf))
    return x


def dbl_ceil(F):
    return -dbl_floor(-Fraction(F))


def sqrt_hi(q, bits=200):
    """a rational >= sqrt(q) within 2^-bits"""
    import math
    n, d = Fraction(q).numerator, Fraction(q).denominator
    N = (n * d) << (2 * bits)
    r = math.isqrt(N)
    return Fraction(r if r * r == N else r + 1, d << bits)


def full_squares(k):
    """squares [i h, (i+1) h] x [j h, (j+1) h], h = 2^-k, of the whole plane with w(A) > 0, as (i, j, count)"""
    N = 1 << k
    M = 8 * N
    out = []
    for j in range(-N, N):
        for i in range(-N, N):
            if all(u * u + v * v <= N * N for u in (i, i + 1) for v in (j, j + 1)):
                cnt = 64
            else:
                cnt = 0
                for u in range(8 * i, 8 * i + 8):
                    for v in range(8 * j, 8 * j + 8):
                        if all(x * x + y * y <= M * M for x in (u, u + 1) for y in (v, v + 1)):
                            cnt += 1
            if cnt:
                out.append((i, j, cnt))
    return out


def ref_bins(kappa, c, tstep):
    """BT, BD (squared bin ends: lo up, lo down, hi up, hi down), KIND, NB_grid (first b with tbar_b > 2.05),
    NBR (first b with tbar_b > 2.3)"""
    if c == 0.0:
        BT = np.zeros(2)
        BD = np.zeros((2, 4))
        KIND = np.zeros(2, dtype=np.int64)
        return BT, BD, KIND, 1, 1
    K, Cc, T = Fraction(kappa), Fraction(c), Fraction(tstep)
    Ds = [None]
    Ts = [0.0]
    nb_grid = None
    b = 1
    while True:
        Db = dbl_floor(-Cc / (2 * K * b * T))
        tb = dbl_ceil(-Cc / (K * Fraction(Db)))
        Ds.append(Db)
        Ts.append(tb)
        if nb_grid is None and tb > TMAX_GRID:
            nb_grid = b
        if tb > TMAX_REF:
            break
        b += 1
    NBR = len(Ds) - 1
    BT = np.array(Ts)
    BD = np.zeros((NBR + 1, 4))
    KIND = np.zeros(NBR + 1, dtype=np.int64)
    for b in range(1, NBR + 1):
        lo2 = Fraction(Ds[b]) ** 2
        BD[b, 0] = dbl_ceil(lo2)
        BD[b, 1] = dbl_floor(lo2)
        if b == 1:
            BD[b, 2] = np.inf
            BD[b, 3] = np.inf
            KIND[b] = 1
        else:
            hi2 = Fraction(Ds[b - 1]) ** 2
            BD[b, 2] = dbl_ceil(hi2)
            BD[b, 3] = dbl_floor(hi2)
            KIND[b] = 2
    return BT, BD, KIND, nb_grid, NBR


# ------------------------------------------------------------------------------------------- the reference loop
@njit(parallel=True)
def ref_pairs(SQ, P1, P2, SAME, kap, q3, delta, ETA, NL, BT, BD, KIND, NB, NBR, LO, HI, EV, EVX):
    """for every listed ordered pair (rows P1[q], P2[q]), every level l and every bin b <= NBR: one call of
    mind_core.cell_at; LO/HI[q, l]: directed sums of the values of the bins b <= NB, EV[q, l]: usable cells with
    b <= NB, EVX[q]: usable cells with b > NB"""
    npairs = P1.shape[0]
    for q in prange(npairs):
        info = np.zeros(13)
        r1 = P1[q]
        r2 = P2[q]
        same = SAME[q] != 0
        evx = 0
        for l in range(1, NL + 1):
            lo = 0.0
            hi = 0.0
            ev = 0
            for b in range(1, NBR + 1):
                v = C.cell_at(SQ, r1, r2, same, kap, q3, delta, ETA[l], BT[b], KIND[b], BD[b, 0], BD[b, 1],
                              BD[b, 2], BD[b, 3], info)
                if info[12] > 0.0:
                    if b <= NB:
                        ev += 1
                    else:
                        evx += 1
                if v > 0.0 and b <= NB:
                    lo = v if lo == 0.0 else np.nextafter(lo + v, -np.inf)
                    hi = v if hi == 0.0 else np.nextafter(hi + v, np.inf)
            LO[q, l] = lo
            HI[q, l] = hi
            EV[q, l] = ev
        EVX[q] = evx


# ------------------------------------------------------------------------------------------- one case
def run_case(kappa, c, k, zstep, zmax, tstep, rng_a=None, rng_b=None, end_to_end=False):
    t0 = time.time()
    name = f"kappa={kappa} c={c} h=2^-{k} zstep={zstep} zmax={zmax} tstep={tstep}"
    if rng_a is not None:
        name += f" first squares {rng_a}..{rng_b - 1}"
    fails = []

    def rule(tag, ok, text):
        print(f"  {tag} {'pass' if ok else 'FAIL'}: {text}", flush=True)
        if not ok:
            fails.append(tag)

    print(f"CASE {name}", flush=True)
    N = 1 << k
    h = Fraction(1, N)
    sq = full_squares(k)
    index = {(i, j): t for t, (i, j, cnt) in enumerate(sq)}
    centres = [(float(Fraction(2 * i + 1, 2 * N)), float(Fraction(2 * j + 1, 2 * N))) for (i, j, cnt) in sq]
    by_centre = {cen: t for t, cen in enumerate(centres)}
    wref = [Fraction(cnt, 64) * h * h for (i, j, cnt) in sq]
    mirror = [index[(i, -j - 1)] for (i, j, cnt) in sq]
    delta = dbl_ceil(h * sqrt_hi(2) / 2)
    # delta is the smallest double >= h sqrt(2)/2: its square is >= h^2/2, the square of the double below is not
    assert Fraction(delta) ** 2 >= h * h / 2 > Fraction(float(np.nextafter(delta, -np.inf))) ** 2
    q3 = dbl_ceil(1 / Fraction(kappa))
    BT, BD, KIND, NB, NBR = ref_bins(kappa, c, tstep)
    q1 = zmax / zstep
    i1 = int(round(q1)) if abs(q1 - round(q1)) <= 1e-9 * max(1.0, abs(q1)) else int(np.ceil(q1))
    ETA = np.array([l * zstep for l in range(i1 + 1)])
    NL = i1
    width = [None] + [Fraction(float(ETA[l])) - Fraction(float(ETA[l - 1])) for l in range(1, NL + 1)]

    # ---- G1: the Grid's data
    G = C.Grid(kappa, c, k, zstep, zmax, tstep)
    up_idx = []
    ok1 = True
    for ia in range(G.n):
        cen = (float(G.SQ[2 * ia, 0]), float(G.SQ[2 * ia, 1]))
        cm = (float(G.SQ[2 * ia + 1, 0]), float(G.SQ[2 * ia + 1, 1]))
        t = by_centre.get(cen)
        if t is None or by_centre.get(cm) != mirror[t] or cen[1] <= 0:
            ok1 = False
            up_idx.append(-1)
            continue
        up_idx.append(t)
        ok1 &= Fraction(float(G.WGT[ia])) == wref[t]
    n_upper_ref = sum(1 for (i, j, cnt) in sq if j >= 0)
    ok1 &= G.n == n_upper_ref and len(sq) == 2 * G.n
    ok1 &= G.delta == delta and G.q3 == q3 and G.NL == NL and np.array_equal(G.ETA, ETA)
    for l in range(1, NL + 1):
        ok1 &= Fraction(float(G.DETA[l])) == Fraction(dbl_floor(width[l]))
    ok1 &= G.NB == NB and G.kind0 == (0 if c == 0.0 else 2)
    for b in range(1, NB + 1):
        ok1 &= float(G.BT[b]) == float(BT[b]) and all(float(G.BD[b, e]) == float(BD[b, e]) for e in range(4))
    rule("G1", ok1, f"{G.n} upper squares ({len(sq)} in the disk), weights, delta {delta!r}, q3 {q3!r}, {NL} levels, "
         f"{NB} bins (reference continues to {NBR}) {'equal to the reference' if ok1 else 'DIFFERENT'}")
    if not ok1:
        return fails

    # ---- G2: classes of ordered pairs of the Grid's pairs in the range
    ia0 = 0 if rng_a is None else rng_a
    ia1 = G.n if rng_b is None else rng_b
    reps = []
    pairs = {}
    ok2 = True
    for ia in range(ia0, ia1):
        for jb in range(2 * (G.n - ia)):
            ib = ia + jb // 2
            s = jb & 1
            p = up_idx[ia]
            q = up_idx[ib] if s == 0 else mirror[up_idx[ib]]
            imgs = {(p, q), (q, p), (mirror[p], mirror[q]), (mirror[q], mirror[p])}
            for im in imgs:
                if im in pairs:
                    ok2 = False
                pairs[im] = len(reps)
            reps.append((ia, jb, p, q, sorted(imgs)))
    if rng_a is None:
        ok2 &= len(pairs) == len(sq) ** 2
    plist = sorted(pairs)
    P1 = np.array([a for (a, b) in plist], dtype=np.int64)
    P2 = np.array([b for (a, b) in plist], dtype=np.int64)
    SAME = np.array([1 if centres[a] == centres[b] else 0 for (a, b) in plist], dtype=np.int64)
    pos = {pr: t for t, pr in enumerate(plist)}
    fac = [len(r[4]) for r in reps]
    rule("G2", ok2, f"{len(reps)} pairs of the Grid, {len(plist)} ordered pairs as their images "
         f"({'all ' + str(len(sq) ** 2) + ' ordered pairs' if rng_a is None else 'range'}), factors "
         f"{sorted(set(fac))}: {'a partition' if ok2 else 'NOT A PARTITION'}")

    # ---- the reference
    SQref = C.make_rows(centres, k, kappa)
    LO = np.zeros((len(plist), NL + 1))
    HI = np.zeros((len(plist), NL + 1))
    EV = np.zeros((len(plist), NL + 1), dtype=np.int64)
    EVX = np.zeros(len(plist), dtype=np.int64)
    tr = time.time()
    ref_pairs(SQref, P1, P2, SAME, float(kappa), q3, delta, ETA, NL, BT, BD, KIND, NB, NBR, LO, HI, EV, EVX)
    tr = time.time() - tr
    nz = np.nonzero(HI.any(axis=1))[0]
    Rlo = [Fraction(0)] * len(plist)
    Rhi = [Fraction(0)] * len(plist)
    for t in nz:
        slo = Fraction(0)
        shi = Fraction(0)
        for l in range(1, NL + 1):
            if HI[t, l] > 0.0:
                slo += width[l] * Fraction(float(LO[t, l]))
                shi += width[l] * Fraction(float(HI[t, l]))
        Rlo[t] = slo
        Rhi[t] = shi
    evp = EV.sum(axis=1)
    ncells = len(plist) * NL * NBR

    # ---- G3: per pair, item length 1
    tg = time.time()
    items1, OUT1, OCNT1 = G.run(ia0, ia1, item_len=1)
    tg = time.time() - tg
    eps = 2 * (NB + NL + 4) * TWO52
    bad3 = []
    worst_lo = Fraction(0)
    nfail = int(OCNT1[:, 2].sum())
    for it in range(items1.shape[0]):
        ia, j0, j1 = (int(x) for x in items1[it])
        ib = ia + j0 // 2
        s = j0 & 1
        p = up_idx[ia]
        q = up_idx[ib] if s == 0 else mirror[up_idx[ib]]
        t = pos[(p, q)]
        f = len({(p, q), (q, p), (mirror[p], mirror[q]), (mirror[q], mirror[p])})
        V = Fraction(float(OUT1[it, 0])) + Fraction(float(OUT1[it, 1]))
        fw = f * wref[p] * wref[q]
        lo_b = fw * Rlo[t] * (1 - eps)
        hi_b = fw * Rhi[t]
        ev_ok = int(OCNT1[it, 0]) == int(evp[t])
        if not (lo_b <= V <= hi_b) or not ev_ok:
            bad3.append((ia, ib, s, float(V), float(fw * Rlo[t]), float(fw * Rhi[t]), int(OCNT1[it, 0]), int(evp[t])))
        if Rhi[t] > 0 and V < fw * Rlo[t]:
            worst_lo = max(worst_lo, (fw * Rlo[t] - V) / (fw * Rlo[t]))
    for x in bad3[:10]:
        print(f"    pair ia={x[0]} ib={x[1]} s={x[2]}: item {x[3]!r}, reference [{x[4]!r}, {x[5]!r}], events "
              f"{x[6]} / {x[7]}")
    ev_grid = int(OCNT1[:, 0].sum())
    rule("G3", not bad3 and nfail == 0,
         f"{items1.shape[0]} items of length 1: {len(bad3)} outside the reference interval or with other event "
         f"counts, failures {nfail}; events {ev_grid} (Grid) / {sum(int(evp[pos[(r[2], r[3])]]) for r in reps)} "
         f"(reference, same pairs); largest loss below R_lo {float(worst_lo):.2e} (allowed {float(eps):.2e})")

    # ---- G4: symmetry of the images
    bad_ev = 0
    neq = 0
    max_rel = Fraction(0)
    A = Fraction(0)                  # sum over the classes of w w |f R(pair) - sum over the images R(image)|
    for (ia, jb, p, q, imgs) in reps:
        t0_ = pos[(p, q)]
        f = len(imgs)
        s_lo = Fraction(0)
        s_hi = Fraction(0)
        for im in imgs:
            t1 = pos[im]
            s_lo += Rlo[t1]
            s_hi += Rhi[t1]
            if t1 == t0_:
                continue
            same_bits = np.array_equal(LO[t0_], LO[t1]) and np.array_equal(HI[t0_], HI[t1])
            neq += same_bits
            if evp[t1] != evp[t0_]:
                bad_ev += 1
            if not same_bits and Rlo[t0_] > 0 and Rlo[t1] > 0:
                max_rel = max(max_rel, abs(Rlo[t1] - Rlo[t0_]) / max(Rlo[t0_], Rlo[t1]))
        A += wref[p] * wref[q] * max(abs(f * Rhi[t0_] - s_lo), abs(f * Rlo[t0_] - s_hi))
    Slo = sum((wref[a] * wref[b] * Rlo[t] for t, (a, b) in enumerate(plist) if Rhi[t] > 0), Fraction(0))
    Shi = sum((wref[a] * wref[b] * Rhi[t] for t, (a, b) in enumerate(plist) if Rhi[t] > 0), Fraction(0))
    nimg = sum(len(r[4]) - 1 for r in reps)
    a_rel = A / Slo if Slo > 0 else Fraction(0)
    rule("G4", bad_ev == 0 and a_rel <= TAU_SYM,
         f"{nimg} images besides the pairs: {bad_ev} with another event count, {neq} with equal doubles in every "
         f"level; largest relative difference of a pair sum {float(max_rel):.2e}; asymmetry of the whole sum "
         f"A/S = {float(a_rel):.2e} (limit {float(TAU_SYM):.0e})")

    # ---- G5: beyond the last bin
    rule("G5", int(EVX.sum()) == 0, f"usable cells in the bins {NB + 1}..{NBR}: {int(EVX.sum())}")

    # ---- G6: whole sum on the job's path
    items, OUT, OCNT = G.run(ia0, ia1)
    T = G.total(OUT)
    ok6 = Slo * (1 - eps) - A <= T <= Shi + A and int(OCNT[:, 2].sum()) == 0
    sc = G.scale(T)
    ok6 &= abs(sc - PI_50 * Fraction(kappa) * T / 2) <= Fraction(1, 10 ** 39) * sc
    T1 = G.total(OUT1)
    ok6 &= abs(T - T1) <= Fraction(1, 10 ** 20) * T1
    ok6 &= int(OCNT[:, 0].sum()) == ev_grid
    relT = (T - Slo) / Slo if Slo > 0 else Fraction(0)
    rule("G6", ok6, f"default items {items.shape[0]}: T = {float(T):.17g}, reference [{float(Slo):.17g}, "
         f"{float(Shi):.17g}] widened by eps and A, (T - S_lo)/S_lo = {float(relT):.2e}; scaled {float(sc):.17g}; "
         f"item lengths 1 and {C.ITEM_LEN} agree: {abs(T - T1) <= Fraction(1, 10 ** 20) * T1}")

    # ---- G7: run_mind.py and sum_mind.py end to end
    if end_to_end:
        with tempfile.TemporaryDirectory(dir=os.path.join(HERE, "logs")) as td:
            logf = os.path.join(td, "mind_log.txt")
            mid = (ia0 + ia1) // 2
            env = dict(os.environ)
            okr = True
            for (a, b, lab) in ((ia0, mid, "e1"), (mid, ia1, "e2")):
                cmd = [sys.executable, "-I", "-B", os.path.join(HERE, "run_mind.py"), repr(kappa), repr(c), str(k),
                       repr(zstep), repr(zmax), repr(tstep), str(a), str(b), "--label", lab, "--parts", "3",
                       "--log", logf]
                r = subprocess.run(cmd, capture_output=True, text=True, env=env)
                okr &= r.returncode == 0
            cmd = [sys.executable, "-I", "-B", os.path.join(HERE, "sum_mind.py"), repr(kappa), repr(c), str(k),
                   repr(zstep), repr(tstep), logf]
            r = subprocess.run(cmd, capture_output=True, text=True, env=env)
            m = re.search(r"SUM .* ranges=(\d+) covered=(\d+) of (\d+) total_exact_down=(\S+) ", r.stdout)
            code_ok = r.returncode == (0 if rng_a is None else 4)
            ok7 = okr and code_ok and m is not None and m.group(1) == "2"
            if ok7:
                D = Fraction(m.group(4))
                lo7 = PI_50 * Fraction(kappa) / 2 * (Slo * (1 - eps) - A) * (1 - Fraction(1, 10 ** 23))
                hi7 = (PI_50 + Fraction(1, 10 ** 50)) * Fraction(kappa) / 2 * (Shi + A)
                ok7 = lo7 <= D <= hi7
                txt = f"run_mind.py on {ia0}..{mid - 1} and {mid}..{ia1 - 1}, sum_mind.py total {m.group(4)}"
            else:
                txt = f"run_mind.py or sum_mind.py failed (exit codes, output: {r.stdout[-300:]!r} {r.stderr[-300:]!r})"
            rule("G7", ok7, txt + f" {'inside' if ok7 else 'NOT inside'} the scaled reference interval")
    print(f"  cells {ncells} evaluated by the reference in {tr:.0f} s; Grid with item length 1 {tg:.0f} s; "
          f"case {time.time() - t0:.0f} s", flush=True)
    return fails


def main(argv):
    from mpmath import mp
    mp.dps = 60
    ok_pi = mp.mpf(PI_50.numerator) / PI_50.denominator < mp.pi < mp.mpf(PI_50.numerator + 1) / PI_50.denominator
    print(f"pi lower bound of this test: {'below pi within 1e-50' if ok_pi else 'WRONG'}")
    mode = argv[0] if argv else "quick"
    cases = [
        (0.54, -0.08, 2, 0.005, 0.3, 0.005, None, None, False),
        (0.5, 0.0, 2, 0.01, 0.3, 0.0, None, None, False),
        (0.54, -0.08, 3, 0.02, 0.3, 0.02, None, None, True),
        (0.55, -0.12, 3, 0.02, 0.3, 0.03, None, None, False),
        (0.5, 0.0, 3, 0.01, 0.3, 0.0, None, None, True),
    ]
    if mode == "full":
        cases += [
            (0.54, -0.08, 3, 0.005, 0.3, 0.005, None, None, False),
            (0.54, -0.08, 4, 0.005, 0.3, 0.005, 200, 204, True),
            (0.54, -0.08, 6, 0.005, 0.3, 0.005, 0, 1, False),
        ]
    fails = [] if ok_pi else ["pi"]
    t0 = time.time()
    for cs in cases:
        f = run_case(*cs)
        fails += [f"{cs[:6]} {x}" for x in f]
    print(f"{len(cases)} cases, {time.time() - t0:.0f} s")
    print("ALL PASS" if not fails else "FAIL: " + "; ".join(fails))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
