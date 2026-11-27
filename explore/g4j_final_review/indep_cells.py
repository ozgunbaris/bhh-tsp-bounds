"""
indep_cells.py: independent check of the cell bounds of verified_g4j.py (joint group term W).

For random fine cells (random constants, grids and size grids) the script takes from the routine
  d_t : the bound of D** returned by delta_cell for the size interval t alone (dbg[0]),
  S_t : the entries of S after one call of delta_cell with all intervals (wt = 1),
  val : the cell value of single_cell.
Independently of the shape form and of the project's reference code it computes, at 50 digits, for shapes of the
fine cell inside Dom (random rational points and corners, exact rational tests of Dom and of ties):
  P(r) = Delta'(G) - sum_{x in G} M(x) for the four points G = r {o, e1, v, z}, from the definitions of
         joint_lemma.tex (y = kappa d3 + c/2, excesses, paths, triples with two closed vertices, M(x)).
Checks (failure = exit code 1):
  (1) d_t <= P(r)/r and S_t <= P(r)/r for r = both ends of the interval, every r = -c/a_e inside it and one random r;
  (2) P(r) >= 0 (Lemma Local maximum);
  (3) val <= int r^5 P(r) exp(-r^2 U4) dr over the size grid (rmode 1) or val <= P(1) U4^(-7/2) (rmode 0), with U4
      the exact area of the union of the four disks (arcs, 50 digits) and the size integral by Gauss-Legendre in
      floats on pieces split at the edges and at r = -c/a_e (relative tolerance 1e-6).
usage: python3 indep_cells.py <module dir> <ncells> <seed>
"""
import sys, os, math, random, itertools, time
from fractions import Fraction
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
import numpy as np
import mpmath as mp
import verified_g4j as VJ

mp.mp.dps = 50
NC = int(sys.argv[2]); random.seed(int(sys.argv[3]))
TOL = mp.mpf(10) ** -35
fails = 0


def fail(msg):
    global fails
    fails += 1
    if fails <= 15:
        print("  FAIL", msg, flush=True)
    if STOP:
        print(f"stopped at the first failure after {ncell} cells", flush=True)
        sys.exit(1)


STOP = len(sys.argv) > 4 and sys.argv[4] == "stop"


PERMS = [p for p in itertools.permutations(range(4)) if p[0] < p[3]]          # the 12 paths
TRIS = list(itertools.combinations(range(4), 3))


def pform(pts, kap, cc, sqrt):
    """Delta'(G) - sum M(x) for four points pts (exact definitions); returns (value, Delta', sum M)"""
    D = [[sqrt((pts[a][0] - pts[b][0]) ** 2 + (pts[a][1] - pts[b][1]) ** 2) if a != b else 0 for b in range(4)]
         for a in range(4)]
    nb = [sorted([u for u in range(4) if u != x], key=lambda u: D[x][u]) for x in range(4)]
    y = [kap * D[x][nb[x][2]] + cc / 2 for x in range(4)]
    w = [[0] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(4):
            if a != b:
                t = y[a] + y[b] - D[a][b]
                w[a][b] = t if t > 0 else 0 * t
    g = min(w[p[0]][p[1]] + w[p[1]][p[2]] + w[p[2]][p[3]] for p in PERMS)
    sub = 0 * g
    for S in TRIS:
        ncl = sum(1 for x in S if set(nb[x][:2]) == set(S) - {x})
        if ncl >= 2:
            sub = sub + min(w[S[0]][S[1]], w[S[0]][S[2]], w[S[1]][S[2]])
    Ms = 0 * g
    for x in range(4):
        o = nb[x]
        mn = min(w[x][p] - w[p][pp] for p in o for pp in o if p != pp)
        if mn > 0:
            Ms = Ms + mn / 2
    return g - sub - Ms, g - sub, Ms


def union_area(C):
    """exact area (mpmath) of the union of disks C = [(cx, cy, r)] by the boundary arcs (Green's formula)"""
    tot = mp.mpf(0)
    for i, (xi, yi, ri) in enumerate(C):
        ivs = []; covered = False
        for j, (xj, yj, rj) in enumerate(C):
            if j == i:
                continue
            d = mp.sqrt((xj - xi) ** 2 + (yj - yi) ** 2)
            if d + ri <= rj:
                covered = True; break          # disk i inside disk j
            if d >= ri + rj or d + rj <= ri:
                continue                       # disjoint, or disk j inside disk i
            ph = mp.atan2(yj - yi, xj - xi)
            al = mp.acos((ri * ri + d * d - rj * rj) / (2 * ri * d))
            lo = ph - al; hi = ph + al
            lo = lo % (2 * mp.pi); hi = lo + 2 * al
            if hi > 2 * mp.pi:
                ivs.append((lo, 2 * mp.pi)); ivs.append((mp.mpf(0), hi - 2 * mp.pi))
            else:
                ivs.append((lo, hi))
        if covered:
            continue
        ivs.sort()
        free = []; cur = mp.mpf(0)
        for lo, hi in ivs:
            if lo > cur:
                free.append((cur, lo))
            if hi > cur:
                cur = hi
        if cur < 2 * mp.pi:
            free.append((cur, 2 * mp.pi))
        for t1, t2 in free:
            tot += (ri * ri * (t2 - t1) + ri * xi * (mp.sin(t2) - mp.sin(t1)) - ri * yi * (mp.cos(t2) - mp.cos(t1))) / 2
    return tot


def sq(P, Q):
    return (P[0] - Q[0]) ** 2 + (P[1] - Q[1]) ** 2


def shape_ok(V, Z):
    """exact: shape in Dom and no ties of distances seen from any point"""
    O = (Fraction(0), Fraction(0)); E = (Fraction(1), Fraction(0))
    P = [O, E, V, Z]
    for (A, B) in [(O, V), (E, V), (O, Z), (E, Z), (V, Z)]:
        if sq(A, B) > 1:
            return False
    for x in range(4):
        ds = [sq(P[x], P[u]) for u in range(4) if u != x]
        if len(set(ds)) < 3 or min(ds) == 0:
            return False
    return True


GX, GW = np.polynomial.legendre.leggauss(10)
RA = VJ.r_grid_geom(0.12, 2.0, 1.03); RB = VJ.r_grid_geom(0.08, 2.5, 1.015)
t0 = time.time()
ncell = 0; ncmp = 0; ncmp_pos = 0; nval = 0; maxr = 0.0; maxv = 0.0; minP = mp.mpf(1); nshape = 0; npos = 0
by_cfg = {}
while ncell < NC:
    u = random.random()
    if u < 0.25:
        kap, cc, rmode, re, cfg = 0.5, 0.0, 0, np.array([0.0, 1.0]), "c0"
    elif u < 0.55:
        kap, cc, rmode, re, cfg = 0.54, -0.08, 1, RA, "A"
    elif u < 0.75:
        kap, cc, rmode, re, cfg = 0.54, -0.08, 1, RB, "B"
    else:
        kap = round(random.uniform(0.42, 0.62), 4); cc = -round(random.uniform(0.0, 0.15), 4)
        re = VJ.r_grid_geom(round(random.uniform(0.04, 0.2), 3), 2.0, round(random.uniform(1.01, 1.1), 3))
        rmode, cfg = 1, "rand"
    n = random.choice([8, 10, 16, 20, 40, 100, 200]); q = random.choice([1, 2, 3, 4]); s = random.choice([1, 2, 4])
    if n * q * s > 8192:
        continue
    nf = n * q
    # random v in the lens, z in the lens within distance 1 of v
    while True:
        vx = random.random(); vy = random.uniform(-0.87, 0.87)
        if vx * vx + vy * vy <= 1 and (vx - 1) ** 2 + vy * vy <= 1:
            break
    while True:
        zx = random.random(); zy = random.uniform(-0.87, 0.87)
        if zx * zx + zy * zy <= 1 and (zx - 1) ** 2 + zy * zy <= 1 and (vx - zx) ** 2 + (vy - zy) ** 2 <= 1:
            break
    iv = int(math.floor(vx * nf)); jv = int(math.floor(vy * nf)); iz = int(math.floor(zx * nf)); jz = int(math.floor(zy * nf))
    i, a = divmod(iv, q); j, b = divmod(jv, q); k, a2 = divmod(iz, q); l, b2 = divmod(jz, q)
    dbg = np.zeros(8)
    val, N = VJ.single_cell(kap, cc, n, q, s, i, j, k, l, a, b, a2, b2, re, rmode, 1000, dbg)
    if N == 0:
        continue
    # the routine's interval bounds
    fv = np.zeros(8); fz = np.zeros(8)
    VJ.square_dist(nf, iv, jv, fv); VJ.square_dist(nf, iz, jz, fz)
    vzl, vzh = VJ.box_norm(VJ.dn(fv[0] - fz[1]), VJ.up(fv[1] - fz[0]), VJ.dn(fv[2] - fz[3]), VJ.up(fv[3] - fz[2]))
    if vzh > 1.0:
        vzh = 1.0
    alo = np.zeros(6); ahi = np.zeros(6); wlo = np.zeros(6); whi = np.zeros(6); F = np.zeros(6, np.bool_)
    nt = 1 if rmode == 0 else len(re) - 1
    dts = []
    for t in range(nt):
        r1 = re[t:t + 2].copy() if rmode == 1 else re
        S1 = np.zeros(1)
        VJ.delta_cell(kap, cc, fv[4], fv[5], fv[6], fv[7], fz[4], fz[5], fz[6], fz[7], vzl, vzh, r1, rmode, 1.0,
                      alo, ahi, wlo, whi, F, S1, dbg, False)
        dts.append(float(dbg[0]))
    S = np.zeros(nt)
    VJ.delta_cell(kap, cc, fv[4], fv[5], fv[6], fv[7], fz[4], fz[5], fz[6], fz[7], vzl, vzh, re, rmode, 1.0,
                  alo, ahi, wlo, whi, F, S, dbg, False)
    ncell += 1
    by_cfg[cfg] = by_cfg.get(cfg, 0) + 1
    posint = [t for t in range(nt) if dts[t] > 0.0 or S[t] > 0.0]
    if posint:
        npos += 1
    if len(posint) > 10:
        best = max(posint, key=lambda t: dts[t])
        posint = sorted(set(random.sample(posint, 9) + [best]))
    # shapes: random rational points and corners of the fine squares
    den = nf * 4096
    shapes = []
    for _ in range(3):
        V = (Fraction(iv * 4096 + random.randrange(4097), den), Fraction(jv * 4096 + random.randrange(4097), den))
        Z = (Fraction(iz * 4096 + random.randrange(4097), den), Fraction(jz * 4096 + random.randrange(4097), den))
        shapes.append((V, Z))
    for _ in range(4):
        V = (Fraction(iv + random.randrange(2), nf), Fraction(jv + random.randrange(2), nf))
        Z = (Fraction(iz + random.randrange(2), nf), Fraction(jz + random.randrange(2), nf))
        shapes.append((V, Z))
    shapes = [(V, Z) for (V, Z) in shapes if shape_ok(V, Z)]
    kmp = mp.mpf(kap); cmp_ = mp.mpf(cc)
    first_interior = None
    for si, (V, Z) in enumerate(shapes):
        nshape += 1
        Vm = (mp.mpf(V[0].numerator) / V[0].denominator, mp.mpf(V[1].numerator) / V[1].denominator)
        Zm = (mp.mpf(Z[0].numerator) / Z[0].denominator, mp.mpf(Z[1].numerator) / Z[1].denominator)
        if si < 3 and first_interior is None:
            first_interior = (Vm, Zm)
        unit = [(mp.mpf(0), mp.mpf(0)), (mp.mpf(1), mp.mpf(0)), Vm, Zm]
        # numbers a_e of the shape (for the breakpoints r = -c/a_e only)
        _, _, _ = None, None, None
        def P_at(r):
            pts = [(r * p[0], r * p[1]) for p in unit]
            return pform(pts, kmp, cmp_, mp.sqrt)
        # breakpoints from the excesses at size 1 with c = 0: w_e(r) = r a_e + c
        pts1 = unit
        D1 = [[mp.sqrt(sq(pts1[x], pts1[u])) if x != u else mp.mpf(0) for u in range(4)] for x in range(4)]
        m1 = [max(D1[x][u] for u in range(4) if u != x) for x in range(4)]
        aes = [kmp * (m1[x] + m1[u]) - D1[x][u] for x in range(4) for u in range(x + 1, 4)]
        for t in posint:
            if rmode == 0:
                rs = [mp.mpf(1)]
            else:
                r0 = mp.mpf(float(re[t])); r1 = mp.mpf(float(re[t + 1]))
                rs = [r0, r1, r0 + (r1 - r0) * mp.mpf(random.random())]
                if cc < 0:
                    for ae in aes:
                        if ae > 0:
                            rb = -cmp_ / ae
                            if r0 < rb < r1:
                                rs.append(rb)
            for r in rs:
                Pv, Dp, Ms = P_at(r)
                ex = Pv / r
                if Pv < minP:
                    minP = Pv
                if Pv < -TOL:
                    fail(f"P < 0: {Pv} cfg={cfg} n={n} q={q} cell={(iv, jv, iz, jz)} r={r}")
                for bound, name in ((dts[t], "d_t"), (float(S[t]), "S_t")):
                    ncmp += 1
                    if bound > 0:
                        ncmp_pos += 1
                        if ex > 0:
                            rr = float(mp.mpf(bound) / ex)
                            if rr > maxr:
                                maxr = rr
                    if mp.mpf(bound) > ex + TOL:
                        fail(f"{name}={bound!r} > exact {mp.nstr(ex, 20)} cfg={cfg} kappa={kap} c={cc} n={n} q={q} s={s} "
                             f"fine=({iv},{jv},{iz},{jz}) t={t} r={mp.nstr(r, 12)} D'={mp.nstr(Dp, 12)} sumM={mp.nstr(Ms, 12)}")
    # (3) cell value against the exact size integral of one interior shape
    if first_interior is not None and val > 0.0:
        Vm, Zm = first_interior
        unit = [(mp.mpf(0), mp.mpf(0)), (mp.mpf(1), mp.mpf(0)), Vm, Zm]
        D1 = [[mp.sqrt(sq(unit[x], unit[u])) if x != u else mp.mpf(0) for u in range(4)] for x in range(4)]
        m1 = [max(D1[x][u] for u in range(4) if u != x) for x in range(4)]
        U = union_area([(unit[x][0], unit[x][1], m1[x]) for x in range(4)])
        if rmode == 0:
            Pv, _, _ = pform(unit, mp.mpf(kap), mp.mpf(cc), mp.sqrt)
            ref = float(Pv * U ** mp.mpf(-3.5))
        else:
            uf = [(float(p[0]), float(p[1])) for p in unit]; Uf = float(U)
            aes = [float(kap * (m1[x] + m1[u]) - D1[x][u]) for x in range(4) for u in range(x + 1, 4)]
            bps = sorted(set([float(e) for e in re] + [-cc / ae for ae in aes if ae > 0 and float(re[0]) < -cc / ae < float(re[-1])]))
            ref = 0.0
            for r0, r1 in zip(bps[:-1], bps[1:]):
                h = (r1 - r0) / 2; mid = (r1 + r0) / 2
                for xg, wg in zip(GX, GW):
                    r = mid + h * xg
                    pts = [(r * p[0], r * p[1]) for p in uf]
                    Pv, _, _ = pform(pts, kap, cc, math.sqrt)
                    ref += h * wg * r ** 5 * Pv * math.exp(-r * r * Uf)
        nval += 1
        if ref > 0:
            maxv = max(maxv, val / ref)
        if val > ref * (1 + 1e-6) + 1e-300:
            fail(f"cell value {val!r} > size integral {ref!r} cfg={cfg} n={n} q={q} s={s} fine=({iv},{jv},{iz},{jz})")
print(f"cells={ncell} {by_cfg} cells_with_positive_bound={npos} shapes={nshape} comparisons={ncmp} "
      f"with_positive_bound={ncmp_pos} cell_value_checks={nval}", flush=True)
print(f"max bound/exact={maxr:.12f} max val/size_integral={maxv:.9f} min P={mp.nstr(minP, 6)} failures={fails} "
      f"[{time.time() - t0:.0f} s]", flush=True)
sys.exit(1 if fails else 0)
