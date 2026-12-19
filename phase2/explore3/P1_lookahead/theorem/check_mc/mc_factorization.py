"""
mc_factorization.py  (explore3/P1_lookahead/theorem/check_mc, 10 December 2026, Chicago time)

Monte Carlo check of Lemmas Y1.4 to Y1.6 and Y1.10 of THEOREM_Y1.md on a toy revelation schedule of the S1 kind, in which a
gap cell is refined between its first revelation and its use as a piece width (the case of the counterexample in
explore3/Y5_info_design/check/CHECK.md Section 1.2).  Floating point; proves nothing.

Toy design (window w = 3, designated index d = 2, extension number E = 1, strip height h, intensity 1):
  heights: D_y[-1] = 2 equal cells (lookahead), D_y[0] = D_y[1] = 4 equal cells, D_y[2] = D_y[3] = 8 equal cells;
  gaps:    D_g[0] = 2 equal-probability cells, D_g[1] = D_g[2] = 4 equal-probability cells;
  bands:   B_- = [0, h/4), B_+ = [3h/4, h) (unions of 8-cells; each is one 4-cell);
  P_m is designated at arrival m + 2 with the cells of that arrival: direction from the 8-cell of Y_m, extension
  e_m = 1 iff the 4-cell of Y_{m+1} is disjoint from the band of the direction; piece p = 0 in gap G_{m+1} with
  width = lower end of its 4-cell (age 1), piece p = 1 in gap G_{m+2} with width = lower end of its 2-cell (age 0).
  The piece in gap G_3 therefore has width from the 2-cell of G_3 when P_1 owns it and from the 4-cell of G_3 when
  P_2 owns it (owner-dependent width).
Neighbour strips: renewal sequences of 60 points (gaps Exp(h), heights uniform), which contain every point with
first coordinate below X_4 except with negligible probability; the pieces are read from them, never simulated per
window, so the Poisson law of the pieces is tested, not assumed.

Checks:
  (1) ownership: no piece is owned by two designated points (Lemma Y1.4);
  (2) joint law of (J_1, J_2) and of (J_1, J_2, 2-cell of G_3, direction of P_2) against the exact factorization
      P = mu(cells) * spurW(rho_1, J_1) * spurW(rho_2, J_2), summed over 8 * 8 * 4 * 4 * 4 * 2 = 8192 cell tuples
      (Lemma Y1.6);
  (3) conditional means of D2 = G_3 - mean(2-cell of G_3) and D4 = G_3 - mean(4-cell of G_3) on history events:
      zero on events of H_3 (cells at arrival 3, J_1) for D2 and of H_4 (cells at arrival 4, J_1, J_2) for D4
      (Lemma Y1.6), nonzero for D2 on events that use J_2 (not in H_3): the counterexample of the check of Y5;
  (4) doubled edge: E[2 |P_m - z_m| ; J_m = j] <= theta_j P(J_m = j) (Lemma Y1.10 (b)).
Usage: nice -n 15 python3 -I -B mc_factorization.py N_batches batch_size seed > ../logs/mc_factorization.log
"""
import math
import sys
import time

import numpy as np

H = 1.5                      # strip height (gap rate h, intensity 1)
THETA = (1.2, 2.4)           # thresholds theta_1 < theta_2; J in {1, 2, 3}, 3 = no spur class
NJ = len(THETA) + 1
KNB = 60                     # points per neighbour sequence


def qcut(N):
    """lower ends of the N equal-probability gap cells (q_N = inf)"""
    return np.array([-math.log(1.0 - i / N) / H for i in range(N)] + [math.inf])


Q2, Q4 = qcut(2), qcut(4)


def gmoments(q, qq):
    """mean and variance of Exp(H) restricted to [q, qq) (Lemma ub:lem:moments)"""
    if math.isinf(qq):
        return q + 1.0 / H, 1.0 / H ** 2
    d = qq - q
    sq, sqq = math.exp(-H * q), math.exp(-H * qq)
    mu = q + 1.0 / H - d * sqq / (sq - sqq)
    var = 1.0 / H ** 2 - d * d * sq * sqq / (sq - sqq) ** 2
    return mu, var


M4 = np.array([gmoments(Q4[i], Q4[i + 1])[0] for i in range(4)])
V4 = np.array([gmoments(Q4[i], Q4[i + 1])[1] for i in range(4)])
M2 = np.array([gmoments(Q2[i], Q2[i + 1])[0] for i in range(2)])
TAU2_8 = (H / 8) ** 2 / 12.0


def ycell(y, n):
    return np.minimum((y / H * n).astype(np.int64), n - 1)


def gcell(g, n):
    return np.minimum((n * (1.0 - np.exp(-H * g))).astype(np.int64), n - 1)


def direction(c8):
    """direction of an 8-cell: -1 lower band, +1 upper band, 0 otherwise"""
    return np.where(c8 <= 1, -1, np.where(c8 >= 6, 1, 0))


def side_dist(c8, dlt):
    mid = (c8 + 0.5) * H / 8
    return np.where(dlt == -1, mid, H - mid)


# ------------------------------------------------------------------ exact areas (Lemma ub:lem:area)
def area_rect_disk(x1, x2, y1, y2, r2):
    """area of {(x, y) in [x1, x2] x [y1, y2] : x^2 + y^2 <= r2}, 0 <= x1 <= x2, 0 < y1 < y2"""
    if r2 <= x1 * x1 + y1 * y1 or x2 <= x1:
        return 0.0
    r = math.sqrt(r2)

    def F(t):
        if t >= r:
            return math.pi * r2 / 4
        return 0.5 * (t * math.sqrt(r2 - t * t) + r2 * math.asin(t / r))
    um = min(max(math.sqrt(max(r2 - y2 * y2, 0.0)), x1), x2)
    up = min(max(math.sqrt(max(r2 - y1 * y1, 0.0)), x1), x2)
    return (um - x1) * (y2 - y1) + F(up) - F(um) - y1 * (up - um)


def spurW_row(c8, c4next, g4, g2next):
    """law of J for a designated point: c8 = 8-cell of its height, c4next = 4-cell of the next height,
    g4 = 4-cell of the gap after it (piece 0, moments of piece 1), g2next = 2-cell of the gap after that (piece 1)"""
    dlt = -1 if c8 <= 1 else (1 if c8 >= 6 else 0)
    w = np.zeros(NJ)
    if dlt == 0:
        w[NJ - 1] = 1.0
        return w
    band4 = 0 if dlt == -1 else 3
    e = 1 if c4next != band4 else 0
    mid = (c8 + 0.5) * H / 8
    o = mid if dlt == -1 else H - mid
    Rs = [0.0]
    for th in THETA:
        tot = 0.0
        # piece 0: width Q4[g4], M = V = 0
        r2 = th * th / 4 - TAU2_8
        tot += area_rect_disk(0.0, Q4[g4], o, o + H, r2)
        if e == 1:
            r2b = th * th / 4 - V4[g4] - TAU2_8
            tot += area_rect_disk(M4[g4], M4[g4] + Q2[g2next], o, o + H, r2b)
        Rs.append(1.0 - math.exp(-tot))
    Rs.append(1.0)
    for j in range(NJ):
        w[j] = Rs[j + 1] - Rs[j]
    return w


def exact_tables():
    """P(J1, J2), and P(J1, J2, 2-cell of G3, dir of P2 != 0) by the factorization of Lemma Y1.6"""
    PJ = np.zeros((NJ, NJ))
    PJx = np.zeros((NJ, NJ, 2, 2))
    PJ1 = np.zeros((NJ, 2))           # (J1, 2-cell of G3)
    for y1 in range(8):
        for y2 in range(8):           # 8-cell of Y_2; its 4-cell is y2 // 2
            for y3 in range(4):
                for g2 in range(4):
                    for g3 in range(4):   # 4-cell of G_3; its 2-cell is g3 // 2
                        for g4 in range(2):
                            mu = (1 / 8) * (1 / 8) * (1 / 4) * (1 / 4) * (1 / 4) * (1 / 2)
                            w1 = spurW_row(y1, y2 // 2, g2, g3 // 2)
                            w2 = spurW_row(y2, y3, g3, g4)
                            own2 = 1 if (y2 <= 1 or y2 >= 6) else 0
                            PJ += mu * np.outer(w1, w2)
                            PJx[:, :, g3 // 2, own2] += mu * np.outer(w1, w2)
                            PJ1[:, g3 // 2] += mu * w1
    return PJ, PJx, PJ1


# ------------------------------------------------------------------ simulation
def batch(rng, n):
    G = rng.exponential(1.0 / H, size=(n, 6))        # G[:, k] = G_k, k = 1..5 (column 0 unused)
    Y = rng.uniform(0.0, H, size=(n, 6))             # Y[:, k] = Y_k
    G[:, 0] = 0.0
    X = np.cumsum(G, axis=1)                          # X[:, k] = X_k
    nb = {}
    for dlt in (-1, 1):
        xs = np.cumsum(rng.exponential(1.0 / H, size=(n, KNB)), axis=1)
        ls = rng.uniform(0.0, H, size=(n, KNB))      # distance from the common side
        nb[dlt] = (xs, ls)
    out = {}
    # cells
    c8 = {m: ycell(Y[:, m], 8) for m in (1, 2)}
    c4 = {m: ycell(Y[:, m], 4) for m in (2, 3)}
    g4 = {k: gcell(G[:, k], 4) for k in (2, 3)}
    g2 = {k: gcell(G[:, k], 2) for k in (3, 4)}
    viol = 0
    J = {}
    edge = {}
    dirs = {}
    for m in (1, 2):
        dlt = direction(c8[m])
        dirs[m] = dlt
        band4 = np.where(dlt == -1, 0, 3)
        e = np.where((dlt != 0) & (c4[m + 1] != band4), 1, 0)
        o = side_dist(c8[m], dlt)
        gA = g4[m + 1]                                # 4-cell of G_{m+1} (age 1 at arrival m + 2)
        gB = g2[m + 2]                                # 2-cell of G_{m+2} (age 0 at arrival m + 2)
        best = np.full(n, np.inf)
        bestlen = np.full(n, np.nan)
        for p in (0, 1):
            start = X[:, m + p]
            width = Q4[gA] if p == 0 else Q2[gB]
            Mp = np.zeros(n) if p == 0 else M4[gA]
            Vp = np.zeros(n) if p == 0 else V4[gA]
            active = (dlt != 0) & ((p == 0) | (e == 1))
            for dd in (-1, 1):
                xs, ls = nb[dd]
                act = active & (dlt == dd)
                rel = xs - start[:, None]
                inwin = act[:, None] & (rel > 0) & (rel <= width[:, None])
                psi = 2.0 * np.sqrt((Mp[:, None] + rel) ** 2 + Vp[:, None] + (o[:, None] + ls) ** 2 + TAU2_8)
                psi = np.where(inwin, psi, np.inf)
                k = np.argmin(psi, axis=1)
                pm = psi[np.arange(n), k]
                hor = (G[:, m + 1] if p == 1 else 0.0) + rel[np.arange(n), k]
                ydist = np.where(dlt == -1, Y[:, m], H - Y[:, m])
                ln = 2.0 * np.sqrt(hor ** 2 + (ydist + ls[np.arange(n), k]) ** 2)
                upd = pm < best
                best = np.where(upd, pm, best)
                bestlen = np.where(upd, ln, bestlen)
        Jm = np.full(n, NJ, dtype=np.int64)
        for j in range(len(THETA), 0, -1):
            Jm = np.where(best <= THETA[j - 1], j, Jm)
        J[m] = Jm
        edge[m] = bestlen
    # ownership of the piece in gap G_3 (after P_2) in a direction: P_1 with e_1 = 1, or P_2 with p = 0
    band4_1 = np.where(dirs[1] == -1, 0, 3)
    e1 = (dirs[1] != 0) & (c4[2] != band4_1)
    viol = int(np.sum(e1 & (dirs[2] == dirs[1]) & (dirs[1] != 0)))
    D2 = G[:, 3] - M2[g2[3]]
    D4 = G[:, 3] - M4[g4[3]]
    out.update(y81=c8[1], y82=c8[2], y43=c4[3], g42=g4[2], g43=g4[3], g24=g2[4])
    out.update(J1=J[1], J2=J[2], g23=g2[3], own2=(dirs[2] != 0).astype(np.int64), D2=D2, D4=D4,
               edge1=edge[1], edge2=edge[2], viol=viol, X4max=float(np.max(X[:, 4])),
               nbmin=float(min(np.min(nb[-1][0][:, -1]), np.min(nb[1][0][:, -1]))),
               trunc=int(np.sum((nb[-1][0][:, -1] <= X[:, 4]) | (nb[1][0][:, -1] <= X[:, 4]))))
    return out


def main():
    nb_ = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    bs = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 20261210
    t0 = time.time()
    PJ, PJx, PJ1 = exact_tables()
    t1 = time.time()
    rng = np.random.default_rng(seed)
    N = 0
    cJ = np.zeros((NJ, NJ))
    cJx = np.zeros((NJ, NJ, 2, 2))
    # sums and sums of squares for the conditional-mean statistics
    stats = {}

    def acc(name, v):
        s = stats.setdefault(name, [0.0, 0.0])
        s[0] += float(np.sum(v))
        s[1] += float(np.sum(v * v))
    viol = 0
    trunc = 0
    x4max = 0.0
    nbmin = math.inf
    for _ in range(nb_):
        o = batch(rng, bs)
        N += bs
        viol += o['viol']
        trunc += o['trunc']
        x4max = max(x4max, o['X4max'])
        nbmin = min(nbmin, o['nbmin'])
        J1, J2 = o['J1'] - 1, o['J2'] - 1
        np.add.at(cJ, (J1, J2), 1.0)
        np.add.at(cJx, (J1, J2, o['g23'], o['own2']), 1.0)
        for j in range(NJ):
            acc('H3: D2 on J1=%d' % (j + 1), o['D2'] * (J1 == j))
            acc('H3: D2 on J1=%d, G3 upper half' % (j + 1), o['D2'] * (J1 == j) * (o['g23'] == 1))
            acc('H4: D4 on J2=%d' % (j + 1), o['D4'] * (J2 == j))
            acc('H4: D4 on J1=%d, J2=1' % (j + 1), o['D4'] * (J1 == j) * (J2 == 0))
            acc('not H3: D2 on J2=%d, P2 has a direction, G3 upper half' % (j + 1),
                o['D2'] * (J2 == j) * (o['own2'] == 1) * (o['g23'] == 1))
        for m, Jm in ((1, J1), (2, J2)):
            for j in range(len(THETA)):
                ev = (Jm == j)
                acc('edge P%d: (2|P-z| - theta_%d) on J%d=%d' % (m, j + 1, m, j + 1),
                    np.where(ev, o['edge%d' % m] - THETA[j], 0.0))
    t2 = time.time()
    print('# mc_factorization.py  h=%g  theta=%s  batches=%d  batch=%d  N=%d  seed=%d' % (H, THETA, nb_, bs, N, seed))
    print('# exact tables %.1f s, simulation %.1f s' % (t1 - t0, t2 - t1))
    print('ownership violations (a piece owned by two designated points): %d' % viol)
    print('largest X_4 %.3f, smallest last neighbour coordinate %.3f (over all samples)' % (x4max, nbmin))
    print('samples whose neighbour sequence ends before X_4 (pieces could miss points): %d' % trunc)
    print()
    print('(2) joint law of (J1, J2): exact (Lemma Y1.6) against Monte Carlo')
    print('J1 J2   exact       MC          z')
    zmax = 0.0
    for a in range(NJ):
        for b in range(NJ):
            p = PJ[a, b]
            f = cJ[a, b] / N
            z = (f - p) / math.sqrt(max(p * (1 - p), 1e-300) / N)
            zmax = max(zmax, abs(z))
            print('%d  %d   %.6f    %.6f    %+.2f' % (a + 1, b + 1, p, f, z))
    print('sum of exact = %.12f' % PJ.sum())
    print('largest |z| over the 9 cells: %.2f' % zmax)
    print()
    print('(2b) joint law of (J1, J2, 2-cell of G3, P2 has a direction): 36 cells')
    zmax = 0.0
    chi2 = 0.0
    pear = 0.0
    ncell = 0
    for a in range(NJ):
        for b in range(NJ):
            for u in range(2):
                for v in range(2):
                    p = PJx[a, b, u, v]
                    f = cJx[a, b, u, v] / N
                    if p == 0.0:
                        if f > 0:
                            print('IMPOSSIBLE CELL OBSERVED', a, b, u, v, f)
                        continue
                    z = (f - p) / math.sqrt(p * (1 - p) / N)
                    print('  J1=%d J2=%d G3-2cell=%d P2-dir=%d  exact %.6f  MC %.6f  z %+.2f' % (a + 1, b + 1, u, v, p, f, z))
                    zmax = max(zmax, abs(z))
                    chi2 += z * z
                    pear += N * (f - p) ** 2 / p
                    ncell += 1
    print('cells with positive exact probability: %d; largest |z| %.2f; sum of z^2 %.1f' % (ncell, zmax, chi2))
    try:
        from scipy.stats import chi2 as _chi2
        pv = _chi2.sf(pear, ncell - 1)
    except Exception:
        pv = float('nan')
    print('Pearson chi-square %.2f with %d degrees of freedom, p-value %.3f' % (pear, ncell - 1, pv))
    print()
    print('(3) means of D on history events (per sample, i.e. E[D 1_event]), with z = mean / standard error')
    print('    D2 = G3 - mean of its 2-cell (cell at arrival 3), D4 = G3 - mean of its 4-cell (cell at arrival 4)')
    for name, (s, s2) in stats.items():
        if not name.startswith('edge'):
            m = s / N
            se = math.sqrt(max(s2 / N - m * m, 1e-300) / N)
            print('%-62s %+.6f  z %+.2f' % (name, m, m / se))
    print()
    print('(4) doubled edge: E[(2|P_m - z_m| - theta_j) 1{J_m = j}] must be <= 0 (Lemma Y1.10 (b))')
    for name, (s, s2) in stats.items():
        if name.startswith('edge'):
            m = s / N
            se = math.sqrt(max(s2 / N - m * m, 1e-300) / N)
            print('%-48s %+.6f  (standard error %.6f)' % (name, m, se))


if __name__ == '__main__':
    main()
