"""
Brute-force test of the combined inequality of Lemma deg (draft_section_degree.tex).

Statement.  X is a finite set of at least five points of a point set, H a closed tour through X, w >= 0 numbers
on the pairs of X.  F_X is the family of the triples with at least two closed vertices that lie in X, V_X the set
of the points u of X with Q(u) = {u} u N3(u) inside X.  Then
    (sum of w over the pairs outside H)  >=  sum_{S in F_X} gamma_S  +  sum_{u in V_X} Lr(u),
and the same with M(u) in the place of Lr(u), because M <= Lr.
Equivalent form that the script checks:  max_H sum_H w  <=  sum w - sum gamma - sum Lambda.

Part A (subsets): X is a subset of 5 to 10 points of a sample of 20000 points on a torus; closed vertices and
        N3 refer to the whole sample.
Part B (whole sets): X is a set of 5 to 9 points in the plane that is taken as the whole point set.
Weights:
  0  excesses of the radii kappa d3 + c/2, (kappa, c) from a list that contains (1/2, 0) and (0.54, -0.08),
  1  excesses of radii a(x) d3(x) with independent factors a(x) uniform in (0.3, 1.2),
  2  abstract matrices: independent integers 0..3 on all pairs,
  3  abstract matrices: independent 0/1 weights on all pairs,
  4  abstract matrices: uniform numbers on the structural pairs (the pairs from a point to its three nearest
     points and the pairs of the triples), 0 on all other pairs,
  5  abstract matrices: independent integers 0..2 on the structural pairs, 0 on all other pairs.
The largest tour weight is found by enumeration of all (m-1)!/2 closed tours for m <= 9 and by the dynamic
programme of Held and Karp for m = 10; for m <= 8 both methods run and must agree.
Controls that must fail (the script reports the number of violations of each, and stops with an error if a
control has no violation):
  W1  (1/2) min_i w(u,p_i): Lr without the subtraction of tau, which is also M without the subtraction of
      the excesses w(p_i,p_j),
  W2  Lr without the factor 1/2,
  W3  M without the factor 1/2,
  W5  the inequality of the lemma on whole sets of exactly four points.

Usage: python3 test_tours.py nsets_per_block seed
"""
import sys
import time
import itertools
import numpy as np
import numba as nb
from structlib import torus_sample, neighbours, family_plus, triples_by_point, terms_on_subset

TOL = 1e-9
NMODE = 6
KC = ((0.5, 0.0), (0.54, -0.08), (0.65, -0.10), (0.85, 0.0))
WNAMES = ['radii kappa d3 + c/2', 'radii a(x) d3(x)', 'integers 0..3 on all pairs', '0/1 on all pairs',
          'uniform on structural pairs', 'integers 0..2 on struct. pairs']


@nb.njit(cache=True)
def max_tour_enum(m, W):
    """Largest sum of W over the edges of a closed tour; all orders of the points 1..m-1 after the point 0."""
    perm = np.arange(m)
    cst = np.zeros(m, np.int64)
    best = -1e300
    count = 0
    k = m - 1
    while True:
        s = W[perm[m - 1], perm[0]]
        for i in range(m - 1):
            s += W[perm[i], perm[i + 1]]
        if s > best:
            best = s
        count += 1
        # next permutation of perm[1:], lexicographic
        i = m - 2
        while i >= 1 and perm[i] > perm[i + 1]:
            i -= 1
        if i < 1:
            break
        j = m - 1
        while perm[j] < perm[i]:
            j -= 1
        t = perm[i]; perm[i] = perm[j]; perm[j] = t
        a = i + 1
        b = m - 1
        while a < b:
            t = perm[a]; perm[a] = perm[b]; perm[b] = t
            a += 1
            b -= 1
    return best, count


@nb.njit(cache=True)
def max_tour_dp(m, W):
    """Held-Karp: largest sum of W over a closed tour through 0..m-1."""
    full = 1 << (m - 1)
    best = np.full((full, m - 1), -1e300)
    for j in range(m - 1):
        best[1 << j, j] = W[0, j + 1]
    for mask in range(1, full):
        for j in range(m - 1):
            if not (mask >> j) & 1:
                continue
            cur = best[mask, j]
            if cur < -1e299:
                continue
            for k in range(m - 1):
                if (mask >> k) & 1:
                    continue
                v = cur + W[j + 1, k + 1]
                nm = mask | (1 << k)
                if v > best[nm, k]:
                    best[nm, k] = v
    res = -1e300
    for j in range(m - 1):
        v = best[full - 1, j] + W[j + 1, 0]
        if v > res:
            res = v
    return res


def max_tour(m, W, cnt):
    if m <= 9:
        b, c_ = max_tour_enum(m, W)
        cnt[0] += c_ // 2
        if m <= 8:
            b2 = max_tour_dp(m, W)
            if abs(b - b2) > 1e-9:
                raise RuntimeError('enumeration and dynamic programme disagree')
        return b
    cnt[1] += 1
    return max_tour_dp(m, W)


def make_weights(mode, rng, m, D, d3X, supp):
    if mode == 0:
        kappa, c = KC[int(rng.integers(len(KC)))]
        y = kappa * d3X + 0.5 * c
        W = np.maximum(y[:, None] + y[None, :] - D, 0.0)
    elif mode == 1:
        y = rng.uniform(0.3, 1.2, m) * d3X
        W = np.maximum(y[:, None] + y[None, :] - D, 0.0)
    elif mode == 2:
        W = np.triu(rng.integers(0, 4, (m, m)).astype(float), 1)
        W = W + W.T
    elif mode == 3:
        W = np.triu(rng.integers(0, 2, (m, m)).astype(float), 1)
        W = W + W.T
    elif mode == 4:
        W = np.triu(rng.random((m, m)), 1) * supp
        W = W + W.T
    else:
        W = np.triu(rng.integers(0, 3, (m, m)).astype(float), 1) * supp
        W = W + W.T
    np.fill_diagonal(W, 0.0)
    return W


def support(X, loc, idx, by_point):
    m = len(X)
    supp = np.zeros((m, m))
    for g in X:
        g = int(g)
        for v in idx[g, 1:4]:
            if int(v) in loc:
                a, b = sorted((loc[g], loc[int(v)]))
                supp[a, b] = 1.0
        for S in by_point.get(g, ()):
            if all(v in loc for v in S):
                for a, b in itertools.combinations(sorted(loc[v] for v in S), 2):
                    supp[a, b] = 1.0
    return supp


def new_stat():
    return dict(sets=0, viol_lr=0, viol_m=0, minslack=1e9, pos_lr=0, pos_m=0, tight=0, w1=0, w2=0, w3=0,
                with_far=0, with_shared=0)


def check(st, X, loc, W, idx, by_point, cnt, far, shared):
    m = len(X)
    gsum, lr, ms, raw, nfull, tri = terms_on_subset(X, loc, W, idx, by_point)
    wmax = max_tour(m, W, cnt)
    sumw = W[np.triu_indices(m, 1)].sum()
    slack = sumw - gsum - lr - wmax
    st['sets'] += 1
    st['viol_lr'] += slack < -TOL
    st['viol_m'] += sumw - gsum - ms - wmax < -TOL
    st['minslack'] = min(st['minslack'], slack)
    st['pos_lr'] += lr > 1e-9
    st['pos_m'] += ms > 1e-9
    st['tight'] += (lr > 1e-9) and (slack < 1e-9)
    st['w1'] += sumw - gsum - raw - wmax < -TOL
    st['w2'] += sumw - gsum - 2.0 * lr - wmax < -TOL
    st['w3'] += sumw - gsum - 2.0 * ms - wmax < -TOL
    st['with_far'] += far
    st['with_shared'] += shared
    return slack


def far_and_shared(X, loc, idx, fam, by_point):
    """far: a triple of F_X through a pair {u,p}, p in N3(u), Q(u) in X, that does not lie in Q(u).
       shared: a pair of X that lies in two triples of F_X."""
    far = False
    pairs = {}
    for g in X:
        g = int(g)
        for S in by_point.get(g, ()):
            if not all(v in loc for v in S):
                continue
            for p in itertools.combinations(sorted(S), 2):
                pairs.setdefault(p, set()).add(S)
            nb_ = [int(v) for v in idx[g, 1:4]]
            if all(v in loc for v in nb_):
                Qs = set(nb_) | {g}
                if any(p in S for p in nb_) and not S <= Qs:
                    far = True
    shared = any(len(v) >= 2 for v in pairs.values())
    return far, shared


def main():
    nper = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 2611241
    rng = np.random.default_rng(seed)
    cnt = np.zeros(2, np.int64)
    t0 = time.time()
    statA = {mode: new_stat() for mode in range(NMODE)}
    statB = {mode: new_stat() for mode in range(NMODE)}
    stat4 = {mode: new_stat() for mode in range(NMODE)}
    # ---------------------------------------------------------------- Part A
    n0 = 20000
    for isamp in range(3):
        pts, side = torus_sample(n0, seed + 17 * isamp)
        dist, idx, tree = neighbours(pts, side, K=15)
        d3 = dist[:, 3].copy()
        fam = family_plus(idx)
        by_point = triples_by_point(fam)
        open_pts = []          # open vertices of triples with exactly two closed vertices
        for S, ncl in fam.items():
            if ncl == 2:
                for x in S:
                    if frozenset((x, int(idx[x, 1]), int(idx[x, 2]))) != S:
                        open_pts.append((x, S))
        for block in ('random', 'open', 'closed'):
            for _ in range(nper):
                m = int(rng.integers(5, 11))
                if block == 'random':
                    u = int(rng.integers(n0))
                    Xs = set(int(v) for v in idx[u, :4])
                elif block == 'open':
                    u, S = open_pts[int(rng.integers(len(open_pts)))]
                    Xs = set(int(v) for v in idx[u, :4]) | set(S)
                else:
                    S = list(fam.keys())[int(rng.integers(len(fam)))]
                    u = int(next(iter(S)))
                    Xs = set(S) | set(int(v) for v in idx[u, :4])
                cand = []
                for v in list(Xs):
                    cand.extend(int(z) for z in idx[v, 1:4])
                    for S2 in by_point.get(v, ()):
                        cand.extend(S2)
                rng.shuffle(cand)
                for z in cand + [int(z) for z in idx[u, 1:15]]:
                    if len(Xs) >= m:
                        break
                    Xs.add(int(z))
                if len(Xs) < 5 or len(Xs) > 10:
                    continue
                X = np.array(sorted(Xs), np.int64)
                m = len(X)
                loc = {int(g): i for i, g in enumerate(X)}
                P = pts[X] - pts[X[0]]
                P -= side * np.round(P / side)
                D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(axis=2))
                supp = support(X, loc, idx, by_point)
                far, shared = far_and_shared(X, loc, idx, fam, by_point)
                for mode in range(NMODE):
                    W = make_weights(mode, rng, m, D, d3[X], supp)
                    check(statA[mode], X, loc, W, idx, by_point, cnt, far, shared)
            print('part A sample %d block %s done, %.0f s' % (isamp, block, time.time() - t0), flush=True)
    # ---------------------------------------------------------------- Part B and control W5
    for m in (4, 5, 6, 7, 8, 9):
        nsets = 3 * nper if m <= 7 else nper
        for it in range(nsets):
            kind = it % 3
            if kind == 0:
                P = rng.random((m, 2))
            elif kind == 1:
                cen = rng.random((2, 2))
                P = cen[rng.integers(0, 2, m)] + 0.12 * rng.standard_normal((m, 2))
            else:
                # two close pairs near a fifth point: triples with a common pair and far vertices
                base = np.array([[0.0, 0.0], [0.5, 0.05], [0.56, -0.02], [-0.45, 0.1], [-0.52, 0.02], [0.05, 0.9],
                                 [0.1, -0.8], [0.9, 0.7], [-0.9, -0.6]])
                P = base[:m] + 0.08 * rng.standard_normal((m, 2))
            dist, idx, _ = neighbours(P, None, K=3)
            d3 = dist[:, 3].copy()
            fam = family_plus(idx)
            by_point = triples_by_point(fam)
            X = np.arange(m)
            loc = {i: i for i in range(m)}
            D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(axis=2))
            supp = support(X, loc, idx, by_point)
            far, shared = far_and_shared(X, loc, idx, fam, by_point)
            for mode in range(NMODE):
                for rep in range(4 if mode >= 2 else 1):
                    W = make_weights(mode, rng, m, D, d3, supp)
                    if m == 4:
                        gsum, lr, ms, raw, nfull, tri = terms_on_subset(X, loc, W, idx, by_point)
                        b = max(W[0, 1] + W[1, 2] + W[2, 3] + W[3, 0], W[0, 1] + W[1, 3] + W[3, 2] + W[2, 0],
                                W[0, 2] + W[2, 1] + W[1, 3] + W[3, 0])
                        sumw = W[np.triu_indices(4, 1)].sum()
                        st = stat4[mode]
                        st['sets'] += 1
                        st['viol_lr'] += sumw - gsum - lr - b < -TOL
                        st['viol_m'] += sumw - gsum - ms - b < -TOL
                    else:
                        check(statB[mode], X, loc, W, idx, by_point, cnt, far, shared)
        print('part B, sets of %d points done, %.0f s' % (m, time.time() - t0), flush=True)
    print('closed tours enumerated: %d; sets solved by the dynamic programme alone: %d' % (cnt[0], cnt[1]))
    bad = 0
    ctrl = np.zeros(3, np.int64)
    for name, stat in (('A (subsets of a sample)', statA), ('B (whole sets)', statB)):
        for mode in range(NMODE):
            st = stat[mode]
            print('part %s, %-28s: %d sets, violations with Lr %d, with M %d, smallest slack %.3e; Lr > 0 in %d sets '
                  '(slack 0 in %d), M > 0 in %d; sets with a far triple %d, with a shared pair %d; '
                  'controls violated: W1 %d, W2 %d, W3 %d'
                  % (name, WNAMES[mode], st['sets'], st['viol_lr'], st['viol_m'], st['minslack'], st['pos_lr'],
                     st['tight'], st['pos_m'], st['with_far'], st['with_shared'], st['w1'], st['w2'], st['w3']))
            bad += st['viol_lr'] + st['viol_m']
            ctrl += np.array([st['w1'], st['w2'], st['w3']])
    w5 = sum(stat4[mode]['viol_lr'] for mode in range(NMODE))
    w5m = sum(stat4[mode]['viol_m'] for mode in range(NMODE))
    n4 = sum(stat4[mode]['sets'] for mode in range(NMODE))
    print('control W5 (whole sets of four points): %d weightings, violations with Lr %d, with M %d' % (n4, w5, w5m))
    print('total violations of the lemma: %d' % bad)
    print('violations of the controls W1, W2, W3: %d %d %d' % tuple(ctrl))
    if bad > 0:
        print('RESULT: FAIL (the lemma is violated)')
        sys.exit(1)
    if np.any(ctrl == 0) or w5 == 0:
        print('RESULT: FAIL (a control was not violated, so the test has no power for it)')
        sys.exit(1)
    print('RESULT: PASS')


if __name__ == '__main__':
    main()
