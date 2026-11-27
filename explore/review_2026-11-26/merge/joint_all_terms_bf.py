"""
Independent brute-force test of the merged tour inequality planned for the next version of paper/bhh_bounds.tex:

  for every closed tour H through a finite set X with |X| >= 5,
    sum_{e not in H} w(e) + sum_{e in H} z(e)
        >= sum_{S in F+_X} gamma_S + sum_{G in G_X} Delta'(G) + sum_{u in V°_X} M(u) + (1/2) sum_{x in X} A_X(x)   (*)

  (third sum of eq:four bounded by Theorem "joint" of explore/joint_lemma/prover_B/joint_lemma.tex, fourth sum by
  Lemma lem:gaps of the paper).  With w = (y_u + y_v - l)_+ and z = (l - y_u - y_v)_+ the left side equals
  len(H) - 2 sum y + sum_all w, so (*) for the shortest tour is the length form of the merged bound.

Written from the definitions of the paper (Definitions def:main, def:open2, Section sec:gaps) and of the drafts
(explore/deg_impl/draft_section_degree.tex Definition def:deg; explore/g4_impl/draft_section_groups.tex
Definitions def:group, def:Delta4).  No code is imported from the project.

The minimum of the left side of (*) over all tours is computed exactly by dynamic programming over subsets
(Held-Karp) with edge costs z(e) - w(e); the left side is sum_all w + min_H sum_{e in H} (z(e) - w(e)).

Modes of the weights:
  tied  : w and z from potentials y and lengths l (geometric y = kappa d3 + c/2, or random y)
  indep : w >= 0 and z >= 0 drawn independently on every pair (both may be positive on the same pair)

Controls that must fail in some instances:
  ctrl_naive : M(u) for all u in V_X (group points included)          [known false, explore/joint_lemma/naive]
  ctrl_gap1  : sum A_X(x) without the factor 1/2
  ctrl_M2    : 2 M(u) in the place of M(u)

usage: python3 joint_all_terms_bf.py <family> <count> <seed>
  family: poisson | planted | abstract
"""
import sys, os, json, math, time, itertools
import numpy as np
from numba import njit

KAPPA = 0.54
MMAX = int(os.environ.get("BF_MMAX", "9"))
C = -0.08


@njit(cache=True)
def tour_min(cost):
    """minimum of sum_{e in H} cost(e) over the closed tours H through the m points (m >= 3)"""
    m = cost.shape[0]
    full = 1 << m
    INF = 1e300
    dp = np.full((full, m), INF)
    dp[1, 0] = 0.0
    for S in range(1, full):
        if not (S & 1):
            continue
        for j in range(m):
            v = dp[S, j]
            if v >= INF:
                continue
            for k in range(1, m):
                if S & (1 << k):
                    continue
                T = S | (1 << k)
                nv = v + cost[j, k]
                if nv < dp[T, k]:
                    dp[T, k] = nv
    best = INF
    for j in range(1, m):
        v = dp[full - 1, j] + cost[j, 0]
        if v < best:
            best = v
    return best


def structures(L):
    """neighbour sets, F+ and closed groups of a universe with length matrix L (distinct lengths)"""
    n = L.shape[0]
    order = [list(np.argsort(L[i])) for i in range(n)]
    for i in range(n):
        order[i] = [j for j in order[i] if j != i]
    N2 = [frozenset(order[i][:2]) for i in range(n)]
    N3 = [frozenset(order[i][:3]) for i in range(n)]
    Fp = set()
    for v in range(n):
        S = frozenset([v]) | N2[v]
        closed = sum(1 for x in S if N2[x] == S - {x})
        if closed >= 2:
            Fp.add(S)
    groups = set()
    for v in range(n):
        G = frozenset([v]) | N3[v]
        if all(frozenset([x]) | N3[x] == G for x in G):
            groups.add(G)
    return N2, N3, Fp, groups


PATHS4 = []
for perm in itertools.permutations(range(4)):
    if perm[0] < perm[-1]:
        PATHS4.append(perm)
assert len(PATHS4) == 12


def terms(X, N3, Fp, groups, W, Z):
    """right-side terms of (*) for the window X (list of universe indices); W, Z dicts of the pair weights"""
    Xs = frozenset(X)
    def w(a, b):
        return W[(a, b) if a < b else (b, a)]
    def z(a, b):
        return Z[(a, b) if a < b else (b, a)]
    FX = [S for S in Fp if S <= Xs]
    GX = [G for G in groups if G <= Xs]
    Y = frozenset().union(*GX) if GX else frozenset()
    gam = {}
    for S in FX:
        a, b, c = sorted(S)
        gam[S] = min(w(a, b), w(a, c), w(b, c))
    sum_gam = sum(gam.values())
    sum_dp = 0.0
    for G in GX:
        pts = sorted(G)
        g = min(sum(w(pts[p[i]], pts[p[i + 1]]) for i in range(3)) for p in PATHS4)
        inner = 0.0
        for S in Fp:
            if S <= G:
                a, b, c = sorted(S)
                inner += min(w(a, b), w(a, c), w(b, c))
        dpg = g - inner
        if dpg < -1e-12:
            raise RuntimeError("Delta' negative: %r" % dpg)
        sum_dp += dpg
    V = [u for u in X if (frozenset([u]) | N3[u]) <= Xs]
    sum_M_out = 0.0; sum_M_all = 0.0; sum_L_out = 0.0
    for u in V:
        nb = sorted(N3[u])
        mm = min(w(u, p) - w(p, q) for p in nb for q in nb if p != q)
        Mu = 0.5 * max(0.0, mm)
        Q = frozenset([u]) | N3[u]
        lam = min(w(u, p) - max([0.0] + [min(w(*sorted(S)[0:2]), w(sorted(S)[0], sorted(S)[2]), w(sorted(S)[1], sorted(S)[2]))
                                       for S in Fp if (u in S and p in S and S <= Q)]) for p in nb)
        Lu = 0.5 * lam
        if Lu < Mu - 1e-12:
            raise RuntimeError("Lambda < M")
        sum_M_all += Mu
        if u not in Y:
            sum_M_out += Mu
            sum_L_out += Lu
    A = 0.0
    for x in X:
        zs = sorted(z(x, xp) for xp in X if xp != x)
        A += zs[0] + zs[1]
    return dict(gam=sum_gam, dp=sum_dp, M_out=sum_M_out, M_all=sum_M_all, L_out=sum_L_out, A=A,
                nF=len(FX), nG=len(GX), nV=len(V), nY=len(Y))


def left_min(X, W, Z):
    m = len(X)
    cost = np.zeros((m, m))
    tot_w = 0.0
    for i in range(m):
        for j in range(i + 1, m):
            a, b = X[i], X[j]
            key = (a, b) if a < b else (b, a)
            cost[i, j] = cost[j, i] = Z[key] - W[key]
            tot_w += W[key]
    return tot_w + tour_min(cost)


def universe(family, rng):
    if family == "poisson":
        side = rng.uniform(6.0, 10.0)
        n = rng.poisson(side * side)
        P = rng.uniform(0.0, side, (max(n, 12), 2))
    elif family == "planted":
        pts = []
        side = 8.0
        for _ in range(rng.integers(2, 6)):
            c = rng.uniform(1.0, side - 1.0, 2)
            s = rng.uniform(0.15, 0.6)
            pts.extend(list(c + s * rng.normal(size=(4, 2))))
            if rng.random() < 0.7:
                # a close pair near a group point: a triple of F+ with its open vertex in the group
                d = rng.normal(size=2); d /= np.linalg.norm(d)
                q = pts[-1 - rng.integers(0, 4)]
                base = q + d * rng.uniform(0.8, 1.6) * s * 2
                pts.append(base); pts.append(base + rng.normal(size=2) * 0.15 * s)
        n_bg = rng.poisson(side * side * rng.uniform(0.2, 0.8))
        pts.extend(list(rng.uniform(0.0, side, (n_bg, 2))))
        P = np.array(pts)
    else:
        return None
    D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1))
    np.fill_diagonal(D, np.inf)
    return D


def abstract_universe(rng):
    n = int(rng.integers(8, 13))
    L = rng.uniform(0.5, 1.5, (n, n))
    L = np.triu(L, 1); L = L + L.T
    # planted groups: small lengths inside random 4-sets
    for _ in range(rng.integers(0, 3)):
        G = rng.choice(n, 4, replace=False)
        for a in G:
            for b in G:
                if a < b:
                    L[a, b] = L[b, a] = rng.uniform(0.05, 0.45)
    np.fill_diagonal(L, np.inf)
    return L


def main():
    family = sys.argv[1]; count = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    stats = dict(windows=0, with_group=0, with_V_group=0, with_tri_one_point=0, pos_gap=0, pos_M=0)
    checks = ["main_M", "main_L", "ctrl_naive", "ctrl_gap1", "ctrl_M2", "length_form"]
    fails = {k: 0 for k in checks}
    worst = {k: -1e300 for k in checks}
    examples = {}
    t0 = time.time()
    while stats["windows"] < count:
        L = abstract_universe(rng) if family == "abstract" else universe(family, rng)
        n = L.shape[0]
        N2, N3, Fp, groups = structures(L)
        d3 = np.array([np.sort(L[i][np.isfinite(L[i])])[2] for i in range(n)])
        for _rep in range(6):
            if stats["windows"] >= count:
                break
            m = int(rng.integers(5, MMAX + 1))
            if m > n:
                continue
            if rng.random() < 0.5 and groups:
                G = sorted(list(groups))[rng.integers(0, len(groups))]
                seed_pt = sorted(G)[rng.integers(0, 4)]
            else:
                seed_pt = int(rng.integers(0, n))
            near = list(np.argsort(L[seed_pt]))
            near = [j for j in near if j != seed_pt]
            pool = [seed_pt] + near[:m + 3]
            if rng.random() < 0.5:
                X = pool[:m]
            else:
                X = [seed_pt] + list(rng.choice(pool[1:], m - 1, replace=False))
            X = [int(x) for x in X]
            mode = "tied" if rng.random() < 0.7 else "indep"
            if mode == "tied":
                if family != "abstract" and rng.random() < 0.6:
                    y = KAPPA * d3 + C / 2
                else:
                    y = d3 * rng.uniform(0.2, 0.9, n) + rng.uniform(-0.3, 0.3, n)
            W = {}; Z = {}
            for i in range(len(X)):
                for j in range(i + 1, len(X)):
                    a, b = sorted((X[i], X[j]))
                    if mode == "tied":
                        e = y[a] + y[b] - L[a, b]
                        W[(a, b)] = max(e, 0.0); Z[(a, b)] = max(-e, 0.0)
                    else:
                        W[(a, b)] = 0.0 if rng.random() < 0.3 else float(rng.integers(0, 4)) if rng.random() < 0.5 else rng.uniform(0, 2)
                        Z[(a, b)] = 0.0 if rng.random() < 0.3 else float(rng.integers(0, 4)) if rng.random() < 0.5 else rng.uniform(0, 2)
            # weights on pairs inside Q(u) for u in V_X are needed; all pairs of X are present
            tm = terms(X, N3, Fp, groups, W, Z)
            lhs = left_min(X, W, Z)
            stats["windows"] += 1
            stats["with_group"] += tm["nG"] > 0
            stats["with_V_group"] += tm["nG"] > 0 and tm["M_all"] > tm["M_out"] + 1e-12
            stats["pos_gap"] += tm["A"] > 0
            stats["pos_M"] += tm["M_out"] > 0
            Xs = frozenset(X)
            if any(len(S & G) == 1 for S in Fp if S <= Xs for G in groups if G <= Xs):
                stats["with_tri_one_point"] += 1
            base = tm["gam"] + tm["dp"]
            rhs = {"main_M": base + tm["M_out"] + 0.5 * tm["A"],
                   "main_L": base + tm["L_out"] + 0.5 * tm["A"],
                   "ctrl_naive": base + tm["M_all"] + 0.5 * tm["A"],
                   "ctrl_gap1": base + tm["M_out"] + tm["A"],
                   "ctrl_M2": base + 2 * tm["M_out"] + 0.5 * tm["A"]}
            if mode == "tied":
                # length form: L(X) >= 2 sum y - sum w + rhs
                mlen = len(X)
                cost = np.zeros((mlen, mlen))
                for i in range(mlen):
                    for j in range(i + 1, mlen):
                        cost[i, j] = cost[j, i] = L[X[i], X[j]]
                LX = tour_min(cost)
                rhs_len = 2 * sum(y[x] for x in X) - sum(W.values()) + rhs["main_M"]
                deficit = rhs_len - LX
                worst["length_form"] = max(worst["length_form"], deficit)
                if deficit > 1e-9:
                    fails["length_form"] += 1
                    examples.setdefault("length_form", dict(X=X, deficit=deficit))
            for k, r in rhs.items():
                deficit = r - lhs
                worst[k] = max(worst[k], deficit)
                if deficit > 1e-9:
                    fails[k] += 1
                    if k not in examples:
                        examples[k] = dict(mode=mode, m=len(X), deficit=deficit, terms=tm, lhs=lhs)
    out = dict(family=family, count=count, seed=seed, seconds=round(time.time() - t0, 1), stats=stats,
               failures=fails, largest_deficit=worst, first_failure=examples)
    os.makedirs("logs", exist_ok=True)
    fn = "logs/joint_all_terms_%s_%d_%d.json" % (family, count, seed)
    with open(fn, "w") as f:
        json.dump(out, f, indent=1, default=str)
    print(json.dumps(dict(family=family, count=count, seed=seed, seconds=out["seconds"], stats=stats,
                          failures=fails, largest_deficit={k: float("%.3g" % v) for k, v in worst.items()}), indent=None, default=str))


if __name__ == "__main__":
    main()
