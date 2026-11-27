# Lemma "deg": (1) all weight matrices with small integer entries for fixed neighbour structures,
# (2) local search over real weights for the largest value of  right side - left side,
# (3) neighbour structures from arbitrary rankings (each point has its own random order of the others).
import sys, time
import numpy as np
from numba import njit
from scipy.spatial import cKDTree
from revlib import max_tour, rhs_eval, ranks_from_dist, structure

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
BUDGET = float(sys.argv[2]) if len(sys.argv) > 2 else 300.0


@njit(cache=True)
def exhaust(n, q, tri, Vu, Vn3):
    """All symmetric matrices with entries in {0,..,q-1}.  Returns counts:
    total, violations (Lambda), violations (M), tight cases with Lambda > 0, controls 2Lambda, no tau, 2M."""
    npair = n * (n - 1) // 2
    pi = np.empty(npair, np.int64)
    pj = np.empty(npair, np.int64)
    k = 0
    for i in range(n):
        for j in range(i + 1, n):
            pi[k] = i
            pj[k] = j
            k += 1
    total = 1
    for k in range(npair):
        total *= q
    W = np.zeros((n, n))
    out = np.zeros(7, np.int64)
    for code in range(total):
        c = code
        tot = 0.0
        for k in range(npair):
            v = c % q
            c //= q
            W[pi[k], pj[k]] = v
            W[pj[k], pi[k]] = v
            tot += v
        lhs = tot - max_tour(W)
        sg, sL, sM, sN = rhs_eval(W, tri, Vu, Vn3)
        out[0] += 1
        if sg + sL > lhs + 1e-9:
            out[1] += 1
        if sg + sM > lhs + 1e-9:
            out[2] += 1
        if sL > 0 and abs(sg + sL - lhs) < 1e-9:
            out[3] += 1
        if sg + 2 * sL > lhs + 1e-9:
            out[4] += 1
        if sg + sN > lhs + 1e-9:
            out[5] += 1
        if sg + 2 * sM > lhs + 1e-9:
            out[6] += 1
    return out


@njit(cache=True)
def climb(n, tri, Vu, Vn3, seed, steps):
    np.random.seed(seed)
    W = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            W[i, j] = W[j, i] = np.random.random()
    def_best = -1e300
    best = def_best
    for it in range(steps + 1):
        if it > 0:
            i = np.random.randint(0, n)
            j = np.random.randint(0, n - 1)
            if j >= i:
                j += 1
            old = W[i, j]
            r = np.random.random()
            if r < 0.2:
                new = 0.0
            elif r < 0.5:
                a = np.random.randint(0, n)
                b = np.random.randint(0, n - 1)
                if b >= a:
                    b += 1
                new = W[a, b]
            elif r < 0.8:
                new = max(old + 0.1 * np.random.standard_normal(), 0.0)
            else:
                new = np.random.random()
            W[i, j] = W[j, i] = new
        tot = 0.0
        for a in range(n):
            for b in range(a + 1, n):
                tot += W[a, b]
        sg, sL, sM, sN = rhs_eval(W, tri, Vu, Vn3)
        v = sg + sL - (tot - max_tour(W))
        if v >= best:
            best = v
        elif it > 0:
            W[i, j] = W[j, i] = old
    return best


def random_structure(n, kind):
    """kind 0: whole planar set; 1: subset of a planar sample; 2: random symmetric matrix; 3: arbitrary rankings."""
    if kind == 0:
        P = rng.random((n, 2)) if rng.random() < 0.6 else np.column_stack([np.sort(rng.random(n)) * n, 0.2 * rng.standard_normal(n)])
        d = np.sqrt(((P[:, None] - P[None]) ** 2).sum(-1))
        return structure(ranks_from_dist(d), range(n))
    if kind == 1:
        big = rng.random((300, 2))
        dd, ii = cKDTree(big).query(big, k=12)
        R = ii[:, 1:]
        u = int(rng.integers(0, 300))
        if rng.random() < 0.5:
            X = [u] + [int(x) for x in R[u, : n - 1]]
        else:
            cand = [int(x) for x in R[u, :11]]
            X = [u] + [int(x) for x in rng.choice(cand, n - 1, replace=False)]
        return structure(R, X)
    N = int(rng.integers(n, n + 4))
    if kind == 2:
        A = rng.random((N, N))
        Dm = np.triu(A, 1)
        Dm = Dm + Dm.T
        R = ranks_from_dist(Dm)
    else:
        R = np.array([rng.permutation([x for x in range(N) if x != v]) for v in range(N)])
    X = [int(x) for x in rng.choice(N, n, replace=False)]
    return structure(R, X)


t0 = time.time()
names = ["whole planar", "planar subset", "random matrix", "arbitrary rankings"]
print("exhaustive: n, entries, structures, matrices, viol(Lambda), viol(M), tight, controls 2Lambda / no tau / 2M", flush=True)
plan = [(4, 4, 30), (5, 4, 40), (6, 2, 60), (6, 3, 3), (7, 2, 10)]
for kind in range(4):
    for n, q, reps in plan:
        if time.time() - t0 > 0.6 * BUDGET and (n, q) in ((6, 3), (7, 2)):
            continue
        acc = np.zeros(7, np.int64)
        nst = 0
        for _ in range(reps):
            tri, Vu, Vn3 = random_structure(n, kind)
            if Vu.shape[0] == 0:
                continue
            acc += exhaust(n, q, tri, Vu, Vn3)
            nst += 1
        print("%-19s n=%d entries 0..%d structures %3d matrices %10d | %6d %6d | tight %8d | %8d %8d %8d  [%.0fs]" % (
            names[kind], n, q - 1, nst, acc[0], acc[1], acc[2], acc[3], acc[4], acc[5], acc[6], time.time() - t0), flush=True)

print("local search for the largest right side minus left side (the lemma states <= 0):", flush=True)
worst = {k: -1e300 for k in range(4)}
cnt = {k: 0 for k in range(4)}
seed = 1
while time.time() - t0 < BUDGET:
    for kind in range(4):
        n = int(rng.integers(5, 9))
        tri, Vu, Vn3 = random_structure(n, kind)
        if Vu.shape[0] == 0:
            continue
        v = climb(n, tri, Vu, Vn3, seed, 3000)
        seed += 1
        cnt[kind] += 1
        worst[kind] = max(worst[kind], v)
for kind in range(4):
    print("%-19s searches %6d  largest value %.3e" % (names[kind], cnt[kind], worst[kind]))
print("seconds %.1f" % (time.time() - t0))
