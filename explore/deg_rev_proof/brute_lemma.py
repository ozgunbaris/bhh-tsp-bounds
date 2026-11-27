# Brute-force test of inequality (deg) of Lemma "deg": for the tour of largest weight,
#   sum_{pairs outside H} w  >=  sum_{S in F+_X} gamma_S + sum_{u in V_X} Lambda(u).
# Controls: Lambda without 1/2, Lambda without tau, M without 1/2, sets of four points.
import sys, time, itertools
import numpy as np
from scipy.spatial import cKDTree
from revlib import max_tour, rhs_eval, ranks_from_dist, structure, excess

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 20261124)
BUDGET = float(sys.argv[2]) if len(sys.argv) > 2 else 240.0
TOL = 1e-9


def enum_max(W):
    n = W.shape[0]
    best = -1e300
    for perm in itertools.permutations(range(1, n)):
        if perm[0] > perm[-1]:
            continue
        s = W[0, perm[0]] + W[perm[-1], 0]
        for a, b in zip(perm[:-1], perm[1:]):
            s += W[a, b]
        best = max(best, s)
    return best


# ---------------------------------------------------------------- point sets
def gen_uniform(n):
    return rng.random((n, 2))


def gen_cluster(n):
    k = rng.integers(1, 4)
    cen = rng.random((k, 2)) * rng.choice([0.3, 1.0, 3.0])
    sig = rng.choice([0.01, 0.05, 0.2])
    return cen[rng.integers(0, k, n)] + sig * rng.standard_normal((n, 2))


def gen_lattice(n):
    kind = rng.integers(0, 2)
    pts = []
    for i in range(4):
        for j in range(4):
            if kind == 0:
                pts.append((i, j))
            else:
                pts.append((i + 0.5 * j, j * np.sqrt(3) / 2))
    pts = np.array(pts, float)
    idx = rng.choice(len(pts), n, replace=False)
    return pts[idx] + rng.choice([1e-6, 1e-3, 0.03, 0.1]) * rng.standard_normal((n, 2))


def gen_neardeg(n):
    kind = rng.integers(0, 5)
    eps = rng.choice([1e-7, 1e-4, 1e-2])
    if kind == 0:  # nearly collinear
        P = np.column_stack([np.sort(rng.random(n)) * n, eps * rng.standard_normal(n)])
    elif kind == 1:  # nearly equilateral triangle and satellites
        tri = np.array([[0, 0], [1, 0], [0.5, np.sqrt(3) / 2]])
        r = rng.choice([0.6, 1.0, 1.5, 2.5])
        ang = rng.random(n - 3) * 2 * np.pi
        sat = np.array([0.5, 0.2887]) + r * rng.uniform(0.8, 1.2, (n - 3, 1)) * np.column_stack([np.cos(ang), np.sin(ang)])
        P = np.vstack([tri, sat]) + eps * rng.standard_normal((n, 2))
    elif kind == 2:  # tight pairs
        cen = rng.random(((n + 1) // 2, 2)) * 2
        P = np.repeat(cen, 2, axis=0)[:n] + 0.05 * rng.standard_normal((n, 2))
    elif kind == 3:  # regular polygon with centre
        ang = 2 * np.pi * np.arange(n - 1) / (n - 1)
        P = np.vstack([np.column_stack([np.cos(ang), np.sin(ang)]), [[0, 0]]]) + eps * rng.standard_normal((n, 2))
    else:  # two triangles facing each other
        a = np.array([[0, 0], [1, 0], [0.5, 0.8]])
        g = rng.choice([0.9, 1.1, 1.4])
        P = np.vstack([a, a * [1, -1] + [0.5 * rng.random(), -g], rng.random((max(n - 6, 0), 2)) * 3 - 1])[:n]
        if P.shape[0] < n:
            P = np.vstack([P, rng.random((n - P.shape[0], 2)) * 3 - 1])
        P = P + eps * rng.standard_normal((n, 2))
    return P


GENS = [("uniform", gen_uniform), ("cluster", gen_cluster), ("lattice", gen_lattice), ("neardeg", gen_neardeg)]
KC = [(0.5, 0.0), (0.54, -0.08), (0.555, -0.12), (0.8, 0.0), (1.0, -0.2), (1.5, -0.3), (3.0, 0.0)]


def weight_sets(P, d3, tri, Vu, Vn3):
    """Yields (name, W) for one structure."""
    n = P.shape[0]
    for kap, c in KC:
        W, _ = excess(P, kap * d3 + c / 2)
        yield "exc(%g,%g)" % (kap, c), W
    sc = np.sqrt(((P - P.mean(0)) ** 2).sum(1).mean()) + 1e-12
    W, _ = excess(P, rng.random(n) * sc * rng.choice([0.5, 1, 2, 4]))
    yield "exc(random y)", W
    for name in ("uniform", "int0-3", "01", "nearheavy"):
        if name == "uniform":
            A = rng.random((n, n))
        elif name == "int0-3":
            A = rng.integers(0, 4, (n, n)).astype(float)
        elif name == "01":
            A = (rng.random((n, n)) < rng.choice([0.3, 0.5, 0.8])).astype(float)
        else:
            A = 0.2 * rng.random((n, n))
            for i in range(Vu.shape[0]):
                for a in range(3):
                    A[Vu[i], Vn3[i, a]] = A[Vn3[i, a], Vu[i]] = 0.5 + rng.random()
        W = np.triu(A, 1)
        W = W + W.T
        yield name, W


stats = {}


def record(tag, W, tri, Vu, Vn3):
    n = W.shape[0]
    tot = np.triu(W, 1).sum()
    lhs = tot - max_tour(W)
    sg, sL, sM, sN = rhs_eval(W, tri, Vu, Vn3)
    st = stats.setdefault(tag, dict(n=0, nontriv=0, tight=0, minslack=1e300, v_lam=0, v_M=0, c_lam2=0, c_notau=0, c_M2=0, worst=None))
    st["n"] += 1
    if sL > 1e-12:
        st["nontriv"] += 1
    slack = lhs - sg - sL
    if slack < st["minslack"]:
        st["minslack"] = slack
    if abs(slack) <= 1e-9 and sL > 1e-12:
        st["tight"] += 1
    if slack < -TOL:
        st["v_lam"] += 1
        if st["worst"] is None or slack < st["worst"][0]:
            st["worst"] = (slack, W.copy(), tri.copy(), Vu.copy(), Vn3.copy())
    if lhs - sg - sM < -TOL:
        st["v_M"] += 1
    if lhs - sg - 2 * sL < -TOL:
        st["c_lam2"] += 1
    if lhs - sg - sN < -TOL:
        st["c_notau"] += 1
    if lhs - sg - 2 * sM < -TOL:
        st["c_M2"] += 1


t0 = time.time()
# ---- 0. Held-Karp against explicit enumeration of all tours
bad = 0
ntours = 0
for _ in range(1500):
    n = int(rng.integers(4, 9))
    A = rng.random((n, n))
    W = np.triu(A, 1)
    W = W + W.T
    if abs(max_tour(W) - enum_max(W)) > 1e-12:
        bad += 1
    ntours += int(np.prod(np.arange(1, n))) // 2
print("Held-Karp vs enumeration: %d mismatches in 1500 sets (%d tours enumerated)" % (bad, ntours), flush=True)

# ---- 1. whole sets (the point set is X itself), n = 5..9, and controls with n = 4
phase_end = t0 + 0.45 * BUDGET
it = 0
while time.time() < phase_end:
    it += 1
    for gname, gen in GENS:
        for n in (4, 5, 6, 7, 8, 9):
            P = gen(n)
            _, d = excess(P, np.zeros(n))
            if np.unique(np.round(d[np.triu_indices(n, 1)], 13)).size < n * (n - 1) // 2:
                continue  # not in general position
            R = ranks_from_dist(d)
            d3 = d[np.arange(n), R[:, 2]]
            tri, Vu, Vn3 = structure(R, range(n))
            for wname, W in weight_sets(P, d3, tri, Vu, Vn3):
                wn = wname if not wname.startswith("exc(") or wname == "exc(random y)" else "exc(kappa,c)"
                record(("whole", "n=4" if n == 4 else "n>=5", gname, wn), W, tri, Vu, Vn3)

# ---- 2. subsets of a large sample; closedness, N3 and d3 refer to the large sample
phase_end = t0 + 0.8 * BUDGET
while time.time() < phase_end:
    N = 4000
    kind = rng.integers(0, 3)
    if kind == 0:
        big = rng.random((N, 2)) * np.sqrt(N)
    elif kind == 1:
        cen = rng.random((N // 8, 2)) * np.sqrt(N)
        big = cen[rng.integers(0, N // 8, N)] + 0.35 * rng.standard_normal((N, 2))
    else:
        g = int(np.sqrt(N))
        big = np.array([(i, j) for i in range(g) for j in range(g)], float)[:N] + 0.2 * rng.standard_normal((g * g, 2))
        N = big.shape[0]
    tree = cKDTree(big)
    dd, ii = tree.query(big, k=12)
    R = ii[:, 1:]
    d3 = dd[:, 3]
    for _ in range(400):
        n = int(rng.integers(4, 10))
        u = int(rng.integers(0, N))
        mode = rng.integers(0, 4)
        if mode == 0:  # centre and nearest points
            X = [u] + [int(x) for x in R[u, : n - 1]]
        elif mode == 1:  # breadth-first search in the graph of three nearest points
            X = [u]
            q = 0
            while len(X) < n and q < len(X):
                for x in R[X[q], :3]:
                    if int(x) not in X and len(X) < n:
                        X.append(int(x))
                q += 1
            if len(X) < n:
                X = [u] + [int(x) for x in R[u, : n - 1]]
        elif mode == 2:  # random walk on nearest points
            X = [u]
            cur = u
            tries = 0
            while len(X) < n and tries < 200:
                tries += 1
                cur = int(R[cur, rng.integers(0, 4)])
                if cur not in X:
                    X.append(cur)
            if len(X) < n:
                continue
        else:  # nearest points with random deletions
            cand = [u] + [int(x) for x in R[u, :11]]
            X = [u] + [int(x) for x in rng.choice(cand[1:], n - 1, replace=False)]
        P = big[X]
        tri, Vu, Vn3 = structure(R, X)
        for wname, W in weight_sets(P, d3[X], tri, Vu, Vn3):
            wn = wname if not wname.startswith("exc(") or wname == "exc(random y)" else "exc(kappa,c)"
            record(("subset", "n=4" if n == 4 else "n>=5", ("unif", "clust", "grid")[kind], wn), W, tri, Vu, Vn3)

# ---- 3. abstract instances: a symmetric matrix of random numbers in the place of the distances
while time.time() < t0 + BUDGET:
    N = int(rng.integers(5, 13))
    A = rng.random((N, N))
    Dm = np.triu(A, 1)
    Dm = Dm + Dm.T
    R = ranks_from_dist(Dm)
    for _ in range(6):
        n = int(rng.integers(4, min(N, 9) + 1))
        X = [int(x) for x in rng.choice(N, n, replace=False)]
        tri, Vu, Vn3 = structure(R, X)
        for name in ("uniform", "int0-3", "01", "nearheavy"):
            if name == "uniform":
                B = rng.random((n, n))
            elif name == "int0-3":
                B = rng.integers(0, 4, (n, n)).astype(float)
            elif name == "01":
                B = (rng.random((n, n)) < rng.choice([0.3, 0.5, 0.8])).astype(float)
            else:
                B = 0.2 * rng.random((n, n))
                for i in range(Vu.shape[0]):
                    for a in range(3):
                        B[Vu[i], Vn3[i, a]] = B[Vn3[i, a], Vu[i]] = 0.5 + rng.random()
            W = np.triu(B, 1)
            W = W + W.T
            record(("abstract", "n=4" if n == 4 else "n>=5", "randmatrix", name), W, tri, Vu, Vn3)

print("%-55s %8s %8s %6s %11s | %6s %6s | %7s %7s %6s" % ("class", "sets", "Lam>0", "tight", "min slack", "v(Lam)", "v(M)", "c:2Lam", "c:notau", "c:2M"))
tot = dict(n=0, v_lam=0, v_M=0, c_lam2=0, c_notau=0, c_M2=0)
tot4 = dict(n=0, v_lam=0, v_M=0)
for tag in sorted(stats):
    st = stats[tag]
    print("%-55s %8d %8d %6d %11.3e | %6d %6d | %7d %7d %6d" % ("/".join(tag), st["n"], st["nontriv"], st["tight"], st["minslack"], st["v_lam"], st["v_M"], st["c_lam2"], st["c_notau"], st["c_M2"]))
    if tag[1] == "n>=5":
        for k in tot:
            tot[k] += st[k]
    else:
        for k in tot4:
            tot4[k] += st[k]
print("TOTAL n>=5:", tot)
print("TOTAL n=4 (control, violations expected):", tot4)
for tag in sorted(stats):
    st = stats[tag]
    if st["worst"] is not None and tag[1] == "n>=5":
        print("VIOLATION in", tag, "slack", st["worst"][0])
        print(repr(st["worst"][1:]))
print("seconds %.1f" % (time.time() - t0))
