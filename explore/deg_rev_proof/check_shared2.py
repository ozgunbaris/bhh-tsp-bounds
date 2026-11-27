# Structural facts used in Steps 2 to 4 of the proof of Lemma "deg", checked on planar samples:
#  (1) a pair lies in at most two triples of F+ (Lemma shared2 (a));
#  (2) a pair in two triples joins, in each of them, the vertex that is not closed to the near vertex (shared2 (b)),
#      so no "reserved pair" (a pair at the far vertex, or any pair of a closed triple) lies in two triples;
#  (3) a triple {u,p,z} of F+ with p in N3(u), z outside Q(u) has u not closed and z as far vertex (Step 4).
import sys, time
import numpy as np
from scipy.spatial import cKDTree

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
t0 = time.time()
tot = dict(samples=0, triples=0, closed=0, shared_pairs=0, bad1=0, bad2=0, step4_cases=0, bad3=0)
for rep in range(12):
    N = 200000
    kind = rep % 3
    if kind == 0:
        P = rng.random((N, 2)) * np.sqrt(N)
    elif kind == 1:
        cen = rng.random((N // 6, 2)) * np.sqrt(N)
        P = cen[rng.integers(0, N // 6, N)] + 0.3 * rng.standard_normal((N, 2))
    else:
        g = int(np.sqrt(N))
        P = np.array(np.meshgrid(np.arange(g), np.arange(g))).reshape(2, -1).T + 0.15 * rng.standard_normal((g * g, 2))
        N = P.shape[0]
    dd, ii = cKDTree(P).query(P, k=4)
    R = ii[:, 1:]
    N2 = [frozenset((int(R[v, 0]), int(R[v, 1]))) for v in range(N)]
    tri = {}
    for v in range(N):
        S = frozenset((v,)) | N2[v]
        if S in tri:
            continue
        cl = [x for x in S if N2[x] == S - {x}]
        if len(cl) >= 2:
            tri[S] = cl
    pairs = {}
    for S, cl in tri.items():
        s = sorted(S)
        for a in range(3):
            for b in range(a + 1, 3):
                pairs.setdefault((s[a], s[b]), []).append(S)
    tot["samples"] += 1
    tot["triples"] += len(tri)
    tot["closed"] += sum(1 for cl in tri.values() if len(cl) == 3)
    for (a, b), lst in pairs.items():
        if len(lst) >= 3:
            tot["bad1"] += 1
        if len(lst) == 2:
            tot["shared_pairs"] += 1
            for S in lst:
                cl = tri[S]
                if len(cl) != 2:
                    tot["bad2"] += 1
                    continue
                q = next(iter(S - set(cl)))
                others = sorted(cl, key=lambda x: np.hypot(*(P[x] - P[q])))
                near = others[0]
                if {a, b} != {q, near}:
                    tot["bad2"] += 1
    for S, cl in tri.items():
        for u in S:
            n3 = set(int(x) for x in R[u])
            rest = S - {u}
            inside = [x for x in rest if x in n3]
            outside = [x for x in rest if x not in n3]
            if len(inside) == 1 and len(outside) == 1:
                tot["step4_cases"] += 1
                z = outside[0]
                p = inside[0]
                ok = (u not in cl) and (z in cl) and (p in cl) and np.hypot(*(P[z] - P[u])) > np.hypot(*(P[p] - P[u]))
                if not ok:
                    tot["bad3"] += 1
print(tot, "seconds %.1f" % (time.time() - t0))
