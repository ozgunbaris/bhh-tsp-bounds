"""Pure-Python check (no numba, no phase-1 code) of the 5-point counterexample with the coordinates rounded to
6 decimals as printed in README.md: kappa = 0.54, c = -0.08, the five points form the whole point set."""
import itertools
import math

P = [(-0.124747, 1.540963), (0.917851, 1.626146), (1.311983, 0.149130), (0.208477, 0.190972),
     (2.491891, 2.085055)]
kappa, c, lam = 0.54, -0.08, 0.3
n = len(P)
dist = lambda a, b: math.hypot(P[a][0] - P[b][0], P[a][1] - P[b][1])
nbr = [sorted([v for v in range(n) if v != u], key=lambda v: dist(u, v)) for u in range(n)]
y = [kappa * dist(u, nbr[u][2]) + c / 2 for u in range(n)]
w = lambda a, b: max(y[a] + y[b] - dist(a, b), 0.0)
N2 = [set(nbr[u][:2]) for u in range(n)]
N3 = [nbr[u][:3] for u in range(n)]
ncl = lambda S: sum(1 for v in S if N2[v] == set(S) - {v})
Fp = [S for S in itertools.combinations(range(n), 3) if ncl(S) >= 2]
gam = {S: min(w(a, b) for a, b in itertools.combinations(S, 2)) for S in Fp}


def M(u):
    p = N3[u]
    return 0.5 * max(0.0, min(w(u, p[i]) - w(p[i], p[j]) for i in range(3) for j in range(3) if i != j))


def MfT(u):
    p = N3[u]
    out = []
    for i in range(3):
        tf = max([min(w(u, p[i]), w(p[i], p[j])) for j in range(3) if j != i and ncl((u, p[i], p[j])) >= 2],
                 default=0.0)
        r = N3[p[i]].index(u) + 1 if u in N3[p[i]] else 0
        th = 1.0 if r == 0 else min(1.0, max(0.0, 0.5 + lam * ((i + 1) - r)))
        out.append(th * (w(u, p[i]) - tf))
    return min(out)


groups = sorted({tuple(sorted([u] + N3[u])) for u in range(n)
                 if all(set(N3[x]) == set([u] + N3[u]) - {x} for x in [u] + N3[u])})
Delta = lambda G: min(w(q[0], q[1]) + w(q[1], q[2]) + w(q[2], q[3]) for q in itertools.permutations(G))
Lmin = min(sum(dist(o[i], o[(i + 1) % n]) for i in range(n))
           for o in ((0,) + q for q in itertools.permutations(range(1, n))))
present = 2 * sum(y) - sum(w(a, b) for a, b in itertools.combinations(range(n), 2)) + sum(gam.values())
gM = sum(Delta(G) - sum(gam[S] for S in Fp if set(S) <= set(G)) - sum(M(x) for x in G) for G in groups)
gQ = sum(Delta(G) - sum(gam[S] for S in Fp if set(S) <= set(G)) - sum(MfT(x) for x in G) for G in groups)
sM = sum(M(u) for u in range(n))
sQ = sum(MfT(u) for u in range(n))
print(f"closed groups {groups}, F+ triples {Fp}")
print("M:", [f"{M(u):.10f}" for u in range(n)])
print("MfT (lambda 0.3):", [f"{MfT(u):.10f}" for u in range(n)])
print(f"shortest tour                      {Lmin:.10f}")
print(f"present + M + W (paper)            {present + sM + gM:.10f}")
print(f"present + MfT + W_MfT              {present + sQ + gQ:.10f}")
print(f"present + MfT + W (naive joint)    {present + sQ + gM:.10f}   excess {present + sQ + gM - Lmin:.10f}")
