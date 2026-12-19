"""Counterexample to the naive joint use (paper's W, which subtracts M(G), together with MfT at the group points)
with the paper's potentials y = 0.54 d3 + c/2, c = -0.08, on a whole set (cX = X); checked again here by a
pure-Python computation from the definitions (all tours enumerated).
usage: python3 find_example.py npz_of_mode_B seed lam_index"""
import sys
import itertools
import numpy as np
from tour_tests import NAMES, LAMS, TOL, run_plane

fn, seed, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
f = np.load(fn)
res, meta = f['res'], f['meta']
R = {nm: res[:, j] for j, nm in enumerate(NAMES)}
base = 2 * R['sumy'] - R['sumw']
WM = R['Dp'] - R['MG']
d = base + R['Fp'] + R[f'Q_{k}'] + WM - R['Lmin']
cand = np.flatnonzero((d > TOL) & (meta[:, 2] == 0))
# prefer small sets with a large violation
cand = cand[np.lexsort((-d[cand], meta[cand, 0]))]
idx = int(cand[0])
print(f"{len(np.flatnonzero((d > TOL) & (meta[:, 2] == 0)))} P0 sets violate; chosen set {idx}: |X| = {int(meta[idx, 0])}, "
      f"violation {d[idx]:.6e}")
_, _, _, kept = run_plane('B', idx + 1, seed, keep={idx})
P, nX, y, W, nb3 = kept[idx]
lam = LAMS[k]

# ---- pure-Python recomputation from the definitions ----
n = len(P)
dist = lambda a, b: float(np.hypot(*(P[a] - P[b])))
nbr = [sorted([v for v in range(n) if v != u], key=lambda v: dist(u, v)) for u in range(n)]
d3 = [dist(u, nbr[u][2]) for u in range(n)]
yy = [0.54 * d3[u] - 0.04 for u in range(n)]
w = lambda a, b: max(yy[a] + yy[b] - dist(a, b), 0.0)
N2 = [set(nbr[u][:2]) for u in range(n)]
N3 = [nbr[u][:3] for u in range(n)]


def nclosed(S):
    return sum(1 for v in S if N2[v] == set(S) - {v})


Fp = [S for S in itertools.combinations(range(nX), 3) if nclosed(S) >= 2]
gam = {S: min(w(S[0], S[1]), w(S[0], S[2]), w(S[1], S[2])) for S in Fp}


def M(u):
    p = N3[u]
    return 0.5 * max(0.0, min(w(u, p[i]) - w(p[i], p[j]) for i in range(3) for j in range(3) if i != j))


def MfT(u):
    p = N3[u]
    vals = []
    for i in range(3):
        tf = max([min(w(u, p[i]), w(p[i], p[j])) for j in range(3) if j != i and nclosed((u, p[i], p[j])) >= 2],
                 default=0.0)
        r = N3[p[i]].index(u) + 1 if u in N3[p[i]] else 0
        th = 1.0 if r == 0 else min(1.0, max(0.0, 0.5 + lam * ((i + 1) - r)))
        vals.append(th * (w(u, p[i]) - tf))
    return min(vals)


groups = []
for u in range(nX):
    G = tuple(sorted([u] + N3[u]))
    if max(G) < nX and all(set(N3[x]) == set(G) - {x} for x in G) and u == G[0]:
        groups.append(G)


def Delta(G):
    best = 1e300
    for perm in itertools.permutations(G):
        best = min(best, w(perm[0], perm[1]) + w(perm[1], perm[2]) + w(perm[2], perm[3]))
    return best


tours = []
for perm in itertools.permutations(range(1, nX)):
    if perm[0] < perm[-1]:
        order = (0,) + perm
        tours.append(sum(dist(order[i], order[(i + 1) % nX]) for i in range(nX)))
Lmin = min(tours)
sumy = sum(yy[:nX])
sumw = sum(w(a, b) for a, b in itertools.combinations(range(nX), 2))
V = [u for u in range(nX) if max(N3[u]) < nX]
present = 2 * sumy - sumw + sum(gam.values())
sM = sum(M(u) for u in V)
sQ = sum(MfT(u) for u in V)
gterm_M = sum(Delta(G) - sum(gam[S] for S in Fp if set(S) <= set(G)) - sum(M(x) for x in G) for G in groups)
gterm_Q = sum(Delta(G) - sum(gam[S] for S in Fp if set(S) <= set(G)) - sum(MfT(x) for x in G) for G in groups)
np.set_printoptions(precision=6, suppress=True)
print("points (paper constants kappa = 0.54, c = -0.08; the set is the whole point set):")
for u in range(nX):
    print(f"  x{u} = ({P[u, 0]:.6f}, {P[u, 1]:.6f})   d3 = {d3[u]:.6f}   N3 = {N3[u]}   M = {M(u):.6e}   "
          f"MfT(lam {lam}) = {MfT(u):.6e}")
print(f"closed groups: {groups}; F+ triples: {Fp}")
print(f"shortest tour {Lmin:.10f}")
print(f"present form {present:.10f}")
print(f"present + M + W_M (paper)            = {present + sM + gterm_M:.10f}")
print(f"present + MfT + W_MfT (valid form)   = {present + sQ + gterm_Q:.10f}")
print(f"present + MfT + W_M (naive joint)    = {present + sQ + gterm_M:.10f}  exceeds the shortest tour by "
      f"{present + sQ + gterm_M - Lmin:.3e}")
print(f"agreement with the numba run: violation {d[idx]:.10e} vs {present + sQ + gterm_M - Lmin:.10e}")
