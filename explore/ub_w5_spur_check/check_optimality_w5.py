"""
check_optimality_w5.py

Exhaustive search against the automaton with spurs of upper/spur/ub_automaton.py (late family, window w,
designated index d).  For random instances with N points (ranks 1..N), random symmetric edge costs (or Euclidean
costs) and random spur costs:

  brute force: minimum over all sets S of spurred points and all paths through the other points with
      every edge joining ranks at most w apart, first end = rank 1, other end among the last w ranks;
      a point of rank p may be spurred only if it is the designated point of an arrival of the late family,
      w+1-d <= p <= N-d and p >= 2.  Cost = path length + sum of the spur costs over S.
      (Held-Karp dynamic programme over subsets; spurred points are added to the subset with their cost.)
  automaton: minimum over all sequences of spurs and allowed choices from the start state at time w, plus the
      cheapest completion of the last frontier (completions_of of the program).

The two minima must agree.  The script also checks with an explicit graph that the minimiser of the automaton
is one path through the points that are not spurred, with bandwidth at most w.
"""
import math
import sys

import numpy as np
from numba import njit

sys.path.insert(0, sys.argv[1])
import ub_automaton as ua      # noqa: E402

W = int(sys.argv[2]) if len(sys.argv) > 2 else 5
NINST = int(sys.argv[3]) if len(sys.argv) > 3 else 300
NMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 11


@njit(cache=True)
def brute(Cm, sc, elig, w):
    N = Cm.shape[0]
    full = (1 << N) - 1
    INF = 1e300
    dp = np.full((1 << N, N), INF)
    dp[1, 0] = 0.0
    for mask in range(1 << N):
        if not (mask & 1):
            continue
        for e in range(N):
            v = dp[mask, e]
            if v >= INF:
                continue
            for j in range(N):
                if mask & (1 << j):
                    continue
                nm = mask | (1 << j)
                if abs(j - e) <= w:
                    c = v + Cm[e, j]
                    if c < dp[nm, j]:
                        dp[nm, j] = c
                if elig[j]:
                    c = v + sc[j]
                    if c < dp[nm, e]:
                        dp[nm, e] = c
    best = INF
    for e in range(max(0, N - w), N):
        if dp[full, e] < best:
            best = dp[full, e]
    return best


def auto_min(A, Cm, sc, w, d, N):
    """returns (min cost, argmin record) ; ranks are 0-based internally (rank r -> index r-1)"""
    states = A['states']
    cur = {A['start']: (0.0, ())}
    for n in range(w + 1, N + 1):            # arrival of rank n
        nxt = {}

        def push(f, val, rec):
            if f not in nxt or val < nxt[f][0]:
                nxt[f] = (val, rec)
        for f, (val, rec) in cur.items():
            opts = [(f, 0.0, None)]
            if A['spur_to'][f] >= 0:
                p = n - d
                opts.append((int(A['spur_to'][f]), sc[p - 1], p))
            for (g, add, p) in opts:
                for (es, t) in A['choices'][g]:
                    c = add
                    edges = []
                    for (i, j) in es:
                        ri, rj = n - i, n - j
                        c += Cm[ri - 1, rj - 1]
                        edges.append((rj, ri))
                    push(t, val + c, rec + ((n, p, tuple(edges)),))
        cur = nxt
    best = math.inf
    brec = None
    for f, (val, rec) in cur.items():
        for es in A['completions'][f]:
            c = 0.0
            edges = []
            for (i, j) in es:
                ri, rj = N + 1 - i, N + 1 - j
                c += Cm[ri - 1, rj - 1]
                edges.append((rj, ri))
            if val + c < best:
                best = val + c
                brec = (rec, tuple(edges))
    return best, brec


def check_structure(rec, N, w):
    rec_arr, comp = rec
    spurred = set(p for (_, p, _) in rec_arr if p is not None)
    edges = [e for (_, _, es) in rec_arr for e in es] + list(comp)
    adj = {r: [] for r in range(1, N + 1)}
    for (u, v) in edges:
        if abs(u - v) > w or u in spurred or v in spurred:
            return False
        adj[u].append(v)
        adj[v].append(u)
    rest = [r for r in range(1, N + 1) if r not in spurred]
    if len(edges) != len(rest) - 1:
        return False
    if len(adj[1]) > 1 or any(len(adj[r]) > 2 for r in rest):
        return False
    seen = {1}
    st = [1]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    if seen != set(rest):
        return False
    other = [r for r in rest if len(adj[r]) <= 1 and r != 1] if len(rest) > 1 else [1]
    return len(other) == 1 and other[0] >= N - w + 1


def main():
    w = W
    rng = np.random.default_rng(20261125)
    allok = True
    for d in range(1, w + 1):
        A = ua.build('late', w, spos=d)
        nbad = 0
        nstruct = 0
        nspur = 0
        for inst in range(NINST):
            N = int(rng.integers(w + 1, NMAX + 1))
            if inst % 2 == 0:
                X = np.sort(rng.random(N) * N / 2.2)
                Y = rng.random(N) * 2.2
                Cm = np.sqrt((X[:, None] - X[None, :]) ** 2 + (Y[:, None] - Y[None, :]) ** 2)
            else:
                M = rng.random((N, N)) * 3
                Cm = np.triu(M, 1)
                Cm = Cm + Cm.T
            sc = rng.random(N) * 1.5
            elig = np.zeros(N, dtype=np.bool_)
            for p in range(max(2, w + 1 - d), N - d + 1):
                elig[p - 1] = True
            b = brute(Cm, sc, elig, w)
            a, rec = auto_min(A, Cm, sc, w, d, N)
            if not abs(a - b) <= 1e-9 * (1 + abs(b)):
                nbad += 1
                if nbad <= 3:
                    print('  MISMATCH d=%d N=%d brute=%.12f auto=%.12f' % (d, N, b, a))
            if not check_structure(rec, N, w):
                nstruct += 1
            nspur += sum(1 for (_, p, _) in rec[0] if p is not None)
        ok = nbad == 0 and nstruct == 0
        allok &= ok
        print('late w=%d d=%d: %d instances (N = %d..%d), mismatches %d, structure errors %d, spurs in optima %d'
              % (w, d, NINST, w + 1, NMAX, nbad, nstruct, nspur), flush=True)
    print('ALL OK' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
