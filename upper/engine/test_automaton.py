"""
test_automaton.py  (test (a))

For random instances with at most 9 points: the minimum over all sequences of allowed choices of the automaton
(plus the best completion of the last frontier by edges among the last w points) of the realised path length
equals the length of the shortest Hamiltonian path of bandwidth w found by exhaustive search, with the same
conventions: the first point (smallest x) is one end of the path, the other end is one of the last w points.

Second part (soundness): random sequences of allowed choices.  After every arrival the labels computed from the
explicit graph (closed, isolated, main end, paired secondary ends) equal the frontier state of the table, and a
random completion of the last frontier gives one path through all points with bandwidth w.

usage: python3 test_automaton.py [instances per (rule, w)] [seed]
"""
import math
import sys
import time

import numpy as np
from numba import njit

import ub_automaton as ua


@njit(cache=True)
def brute_min_path(X, Y, w):
    """exhaustive depth-first search over all Hamiltonian paths that start at point 0, use only steps between
    points whose ranks differ by at most w, and end at one of the last w points"""
    n = len(X)
    best = np.inf
    count = 0
    path = np.empty(n, np.int64)
    used = np.zeros(n, np.bool_)
    nxt = np.empty(n, np.int64)
    length = np.zeros(n)
    depth = 0
    path[0] = 0
    used[0] = True
    nxt[0] = 0
    while depth >= 0:
        cur = path[depth]
        if depth == n - 1:
            if cur >= n - w:
                count += 1
                if length[depth] < best:
                    best = length[depth]
            used[cur] = False
            depth -= 1
            continue
        advanced = False
        j = nxt[depth]
        lo = cur - w
        if j < lo:
            j = lo
        if j < 0:
            j = 0
        hi = cur + w
        if hi > n - 1:
            hi = n - 1
        while j <= hi:
            if not used[j]:
                nxt[depth] = j + 1
                d = math.sqrt((X[cur] - X[j]) ** 2 + (Y[cur] - Y[j]) ** 2)
                depth += 1
                path[depth] = j
                used[j] = True
                length[depth] = length[depth - 1] + d
                nxt[depth] = 0
                advanced = True
                break
            j += 1
        if not advanced:
            used[cur] = False
            depth -= 1
    return best, count


def automaton_min(A, X, Y):
    """dynamic programme over the frontier states with exact Euclidean edge lengths"""
    w = A['w']
    n = len(X)
    n0 = A['n0']
    assert n >= n0
    INF = float('inf')
    dp = {A['start']: 0.0}

    def dist(p, q):
        return math.hypot(X[p] - X[q], Y[p] - Y[q])
    for t in range(n0, n):                 # arrival of point t (0-based); present index j is point t - j
        new = {}
        for f, val in dp.items():
            for (es, f2) in A['choices'][f]:
                c = val
                for (i, j) in es:
                    assert t - j >= 0
                    c += dist(t - i, t - j)
                if c < new.get(f2, INF):
                    new[f2] = c
        dp = new
    best = INF
    for f, val in dp.items():              # window position k is point n - k
        for es in A['completions'][f]:
            c = val
            ok = True
            for (i, j) in es:
                if n - j < 0:
                    ok = False
                    break
                c += dist(n - i, n - j)
            if ok and c < best:
                best = c
    return best


def labels_from_graph(n, edges, w):
    """labels of the window positions 1..w at time n, computed from the explicit graph on the ranks 1..n
    (0 closed, 1 isolated, 2 main end, 3.. secondary ends in normal form); None if the graph is not a
    configuration"""
    adj = {v: [] for v in range(1, n + 1)}
    for (u, v) in edges:
        if abs(u - v) > w or u == v:
            return None
        adj[u].append(v)
        adj[v].append(u)
    if any(len(a) > 2 for a in adj.values()) or len(adj[1]) > 1:
        return None
    # components and their ends
    comp = {}
    ends = {}
    for v in range(1, n + 1):
        if v in comp:
            continue
        stack = [v]
        comp[v] = v
        members = [v]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in comp:
                    comp[y] = v
                    members.append(y)
                    stack.append(y)
        ne = sum(len(adj[x]) for x in members) // 2
        if ne != len(members) - 1:
            return None                                   # a cycle
        ends[v] = [x for x in members if len(adj[x]) <= 1]
    window = [n - k + 1 for k in range(1, w + 1)]          # position k is rank n - k + 1
    main_comp = comp[1]
    me = [x for x in ends[main_comp] if x != 1]
    main_end = me[0] if me else 1
    lab = []
    for r in window:
        if r < 1:
            lab.append(ua.C_)
            continue
        if r == main_end:
            lab.append(ua.M_)
        elif comp[r] == main_comp or r not in ends[comp[r]]:
            lab.append(ua.C_)
        elif len(ends[comp[r]]) == 1:
            lab.append(ua.I_)
        else:
            lab.append(100 + comp[r])
    # every end of every component must be in the window (or be vertex 1 on the main path)
    for cid, es in ends.items():
        for x in es:
            if x not in window and not (cid == main_comp and x == 1):
                return None
    if main_end not in window:
        return None
    return ua.canon(lab)


def soundness(A, rng, ntrials, nmax):
    """random sequences of allowed choices: after every arrival the labels computed from the explicit graph
    equal the frontier state of the table; a random completion gives one path through all points"""
    w = A['w']
    bad = 0
    for _ in range(ntrials):
        n = int(rng.integers(max(1, A['n0']), nmax + 1))
        f = A['start']
        edges = []
        t = A['n0']
        if labels_from_graph(t, edges, w) != A['states'][f]:
            bad += 1
            continue
        ok = True
        while t < n:
            t += 1                                         # arrival of rank t; present index j is rank t - j
            es, f2 = A['choices'][f][int(rng.integers(len(A['choices'][f])))]
            for (i, j) in es:
                edges.append((t - i, t - j))
            f = f2
            if labels_from_graph(t, edges, w) != A['states'][f]:
                ok = False
                break
        if not ok:
            bad += 1
            continue
        comps = A['completions'][f]
        if not comps or min(len(c) for c in comps) > w - 1:
            bad += 1
            continue
        es = comps[int(rng.integers(len(comps)))]
        full = edges + [(n - i + 1, n - j + 1) for (i, j) in es]       # window position k is rank n - k + 1
        deg = np.zeros(n + 2, dtype=np.int64)
        for (u, v) in full:
            if not (1 <= u <= n and 1 <= v <= n and abs(u - v) <= w):
                ok = False
            deg[u] += 1
            deg[v] += 1
        if n == 1:
            ok = ok and len(full) == 0
        else:
            ones = [v for v in range(1, n + 1) if deg[v] == 1]
            ok = ok and len(full) == n - 1 and all(1 <= deg[v] <= 2 for v in range(1, n + 1)) and len(ones) == 2 \
                and 1 in ones and max(ones) >= n - w + 1 and labels_from_graph(n, full, max(w, n)) is not None
            # n - 1 edges, degrees at most 2, exactly two vertices of degree 1 and no cycle: one path
        if not ok:
            bad += 1
    return bad


def main():
    ninst = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 12345
    rng = np.random.default_rng(seed)
    print('test (a): automaton against exhaustive search; instances per case = %d, seed = %d' % (ninst, seed))
    for w in (1, 2, 3, 4):
        st = ua.all_states(w)
        print('w=%d: number of frontier states = %d' % (w, len(st)))
    assert [len(ua.all_states(w)) for w in (2, 3, 4)] == [4, 15, 56]
    allok = True
    for rule in ('early', 'late', 'free'):
        for w in (1, 2, 3, 4):
            A = ua.build(rule, w)
            t0 = time.time()
            maxdiff = 0.0
            npaths = 0
            ns = np.zeros(10, dtype=np.int64)
            for it in range(ninst):
                nmin = max(2, A['n0'])
                n = int(rng.integers(nmin, 10))
                h = float(rng.choice(np.array([0.7, 1.0, 1.7320508075688772, 2.5, 4.0])))
                X = np.cumsum(rng.exponential(1.0 / h, size=n))
                Y = rng.uniform(0.0, h, size=n)
                b, cnt = brute_min_path(X, Y, w)
                a = automaton_min(A, X, Y)
                npaths += cnt
                ns[n] += 1
                d = abs(a - b)
                if d > maxdiff:
                    maxdiff = d
                if not d <= 1e-9 * (1.0 + b):
                    allok = False
                    print('MISMATCH rule=%s w=%d n=%d automaton=%.12f brute=%.12f' % (rule, w, n, a, b))
            print('%-5s w=%d  live states=%2d  instances=%d  (n from %d to 9, counts %s)  paths searched=%d  '
                  'max |difference|=%.3e  %s  %.1fs'
                  % (rule, w, A['F'], ninst, max(2, A['n0']), [int(v) for v in ns[2:]], npaths, maxdiff,
                     'OK' if maxdiff <= 1e-9 else 'FAIL', time.time() - t0))
    print('soundness: random sequences of allowed choices and random completions')
    for rule in ('early', 'late', 'free'):
        for w in (1, 2, 3, 4, 5):
            if rule == 'free' and w == 5:
                continue
            A = ua.build(rule, w)
            ncomp_min = min(len(c) for c in A['completions'])
            bad = soundness(A, rng, ninst, 14)
            if bad or ncomp_min == 0:
                allok = False
            print('%-5s w=%d  live states=%3d  trials=%d  failures=%d  every live state has a completion: %s'
                  % (rule, w, A['F'], ninst, bad, ncomp_min > 0))
    print('RESULT:', 'all cases agree' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
