"""
test_spur_automaton.py  (test (a) with spurs)

The frontier automaton with spur transitions (ub_automaton.build(rule, w, spos=...)) against exhaustive search
on explicit graphs.

Part 1 (optimisation).  Random instances with at most 9 points; every point i has a random spur cost s_i.
A structure is a set S of spurred points and a path through the other points with these conventions:
  * every edge of the path joins two points whose ranks differ by at most w (ranks of ALL points);
  * the first point is an end of the path and is not spurred; the other end is one of the last w points;
  * a point can be spurred only if it is the designated point of some arrival, that is, its rank r (1-based)
    satisfies n0 + 1 - spos <= r <= n - spos, where n0 is the number of points of the start state.
The cost is the length of the path plus the sum of s_i over S.  The exhaustive search runs over all sets S and
all paths.  The automaton value is the minimum over all sequences of spurs and allowed choices plus the best
completion.  The two minima must agree.

Part 2 (soundness).  Random sequences of spurs and allowed choices.  After every arrival the labels computed
from the explicit graph (spurred points count as closed points without edges) equal the frontier state of the
table.  A random completion gives one path through all points that are not spurred, with the first point as
one end and a point of the last window as the other end.

usage: python3 test_spur_automaton.py [instances per case] [seed]
"""
import itertools
import math
import sys
import time

import numpy as np
from numba import njit

import ub_automaton as ua


@njit(cache=True)
def brute_min_path_sub(X, Y, w, act):
    """exhaustive depth-first search over all paths through the points with act[i] = True that start at
    point 0, use only steps between points whose ranks differ by at most w, and end at one of the last w
    points.  Returns (minimum length, number of paths); the minimum is inf when no path exists."""
    n = len(X)
    na = 0
    for i in range(n):
        if act[i]:
            na += 1
    best = np.inf
    count = 0
    if not act[0]:
        return best, count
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
        if depth == na - 1:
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
            if act[j] and not used[j]:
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


def brute_min(X, Y, w, spos, n0, sc):
    """minimum over all sets S of spurred points and all paths through the other points"""
    n = len(X)
    cand = [r - 1 for r in range(max(2, n0 + 1 - spos), n - spos + 1)]      # 0-based indices that may be spurred
    best = math.inf
    nstruct = 0
    for k in range(len(cand) + 1):
        for S in itertools.combinations(cand, k):
            act = np.ones(n, dtype=np.bool_)
            for i in S:
                act[i] = False
            b, cnt = brute_min_path_sub(X, Y, w, act)
            nstruct += cnt
            c = b + sum(sc[i] for i in S)
            if c < best:
                best = c
    return best, nstruct


def automaton_min(A, X, Y, sc):
    """dynamic programme over the frontier states with exact edge lengths and the spur costs sc"""
    n = len(X)
    n0 = A['n0']
    spos = A['spos']
    INF = float('inf')
    dp = {A['start']: 0.0}

    def dist(p, q):
        return math.hypot(X[p] - X[q], Y[p] - Y[q])
    for t in range(n0, n):                 # arrival of point t (0-based); present index j is point t - j
        new = {}
        for f, val in dp.items():
            starts = [(f, val)]
            f2 = int(A['spur_to'][f])
            if f2 >= 0:
                assert t - spos >= 1
                starts.append((f2, val + sc[t - spos]))
            for (fa, va) in starts:
                for (es, f3) in A['choices'][fa]:
                    c = va
                    for (i, j) in es:
                        assert t - j >= 0
                        c += dist(t - i, t - j)
                    if c < new.get(f3, INF):
                        new[f3] = c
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


def labels_from_graph(n, edges, w, spurred):
    """labels of the window positions 1..w at time n from the explicit graph on the ranks 1..n; spurred ranks
    must have no edge and get the label closed.  None if the graph is not a configuration."""
    adj = {v: [] for v in range(1, n + 1)}
    for (u, v) in edges:
        if abs(u - v) > w or u == v or u in spurred or v in spurred:
            return None
        adj[u].append(v)
        adj[v].append(u)
    if 1 in spurred:
        return None
    if any(len(a) > 2 for a in adj.values()) or len(adj[1]) > 1:
        return None
    comp = {}
    ends = {}
    for v in range(1, n + 1):
        if v in comp or v in spurred:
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
        if r < 1 or r in spurred:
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
    for cid, es in ends.items():
        for x in es:
            if x not in window and not (cid == main_comp and x == 1):
                return None
    if main_end not in window:
        return None
    return ua.canon(lab)


def soundness(A, rng, ntrials, nmax, pspur):
    w = A['w']
    spos = A['spos']
    bad = 0
    nspur = 0
    for _ in range(ntrials):
        n = int(rng.integers(max(1, A['n0']), nmax + 1))
        f = A['start']
        edges = []
        spurred = set()
        t = A['n0']
        if labels_from_graph(t, edges, w, spurred) != A['states'][f]:
            bad += 1
            continue
        ok = True
        while t < n:
            t += 1                                         # arrival of rank t; present index j is rank t - j
            f2 = int(A['spur_to'][f])
            if f2 >= 0 and rng.random() < pspur:
                spurred.add(t - spos)
                nspur += 1
                f = f2
            es, f3 = A['choices'][f][int(rng.integers(len(A['choices'][f])))]
            for (i, j) in es:
                edges.append((t - i, t - j))
            f = f3
            if labels_from_graph(t, edges, w, spurred) != A['states'][f]:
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
        rest = [v for v in range(1, n + 1) if v not in spurred]
        deg = {v: 0 for v in rest}
        for (u, v) in full:
            if not (u in deg and v in deg and abs(u - v) <= w):
                ok = False
                break
            deg[u] += 1
            deg[v] += 1
        if ok:
            if len(rest) == 1:
                ok = len(full) == 0 and rest == [1]
            else:
                ones = [v for v in rest if deg[v] == 1]
                ok = (len(full) == len(rest) - 1 and all(1 <= deg[v] <= 2 for v in rest) and len(ones) == 2
                      and 1 in ones and max(ones) >= n - w + 1
                      and labels_from_graph(n, full, max(w, n), spurred) is not None)
                # len(rest) - 1 edges, degrees at most 2, exactly two points of degree 1 and no cycle: one path
        if not ok:
            bad += 1
    return bad, nspur


def main():
    ninst = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 4711
    rng = np.random.default_rng(seed)
    print('test (a) with spurs: automaton against exhaustive search; instances per case = %d, seed = %d'
          % (ninst, seed))
    allok = True
    cases = []
    for rule in ('late', 'early', 'free'):
        for w in (2, 3, 4):
            for spos in range(1, w + 1):
                if rule == 'early' and spos == w:
                    # early rule: every edge contains the new point, so an isolated oldest point cannot be
                    # closed and no live state has an isolated point at index w; there is no spur to compare
                    assert ua.build(rule, w, spos=spos)['n_spur'] == 0
                    continue
                cases.append((rule, w, spos))
    for (rule, w, spos) in cases:
        A = ua.build(rule, w, spos=spos)
        A0 = ua.build(rule, w)
        t0 = time.time()
        maxdiff = 0.0
        nstruct = 0
        nwith = 0
        for it in range(ninst):
            nmin = max(3, A['n0'])
            n = int(rng.integers(nmin, 10))
            h = float(rng.choice(np.array([1.0, 1.7320508075688772, 2.2, 4.0])))
            X = np.cumsum(rng.exponential(1.0 / h, size=n))
            Y = rng.uniform(0.0, h, size=n)
            sc = rng.uniform(0.0, 2.0, size=n) * float(rng.choice(np.array([0.2, 1.0, 3.0])))
            b, cnt = brute_min(X, Y, w, spos, A['n0'], sc)
            a = automaton_min(A, X, Y, sc)
            a0 = automaton_min(A0, X, Y, sc)
            nstruct += cnt
            if a < a0 - 1e-12:
                nwith += 1
            d = abs(a - b)
            maxdiff = max(maxdiff, d)
            if not d <= 1e-9 * (1.0 + b):
                allok = False
                print('MISMATCH rule=%s w=%d spos=%d n=%d automaton=%.12f brute=%.12f' % (rule, w, spos, n, a, b))
        print('%-5s w=%d spos=%d  live states=%2d (without spur %2d)  states with a spur=%2d  instances=%d  '
              'structures searched=%d  optimum uses a spur in %d instances  max |difference|=%.3e  %s  %.1fs'
              % (rule, w, spos, A['F'], A0['F'], A['n_spur'], ninst, nstruct, nwith, maxdiff,
                 'OK' if maxdiff <= 1e-9 else 'FAIL', time.time() - t0), flush=True)
    print('soundness: random sequences of spurs and allowed choices, random completions')
    for rule in ('late', 'early', 'free'):
        for w in (2, 3, 4, 5):
            if rule == 'free' and w == 5:
                continue
            for spos in range(1, w + 1):
                A = ua.build(rule, w, spos=spos)
                ncomp_min = min(len(c) for c in A['completions'])
                bad, nspur = soundness(A, rng, 4 * ninst, 16, 0.5)
                if bad or ncomp_min == 0:
                    allok = False
                print('%-5s w=%d spos=%d  live states=%3d  trials=%d  spurs=%d  failures=%d  every live state has a '
                      'completion: %s' % (rule, w, spos, A['F'], 4 * ninst, nspur, bad, ncomp_min > 0), flush=True)
    print('RESULT:', 'all cases agree' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
