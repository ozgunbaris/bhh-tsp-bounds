"""
my_automaton.py  (review code, nothing imported from the reviewed files)

Frontier states and choices of the draft (Section "Paths of bandwidth w, frontier states and rules"), computed
from explicit graphs.

A configuration at time n is a graph on the vertices 1..n (ranks) with (C1)-(C4).  This module
  * computes the labels of the window positions 1..w from the graph (closed / isolated / main end / end of a
    secondary path with the position of the other end);
  * enumerates the choices of the three families (early, late, free) on the explicit graph: sets of edges between
    present vertices that can be added one after the other by Lemma "Joining two ends", such that present vertex
    w is closed afterwards if it exists;
  * explores all configurations reachable from the start up to a given number of arrivals and records, for every
    frontier state, the set of (edge set, next frontier state); it checks that this set is the same for every
    configuration with the same frontier state (the statement of the draft);
  * computes the live states and the allowed choices.

Frontier state as a tuple over the window positions 1..w:  'C', 'I', 'M', or an integer k = position of the other
end of the secondary path.
"""
import itertools


def components(n, adj):
    comp = {}
    for v in range(1, n + 1):
        if v in comp:
            continue
        stack = [v]
        comp[v] = v
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in comp:
                    comp[y] = v
                    stack.append(y)
    return comp


def is_path_system(n, adj):
    """(C1): every component is a path (no vertex of degree 3, no cycle)"""
    if any(len(adj[v]) > 2 for v in range(1, n + 1)):
        return False
    comp = components(n, adj)
    nv = {}
    ne = {}
    for v in range(1, n + 1):
        nv[comp[v]] = nv.get(comp[v], 0) + 1
        ne[comp[v]] = ne.get(comp[v], 0) + len(adj[v])
    return all(ne[c] // 2 == nv[c] - 1 for c in nv)


def vertex_labels(n, adj, active):
    """labels of the active vertices by the definitions of the draft; returns dict vertex -> label, where the
    label of a secondary end is ('S', other end).  Returns None if (C1)-(C3) fail for this active set."""
    if not is_path_system(n, adj):
        return None
    if len(adj[1]) > 1:
        return None                                           # (C2) degree of vertex 1
    comp = components(n, adj)
    members = {}
    for v in range(1, n + 1):
        members.setdefault(comp[v], []).append(v)
    main = comp[1]
    if len(members[main]) == 1:
        main_end = 1
    else:
        ends = [v for v in members[main] if len(adj[v]) == 1 and v != 1]
        assert len(ends) == 1
        main_end = ends[0]
    if main_end not in active:
        return None                                           # (C2)
    lab = {}
    for c, mem in members.items():
        if c == main:
            continue
        if len(mem) == 1:
            ends = [mem[0], mem[0]]
        else:
            ends = [v for v in mem if len(adj[v]) == 1]
            assert len(ends) == 2
        if not all(e in active for e in ends):
            return None                                       # (C3)
    for v in active:
        d = len(adj[v])
        if v == main_end:
            lab[v] = 'M'
        elif d == 2 or (v == 1 and d == 1):
            lab[v] = 'C'                                      # closed: not an end, or vertex 1 with degree 1
        elif d == 0:
            lab[v] = 'I'                                      # a component by itself, not the main end
        else:
            mem = members[comp[v]]
            other = [x for x in mem if len(adj[x]) == 1 and x != v]
            assert len(other) == 1 and comp[v] != main
            lab[v] = ('S', other[0])
    return lab


def frontier(n, adj, w):
    """frontier state at time n: labels of the window positions 1..w (position k = rank n - k + 1)"""
    active = [n - k + 1 for k in range(1, w + 1) if n - k + 1 >= 1]
    lab = vertex_labels(n, adj, active)
    if lab is None:
        return None
    out = []
    for k in range(1, w + 1):
        r = n - k + 1
        if r < 1:
            out.append('C')                                   # a position without a vertex is closed
        else:
            x = lab[r]
            if isinstance(x, tuple):
                out.append(n - x[1] + 1)                      # position of the other end
            else:
                out.append(x)
    return tuple(out)


def can_join(n, adj, active, x, y):
    """hypothesis of Lemma "Joining two ends": x != y active, not closed, not the two ends of one secondary path"""
    lab = vertex_labels(n, adj, active)
    if x == y or lab is None:
        return False
    if lab[x] == 'C' or lab[y] == 'C':
        return False
    if isinstance(lab[x], tuple) and lab[x][1] == y:
        return False
    return True


def _try_order(N, base, active, order):
    a2 = {v: list(base[v]) for v in base}
    for (i, j) in order:
        x, y = N - i, N - j
        if not can_join(N, a2, active, x, y):
            return None
        a2[x].append(y)
        a2[y].append(x)
    return a2


def choices_explicit(rule, n, adj, w, check_orders=True):
    """
    Arrival of the vertex n + 1 at a configuration (n, adj).  Returns the list of (edges, new adj), edges = tuple of
    pairs (i, j), i < j, of present vertices (present vertex k = rank n + 1 - k), for the given family.
    An edge set is accepted if its edges can be added one after the other in increasing order with the hypothesis
    of Lemma "Joining two ends" at every step.  For sets of at most 3 edges all other orders are tried as well and
    must give the same answer (the property does not depend on the order).
    """
    N = n + 1
    base = {v: list(adj[v]) for v in adj}
    base[N] = []
    present = [k for k in range(0, w + 1) if N - k >= 1]
    active = [N - k for k in present]
    has_oldest = (N - w >= 1)
    if rule == 'late':
        cand = [(k, w) for k in range(0, w)] if has_oldest else []
        maxr = 2
    elif rule == 'early':
        cand = [(0, k) for k in range(1, w + 1) if N - k >= 1]
        maxr = 2
    elif rule == 'free':
        cand = [(i, j) for i in present for j in present if i < j]
        maxr = len(cand)
    else:
        raise ValueError(rule)
    res = []
    for r in range(0, min(maxr, len(cand)) + 1):
        for es in itertools.combinations(cand, r):
            a2 = _try_order(N, base, active, es)
            if check_orders and 2 <= r <= 3:
                for order in itertools.permutations(es):
                    b2 = _try_order(N, base, active, order)
                    assert (b2 is None) == (a2 is None), 'the order of the joins matters'
            if a2 is None:
                continue
            lab = vertex_labels(N, a2, active)
            assert lab is not None                            # Lemma "Joining two ends"
            if has_oldest and lab[N - w] != 'C':
                continue                                      # present vertex w must be closed afterwards
            res.append((tuple(sorted(es)), a2))
    return res


def start_configuration(rule, w):
    if rule == 'early':
        n0 = 1
    else:
        n0 = w
    return n0, {v: [] for v in range(1, n0 + 1)}


def explore(rule, w, per_state=8, walks=200, walk_len=25, seed=1):
    """
    Explores configurations from the start: breadth first, expanding at most `per_state` different configurations
    for every frontier state, and then random walks of `walk_len` arrivals.  Returns
      trans[f] = set of (edges, next frontier); conflicts = number of configurations whose set differs from the
      set recorded for the same frontier state (the draft states that there is none).
    """
    import random
    rnd = random.Random(seed)
    n0, adj0 = start_configuration(rule, w)
    f0 = frontier(n0, adj0, w)
    trans = {}
    count = {}
    conflicts = 0
    nconf = 0
    queue = [(n0, adj0)]
    seen = set()
    qi = 0

    def expand(n, adj):
        nonlocal conflicts, nconf
        f = frontier(n, adj, w)
        assert f is not None
        ch = choices_explicit(rule, n, adj, w)
        tset = set()
        kids = []
        for (es, a2) in ch:
            f2 = frontier(n + 1, a2, w)
            assert f2 is not None, 'the result of a choice is not a configuration'
            tset.add((es, f2))
            kids.append((n + 1, a2))
        if f in trans:
            if trans[f] != tset:
                conflicts += 1
        else:
            trans[f] = tset
        nconf += 1
        return f, kids
    while qi < len(queue):
        n, adj = queue[qi]
        qi += 1
        f = frontier(n, adj, w)
        if count.get(f, 0) >= per_state:
            continue
        key = (n, tuple(sorted((u, v) for u in adj for v in adj[u] if u < v)))
        if key in seen:
            continue
        seen.add(key)
        count[f] = count.get(f, 0) + 1
        f, kids = expand(n, adj)
        queue.extend(kids)
    for _ in range(walks):
        n, adj = n0, adj0
        for _ in range(walk_len):
            f, kids = expand(n, adj)
            if not kids:
                break
            n, adj = kids[rnd.randrange(len(kids))]
    return trans, f0, nconf, conflicts


def live_tables(rule, w, per_state=8, walks=200, walk_len=25, seed=1):
    """live frontier states and allowed choices from the explored transitions"""
    trans, f0, nconf, conflicts = explore(rule, w, per_state, walks, walk_len, seed)
    reach = {f0}
    stack = [f0]
    incomplete = set()
    while stack:
        f = stack.pop()
        if f not in trans:
            incomplete.add(f)
            continue
        for (_, f2) in trans[f]:
            if f2 not in reach:
                reach.add(f2)
                stack.append(f2)
    live = set(reach)
    changed = True
    while changed:
        changed = False
        for f in list(live):
            if not any(f2 in live for (_, f2) in trans.get(f, ())):
                live.discard(f)
                changed = True
    allowed = {f: sorted((es, f2) for (es, f2) in trans[f] if f2 in live) for f in live}
    return {'live': live, 'allowed': allowed, 'start': f0, 'nconf': nconf, 'conflicts': conflicts,
            'incomplete': incomplete, 'reach': reach, 'trans': trans}


def from_code_state(lab):
    """translate a label tuple of ub_automaton.py (0 = C, 1 = I, 2 = M, 3.. = pair numbers) into the form of this
    module"""
    out = []
    for k, x in enumerate(lab):
        if x == 0:
            out.append('C')
        elif x == 1:
            out.append('I')
        elif x == 2:
            out.append('M')
        else:
            other = [j for j, y in enumerate(lab) if y == x and j != k]
            assert len(other) == 1
            out.append(other[0] + 1)
    return tuple(out)


if __name__ == '__main__':
    import time
    for rule in ('early', 'late', 'free'):
        for w in (1, 2, 3):
            t0 = time.time()
            t = live_tables(rule, w)
            print(rule, w, 'configurations', t['nconf'], 'reachable', len(t['reach']), 'live', len(t['live']),
                  'conflicts', t['conflicts'], 'not expanded', len(t['incomplete']), '%.1fs' % (time.time() - t0))
