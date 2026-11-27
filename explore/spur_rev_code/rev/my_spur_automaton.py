"""
my_spur_automaton.py  (review code; nothing imported from the reviewed files)

Frontier states, choices and spur transitions of draft_spur.tex (Section 4, "Rules with spurs"), derived from
explicit graphs.

A configuration with spurs at time n is a pair (graph on 1..n, set Sigma of spurred vertices without edges); the
graph on the vertices outside Sigma must be a configuration of [U]:
   (C1) every component is a path;  (C2) vertex 1 has degree <= 1 and the other end of its path (the main end)
   is active;  (C3) both ends of every other path are active;  (C4) edges join ranks that differ by at most w.
The active set is the window (the last w ranks) without the spurred vertices.
Labels of the window positions k = 1..w (rank n - k + 1): 'C' closed (also: no vertex at this position, or a
spurred vertex), 'I' isolated, 'M' main end, or the window position of the other end of a secondary path.

Arrival of the vertex n + 1 with the designated index d: the designated vertex is the present vertex d (rank
n + 1 - d).  If its label is 'I', a spur may put it into Sigma.  Then a choice of the family follows: edges
between present vertices, each added under the hypothesis of the joining lemma (two different active vertices,
not closed, not the two ends of one secondary path), such that the present vertex w is closed afterwards.
   late : all edges contain the present vertex w;   early : all edges contain the new vertex 0, at most two;
   free : any edges between present vertices.
"""
import itertools
import random


def _labels(n, adj, sig, active):
    """labels of the active vertices (none of them spurred), or None if (C1)-(C3) fail"""
    verts = [v for v in range(1, n + 1) if v not in sig]
    for v in verts:
        if len(adj[v]) > 2:
            return None
    comp = {}
    for v in verts:
        if v in comp:
            continue
        comp[v] = v
        st = [v]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in comp:
                    comp[y] = v
                    st.append(y)
    mem = {}
    for v in verts:
        mem.setdefault(comp[v], []).append(v)
    for c, ms in mem.items():
        ne = sum(len(adj[v]) for v in ms) // 2
        if ne != len(ms) - 1:
            return None                                   # a cycle
    if 1 in sig or len(adj[1]) > 1:
        return None
    main = comp[1]
    if len(mem[main]) == 1:
        main_end = 1
    else:
        ends = [v for v in mem[main] if len(adj[v]) == 1 and v != 1]
        if len(ends) != 1:
            return None
        main_end = ends[0]
    if main_end not in active:
        return None
    for c, ms in mem.items():
        if c == main:
            continue
        ends = ms if len(ms) == 1 else [v for v in ms if len(adj[v]) == 1]
        if not all(e in active for e in ends):
            return None
    lab = {}
    for v in active:
        d = len(adj[v])
        if v == main_end:
            lab[v] = 'M'
        elif d == 2 or (v == 1 and d == 1):
            lab[v] = 'C'
        elif d == 0:
            lab[v] = 'I'
        else:
            other = [x for x in mem[comp[v]] if len(adj[x]) == 1 and x != v]
            assert len(other) == 1
            lab[v] = ('S', other[0])
    return lab


def frontier(n, adj, sig, w):
    active = [n - k + 1 for k in range(1, w + 1) if n - k + 1 >= 1 and (n - k + 1) not in sig]
    lab = _labels(n, adj, sig, active)
    if lab is None:
        return None
    out = []
    for k in range(1, w + 1):
        r = n - k + 1
        if r < 1 or r in sig:
            out.append('C')
        else:
            x = lab[r]
            out.append(n - x[1] + 1 if isinstance(x, tuple) else x)
    return tuple(out)


def _try(N, base, sig, active, order):
    a2 = {v: list(base[v]) for v in base}
    for (i, j) in order:
        x, y = N - i, N - j
        if x not in active or y not in active or x == y:
            return None
        lab = _labels(N, a2, sig, active)
        if lab is None or lab[x] == 'C' or lab[y] == 'C':
            return None
        if isinstance(lab[x], tuple) and lab[x][1] == y:
            return None
        a2[x].append(y)
        a2[y].append(x)
    return a2


def choices(rule, n, adj, sig, w):
    """choices at the arrival of the vertex n + 1 (after the spur decision): list of (edges, new adj)"""
    N = n + 1
    base = {v: list(adj[v]) for v in adj}
    base[N] = []
    present = [k for k in range(0, w + 1) if N - k >= 1]
    active = [N - k for k in present if (N - k) not in sig]
    has_oldest = (N - w >= 1)
    if rule == 'late':
        cand = [(k, w) for k in range(0, w)] if has_oldest else []
        maxr = 2
    elif rule == 'early':
        cand = [(0, k) for k in range(1, w + 1) if N - k >= 1]
        maxr = 2
    else:
        cand = [(i, j) for i in present for j in present if i < j]
        maxr = len(cand)
    res = []
    for r in range(0, min(maxr, len(cand)) + 1):
        for es in itertools.combinations(cand, r):
            a2 = _try(N, base, sig, active, es)
            if a2 is None:
                continue
            lab = _labels(N, a2, sig, active)
            assert lab is not None
            old = N - w
            if has_oldest and old not in sig and lab[old] != 'C':
                continue
            res.append((tuple(sorted(es)), a2))
    return res


def explore(rule, w, d, per_state=6, walks=150, walk_len=30, seed=1):
    """
    returns trans[f] = set of (edges, next frontier) for the choices, spur[f] = frontier after the spur of the
    designated vertex or None, the start frontier and the number of conflicts (configurations with the same
    frontier state and different transitions).
    """
    rnd = random.Random(seed)
    n0 = 1 if rule == 'early' else w
    adj0 = {v: [] for v in range(1, n0 + 1)}
    sig0 = frozenset()
    f0 = frontier(n0, adj0, sig0, w)
    trans = {}
    spur = {}
    count = {}
    stat = {'conflicts': 0, 'nconf': 0}

    def expand(n, adj, sig):
        f = frontier(n, adj, sig, w)
        assert f is not None
        tset = set()
        kids = []
        for (es, a2) in choices(rule, n, adj, sig, w):
            f2 = frontier(n + 1, a2, sig, w)
            assert f2 is not None, 'the result of a choice is not a configuration'
            tset.add((es, f2))
            kids.append((n + 1, a2, sig))
        # spur of the designated vertex (present vertex d of the arrival of n + 1 = window position d now)
        sp = None
        v = n + 1 - d
        if v >= 1 and f[d - 1] == 'I':
            assert v != 1 and v not in sig and len(adj[v]) == 0
            sig2 = frozenset(set(sig) | {v})
            sp = frontier(n, adj, sig2, w)
            assert sp is not None, 'the result of a spur is not a configuration'
            kids.append((n, adj, sig2))
        if f in trans:
            if trans[f] != tset or spur[f] != sp:
                stat['conflicts'] += 1
        else:
            trans[f] = tset
            spur[f] = sp
        stat['nconf'] += 1
        return f, kids
    queue = [(n0, adj0, sig0)]
    seen = set()
    qi = 0
    while qi < len(queue):
        n, adj, sig = queue[qi]
        qi += 1
        f = frontier(n, adj, sig, w)
        if count.get(f, 0) >= per_state:
            continue
        key = (n, tuple(sorted((u, v) for u in adj for v in adj[u] if u < v)), sig)
        if key in seen:
            continue
        seen.add(key)
        count[f] = count.get(f, 0) + 1
        f, kids = expand(n, adj, sig)
        queue.extend(kids)
    for _ in range(walks):
        n, adj, sig = n0, adj0, sig0
        for _ in range(walk_len):
            f, kids = expand(n, adj, sig)
            if not kids:
                break
            n, adj, sig = kids[rnd.randrange(len(kids))]
    return trans, spur, f0, stat


def tables(rule, w, d, **kw):
    """live states and allowed transitions.
    live_code  : the construction of the docstring of ub_automaton.py (reachable with choices and spurs; then the
                 states with arbitrarily long sequences of choices without spurs; then reachable from the start
                 through such states)
    live_draft : the sentence of the draft: reachable from the start by spurs and choices, and arbitrarily long
                 sequences of choices without spurs start from it."""
    trans, spur, f0, stat = explore(rule, w, d, **kw)

    def succ(f):
        out = [f2 for (_, f2) in trans.get(f, ())]
        if spur.get(f) is not None:
            out.append(spur[f])
        return out
    reach = {f0}
    st = [f0]
    missing = set()
    while st:
        f = st.pop()
        if f not in trans:
            missing.add(f)
            continue
        for f2 in succ(f):
            if f2 not in reach:
                reach.add(f2)
                st.append(f2)
    inf = set(reach)
    changed = True
    while changed:
        changed = False
        for f in list(inf):
            if not any(f2 in inf for (_, f2) in trans.get(f, ())):
                inf.discard(f)
                changed = True
    live_draft = set(inf)
    live = {f0}
    st = [f0]
    while st:
        f = st.pop()
        for f2 in succ(f):
            if f2 in inf and f2 not in live:
                live.add(f2)
                st.append(f2)
    allowed = {f: sorted((es, f2) for (es, f2) in trans[f] if f2 in live) for f in live}
    spur_to = {f: (spur[f] if spur[f] in live else None) for f in live}
    return {'live': live, 'live_draft': live_draft, 'allowed': allowed, 'spur_to': spur_to, 'start': f0,
            'conflicts': stat['conflicts'], 'nconf': stat['nconf'], 'missing': missing, 'reach': reach,
            'trans': trans, 'spur_raw': spur}
