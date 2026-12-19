"""
ub_automaton.py

Frontier states and transition tables for Hamiltonian paths of bandwidth w (every edge joins two points whose
ranks in horizontal order differ by at most w).

Window.  Before a new point arrives the window holds the last w points.  Window position 1 is the newest point,
position w the oldest.  When the new point N arrives, the w+1 "present" points are numbered
    0 = N,  k = window position k  (k = 1..w),
so present point k is k ranks older than N.  An edge is a pair (i, j) with 0 <= i < j <= w of present points.

Labels of a window point:
    C_ = 0   closed (degree 2, or the first point of the path, which keeps degree 1)
    I_ = 1   isolated (degree 0)
    M_ = 2   open end of the main partial path (the partial path that contains the first point of the strip)
    3, 4, .. end of a secondary partial path; the two ends of one secondary path carry the same number
A frontier state is the tuple of the labels of positions 1..w, with exactly one M_, in normal form (pair
numbers 3, 4, ... in order of first appearance).  The number of such tuples is w*a(w-1), a = 1, 2, 5, 14, 43.

join(lab, x, y) adds one edge between two present points and updates the labels.  All rules are defined by
sequences of joins:
    early : the new point N is joined to a set T of at most two window points; edges are added only at the
            arrival of their newer end point.
    late  : the oldest present point (window position w) receives all its missing edges, to other present
            points (N included); edges are added only when their older end point is about to leave.
    free  : any set of edges among the present points may be added at an arrival.
In every rule the oldest present point must be closed after the choice; it then leaves the window, and N
becomes window position 1.

build(rule, w) returns the tables that the engine uses:
    states      list of live frontier states (tuples)
    start       index of the start state;  n0 = number of real points present in the start state
    pairs       list of the edges (i, j) that occur
    es_n, es_p  edge sets: es_n[e] = number of edges, es_p[e, :] = indices into pairs; the first es_ns[e]
                edges join two window points, the others contain the new point N
    es_buf      index of a work buffer for the edge sets whose cost depends on the classes of N and is not a
                single table row (-1 otherwise); nbuf = number of buffers
    ch_ptr, ch_es, ch_next   choices of state f are q = ch_ptr[f] .. ch_ptr[f+1]-1 with edge set ch_es[q] and
                             next state ch_next[q]
    completions[f]  all sets of edges among the window points that complete the frontier f to one path
                    (used by the finite tests and by the description of the right end of a strip)

Spur choices (parameter spos of build, 0 = none).  At an arrival the present point with index spos (1 <= spos
<= w; the default of the spur engine is w-1) is the designated point.  If it is isolated, it may be removed from
the path of its strip before the choice of the edges: its label becomes C_ and no edge ever touches it.  The
point is then joined by a doubled edge to a point of a neighbouring strip (see draft_spur.tex).  build returns
    spur_to[f]  index of the frontier state after the spur of the designated point, or -1 when the designated
                point of f is not isolated or the resulting state is not live.
A frontier state is live if arbitrarily long sequences of choices WITHOUT spurs start from it; the reachable set
is computed with the choices and the spurs.

Start conventions.  early: after the first point; the frontier is (M, C, ..., C), the positions 2..w are
virtual closed points (no edge ever touches a closed point).  late and free: after the first w points, no edge
has been added; the frontier is (I, ..., I, M) with the first point of the strip at position w.
In all rules the first point of the strip is an end of the final path, and the other end is one of the last w
points.
"""
import itertools

import numpy as np

C_, I_, M_ = 0, 1, 2


def a_count(n):
    """number of labelings of n positions by C, I and pairs: sum_k C(n,2k) (2k-1)!! 2^(n-2k)"""
    from math import comb
    tot = 0
    for k in range(0, n // 2 + 1):
        df = 1
        for t in range(1, 2 * k, 2):
            df *= t
        tot += comb(n, 2 * k) * df * 2 ** (n - 2 * k)
    return tot


def canon(lab):
    """normal form: pair numbers 3, 4, ... in order of first appearance"""
    m = {}
    out = []
    for x in lab:
        if x >= 3:
            if x not in m:
                m[x] = 3 + len(m)
            out.append(m[x])
        else:
            out.append(x)
    return tuple(out)


def is_state(lab):
    if sum(1 for x in lab if x == M_) != 1:
        return False
    for x in set(lab):
        if x >= 3 and sum(1 for y in lab if y == x) != 2:
            return False
    return True


def all_states(w):
    """all frontier states of window size w in normal form, sorted"""
    npair = (w - 1) // 2
    alphabet = [C_, I_, M_] + [3 + k for k in range(npair)]
    res = set()
    for lab in itertools.product(alphabet, repeat=w):
        if is_state(lab) and canon(lab) == lab:
            res.add(lab)
    return sorted(res)


def join(lab, x, y):
    """
    add the edge {x, y} to the labelled structure lab (list over the present points).
    Returns the new list, or None when the edge is not allowed (a closed end point, or a cycle).
    """
    if x == y:
        return None
    lx, ly = lab[x], lab[y]
    if lx == C_ or ly == C_:
        return None
    if lx >= 3 and lx == ly:
        return None                      # the two ends of one secondary path: the edge would close a cycle
    if lx == M_ and ly == M_:
        return None
    lab = list(lab)
    if lx == I_ and ly == I_:
        new = max(max(lab), 2) + 1
        lab[x] = new
        lab[y] = new
        return lab
    # order so that (lx, ly) is one of (I, M), (I, S), (M, S), (S, S')
    if ly == I_ or (ly == M_ and lx >= 3):
        x, y = y, x
        lx, ly = ly, lx
    if lx == I_ and ly == M_:
        lab[x] = M_
        lab[y] = C_
    elif lx == I_ and ly >= 3:
        lab[x] = ly
        lab[y] = C_
    elif lx == M_ and ly >= 3:
        other = [k for k in range(len(lab)) if lab[k] == ly and k != y][0]
        lab[x] = C_
        lab[y] = C_
        lab[other] = M_
    else:                                # two ends of different secondary paths
        other = [k for k in range(len(lab)) if lab[k] == ly and k != y][0]
        lab[x] = C_
        lab[y] = C_
        lab[other] = lx
    return lab


def apply_edges(lab, edges):
    for (i, j) in edges:
        lab = join(lab, i, j)
        if lab is None:
            return None
    return lab


def raw_choices(rule, state):
    """all choices of one state: list of (edges, next_state); edges is a tuple of pairs (i, j), i < j"""
    w = len(state)
    present = [I_] + list(state)
    out = []
    if rule == 'early':
        cand = [k for k in range(1, w + 1) if present[k] != C_]
        sets = [()] + [(k,) for k in cand] + list(itertools.combinations(cand, 2))
        edge_sets = [tuple((0, k) for k in T) for T in sets]
    elif rule == 'late':
        lo = present[w]
        need = 0 if lo == C_ else (2 if lo == I_ else 1)
        cand = [k for k in range(0, w) if present[k] != C_]
        edge_sets = [tuple((k, w) for k in T) for T in itertools.combinations(cand, need)]
    elif rule == 'free':
        allp = [(i, j) for i in range(0, w + 1) for j in range(i + 1, w + 1)
                if present[i] != C_ and present[j] != C_]
        edge_sets = []
        for r in range(0, w + 2):
            edge_sets += list(itertools.combinations(allp, r))
    else:
        raise ValueError('unknown rule ' + rule)
    for es in edge_sets:
        lab = apply_edges(present, es)
        if lab is None:
            continue
        if lab[w] != C_:
            continue                     # the oldest present point must be closed when it leaves
        nxt = canon(lab[0:w])
        # fixed order of the edges of a choice: edges between window points first, then edges of N
        es = tuple(sorted(es, key=lambda pr: (pr[0] == 0, pr)))
        out.append((es, nxt))
    return out


def start_state(rule, w):
    if rule == 'early':
        return tuple([M_] + [C_] * (w - 1)), 1
    return tuple([I_] * (w - 1) + [M_]), w


def completions_of(state):
    """all edge sets among the window points (positions 1..w) that turn the frontier into one complete path"""
    w = len(state)
    lab0 = [C_] + list(state)            # present index 0 unused (closed), positions 1..w
    allp = [(i, j) for i in range(1, w + 1) for j in range(i + 1, w + 1)]
    res = []
    for r in range(0, len(allp) + 1):
        for es in itertools.combinations(allp, r):
            lab = apply_edges(lab0, es)
            if lab is None:
                continue
            rest = lab[1:]
            if sum(1 for x in rest if x == M_) == 1 and all(x in (C_, M_) for x in rest):
                res.append(tuple(es))
    return res


def spur_state(state, spos):
    """the frontier state after the spur of the designated present point spos (window position spos), or None
    when that point is not isolated"""
    if spos < 1 or spos > len(state) or state[spos - 1] != I_:
        return None
    lab = list(state)
    lab[spos - 1] = C_
    return canon(lab)


def build(rule, w, verbose=False, spos=0):
    if not (0 <= spos <= w):
        raise ValueError('spos must be 0 (no spur) or a present index 1..w')
    allst = all_states(w)
    n_all = len(allst)
    assert n_all == w * a_count(w - 1), (n_all, w * a_count(w - 1))
    raw = {s: raw_choices(rule, s) for s in allst}
    s0, n0 = start_state(rule, w)
    spur_raw = {s: (spur_state(s, spos) if spos > 0 else None) for s in allst}

    def successors(s):
        out = [t for (_, t) in raw[s]]
        if spur_raw[s] is not None:
            out.append(spur_raw[s])
        return out
    # 1. reachable from the start (choices and spurs)
    reach = {s0}
    stack = [s0]
    while stack:
        s = stack.pop()
        for t in successors(s):
            if t not in reach:
                reach.add(t)
                stack.append(t)
    # 2. states with an infinite continuation (greatest fixed point), inside the reachable set
    live = set(reach)
    changed = True
    while changed:
        changed = False
        for s in list(live):
            if not any(t in live for (_, t) in raw[s]):
                live.discard(s)
                changed = True
    assert s0 in live
    # 3. reachable from the start through live states (choices and spurs)
    reach2 = {s0}
    stack = [s0]
    while stack:
        s = stack.pop()
        for t in successors(s):
            if t in live and t not in reach2:
                reach2.add(t)
                stack.append(t)
    live = reach2
    states = sorted(live)
    idx = {s: k for k, s in enumerate(states)}
    choices = []
    for s in states:
        lst = [(es, idx[t]) for (es, t) in raw[s] if t in live]
        assert lst
        choices.append(lst)
    spur_to = -np.ones(len(states), dtype=np.int64)
    for f, s in enumerate(states):
        t = spur_raw[s]
        if t is not None and t in live:
            spur_to[f] = idx[t]
    # closed classes of the frontier graph: states from which s can be reached back
    succ = [sorted(set([t for (_, t) in lst] + ([int(spur_to[f])] if spur_to[f] >= 0 else [])))
            for f, lst in enumerate(choices)]
    F = len(states)

    def reach_from(k):
        seen = {k}
        st = [k]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        return seen
    R = [reach_from(k) for k in range(F)]
    closed_members = [k for k in range(F) if all(k in R[y] for y in R[k])]   # k lies in a closed class
    # number of closed classes
    classes = []
    for k in closed_members:
        cl = frozenset(R[k])
        if cl not in classes:
            classes.append(cl)
    n_closed_classes = len(classes)
    has_loop = any(k in succ[k] for k in closed_members)
    # tables
    pairs = sorted(set(p for lst in choices for (es, _) in lst for p in es))
    pidx = {p: k for k, p in enumerate(pairs)}
    esets = sorted(set(es for lst in choices for (es, _) in lst), key=lambda e: (len(e), e))
    eidx = {e: k for k, e in enumerate(esets)}
    maxk = max(1, max(len(e) for e in esets))
    es_n = np.array([len(e) for e in esets], dtype=np.int64)
    es_ns = np.array([sum(1 for pr in e if pr[0] != 0) for e in esets], dtype=np.int64)   # edges without N
    # edge sets whose cost depends on (a, b) and is not a single table row need a work buffer in the engine
    es_buf = -np.ones(len(esets), dtype=np.int64)
    nbuf = 0
    for k, e in enumerate(esets):
        na = len(e) - int(es_ns[k])
        if na >= 1 and (na >= 2 or es_ns[k] >= 1):
            es_buf[k] = nbuf
            nbuf += 1
    es_p = np.zeros((len(esets), maxk), dtype=np.int64)
    for k, e in enumerate(esets):
        for t, p in enumerate(e):
            es_p[k, t] = pidx[p]
    ch_ptr = np.zeros(F + 1, dtype=np.int64)
    ch_es, ch_next = [], []
    for f, lst in enumerate(choices):
        for (es, t) in lst:
            ch_es.append(eidx[es])
            ch_next.append(t)
        ch_ptr[f + 1] = len(ch_es)
    A = {
        'rule': rule, 'w': w, 'n_all': n_all, 'states': states, 'F': F, 'start': idx[s0], 'n0': n0,
        'choices': choices, 'pairs': pairs, 'esets': esets,
        'pair_i': np.array([p[0] for p in pairs], dtype=np.int64),
        'pair_j': np.array([p[1] for p in pairs], dtype=np.int64),
        'es_n': es_n, 'es_ns': es_ns, 'es_buf': es_buf, 'nbuf': nbuf, 'es_p': es_p, 'ch_ptr': ch_ptr,
        'ch_es': np.array(ch_es, dtype=np.int64), 'ch_next': np.array(ch_next, dtype=np.int64),
        'n_reach': len(reach), 'n_closed_classes': n_closed_classes,
        'n_closed_states': len(closed_members), 'closed_has_loop': has_loop,
        'completions': [completions_of(s) for s in states],
        'spos': spos, 'spur_to': spur_to, 'n_spur': int(np.sum(spur_to >= 0)),
    }
    if verbose:
        print(describe(A))
    return A


def label_str(s):
    names = {C_: 'C', I_: 'I', M_: 'M'}
    return ''.join(names.get(x, chr(ord('a') + x - 3)) for x in s)


def describe(A):
    nch = [len(c) for c in A['choices']]
    return ('rule=%s w=%d spos=%d all_states=%d reachable=%d live=%d spur_states=%d closed_classes=%d '
            'closed_states=%d loop=%s choices(min/mean/max)=%d/%.2f/%d pairs=%d edge_sets=%d start=%s'
            % (A['rule'], A['w'], A['spos'], A['n_all'], A['n_reach'], A['F'], A['n_spur'], A['n_closed_classes'],
               A['n_closed_states'], A['closed_has_loop'], min(nch), sum(nch) / len(nch), max(nch), len(A['pairs']),
               len(A['esets']), label_str(A['states'][A['start']])))


if __name__ == '__main__':
    for w in range(1, 6):
        print('w=%d: number of frontier states %d (formula %d)' % (w, len(all_states(w)), w * a_count(w - 1)))
    for rule in ('early', 'late', 'free'):
        for w in range(2, 6):
            if rule == 'free' and w > 4:
                continue
            for spos in range(1, w + 1):
                A0 = build(rule, w)
                A = build(rule, w, spos=spos)
                same = A['states'] == A0['states']
                print('spur: ' + describe(A) + '  same states as without spur: %s' % same)
    for rule in ('early', 'late', 'free'):
        for w in range(1, 6):
            if rule == 'free' and w > 4:
                continue
            A = build(rule, w)
            print(describe(A))
            if w <= 2:
                for f, s in enumerate(A['states']):
                    print('   ', label_str(s), [(es, label_str(A['states'][t])) for (es, t) in A['choices'][f]])
