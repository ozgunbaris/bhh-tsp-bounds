"""
check_automaton_w5.py

Independent check of the frontier automaton with spurs of upper/spur/ub_automaton.py for the late-decision
family, window w (default 5), every designated index d = spos.

The configurations are explicit graphs (adjacency sets on the ranks 1..n and a set of spurred ranks).  Labels,
spur eligibility, allowed edge sets and validity are computed from the explicit graph with the definitions of
Section 10 of the paper and Section 4 of draft_spur.tex; join() and canon() of the program are not used.

For every frontier state that occurs, up to REP explicit representatives reached by different histories are
expanded.  The transitions (spur flag, edge set, next labels) must not depend on the representative.  Then the
live set is computed with the definition of the draft (reachable with spurs and choices, arbitrarily long
continuations without spurs) and compared with ub_automaton.build(..., spos=d): states, choices with next
states, and spur_to.
"""
import itertools
import sys
from collections import defaultdict, deque

W, REP, MAXN = 5, 25, 40


class Conf:
    __slots__ = ('n', 'adj', 'spur')

    def __init__(self, n, adj, spur):
        self.n = n
        self.adj = adj
        self.spur = spur

    def copy(self):
        return Conf(self.n, {k: set(v) for k, v in self.adj.items()}, set(self.spur))


def comp_of(conf, v):
    seen = {v}
    st = [v]
    while st:
        x = st.pop()
        for y in conf.adj[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    return seen


def ends_of(conf, comp):
    if len(comp) == 1:
        return list(comp)
    return [x for x in comp if len(conf.adj[x]) <= 1]


def valid(conf, w):
    """(C1)-(C4) with spurs; active set = window ranks n-w+1..n minus spurred"""
    n = conf.n
    win = set(r for r in range(max(1, n - w + 1), n + 1)) - conf.spur
    for v in range(1, n + 1):
        if v in conf.spur:
            if conf.adj[v]:
                return False
            continue
        if len(conf.adj[v]) > 2:
            return False
        for u in conf.adj[v]:
            if abs(u - v) > w or u in conf.spur:
                return False
    if len(conf.adj[1]) > 1 or 1 in conf.spur:
        return False
    seen = set()
    for v in range(1, n + 1):
        if v in conf.spur or v in seen:
            continue
        comp = comp_of(conf, v)
        seen |= comp
        ne = sum(len(conf.adj[x]) for x in comp) // 2
        if ne != len(comp) - 1:
            return False                     # cycle
        ends = ends_of(conf, comp)
        if len(comp) > 1 and len(ends) != 2:
            return False
        if 1 in comp:
            other = [x for x in ends if x != 1] if len(comp) > 1 else [1]
            if len(other) != 1 or other[0] not in win:
                return False
        else:
            for x in ends:
                if x not in win:
                    return False
    return True


def labels(conf, w):
    """frontier labels of window positions 1..w (position k = rank n+1-k), in normal form"""
    n = conf.n
    main = comp_of(conf, 1)
    out = []
    pairmap = {}
    for k in range(1, w + 1):
        r = n + 1 - k
        if r < 1 or r in conf.spur:
            out.append(0)
            continue
        d = len(conf.adj[r])
        if d == 2 or (r == 1 and d == 1):
            out.append(0)
            continue
        if r in main:
            out.append(2)
            continue
        if d == 0:
            out.append(1)
            continue
        comp = comp_of(conf, r)
        key = frozenset(ends_of(conf, comp))
        if key not in pairmap:
            pairmap[key] = 3 + len(pairmap)
        out.append(pairmap[key])
    return tuple(out)


def expand(conf, w, d):
    """all (spur flag, edges as present index pairs (k, w), child conf) from conf at the arrival of rank n+1"""
    n = conf.n
    res = []
    base = conf.copy()
    base.n = n + 1
    base.adj[n + 1] = set()
    options = [(0, base)]
    pd = n + 1 - d
    if 1 <= pd <= n and pd != 1 and pd not in conf.spur and not conf.adj[pd]:
        main = comp_of(conf, 1)
        if pd not in main:                     # isolated, not the main end
            c2 = base.copy()
            c2.spur.add(pd)
            options.append((1, c2))
    old = n + 1 - w
    for flag, c in options:
        if old < 1:
            raise RuntimeError('late family starts at n0 = w')
        if old in c.spur:
            need = 0
        else:
            need = (1 if old == 1 else 2) - len(c.adj[old])
        if need < 0:
            raise RuntimeError('degree')
        cand = [k for k in range(0, w) if (n + 1 - k) >= 1 and (n + 1 - k) not in c.spur
                and len(c.adj[n + 1 - k]) < 2 and not (n + 1 - k == 1 and len(c.adj[1]) >= 1)]
        for T in itertools.combinations(cand, need):
            c3 = c.copy()
            for k in T:
                u = n + 1 - k
                c3.adj[u].add(old)
                c3.adj[old].add(u)
            if valid(c3, w):
                res.append((flag, tuple(sorted((k, w) for k in T)), c3))
    return res


def main():
    global W, REP, MAXN
    sys.path.insert(0, sys.argv[1])          # folder of the program under test (upper/spur)
    import ub_automaton as ua
    W = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    REP = int(sys.argv[3]) if len(sys.argv) > 3 else 25
    MAXN = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    w = W
    report = []
    allok = True
    for d in range(1, w + 1):
        start = Conf(w, {r: set() for r in range(1, w + 1)}, set())
        assert valid(start, w)
        lab0 = labels(start, w)
        trans = {}                 # label -> frozenset of (flag, edges, next label)
        nrep = defaultdict(int)
        conflicts = 0
        q = deque([start])
        nrep[lab0] = 1
        nexp = 0
        while q:
            c = q.popleft()
            lab = labels(c, w)
            tr = set()
            for flag, es, c2 in expand(c, w, d):
                lab2 = labels(c2, w)
                tr.add((flag, es, lab2))
                if nrep[lab2] < REP and c2.n <= MAXN:
                    nrep[lab2] += 1
                    q.append(c2)
            tr = frozenset(tr)
            nexp += 1
            if lab in trans and trans[lab] != tr:
                conflicts += 1
            trans.setdefault(lab, tr)
        # live set per the draft
        reach = set()
        st = [lab0]
        reach.add(lab0)
        while st:
            s = st.pop()
            for (_, _, t) in trans[s]:
                if t not in reach:
                    reach.add(t)
                    st.append(t)
        live = set(reach)
        ch = True
        while ch:
            ch = False
            for s in list(live):
                if not any(fl == 0 and t in live for (fl, _, t) in trans[s]):
                    live.discard(s)
                    ch = True
        r2 = {lab0}
        st = [lab0]
        while st:
            s = st.pop()
            for (_, _, t) in trans[s]:
                if t in live and t not in r2:
                    r2.add(t)
                    st.append(t)
        live = r2
        A = ua.build('late', w, spos=d)
        prog_states = set(A['states'])
        # the program also counts the frontier state right after a spur (before the choice) as a state; such a
        # state is reached by a spur alone.  Extra program states are accepted only if they are of this kind.
        spur_targets = set(A['states'][t] for t in A['spur_to'] if t >= 0)
        extra = prog_states - live
        ok_states = live <= prog_states and extra <= spur_targets
        if extra:
            print('    program states that occur only right after a spur: %d' % len(extra))
        mine_ch = {s: set((es, t) for (fl, es, t) in trans[s] if fl == 0 and t in live) for s in live}
        mine_sp = {s: [t for (fl, es, t) in trans[s] if fl == 1] for s in live}
        ok_ch = True
        ok_sp = True
        nsp = 0
        for f, s in enumerate(A['states']):
            if s not in live:
                continue
            prog = set((tuple(sorted(es)), A['states'][t]) for (es, t) in A['choices'][f])
            if prog != mine_ch[s]:
                ok_ch = False
            # spur target: label after spur, before choice = position d set to closed
            if A['spur_to'][f] >= 0:
                nsp += 1
                tgt = A['states'][A['spur_to'][f]]
                # my transitions with flag 1 must equal the choices of the target state (spur then choice)
                mine_after = set((es, t) for (fl, es, t) in trans[s] if fl == 1 and t in live)
                prog_after = set((tuple(sorted(es)), A['states'][t])
                                 for (es, t) in A['choices'][A['spur_to'][f]])
                if mine_after != prog_after:
                    ok_sp = False
            else:
                # no spur allowed by the program: then my spur transitions must lead nowhere live
                if any(t in live for (fl, es, t) in trans[s] if fl == 1):
                    ok_sp = False
        # random deep walks: explicit transitions after long histories must equal the recorded ones
        import random
        rng = random.Random(1000 + d)
        walk_conf = 0
        nsteps = 0
        for _ in range(200):
            c = start
            for _ in range(150):
                ex = expand(c, w, d)
                lab = labels(c, w)
                tr = frozenset((flag, es, labels(c2, w)) for flag, es, c2 in ex)
                if trans.get(lab) != tr:
                    walk_conf += 1
                # continue only through live labels (spurs taken with probability 1/2 when possible)
                opts = [x for x in ex if labels(x[2], w) in live]
                sp = [x for x in opts if x[0] == 1]
                if sp and rng.random() < 0.5:
                    c = rng.choice(sp)[2]
                else:
                    c = rng.choice([x for x in opts if x[0] == 0] or opts)[2]
                nsteps += 1
        print('    random walks: %d steps, conflicts with the recorded transitions: %d' % (nsteps, walk_conf))
        conflicts += walk_conf
        ok = ok_states and ok_ch and ok_sp and conflicts == 0
        allok &= ok
        line = ('late w=%d d=%d: explored labels=%d expansions=%d conflicts=%d live(mine)=%d live(prog)=%d '
                'spur states(prog)=%d same states=%s same choices=%s same spurs=%s n_choices=%d'
                % (w, d, len(trans), nexp, conflicts, len(live), len(prog_states), nsp, ok_states, ok_ch, ok_sp,
                   sum(len(v) for v in mine_ch.values())))
        print(line, flush=True)
        A0 = ua.build('late', w)
        print('    live states without spur transitions: %d; same set as with spurs: %s'
              % (A0['F'], set(A0['states']) == prog_states), flush=True)
    print('ALL OK' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
