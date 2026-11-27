"""
fsm.py -- frontier state machines for paths built from left to right in a strip.

Own implementation for the folder ub_lab_other (no code imported from other folders).

Slots: the last W points in order of increasing x (slot 0 = oldest, slot W-1 = newest).
Labels:
    C (-1)  closed, degree 2
    Z (-2)  isolated, degree 0
    A (-3)  degree 1, end of a main partial path (its other end lies left of the window)
    q >= 0  degree 1, end of a secondary partial path whose other end is slot q
A machine with npaths main paths has exactly npaths labels A in every state.

Step (early decision): a new point N arrives and is joined to a set T of at most two slots
that are not closed.  After the update slot 0 must be closed; then it leaves.
Options:
    kmax      : at most kmax slots that are not closed after every step ("open-point memory")
    npaths    : number of main paths (1 = one path through the strip, 2 = two parallel paths)
"""
import itertools
import numpy as np

C_, Z_, A_ = -1, -2, -3


def step_state(state, T, W):
    """Return the next state (tuple) or None if the step is not allowed."""
    st = list(state) + [Z_]
    new = W
    for q in T:
        lq = st[q]
        ln = st[new]
        if lq == C_ or ln == C_:
            return None
        if ln == q:                 # N and q are the two ends of one secondary path: cycle
            return None
        # far end of the component on the side of N and on the side of q
        e1 = new if ln == Z_ else ('OUT' if ln == A_ else ln)
        e2 = q if lq == Z_ else ('OUT' if lq == A_ else lq)
        if ln != Z_:
            st[new] = C_
        if lq != Z_:
            st[q] = C_
        if e1 == 'OUT' and e2 == 'OUT':
            return None             # would join two main paths
        if e1 == 'OUT':
            st[e2] = A_
        elif e2 == 'OUT':
            st[e1] = A_
        else:
            st[e1] = e2
            st[e2] = e1
    if st[0] != C_:
        return None
    rest = st[1:]
    return tuple(e - 1 if e >= 0 else e for e in rest)


def all_actions(W):
    acts = [()]
    acts += [(j,) for j in range(W)]
    acts += [(j, k) for j in range(W) for k in range(j + 1, W)]
    return acts


def syntactic_states(W, npaths=1):
    """All label vectors with exactly npaths labels A; the others closed, isolated or paired."""
    out = []

    def rec(i, cur, open_slots, na):
        if i == W:
            if not open_slots and na == npaths:
                out.append(tuple(cur))
            return
        # closed / isolated / A
        for lab in (C_, Z_):
            cur.append(lab)
            rec(i + 1, cur, open_slots, na)
            cur.pop()
        if na < npaths:
            cur.append(A_)
            rec(i + 1, cur, open_slots, na + 1)
            cur.pop()
        # close a pair with an earlier open slot
        for j in list(open_slots):
            cur[j] = i
            cur.append(j)
            open_slots.remove(j)
            rec(i + 1, cur, open_slots, na)
            open_slots.add(j)
            cur.pop()
            cur[j] = None
        # open a pair
        cur.append(None)
        open_slots.add(i)
        rec(i + 1, cur, open_slots, na)
        open_slots.remove(i)
        cur.pop()

    rec(0, [], set(), 0)
    return out


def count_syntactic(W, npaths=1):
    states = syntactic_states(W, npaths)
    acts = all_actions(W)
    ntr = 0
    for s in states:
        for T in acts:
            if step_state(s, T, W) is not None:
                ntr += 1
    return len(states), ntr


def n_open(state):
    return sum(1 for e in state if e != C_)


def build(W, npaths=1, kmax=None, start=None, verbose=False):
    """Reachable and alive states, transitions sorted by source.
    Returns dict with arrays: states (ns, W), rowptr (ns+1), q1, q2, dst, s0, nopen."""
    acts = all_actions(W)
    if start is None:
        start = tuple([C_] * (W - npaths) + [A_] * npaths)
    index = {start: 0}
    states = [start]
    trans = []
    head = 0
    while head < len(states):
        s = states[head]
        for T in acts:
            if any(s[q] == C_ for q in T):
                continue
            t = step_state(s, T, W)
            if t is None:
                continue
            if kmax is not None and n_open(t) > kmax:
                continue
            j = index.get(t)
            if j is None:
                j = len(states)
                index[t] = j
                states.append(t)
            trans.append((head, T[0] if len(T) > 0 else -1, T[1] if len(T) > 1 else -1, j))
        head += 1
    ns = len(states)
    src = np.array([t[0] for t in trans], dtype=np.int64)
    dst = np.array([t[3] for t in trans], dtype=np.int64)
    alive = np.ones(ns, dtype=bool)
    while True:
        has = np.zeros(ns, dtype=bool)
        ok = alive[dst]
        has[src[ok]] = True
        new_alive = alive & has
        if (new_alive == alive).all():
            break
        alive = new_alive
    # also keep only states reachable from the start through alive states
    reach = np.zeros(ns, dtype=bool)
    if alive[0]:
        adj = [[] for _ in range(ns)]
        for (s, a, b, t) in trans:
            if alive[s] and alive[t]:
                adj[s].append(t)
        stack = [0]
        reach[0] = True
        while stack:
            s = stack.pop()
            for t in adj[s]:
                if not reach[t]:
                    reach[t] = True
                    stack.append(t)
    keep = alive & reach
    newid = -np.ones(ns, dtype=np.int64)
    newid[keep] = np.arange(keep.sum())
    tr2 = sorted((newid[s], a, b, newid[t]) for (s, a, b, t) in trans if keep[s] and keep[t])
    st2 = [s for i, s in enumerate(states) if keep[i]]
    n2 = len(st2)
    rowptr = np.zeros(n2 + 1, dtype=np.int64)
    for (s, a, b, t) in tr2:
        rowptr[s + 1] += 1
    rowptr = np.cumsum(rowptr)
    m = dict(W=W, npaths=npaths, kmax=-1 if kmax is None else kmax,
             states=np.array(st2, dtype=np.int8).reshape(n2, W),
             rowptr=rowptr,
             q1=np.array([t[1] for t in tr2], dtype=np.int32),
             q2=np.array([t[2] for t in tr2], dtype=np.int32),
             dst=np.array([t[3] for t in tr2], dtype=np.int32),
             s0=int(newid[0]),
             nopen=np.array([n_open(s) for s in st2], dtype=np.int32),
             n_reach=ns)
    if verbose:
        print(f"W={W} npaths={npaths} kmax={kmax}: reachable {ns}, kept {n2}, "
              f"transitions {len(tr2)}")
    return m


def state_str(s):
    out = []
    for e in s:
        out.append({C_: 'C', Z_: 'Z', A_: 'A'}.get(int(e), str(int(e))))
    return ''.join(out)


if __name__ == '__main__':
    print("syntactic counts (states, transitions) for one main path:")
    for W in range(1, 7):
        ns, ntr = count_syntactic(W, 1)
        m = build(W, 1)
        print(f"  W={W}: syntactic states {ns}, transitions {ntr}; alive+reachable states "
              f"{m['states'].shape[0]}, transitions {len(m['dst'])}")
    for W in (2, 3):
        m = build(W, 1)
        print(f"  W={W} alive states:", [state_str(s) for s in m['states']])
    print("open-point memory machines (kmax):")
    for W in (6, 8, 10, 12):
        for k in (2, 3, 4):
            m = build(W, 1, kmax=k)
            print(f"  W={W} kmax={k}: states {m['states'].shape[0]}, transitions {len(m['dst'])}")
    print("two main paths:")
    for W in (2, 3, 4, 5, 6):
        m = build(W, 2)
        print(f"  W={W}: states {m['states'].shape[0]}, transitions {len(m['dst'])}")
