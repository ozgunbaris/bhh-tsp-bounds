"""
automaton_check.py  (independent check of the upper bound)

Frontier states, late-decision choices, live states and spurs, written from Section 10.5 (configurations,
labels, Lemma "Joining two ends", arrival step, late decision, live states) and Section 10.8 (spurs,
live states with spurs, allowed spurs) of paper/bhh_bounds.tex.

A label list has one entry per window position 1..w (position 1 = newest vertex):
    'C'          closed
    'I'          isolated
    'M'          main end
    ('S', j)     end of a secondary path whose other end is at position j
During an arrival step the same labels refer to the present vertices 0..w (0 = the new vertex, k = window
position k), and the partner index of a secondary end is a present index.

The engine numbers the frontier states by the sorted list of their codes (code: C=0, I=1, M=2, the two ends
of a secondary path share a number 3, 4, ... in the order of first appearance).  This module produces the
same codes and the same sorted order from its own construction; compare_order.py checks the equality with
the engine's list.
"""
from itertools import combinations

C, I, M = 'C', 'I', 'M'


def kind(lab):
    return 'S' if isinstance(lab, tuple) else lab


def join(pres, x, y):
    """add the edge {x, y} by Lemma 'Joining two ends'; returns the new label tuple or None if not allowed"""
    if x == y:
        return None
    lx, ly = pres[x], pres[y]
    if lx == C or ly == C:
        return None
    kx, ky = kind(lx), kind(ly)
    if kx == 'S' and lx[1] == y:
        return None                       # the two ends of one secondary path: the edge would close a cycle
    new = list(pres)
    if kx == I and ky == I:               # (a)
        new[x] = ('S', y)
        new[y] = ('S', x)
    elif {kx, ky} == {I, M}:              # (b)
        i, mm = (x, y) if kx == I else (y, x)
        new[mm] = C
        new[i] = M
    elif {kx, ky} == {I, 'S'}:            # (c)
        i, e = (x, y) if kx == I else (y, x)
        p = pres[e][1]
        new[e] = C
        new[i] = ('S', p)
        new[p] = ('S', i)
    elif {kx, ky} == {M, 'S'}:            # (d)
        mm, e = (x, y) if kx == M else (y, x)
        p = pres[e][1]
        new[e] = C
        new[mm] = C
        new[p] = M
    elif kx == 'S' and ky == 'S':         # (e)
        p1, p2 = lx[1], ly[1]
        new[x] = C
        new[y] = C
        new[p1] = ('S', p2)
        new[p2] = ('S', p1)
    else:
        raise AssertionError('two main ends')
    return tuple(new)


def check_state(lab):
    """properties of a label list: exactly one main end, consistent secondary pairs"""
    if sum(1 for t in lab if t == M) != 1:
        return False
    for k, t in enumerate(lab):
        if kind(t) == 'S':
            j = t[1]
            if not (0 <= j < len(lab)) or j == k or kind(lab[j]) != 'S' or lab[j][1] != k:
                return False
    return True


def code(f):
    """engine code of a label list f of the window positions 1..w (partners given as 0-based list indices)"""
    out = [None] * len(f)
    nxt = 3
    for k, t in enumerate(f):
        if t == C:
            out[k] = 0
        elif t == I:
            out[k] = 1
        elif t == M:
            out[k] = 2
        elif out[k] is None:
            out[k] = nxt
            out[t[1]] = nxt
            nxt += 1
    return tuple(out)


def late_choices(f, w):
    """all choices of the late-decision family at a frontier f (tuple of w labels, partners 0-based list indices,
    so that list index k-1 is window position k).

    Present vertices: 0 = new isolated vertex, k = window position k.  Present vertex w (the oldest) receives the
    0, 1 or 2 edges it needs to become closed.  Returns a list of (partners, next frontier)."""
    # labels of the present vertices; a partner at list index j (position j+1) is present vertex j+1
    pres = [I] + [(('S', t[1] + 1) if kind(t) == 'S' else t) for t in f]
    pres = tuple(pres)
    need = {C: 0, I: 2, M: 1, 'S': 1}[kind(pres[w])]
    out = []
    for X in combinations(range(w), need):
        results = []
        for order in ([X] if len(X) < 2 else [X, X[::-1]]):
            p = pres
            for x in order:
                p = join(p, w, x)
                if p is None:
                    break
            results.append(p)
        if len(results) == 2 and (results[0] is None) != (results[1] is None):
            raise AssertionError('validity depends on the order of the edges')
        if len(results) == 2 and results[0] is not None and results[0] != results[1]:
            raise AssertionError('labels depend on the order of the edges')
        p = results[0]
        if p is None:
            continue
        if p[w] != C:
            raise AssertionError('oldest vertex not closed after the choice')
        # shift: present vertex k becomes window position k+1, i.e. list index k
        nf = []
        for k in range(w):
            t = p[k]
            if kind(t) == 'S':
                if t[1] == w:
                    raise AssertionError('partner leaves the window')
                nf.append(('S', t[1]))      # present index j -> position j+1 -> list index j
            else:
                nf.append(t)
        nf = tuple(nf)
        if not check_state(nf):
            raise AssertionError('invalid next frontier')
        out.append((X, nf))
    return out


def spur_of(f, d):
    """frontier after the spur of the designated vertex (window position d), or None if it is not isolated"""
    if f[d - 1] != I:
        return None
    g = list(f)
    g[d - 1] = C
    return tuple(g)


def start_late(w):
    return tuple([I] * (w - 1) + [M])


def build(w, d):
    """live frontier states of the late family with spurs at the designated index d (d = 0: no spurs).

    Returns a dict with the live states in the engine order (sorted codes), the allowed choices (partner sets and
    next indices) and spur_to (index of the live state after a spur, or -1)."""
    start = start_late(w)
    # reachable set over choice edges and spur edges
    seen = {start}
    todo = [start]
    succ = {}
    while todo:
        f = todo.pop()
        ch = late_choices(f, w)
        succ[f] = ch
        nxt = [nf for _, nf in ch]
        if d > 0:
            g = spur_of(f, d)
            if g is not None:
                nxt.append(g)
        for nf in nxt:
            if nf not in seen:
                seen.add(nf)
                todo.append(nf)
    # states from which arbitrarily long sequences of choices without spurs start: greatest fixed point
    alive = set(seen)
    while True:
        rem = {f for f in alive if not any(nf in alive for _, nf in succ[f])}
        if not rem:
            break
        alive -= rem
    live = sorted(alive, key=code)
    index = {f: i for i, f in enumerate(live)}
    choices = []
    for f in live:
        choices.append([(X, index[nf]) for X, nf in succ[f] if nf in index])
    spur_to = []
    for f in live:
        g = spur_of(f, d) if d > 0 else None
        spur_to.append(index[g] if (g is not None and g in index) else -1)
    return dict(w=w, d=d, live=live, codes=[code(f) for f in live], choices=choices, spur_to=spur_to,
                start=index.get(start, -1), n_reach=len(seen),
                n_choices=sum(len(c) for c in choices), n_spur=sum(1 for t in spur_to if t >= 0))


def all_label_lists(w):
    """all label lists of w positions with exactly one main end (for the count w*a(w-1))"""
    res = set()

    def rec(k, cur):
        if k == w:
            t = tuple(cur)
            if check_state(t):
                res.add(code(t))
            return
        if cur[k] is not None:
            rec(k + 1, cur)
            return
        for lab in (C, I, M):
            cur[k] = lab
            rec(k + 1, cur)
            cur[k] = None
        for j in range(k + 1, w):
            if cur[j] is None:
                cur[k] = ('S', j)
                cur[j] = ('S', k)
                rec(k + 1, cur)
                cur[k] = None
                cur[j] = None

    rec(0, [None] * w)
    return res


if __name__ == '__main__':
    for w in (2, 3, 4, 5):
        A0 = build(w, 0)
        print('w=%d label lists %d live (no spurs) %d choices %d' % (w, len(all_label_lists(w)), len(A0['live']),
                                                                     A0['n_choices']))
        for d in range(1, w + 1):
            A = build(w, d)
            print('   d=%d live %d choices %d spur states %d reachable %d' % (d, len(A['live']), A['n_choices'],
                                                                           A['n_spur'], A['n_reach']))
