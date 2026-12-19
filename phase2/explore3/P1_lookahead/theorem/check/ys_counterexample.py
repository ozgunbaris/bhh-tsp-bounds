"""
ys_counterexample.py (theorem/check, 10 December 2026, Chicago time)

Counterexample to the second sentence of Corollary Y1.S of THEOREM_Y1.md as written.
Trivial schedule, one frontier state f, window positions 1 and 2, two classes {A, B} at every age,
fresh class at position 0 with probability 1/2 each, shift: next c1 = kappa_0, next c2 = kappa_1 = c1.
All costs 0 and no spurs, so the set of relevant positions of f can be empty: (i) and (ii) hold.
Store map sigma(f, c1, c2) = (f, c2): it determines f and the (empty) relevant cells, so (iii) holds.
V'(f, A) = 0, V'(f, B) = 1.  r(s) = left side of (Y1) minus V(s).
"""
from fractions import Fraction as Fr

Vp = {'A': Fr(0), 'B': Fr(1)}
states = [(c1, c2) for c1 in 'AB' for c2 in 'AB']


def r(c1, c2):
    lhs = sum(Fr(1, 2) * (0 + Vp[c1]) for k0 in 'AB')   # next state (k0, c1), V read through sigma -> c1
    return lhs - Vp[c2]


full = max(r(*s) for s in states)
fibre_reps = {'A': ('A', 'A'), 'B': ('A', 'B')}            # one full state per fibre of sigma (c1 = A)
per_fibre = max(r(*fibre_reps[k]) for k in fibre_reps)
for s in states:
    print('state', s, 'r =', r(*s))
print('max r over every full state  :', full)
print('max r over one state per fibre:', per_fibre)
