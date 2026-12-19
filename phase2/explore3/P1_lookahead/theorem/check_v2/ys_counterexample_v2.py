"""
ys_counterexample_v2.py (theorem/check_v2, 10 December 2026, Chicago time)

Re-check of the counterexample theorem/check/ys_counterexample.py against the corrected Corollary Y1.S of
THEOREM_Y1_v2.md, whose condition (iii') reads: V(f, c) depends only on f and the cells of the relevant positions
of f; the pass visits one state per class of equal (f, relevant cells).

Part A.  The original counterexample (one frontier state f, window positions 1 and 2, classes {A, B}, fresh class at
position 0 with probability 1/2 each, zero costs, no spurs, store map sigma(f, c1, c2) = (f, c2), V'(A) = 0,
V'(B) = 1), for every choice R of relevant positions of f: which of (i), (ii), (iii) and (iii') hold, and the
maximum of r over one state per class (every choice of representatives) against the maximum over every full state.

Part B.  Random small revelation schedules with cell-dependent splits (1 to 3 children per cell, rational
conditional probabilities that are not doubles), three positions, three frontier states with random relevant sets,
choices that satisfy (ii), costs and spur rows that read only relevant and fresh coordinates (i), and spur terms
min_J [(1 - R_J) A0 + R_J A1 + Theta_J].
  B1  with V satisfying (iii'): the exact r(s) (rationals) is constant on every class of equal (f, relevant cells);
  B2  an upward-rounded pass that loops over every coordinate (irrelevant ones included, rounded weights): counts
      the classes whose doubles differ, and checks r_hat(s) >= exact r(s') for all s, s' in one class;
  B3  an upward-rounded pass that sums every irrelevant position out exactly (shortcut (i) of Corollary Y1.V):
      counts the classes whose doubles differ (expected 0) and checks r_hat >= exact r;
  B4  with V reading extra irrelevant positions (old (iii) holds for sigma = (f, relevant cells, extra cells),
      (iii') fails): how often the maximum over one state per fibre lies below the maximum over every full state.

Usage: nice -n 5 python3 -I -B ys_counterexample_v2.py [n_instances] [seed]
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

INF = math.inf


def up(x):
    return math.nextafter(x, INF)


def f_up(q):
    """smallest double >= the rational q (q >= 0)"""
    x = float(q)
    if Fr(x) < q:
        x = up(x)
    return x


# ---------------------------------------------------------------- Part A
def part_a():
    print('Part A: original counterexample (theorem/check/ys_counterexample.py) against (iii)')
    Vp = {'A': Fr(0), 'B': Fr(1)}
    cls = 'AB'
    states = [(c1, c2) for c1 in cls for c2 in cls]

    def V(s):
        return Vp[s[1]]                      # V = V' o sigma, sigma(f, c1, c2) = (f, c2)

    def r(s):
        c1, c2 = s
        lhs = sum(Fr(1, 2) * (0 + V((k0, c1))) for k0 in cls)   # next state (k0, c1)
        return lhs - V(s)

    full = max(r(s) for s in states)
    print('  r at every full state:', {s: str(r(s)) for s in states}, ' max =', full)
    # old pass: one state per fibre of sigma (fibres = equal c2), every choice of representatives
    fib = {}
    for s in states:
        fib.setdefault(s[1], []).append(s)
    fmax = sorted(set(max(r(s) for s in ch) for ch in itertools.product(*fib.values())))
    print('  old pass, one state per fibre of sigma: max r over the %d choices of representatives takes the values %s'
          ' (the original script uses c1 = A in both fibres: %s)'
          % (2 ** len(fib), [str(x) for x in fmax], max(r(('A', k)) for k in fib)))
    out = []
    for R in [(), (1,), (2,), (1, 2)]:
        cond_i = True                        # zero costs, no rows: nothing is read
        cond_ii = not (2 in R and 1 not in R)  # next position 2 comes from position 1; position 1 from fresh 0
        # old (iii): sigma(s) = (f, c2) determines the relevant cells  <=>  R is contained in {2}
        cond_iii = all(q == 2 for q in R)
        # (iii'): V depends only on the relevant cells
        cond_iii2 = all(V(s) == V(t) for s in states for t in states if all(s[q - 1] == t[q - 1] for q in R))
        classes = {}
        for s in states:
            classes.setdefault(tuple(s[q - 1] for q in R), []).append(s)
        reps_max = [max(r(s) for s in choice) for choice in itertools.product(*classes.values())]
        lo, hi = min(reps_max), max(reps_max)
        print('  R = %-7s (i) %d (ii) %d (iii) %d (iii\') %d | classes %d | max r over one state per class: '
              'from %s to %s over %d choices of representatives; full max %s'
              % (str(set(R)) if R else '{}', cond_i, cond_ii, cond_iii, cond_iii2, len(classes), lo, hi,
                 len(reps_max), full))
        out.append((R, cond_i, cond_ii, cond_iii, cond_iii2, lo, hi))
    # the counterexample: (i), (ii), (iii) hold and some choice of representatives gives max < full max
    old_broken = any(c1 and c2 and c3 and lo < full for (R, c1, c2, c3, c4, lo, hi) in out)
    new_ok = all(lo == full for (R, c1, c2, c3, c4, lo, hi) in out if c1 and c2 and c4)
    n_new = sum(1 for (R, c1, c2, c3, c4, lo, hi) in out if c1 and c2 and c4)
    print('  old Corollary Y1.S broken by the example (some R with (i)-(iii), per-class max < full max):', old_broken)
    print('  relevant sets with (i), (ii), (iii\'):', n_new,
          '; every choice of representatives gives the full max for all of them:', new_ok)
    return old_broken, new_ok


# ---------------------------------------------------------------- Part B
W = 3                      # window positions 1..W; position k holds a cell of age k-1; kappa_q has age q, q = 0..W
NF = 3


def rand_prob(rng, k):
    """k positive rationals that sum to 1, denominators chosen so that most are not doubles"""
    ws = [rng.choice([1, 2, 3, 4, 5, 7]) for _ in range(k)]
    tot = sum(ws)
    return [Fr(x, tot) for x in ws]


def build_tree(rng):
    """cells by age 0..W: cell id -> (age, parent, conditional prob given the parent)"""
    cells = {}
    children = {'root': []}
    for i, p in enumerate(rand_prob(rng, 2)):
        cid = ('0', i)
        cells[cid] = (0, 'root', p)
        children['root'].append(cid)
    for age in range(1, W + 1):
        for cid in [c for c in cells if cells[c][0] == age - 1]:
            k = rng.choice([1, 2, 2, 3])     # cell-dependent splits
            children[cid] = []
            for i, p in enumerate(rand_prob(rng, k)):
                nid = (cid, i)
                cells[nid] = (age, cid, p)
                children[nid] = []
                children[cid].append(nid)
    return cells, children


class Instance:
    def __init__(self, rng, extra):
        self.rng = rng
        self.cells, self.children = build_tree(rng)
        # relevant sets; frontier state 0 has R = {1}, which every f may reach under (ii)
        self.R = [frozenset({1})] + [frozenset(q for q in range(1, W + 1) if rng.random() < 0.5)
                                      for _ in range(NF - 1)]
        # extra positions that V reads (Part B4): irrelevant positions only
        self.E = []
        for f in range(NF):
            irr = [q for q in range(1, W + 1) if q not in self.R[f]]
            self.E.append(frozenset(q for q in irr if rng.random() < 0.7) if extra else frozenset())
        self.allowed = []
        for f in range(NF):
            src = set(self.R[f]) | {0}
            ok = [g for g in range(NF) if all((k - 1) in src for k in self.R[g])]   # condition (ii)
            self.allowed.append(ok)
        self.choices = [[rng.choice(self.allowed[f]) for _ in range(2)] for f in range(NF)]
        self.spur = [rng.random() < 0.7 for _ in range(NF)]
        self.spur_choices = [[rng.choice(self.allowed[f]) for _ in range(2)] for f in range(NF)]
        self.memo = {}
        self.theta = (Fr(1, 2), Fr(1))

    def rv(self, key, den):
        if key not in self.memo:
            self.memo[key] = Fr(self.rng.randint(0, 3 * den), den)
        return self.memo[key]

    def vval(self, f, c):
        """V(f, c): reads f and the cells of R(f) | E(f); stored as doubles so that the exact value is a double"""
        key = ('V', f, tuple(c[q - 1] if q in self.R[f] or q in self.E[f] else None for q in range(1, W + 1)))
        if key not in self.memo:
            self.memo[key] = Fr(float(Fr(self.rng.randint(0, 40), 7)))
        return self.memo[key]

    def rd(self, f, kap):
        """the coordinates of kappa that the costs and rows of f may read: fresh q = 0 and relevant q"""
        return tuple(kap[q] if (q == 0 or q in self.R[f]) else None for q in range(W + 1))

    def cost(self, f, which, i, kap):
        return self.rv(('c', f, which, i, self.rd(f, kap)), 3)

    def rows(self, f, kap):
        key = ('R', f, self.rd(f, kap))
        if key not in self.memo:
            a = Fr(self.rng.randint(1, 5), 11)
            b = a + Fr(self.rng.randint(1, 5), 13)
            self.memo[key] = (a, min(b, Fr(9, 10)))
        return self.memo[key]

    def states(self):
        lv = [[c for c in self.cells if self.cells[c][0] == k - 1] for k in range(1, W + 1)]
        for f in range(NF):
            for c in itertools.product(*lv):
                yield f, c

    def kappas(self, c, sumout_f=None):
        """decision configurations kappa in K(c) with their exact weights; with sumout_f, every irrelevant
        position of f is summed out exactly: one child, weight factor 1"""
        opts = [[(k, self.cells[k][2]) for k in self.children['root']]]
        for q in range(1, W + 1):
            ch = self.children[c[q - 1]]
            if sumout_f is not None and q not in self.R[sumout_f]:
                opts.append([(ch[0], Fr(1))])
            else:
                opts.append([(k, self.cells[k][2]) for k in ch])
        for combo in itertools.product(*opts):
            yield tuple(k for k, _ in combo), [p for _, p in combo]

    # exact bracket
    def T_exact(self, f, kap):
        nxt = kap[:W]                        # shift: c'_k = kappa_{k-1}, k = 1..W
        A0 = min(self.cost(f, 0, i, kap) + self.vval(g, nxt) for i, g in enumerate(self.choices[f]))
        if not self.spur[f]:
            return A0
        A1 = min(self.cost(f, 1, i, kap) + self.vval(g, nxt) for i, g in enumerate(self.spur_choices[f]))
        R1, R2 = self.rows(f, kap)
        Rs = (Fr(0), R1, R2)
        Th = (Fr(0), R1 * self.theta[0], R1 * self.theta[0] + (R2 - R1) * self.theta[1])
        return min((1 - Rs[J]) * A0 + Rs[J] * A1 + Th[J] for J in range(3))

    def r_exact(self, f, c):
        tot = Fr(0)
        for kap, ps in self.kappas(c):
            w = Fr(1)
            for p in ps:
                w *= p
            tot += w * self.T_exact(f, kap)
        return tot - self.vval(f, c)

    # upward-rounded bracket and pass
    def T_up(self, f, kap):
        nxt = kap[:W]
        A0 = min(up(f_up(self.cost(f, 0, i, kap)) + float(self.vval(g, nxt))) for i, g in enumerate(self.choices[f]))
        if not self.spur[f]:
            return A0
        A1 = min(up(f_up(self.cost(f, 1, i, kap)) + float(self.vval(g, nxt)))
                 for i, g in enumerate(self.spur_choices[f]))
        R1, R2 = self.rows(f, kap)
        Rs = (Fr(0), R1, R2)
        Th = (Fr(0), R1 * self.theta[0], R1 * self.theta[0] + (R2 - R1) * self.theta[1])
        best = INF
        for J in range(3):
            v = up(up(up(f_up(1 - Rs[J]) * A0) + up(f_up(Rs[J]) * A1)) + f_up(Th[J]))
            best = min(best, v)
        return best

    def r_up(self, f, c, sumout):
        tot = 0.0
        for kap, ps in self.kappas(c, sumout_f=f if sumout else None):
            w = 1.0
            for p in ps:
                w = up(w * f_up(p)) if p != 1 else w
            tot = up(tot + up(w * self.T_up(f, kap)))
        return up(tot - float(self.vval(f, c)))


def part_b(n_inst, seed):
    rng = random.Random(seed)
    tot = dict(inst=0, states=0, classes=0, exact_nonconst=0, loop_diff=0, loop_unsound=0, sum_diff=0,
               sum_unsound=0, max_spread=0.0, cls_irrel_split=0)
    for _ in range(n_inst):
        I = Instance(rng, extra=False)
        tot['inst'] += 1
        classes = {}
        for f, c in I.states():
            key = (f, tuple(c[q - 1] for q in sorted(I.R[f])))
            classes.setdefault(key, []).append(c)
        for (f, _), members in classes.items():
            tot['classes'] += 1
            tot['states'] += len(members)
            ex = [I.r_exact(f, c) for c in members]
            if len(set(ex)) != 1:
                tot['exact_nonconst'] += 1
            lp = [I.r_up(f, c, False) for c in members]
            so = [I.r_up(f, c, True) for c in members]
            if len(set(lp)) != 1:
                tot['loop_diff'] += 1
                tot['max_spread'] = max(tot['max_spread'], max(lp) - min(lp))
            if len(set(so)) != 1:
                tot['sum_diff'] += 1
            exmax = max(ex)
            if min(lp) < exmax:
                tot['loop_unsound'] += 1
            if min(so) < exmax:
                tot['sum_unsound'] += 1
            # does the class contain states whose irrelevant positions have different numbers of children?
            nch = set(tuple(len(I.children[c[q - 1]]) for q in range(1, W + 1) if q not in I.R[f]) for c in members)
            if len(nch) > 1:
                tot['cls_irrel_split'] += 1
    return tot


def part_b4(n_inst, seed):
    rng = random.Random(seed)
    res = dict(inst=0, inst_with_extra=0, below=0, worst_gap=Fr(0))
    for _ in range(n_inst):
        I = Instance(rng, extra=True)
        if not any(I.E):
            continue
        res['inst'] += 1
        res['inst_with_extra'] += 1
        fibres = {}
        full = None
        for f, c in I.states():
            r = I.r_exact(f, c)
            full = r if full is None else max(full, r)
            key = (f, tuple(c[q - 1] for q in sorted(I.R[f] | I.E[f])))   # sigma determines f and relevant cells
            fibres.setdefault(key, []).append(r)
        # one state per fibre: the first state of the fibre in enumeration order
        rep_max = max(v[0] for v in fibres.values())
        if rep_max < full:
            res['below'] += 1
            res['worst_gap'] = max(res['worst_gap'], full - rep_max)
    return res


def main():
    n_inst = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261210
    print('ys_counterexample_v2.py  n_instances=%d  seed=%d' % (n_inst, seed))
    old_broken, new_ok = part_a()
    print()
    print('Part B: random schedules with cell-dependent splits, V satisfying (iii\')')
    t = part_b(n_inst, seed)
    print('  instances %d, full states %d, classes of equal (f, relevant cells) %d' % (t['inst'], t['states'],
                                                                                         t['classes']))
    print('  classes whose states have different numbers of children at an irrelevant position: %d'
          % t['cls_irrel_split'])
    print('  B1 classes with a non-constant exact r: %d' % t['exact_nonconst'])
    print('  B2 rounded pass looping over every coordinate: classes with different doubles %d (largest spread %.3e); '
          'classes with min r_hat < max exact r: %d' % (t['loop_diff'], t['max_spread'], t['loop_unsound']))
    print('  B3 rounded pass with exact sum-out of irrelevant positions: classes with different doubles %d; '
          'classes with min r_hat < max exact r: %d' % (t['sum_diff'], t['sum_unsound']))
    print()
    print('Part B4: V reads extra irrelevant positions (old (iii) holds for sigma = (f, relevant and extra cells), '
          '(iii\') fails)')
    b4 = part_b4(n_inst, seed + 1)
    print('  instances with extra positions %d; one state per fibre gives a maximum below the full maximum in %d '
          '(largest gap %.6f)' % (b4['inst_with_extra'], b4['below'], float(b4['worst_gap'])))
    print()
    ok = (old_broken and new_ok and t['exact_nonconst'] == 0 and t['loop_unsound'] == 0 and t['sum_diff'] == 0
          and t['sum_unsound'] == 0)
    print('RESULT: %s' % ('PASS: the counterexample violates (iii\'); every relevant set with (i), (ii), (iii\') '
                          'gives the full maximum; B1, B3 and the soundness half of B2 hold' if ok else 'FAIL'))


if __name__ == '__main__':
    main()
