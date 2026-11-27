"""
test_cost_tables.py  (independent check of the upper bound)

Reference values of the cost bound Xi (eq. (ub:eq:kb)) computed with mpmath at 40 digits directly from the
formulas of Section 10.2 (boundaries q = -ln(s)/h, moments of Lemma 'Moments of a truncated exponential law',
height midpoints and variances) and of Definition 'Xi', for a sample of entries.  Each entry of the checker's
table (ub_check.make_cost_tables) must lie at or above the reference; the relative excess is printed.
With --engine the same entries of the engine's table (ub_engine.build_cost_tables, layout from the engine's
docstring) are compared with the reference as well.

usage: python3 test_cost_tables.py <h2> <Ng> <Ny> <m> <T> <w> [--engine] [--max-entries N]
"""
import itertools
import math
import os
import random
import sys
import time
from fractions import Fraction as Fr

import mpmath
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, HERE)


def reference_data(h, Ng, Ny, m, T):
    """sub-class weights, means, variances and height terms as mpf numbers (40 digits)"""
    mpmath.mp.dps = 40
    H = mpmath.mpf(Fr(h).numerator) / mpmath.mpf(Fr(h).denominator)
    S = [mpmath.mpf(1) - mpmath.mpf(a) / Ng for a in range(Ng)] + [mpmath.mpf(0)]
    subs = []
    for a in range(Ng):
        if a < Ng - 1 or T == 0:
            s = [S[a] - (S[a] - S[a + 1]) * mpmath.mpf(i) / m for i in range(m + 1)]
        else:
            s = [S[a] * (1 - mpmath.mpf(j) / T) ** 3 for j in range(T)] + [mpmath.mpf(0)]
        rows = []
        pa = S[a] - S[a + 1]
        for i in range(len(s) - 1):
            q = -mpmath.log(s[i]) / H
            if s[i + 1] == 0:
                mu, var = q + 1 / H, 1 / H ** 2
            else:
                q2 = -mpmath.log(s[i + 1]) / H
                dd = q2 - q
                mu = q + 1 / H - dd * s[i + 1] / (s[i] - s[i + 1])
                var = 1 / H ** 2 - dd ** 2 * s[i] * s[i + 1] / (s[i] - s[i + 1]) ** 2
            rows.append(((s[i] - s[i + 1]) / pa, mu, var))
        subs.append(rows)
    tb = [H * b / Ny for b in range(Ny + 1)]
    cm = [[tb[b] + (u + mpmath.mpf(1) / 2) * (tb[b + 1] - tb[b]) / m for u in range(m)] for b in range(Ny)]
    tau2 = [(tb[b + 1] - tb[b]) ** 2 / (12 * m * m) for b in range(Ny)]
    return subs, cm, tau2


def xi_ref(subs, cm, tau2, m, gaps, b, b2):
    hs = [(cm[b][u] - cm[b2][v]) ** 2 + tau2[b] + tau2[b2] for u in range(m) for v in range(m)]
    tot = mpmath.mpf(0)
    for combo in itertools.product(*[subs[a] for a in gaps]):
        wgt = mpmath.mpf(1)
        smu = mpmath.mpf(0)
        ssg = mpmath.mpf(0)
        for (om, mu, var) in combo:
            wgt *= om
            smu += mu
            ssg += var
        G = smu * smu + ssg
        tot += wgt * mpmath.fsum(mpmath.sqrt(G + x) for x in hs) / (m * m)
    return tot


def main():
    h2, Ng, Ny, m, T, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    use_engine = '--engine' in sys.argv
    maxn = 60
    if '--max-entries' in sys.argv:
        maxn = int(sys.argv[sys.argv.index('--max-entries') + 1])
    import classes_check as CC
    import ub_check
    cl = CC.Classes(h2, Ng, Ny, m, T)
    t0 = time.time()
    Tflat, toff = ub_check.make_cost_tables(cl.cost_inputs(), Ng, Ny, w)
    t_mine = time.time() - t0
    eng = None
    if use_engine:
        sys.path.insert(0, os.path.join(ROOT, 'upper', 'spur_final'))
        import ub_automaton
        import ub_classes
        import ub_engine
        ecls = ub_classes.make_classes(math.sqrt(float(h2)), Ng, Ny, 'eq', 'eq', sub=m, tail=T)
        A = ub_automaton.build('late', w, spos=2 if w >= 2 else 0)
        t0 = time.time()
        ctab, tab_base = ub_engine.build_cost_tables(A, ecls)
        print('engine cost tables %.1f s' % (time.time() - t0), flush=True)
        eng = (ctab, tab_base)
    subs, cm, tau2 = reference_data(cl.h, Ng, Ny, m, T)
    rng = random.Random(5)
    entries = []
    per_k = max(4, maxn // w)
    for k in range(1, w + 1):
        tups = list(itertools.product(range(Ng), repeat=k))
        # the tuple with all gaps in the last class has the most sub-classes; always include it
        pick = [tuple([Ng - 1] * k), tuple([0] * k)] + rng.sample(tups, min(len(tups), 6))
        ek = []
        for tup in pick:
            ncomb = 1
            for a in tup:
                ncomb *= cl.nsub[a]
            if ncomb > 300000:
                continue
            for (b, b2) in ((0, 0), (0, Ny - 1), (Ny - 1, 1), (rng.randrange(Ny), rng.randrange(Ny))):
                ek.append((k, tup, b, b2))
        entries += ek[:per_k]
    worst_mine = -1.0
    worst_eng = -1.0
    bad = 0
    t0 = time.time()
    for (k, tup, b, b2) in entries:
        t = 0
        for a in tup:
            t = t * Ng + a
        mine = float(Tflat[toff[k] + (t * Ny + b) * Ny + b2])
        ref = xi_ref(subs, cm, tau2, m, tup, b, b2)
        ex_m = float((mpmath.mpf(mine) - ref) / ref)
        line = 'k=%d gaps=%s b=%d b2=%d ref=%s mine_rel_excess=%.3e' % (k, tup, b, b2, mpmath.nstr(ref, 20), ex_m)
        if ex_m < -1e-30:
            bad += 1
            line += ' BELOW'
        worst_mine = max(worst_mine, ex_m)
        if eng is not None:
            ctab, tab_base = eng
            if tab_base[k] >= 0:
                # engine layout: ((rest*Ny + y_j)*Ng + gap_i)*Ny + y_i, rest = sum_{l>=1} gap_{i+l} Ng^(l-1)
                rest = 0
                for l in range(k - 1, 0, -1):
                    rest = rest * Ng + tup[l]
                ev = float(ctab[tab_base[k] + ((rest * Ny + b2) * Ng + tup[0]) * Ny + b])
                ex_e = float((mpmath.mpf(ev) - ref) / ref)
                line += ' engine_rel_excess=%.3e' % ex_e
                if ex_e < -1e-30:
                    line += ' ENGINE_BELOW'
                    bad += 1
                worst_eng = max(worst_eng, ex_e)
        print(line, flush=True)
    print('entries %d, below the reference %d, largest relative excess: check %.3e, engine %.3e; '
          'check tables %.1f s, references %.1f s' % (len(entries), bad, worst_mine, worst_eng, t_mine, time.time() - t0))
    print('ALL AT OR ABOVE THE REFERENCE' if bad == 0 else 'SOME BELOW THE REFERENCE')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
