"""
check_spur_engine.py  (review code)

For cases with spurs (w = 2, 3, 4) and several tables V:
  K1  sweep_kernel (parallel, verified) and sweep_kernel_ref give the same double r-hat(s) for every state;
      the maximum and minimum returned by the kernel are those of the per-state values; masked_kernel gives the
      same maxima and minima per low group (all states) and for random masks.
  K2  for random states the replica rvs.SpurCase.rhat_rep_spur (plain Python floats, written from the draft, own
      automaton, own row computation) equals r-hat(s) bit for bit.
  K3  for random states the enclosure of [left side of (1.1) - V(s)] for the rule that the pass certifies lies at
      or below r-hat(s), and r-hat(s) exceeds its lower end by a small amount only.
usage: python3 check_spur_engine.py <folder with the files under test> [quick|full] [seed]
"""
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
folder = os.path.abspath(sys.argv[1])
mode = sys.argv[2] if len(sys.argv) > 2 else 'full'
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 12345
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'src'))    # files that the folder under test does not hold
sys.path.insert(0, folder)
import ub_classes as uc          # noqa: E402
import ub_automaton as ua        # noqa: E402
import ub_engine as ue           # noqa: E402
import rvs                       # noqa: E402
from qiv import ONE              # noqa: E402

print('files under test:', uc.__file__, ua.__file__, ue.__file__)

# (rule, w, Ng, Ny, h2, m, T, d, E, ke, c0, step, K, states for K2, states for K3)
FULL = [
    ('late', 2, 4, 4, 3.5, 2, 4, 1, 0, 1, '0.2', '0.05', 40, 300, 150),
    ('late', 2, 3, 6, 5.0, 1, 0, 1, 0, 3, '0.1', '0.07', 30, 300, 150),
    ('late', 2, 4, 4, 4.25, 2, 4, 2, 1, 2, '0.15', '0.05', 40, 300, 150),
    ('late', 2, 3, 5, 4.25, 3, 6, 2, 0, 2, '0.3', '0.1', 20, 300, 100),
    ('late', 3, 3, 4, 4.25, 2, 4, 2, 1, 2, '0.2', '0.05', 40, 300, 120),
    ('late', 3, 3, 5, 5.0, 1, 0, 3, 2, 2, '0.2', '0.06', 32, 300, 120),
    ('late', 3, 4, 4, 4.5, 2, 4, 2, 0, 1, '0.25', '0.05', 36, 300, 100),
    ('late', 3, 3, 4, 3.5, 2, 3, 1, 0, 2, '0.2', '0.05', 40, 300, 100),
    ('late', 3, 2, 6, 4.25, 1, 0, 3, 1, 3, '0', '0.08', 28, 300, 100),
    ('late', 4, 2, 4, 4.5, 1, 0, 2, 1, 2, '0.2', '0.05', 40, 300, 100),
    ('late', 4, 3, 3, 5.0, 1, 0, 3, 2, 1, '0.2', '0.06', 32, 300, 80),
    ('late', 4, 2, 4, 4.8, 2, 3, 4, 3, 2, '0.3', '0.05', 36, 300, 60),
    ('late', 4, 2, 2, 5.0, 2, 3, 3, 1, 1, '0.2', '0.05', 40, 300, 60),
    ('late', 4, 2, 3, 4.5, 1, 0, 1, 0, 1, '0.2', '0.05', 40, 200, 60),
    ('early', 3, 2, 4, 5.0, 1, 0, 1, 0, 2, '0.2', '0.05', 40, 200, 80),
    ('early', 3, 3, 4, 4.0, 2, 4, 2, 1, 1, '0.2', '0.05', 40, 200, 80),
    ('free', 2, 3, 4, 3.5, 2, 4, 2, 1, 2, '0.2', '0.05', 40, 200, 80),
    ('free', 3, 2, 2, 4.0, 1, 3, 2, 1, 1, '0.3', '0.05', 36, 150, 60),
    ('late', 2, 3, 4, 3.0, 1, 0, 2, 1, 2, '0.5', '0.25', 24, 144, 100),   # large thresholds
    ('late', 3, 3, 4, 3.0, 2, 4, 3, 2, 2, '0.4', '0.2', 30, 300, 100),    # large thresholds
]
QUICK = [
    ('late', 2, 3, 4, 3.5, 2, 3, 1, 0, 1, '0.2', '0.08', 24, 60, 30),
    ('late', 2, 3, 4, 4.25, 1, 0, 2, 1, 2, '0.15', '0.08', 24, 60, 30),
    ('late', 3, 2, 4, 4.25, 1, 0, 2, 1, 2, '0.2', '0.08', 24, 60, 30),
    ('late', 3, 2, 5, 5.0, 1, 0, 3, 2, 2, '0.2', '0.08', 24, 60, 30),
    ('late', 3, 3, 3, 4.5, 2, 3, 2, 1, 1, '0.2', '0.08', 24, 50, 25),
    ('late', 2, 3, 4, 3.0, 1, 0, 2, 1, 2, '0.5', '0.25', 24, 60, 30),     # large thresholds
]
cases = QUICK if mode == 'quick' else FULL
rng = np.random.default_rng(seed)
t00 = time.time()
allok = True
tot = {'states_all': 0, 'k2': 0, 'k3': 0, 'spur_terms': 0}
worst_gap = 0.0
worst_gap_min = 0.0
for case in cases:
    (rule, w, Ng, Ny, h2, m, T, d, E, ke, c0, step, K, n2, n3) = case
    t0 = time.time()
    try:
        cs = rvs.SpurCase((uc, ua, ue), rule, w, math.sqrt(h2), Ng, Ny, m, T, d, E, ke, c0, step, K)
    except Exception as ex:
        allok = False
        print('CASE %s: EXCEPTION in setup: %s: %s' % (case[:10], type(ex).__name__, ex), flush=True)
        continue
    pb = cs.pb
    if not cs.auto_ok:
        allok = False
        print('CASE %s: automaton tables differ from the review tables' % (case[:10],), flush=True)
        continue
    tables = [('random f8', rng.uniform(0.0, 2.0, size=(pb.NC, pb.F)))]
    try:
        Vc, info = ue.value_iteration(pb, tol=1e-11, maxsweeps=400)
        tables.append(('converged f8', Vc))
        if mode != 'quick':
            tables.append(('converged f4', Vc.astype(np.float32)))
            tables.append(('random f4', rng.uniform(0.0, 3.0, size=(pb.NC, pb.F)).astype(np.float32)))
    except Exception as ex:
        allok = False
        print('CASE %s: EXCEPTION in the value iteration: %s: %s' % (case[:10], type(ex).__name__, ex), flush=True)
    for (tname, V) in tables:
        msgs = []
        try:
            R1, R2, rmin, rmax, m1, m2, cnt = cs.kernels(V)
            g_up, gmin = ue.verified_pass(pb, V)
        except Exception as ex:
            allok = False
            print('CASE %s %s: EXCEPTION in the kernels: %s: %s' % (case[:10], tname, type(ex).__name__, ex), flush=True)
            continue
        NL = pb.NL
        if not np.array_equal(R1, R2):
            msgs.append('K1 sweep_kernel != sweep_kernel_ref in %d states' % int(np.sum(R1 != R2)))
        if not (rmax == R1.max() and rmin == R1.min() and g_up == R1.max()):
            msgs.append('K1 maximum of the kernel')
        RL = R1.reshape(pb.NH, NL, pb.F)
        if not (np.array_equal(RL.max(axis=(0, 2)), m2) and np.array_equal(RL.min(axis=(0, 2)), m1)
                and int(cnt.sum()) == pb.nstates):
            msgs.append('K1 masked_kernel (all states)')
        # random masks
        for _ in range(3):
            mask = (rng.random((pb.NC, pb.F)) < 0.15).astype(np.uint8)
            r1 = np.empty(NL)
            r2 = np.empty(NL)
            cn = np.empty(NL, dtype=np.int64)
            none = np.zeros((1, 1), dtype=np.uint8)
            ue.masked_kernel(pb.w, pb.Ng, pb.Ny, pb.F, V.astype(np.float64), pb.ctab, pb.tab_base, *pb.auto_ref,
                             mask, none, False, True, r1, r2, cn)
            Rm = np.where(mask.reshape(pb.NH, NL, pb.F) != 0, RL, -np.inf).max(axis=(0, 2))
            Rn = np.where(mask.reshape(pb.NH, NL, pb.F) != 0, RL, np.inf).min(axis=(0, 2))
            if not (np.array_equal(Rm, r2) and np.array_equal(Rn, r1) and int(cn.sum()) == int(mask.sum())):
                msgs.append('K1 masked_kernel (random mask)')
        tot['states_all'] += pb.nstates
        # K2, K3
        # sample: two thirds of the states have a frontier state that allows a spur
        nn = min(n2, pb.nstates)
        fsp = np.nonzero(np.asarray(cs.A['spur_to']) >= 0)[0]
        pool = set()
        while len(pool) < (2 * nn) // 3 and len(fsp) > 0 and len(pool) < len(fsp) * pb.NC:
            pool.add(int(rng.integers(pb.NC)) * pb.F + int(fsp[rng.integers(len(fsp))]))
        while len(pool) < nn:
            pool.add(int(rng.integers(pb.nstates)))
        idx = np.array(sorted(pool))
        rng.shuffle(idx)
        bad2 = 0
        bad3 = 0
        nsp = 0
        gap = 0.0
        gapmin = 0.0
        k3 = 0
        for t, s in enumerate(idx):
            c, f = divmod(int(s), pb.F)
            rr, rl = cs.rhat_rep_spur(V, f, c, want_rule=True)
            if rr != float(R1[c, f]):
                bad2 += 1
            nsp += sum(1 for v in rl.values() if v[0] >= 1)
            if t < n3:
                k3 += 1
                enc = cs.lhs_iv(V, f, c, rl)
                rhat = Fraction(float(R1[c, f]))
                if not (enc.hi_frac() <= rhat):
                    bad3 += 1
                gap = max(gap, float(rhat - enc.lo_frac()))
                if t < n3 // 3:
                    emin = cs.lhs_min_iv(V, f, c)
                    if not (emin.lo_frac() <= enc.hi_frac()):
                        bad3 += 1
                    gapmin = max(gapmin, float(rhat - emin.lo_frac()))
        tot['k2'] += len(idx)
        tot['k3'] += k3
        tot['spur_terms'] += nsp
        worst_gap = max(worst_gap, gap)
        worst_gap_min = max(worst_gap_min, gapmin)
        if bad2:
            msgs.append('K2 replica differs in %d of %d states' % (bad2, len(idx)))
        if bad3:
            msgs.append('K3 r-hat below the enclosure in %d of %d states' % (bad3, k3))
        if gap > 1e-9:
            msgs.append('K3 r-hat exceeds the left side by %.2e' % gap)
        if nsp == 0:
            msgs.append('no term with a spur in the sample')
        ok = not msgs
        allok = allok and ok
        print('%-5s w=%d %dx%d h2=%.2f m=%d T=%d d=%d E=%d ke=%d K=%d %-12s states=%6d F=%2d spur states=%2d  '
              'K2 %3d states (%5d terms with J>=1)  K3 %3d states, max(r-hat - lower end) %.1e, above the '
              'smallest left side %.1e  %s'
              % (rule, w, Ng, Ny, h2, m, T, d, E, ke, K, tname, pb.nstates, pb.F, int(np.sum(cs.A['spur_to'] >= 0)),
                 len(idx), nsp, k3, gap, gapmin, 'OK' if ok else 'FAIL: ' + '; '.join(msgs)), flush=True)
# ------------------------------------------------------------------ K4: guards
try:
    cls = uc.make_classes(math.sqrt(4.25), 3, 4, 'eq', 'eq', sub=1, tail=0)
    A = ua.build('late', 3, spos=2)
    sp = uc.make_spur(cls, 3, 2, 1, 2, '0.2', '0.1', 12)
    pb = ue.Problem(A, cls, sp)
    V = rng.uniform(0.0, 2.0, size=(pb.NC, pb.F))
    refused = []
    for bad in (-1e-3, float('nan'), float('inf')):
        sp2 = dict(sp)
        sp2['tab'] = sp['tab'].copy()
        sp2['tab'][7, 3, 2] = bad
        try:
            ue.verified_pass(ue.Problem(A, cls, sp2), V)
            refused.append(False)
        except ValueError:
            refused.append(True)
    # tables for another designated index, automaton without spur transitions, emax too large
    for (AA, spx) in ((ua.build('late', 3, spos=3), sp), (ua.build('late', 3), sp), (A, None)):
        try:
            ue.Problem(AA, cls, spx)
            refused.append(False)
        except ValueError:
            refused.append(True)
    sp3 = dict(sp)
    sp3['emax'] = 2
    try:
        ue.Problem(A, cls, sp3)
        refused.append(False)
    except ValueError:
        refused.append(True)
    for args in ((cls, 3, 2, 2, 2, '0.2', '0.1', 12), (cls, 3, 4, 1, 2, '0.2', '0.1', 12), (cls, 3, 2, 1, 3, '0.2', '0.1', 12),
                 (cls, 3, 2, 1, 2, '0.2', '0', 12), (cls, 3, 2, 1, 2, '-0.1', '0.1', 12)):
        try:
            uc.make_spur(*args)
            refused.append(False)
        except ValueError:
            refused.append(True)
    k4 = all(refused)
    print('K4 guards: spur table entries -1e-3, nan, inf; other designated index; automaton without spurs; automaton '
          'with spurs and no tables; emax = spos; make_spur with emax = spos, spos > w, 2 ke > Ny, step 0, c0 < 0: '
          'refused %s  %s' % (refused, 'OK' if k4 else 'FAIL'), flush=True)
except Exception as ex:
    k4 = False
    print('K4 guards: EXCEPTION %s: %s' % (type(ex).__name__, ex), flush=True)
allok = allok and k4
print('TOTAL: %d state values compared between the kernels, %d states with the replica, %d states with the '
      'enclosure, %d terms with a spur; largest r-hat minus lower end of the enclosure %.2e (rule of the pass), '
      '%.2e (smallest left side)' % (tot['states_all'], tot['k2'], tot['k3'], tot['spur_terms'], worst_gap,
                                     worst_gap_min))
print('RESULT engine:', 'all checks passed' if allok else 'FAILURE', '(%.0fs)' % (time.time() - t00))
sys.exit(0 if allok else 1)
