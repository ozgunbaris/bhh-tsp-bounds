"""
test_spur_replica.py  (test (h): the verified pass with spurs, state by state)

This test applies fix (3) of the review explore/spur_rev_code/REPORT.md (finding 3).  It compares the verified pass
of ub_engine.py with code that shares no line with the files under test.  This code is in the folder review_lib.
The folder holds byte-identical copies of qiv.py, qx.py, rv.py, rvs.py, my_classes.py, my_automaton.py,
my_spur_automaton.py and my_spur.py.  The reviewer of 24 November 2026 wrote these modules in
explore/spur_rev_code/rev.  They read the class tables, spur tables, cost tables and kernels of the files under
test only to compare them.  Their own values use neither mpmath nor numba.

Part 1 has 23 small cases with w = 2 to 5 and the families late, early and free.  Each case has four tables V:
random and converged, in double and in single precision.
  K1  For every state, sweep_kernel in verified mode and the plain reference sweep_kernel_ref return the same
      double r-hat(s).  The pass returns the maximum and the minimum of these per-state values.  masked_kernel
      returns the same maxima and minima per low group, for all states and for three random masks.
  K2  For random states, the replica rvs.SpurCase.rhat_rep_spur returns r-hat(s) bit for bit.  The replica repeats
      the upward-rounded evaluation of draft_spur.tex, Section 7, in plain Python floats.  It computes its own
      frontier states and choices from explicit graphs, and its own row index of the spur tables.
  K3  For random states, an enclosure of [left side of (1.1) - V(s)] lies at or below r-hat(s).  The enclosure
      belongs to the rule that the pass certifies.  It uses exact integer interval arithmetic with 320 binary
      digits, the exact class probabilities, the exact cost bounds and the review's own enclosures of R_J and S_J.
      r-hat(s) may exceed the lower end of the enclosure by at most 1e-9.
Part 2 recomputes six rows of Table 1 of draft_spur.tex (K = 256, m = 3, T = 24).  The value iteration and the
  verified pass with the options of run_ub.py must return the double logged in logs/values.log.  The replica must
  return the double of the kernel at the maximising state and at 150 random states.  Enclosures are computed for
  46 states of the first two rows.
Part 3 checks the inputs.  The verified pass must refuse spur tables with a negative, undefined or infinite entry.
  Problem must refuse tables for another designated index, an automaton without spur transitions, and spur
  transitions without tables.  Tables whose strip height, numbers of classes, gap grid or height grid differ from
  those of the classes must be refused as well (fix (1) of the review).  The same holds for a table dict without
  these parameters.  Tables for the same classes with other sub-classes must be accepted.  They are identical,
  because sub-classes do not enter the spur tables.

usage: python3 test_spur_replica.py [quick|full] [seed]
The exit code is 0 when all checks pass and 1 otherwise.
"""
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'review_lib'))
sys.path.insert(0, HERE)
import ub_classes as uc          # noqa: E402
import ub_automaton as ua        # noqa: E402
import ub_engine as ue           # noqa: E402
import rvs                       # noqa: E402

mode = sys.argv[1] if len(sys.argv) > 1 else 'full'
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 12345
print('files under test:', uc.__file__, ua.__file__, ue.__file__)
print('independent code:', rvs.__file__)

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
    # window w = 5, the window of the run bhh-ub-s5a (designated index 2, one extension piece)
    ('late', 5, 2, 2, 4.5, 1, 0, 2, 1, 1, '0.2', '0.05', 40, 300, 100),
    ('late', 5, 2, 3, 5.0, 2, 3, 3, 2, 1, '0.2', '0.06', 32, 300, 60),
    ('late', 5, 2, 4, 5.0, 3, 12, 2, 1, 2, '0.1', '0.01', 256, 300, 20),  # options of bhh-ub-s5a on a small grid
]
QUICK = [
    ('late', 2, 3, 4, 3.5, 2, 3, 1, 0, 1, '0.2', '0.08', 24, 60, 30),
    ('late', 2, 3, 4, 4.25, 1, 0, 2, 1, 2, '0.15', '0.08', 24, 60, 30),
    ('late', 3, 2, 4, 4.25, 1, 0, 2, 1, 2, '0.2', '0.08', 24, 60, 30),
    ('late', 3, 2, 5, 5.0, 1, 0, 3, 2, 2, '0.2', '0.08', 24, 60, 30),
    ('late', 3, 3, 3, 4.5, 2, 3, 2, 1, 1, '0.2', '0.08', 24, 50, 25),
    ('late', 2, 3, 4, 3.0, 1, 0, 2, 1, 2, '0.5', '0.25', 24, 60, 30),     # large thresholds
    ('late', 5, 2, 2, 4.5, 1, 0, 2, 1, 1, '0.2', '0.05', 40, 60, 20),
]
# rows of Table 1 of draft_spur.tex: (w, Ng, Ny, h2, d, E, ke, c0, step, K, logged g_verified, states for enclosures)
ROWS = [
    (3, 4, 6, 4.25, 2, 1, 2, '0.2', '0.01', 256, '0.8627766955360193', 40),
    (4, 3, 4, 4.5, 2, 1, 1, '0.2', '0.01', 256, '0.8598860270571681', 6),
    (3, 6, 8, 4.25, 2, 1, 2, '0.2', '0.01', 256, '0.8585469736985128', 0),
    (4, 3, 6, 5.0, 2, 1, 2, '0.2', '0.01', 256, '0.8520046311769122', 0),
    (4, 3, 8, 5.0, 2, 1, 2, '0.2', '0.01', 256, '0.8488231504650444', 0),
    (4, 4, 4, 4.5, 2, 1, 1, '0.2', '0.01', 256, '0.8574779385392938', 0),
]
cases = QUICK if mode == 'quick' else FULL
rows = ROWS[:2] if mode == 'quick' else ROWS
rng = np.random.default_rng(seed)
t00 = time.time()
allok = True
tot = {'states_all': 0, 'k2': 0, 'k3': 0, 'spur_terms': 0}
worst_gap = 0.0
worst_gap_min = 0.0

# ------------------------------------------------------------------------------------------------ part 1
for case in cases:
    (rule, w, Ng, Ny, h2, m, T, d, E, ke, c0, step, K, n2, n3) = case
    t0 = time.time()
    try:
        cs = rvs.SpurCase((uc, ua, ue), rule, w, math.sqrt(h2), Ng, Ny, m, T, d, E, ke, c0, step, K)
    except Exception as ex:
        allok = False
        print('CASE %s: EXCEPTION in setup: %s: %s' % (case[:13], type(ex).__name__, ex), flush=True)
        continue
    pb = cs.pb
    if not cs.auto_ok:
        allok = False
        print('CASE %s: the frontier states differ from those of the explicit graphs' % (case[:13],), flush=True)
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
        print('CASE %s: EXCEPTION in the value iteration: %s: %s' % (case[:13], type(ex).__name__, ex), flush=True)
    for (tname, V) in tables:
        msgs = []
        try:
            R1, R2, rmin, rmax, m1, m2, cnt = cs.kernels(V)
            g_up, gmin = ue.verified_pass(pb, V)
        except Exception as ex:
            allok = False
            print('CASE %s %s: EXCEPTION in the kernels: %s: %s' % (case[:13], tname, type(ex).__name__, ex),
                  flush=True)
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
        # K2 and K3: two thirds of the sampled states have a frontier state that allows a spur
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
        print('1. %-5s w=%d %dx%d h2=%.2f m=%d T=%d d=%d E=%d ke=%d K=%d %-12s states=%7d F=%3d spur states=%2d  '
              'K2 %3d states (%5d terms with J>=1)  K3 %3d states, max(r-hat - lower end) %.1e, above the '
              'smallest left side %.1e  %s  (%.0fs)'
              % (rule, w, Ng, Ny, h2, m, T, d, E, ke, K, tname, pb.nstates, pb.F, int(np.sum(cs.A['spur_to'] >= 0)),
                 len(idx), nsp, k3, gap, gapmin, 'OK' if ok else 'FAIL: ' + '; '.join(msgs), time.time() - t0),
              flush=True)

# ------------------------------------------------------------------------------------------------ part 2
rng2 = np.random.default_rng(31337)
for k, row in enumerate(rows):
    (w, Ng, Ny, h2, d, E, ke, c0, step, K, logged, n3) = row
    t0 = time.time()
    msgs = []
    cs = rvs.SpurCase((uc, ua, ue), 'late', w, math.sqrt(h2), Ng, Ny, 3, 24, d, E, ke, c0, step, K)
    pb = cs.pb
    # the options of run_ub.py: tol 1e-10, maxsweeps 5000, maxseconds 1500, two tables in double precision
    V, info = ue.value_iteration(pb, dtype=np.float64, tol=1e-10, maxsweeps=5000, maxseconds=1500.0)
    g_up, gmin = ue.verified_pass(pb, V)
    if repr(g_up) != logged:
        msgs.append('g_verified %r differs from the logged value %s' % (g_up, logged))
    if not cs.auto_ok:
        msgs.append('frontier states differ from those of the explicit graphs')
    S = np.empty((pb.NC, pb.F))
    rmin, rmax, _ = pb.sweep(V, S, True, 0.0, True)
    R1 = np.nextafter(S - V, np.inf)
    del S
    if not (rmax == g_up and float(R1.max()) == g_up):
        msgs.append('maximum of the per-state values')
    smax = int(np.argmax(R1))
    idx = [smax] + [int(x) for x in rng2.choice(pb.nstates, size=150, replace=False)]
    bad2 = 0
    nsp = 0
    rules = {}
    for s in idx:
        c, f = divmod(s, pb.F)
        rr, rl = cs.rhat_rep_spur(V, f, c, want_rule=True)
        if rr != float(R1[c, f]):
            bad2 += 1
        nsp += sum(1 for v in rl.values() if v[0] >= 1)
        rules[s] = rl
    if bad2:
        msgs.append('replica differs in %d of %d states' % (bad2, len(idx)))
    gap = float('nan')
    bad3 = 0
    if n3 > 0:
        gap = 0.0
        for s in idx[:n3]:
            c3, f3 = divmod(s, pb.F)
            enc = cs.lhs_iv(V, f3, c3, rules[s])
            rhat = Fraction(float(R1[c3, f3]))
            if not enc.hi_frac() <= rhat:
                bad3 += 1
            gap = max(gap, float(rhat - enc.lo_frac()))
        if bad3:
            msgs.append('r-hat below the enclosure in %d states' % bad3)
        if gap > 1e-9:
            msgs.append('r-hat exceeds the left side by %.2e' % gap)
    tot['k2'] += len(idx)
    tot['k3'] += n3
    tot['spur_terms'] += nsp
    ok = not msgs
    allok = allok and ok
    c, f = divmod(smax, pb.F)
    print('2. late w=%d h2=%.2f %dx%d m=3 T=24 (d,E,ke)=(%d,%d,%d) (c0,step,K)=(%s,%s,%d): states=%d sweeps=%d '
          'g_verified=%r (logged %s)  maximising state (c=%d, f=%d)  replica equal in %d of %d states (%d terms '
          'with J>=1)  enclosure states %d, max(r-hat - lower end) %.1e  %s  (%.0fs)'
          % (w, h2, Ng, Ny, d, E, ke, c0, step, K, pb.nstates, info['sweeps'], g_up, logged, c, f, len(idx) - bad2,
             len(idx), nsp, n3, gap, 'OK' if ok else 'FAIL: ' + '; '.join(msgs), time.time() - t0), flush=True)

# ------------------------------------------------------------------------------------------------ part 3
try:
    h425 = math.sqrt(4.25)
    cls = uc.make_classes(h425, 3, 4, 'eq', 'eq', sub=1, tail=0)
    A = ua.build('late', 3, spos=2)
    sp = uc.make_spur(cls, 3, 2, 1, 2, '0.2', '0.1', 12)
    pb = ue.Problem(A, cls, sp)
    V = rng.uniform(0.0, 2.0, size=(pb.NC, pb.F))
    refused = []
    names = []
    for bad in (-1e-3, float('nan'), float('inf')):
        sp2 = dict(sp)
        sp2['tab'] = sp['tab'].copy()
        sp2['tab'][7, 3, 2] = bad
        names.append('entry %r' % bad)
        try:
            ue.verified_pass(ue.Problem(A, cls, sp2), V)
            refused.append(False)
        except ValueError:
            refused.append(True)
    for (nm, AA, spx) in (('other designated index', ua.build('late', 3, spos=3), sp),
                          ('automaton without spur transitions', ua.build('late', 3), sp),
                          ('spur transitions without tables', A, None)):
        names.append(nm)
        try:
            ue.Problem(AA, cls, spx)
            refused.append(False)
        except ValueError:
            refused.append(True)
    sp3 = dict(sp)
    sp3['emax'] = 2
    names.append('emax = spos')
    try:
        ue.Problem(A, cls, sp3)
        refused.append(False)
    except ValueError:
        refused.append(True)
    for args in ((cls, 3, 2, 2, 2, '0.2', '0.1', 12), (cls, 3, 4, 1, 2, '0.2', '0.1', 12),
                 (cls, 3, 2, 1, 3, '0.2', '0.1', 12), (cls, 3, 2, 1, 2, '0.2', '0', 12),
                 (cls, 3, 2, 1, 2, '-0.1', '0.1', 12)):
        names.append('make_spur%r' % (args[1:],))
        try:
            uc.make_spur(*args)
            refused.append(False)
        except ValueError:
            refused.append(True)
    # tables made for other classes (fix (1) of the review)
    others = (('h^2 = 9', uc.make_classes(3.0, 3, 4, 'eq', 'eq')),
              ('Ng = 4', uc.make_classes(h425, 4, 4, 'eq', 'eq')),
              ('Ny = 8', uc.make_classes(h425, 3, 8, 'eq', 'eq')),
              ('gap grid pow:2', uc.make_classes(h425, 3, 4, 'pow:2', 'eq')),
              ('height grid list:0.125,0.5,0.875', uc.make_classes(h425, 3, 4, 'eq', 'list:0.125,0.5,0.875')))
    for (nm, c2) in others:
        names.append('tables for ' + nm)
        sp4 = uc.make_spur(c2, 3, 2, 1, 2, '0.2', '0.1', 12)
        try:
            ue.Problem(A, cls, sp4)
            refused.append(False)
        except ValueError:
            refused.append(True)
    for drop in ('h', 'Ng', 'Ny', 'ggrid', 'ygrid'):
        names.append('dict without ' + drop)
        sp5 = {k: v for k, v in sp.items() if k != drop}
        try:
            ue.Problem(A, cls, sp5)
            refused.append(False)
        except ValueError:
            refused.append(True)
    k4 = all(refused)
    print('3. input checks: %d of %d inputs refused  %s' % (sum(refused), len(refused), 'OK' if k4 else 'FAIL'),
          flush=True)
    for nm, rf in zip(names, refused):
        if not rf:
            print('   accepted: ' + nm, flush=True)
    # classes with other sub-classes must give identical spur tables and the same verified double
    cls_sub = uc.make_classes(h425, 3, 4, 'eq', 'eq', sub=3, tail=6)
    sp_sub = uc.make_spur(cls_sub, 3, 2, 1, 2, '0.2', '0.1', 12)
    same_tab = np.array_equal(sp_sub['tab'], sp['tab']) and np.array_equal(sp_sub['tab_lo'], sp['tab_lo'])
    g_a, _ = ue.verified_pass(ue.Problem(A, cls, sp), V)
    g_b, _ = ue.verified_pass(ue.Problem(A, cls, sp_sub), V)
    k5 = same_tab and g_a == g_b
    print('3. tables made for the same classes with m = 3 and T = 6 are identical to those for m = 1, T = 0: %s; '
          'accepted, same verified double %r: %s  %s' % (same_tab, g_a, g_a == g_b, 'OK' if k5 else 'FAIL'),
          flush=True)
    k4 = k4 and k5
except Exception as ex:
    k4 = False
    print('3. input checks: EXCEPTION %s: %s' % (type(ex).__name__, ex), flush=True)
allok = allok and k4
print('TOTAL: %d state values compared between the kernels, %d states with the replica, %d states with the '
      'enclosure, %d terms with a spur; largest r-hat minus lower end of the enclosure %.2e (rule of the pass), '
      '%.2e (smallest left side)' % (tot['states_all'], tot['k2'], tot['k3'], tot['spur_terms'], worst_gap,
                                     worst_gap_min))
print('RESULT:', 'all checks passed' if allok else 'FAILURE', '(%.0fs)' % (time.time() - t00))
sys.exit(0 if allok else 1)
