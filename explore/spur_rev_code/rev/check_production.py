"""
check_production.py  (review code)

Rows of Table 1 of draft_spur.tex recomputed with the copies in ../src (byte-identical to upper/spur):
  P1  value iteration and verified pass as in run_ub.py; g_verified must equal the logged string of
      upper/spur/logs/values.log;
  P2  the maximising state and random states: the replica (plain Python floats, own automaton, own row
      computation) must give the same double r-hat(s); the maximum of the kernel must be the per-state maximum;
  P3  (first case only) for the maximising state and a few random states the enclosure of the left side of (1.1)
      minus V(s) for the certified rule, with the exact cost bounds (m = 3, T = 24) and my spur law (K = 256).
usage: python3 check_production.py <case index or 'all'> [states for P2]
"""
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(os.path.dirname(HERE), 'src')
sys.path.insert(0, HERE)
sys.path.insert(0, SRC)
import ub_classes as uc          # noqa: E402
import ub_automaton as ua        # noqa: E402
import ub_engine as ue           # noqa: E402
import rvs                       # noqa: E402

# (w, Ng, Ny, h2, d, E, ke, c0, step, K, logged g_verified, states for P3)
CASES = [
    (3, 4, 6, 4.25, 2, 1, 2, '0.2', '0.01', 256, '0.8627766955360193', 40),
    (4, 3, 4, 4.5, 2, 1, 1, '0.2', '0.01', 256, '0.8598860270571681', 6),
    (3, 6, 8, 4.25, 2, 1, 2, '0.2', '0.01', 256, '0.8585469736985128', 0),
    (4, 3, 6, 5.0, 2, 1, 2, '0.2', '0.01', 256, '0.8520046311769122', 0),
    (4, 3, 8, 5.0, 2, 1, 2, '0.2', '0.01', 256, '0.8488231504650444', 0),
    (4, 4, 4, 4.5, 2, 1, 1, '0.2', '0.01', 256, '0.8574779385392938', 0),
]
which = sys.argv[1] if len(sys.argv) > 1 else 'all'
n2 = int(sys.argv[2]) if len(sys.argv) > 2 else 150
sel = range(len(CASES)) if which == 'all' else [int(which)]
rng = np.random.default_rng(31337)
allok = True
for k in sel:
    (w, Ng, Ny, h2, d, E, ke, c0, step, K, logged, n3) = CASES[k]
    t0 = time.time()
    cs = rvs.SpurCase((uc, ua, ue), 'late', w, math.sqrt(h2), Ng, Ny, 3, 24, d, E, ke, c0, step, K)
    pb = cs.pb
    V, info = ue.value_iteration(pb, dtype=np.float64, tol=1e-10, maxsweeps=5000, maxseconds=1500.0)
    g_up, gmin = ue.verified_pass(pb, V)
    msgs = []
    if repr(g_up) != logged:
        msgs.append('g_verified %r differs from the logged value %s' % (g_up, logged))
    S = np.empty((pb.NC, pb.F))
    rmin, rmax, _ = pb.sweep(V, S, True, 0.0, True)
    R1 = np.nextafter(S - V, np.inf)
    del S
    if not (rmax == g_up and float(R1.max()) == g_up):
        msgs.append('maximum of the per-state values')
    smax = int(np.argmax(R1))
    idx = [smax] + [int(x) for x in rng.choice(pb.nstates, size=n2, replace=False)]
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
    c, f = divmod(smax, pb.F)
    t1 = time.time()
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
    ok = not msgs
    allok = allok and ok
    print('late w=%d h2=%.2f %dx%d m=3 T=24 (d,E,ke)=(%d,%d,%d) (c0,step,K)=(%s,%s,%d): states=%d sweeps=%d '
          'g_verified=%r (logged %s)  maximising state (c=%d, f=%d)  replica equal in %d of %d states (%d terms with '
          'J>=1)  enclosure states %d, max(r-hat - lower end) %.1e  %s  (%.0fs, enclosures %.0fs)'
          % (w, h2, Ng, Ny, d, E, ke, c0, step, K, pb.nstates, info['sweeps'], g_up, logged, c, f, len(idx) - bad2,
             len(idx), nsp, n3, gap, 'OK' if ok else 'FAIL: ' + '; '.join(msgs), time.time() - t0, time.time() - t1),
          flush=True)
print('RESULT production rows:', 'all checks passed' if allok else 'FAILURE')
sys.exit(0 if allok else 1)
