"""
Regression of the group-term code (task C2, 7 December 2026): cert/regress_g4j.py with the four rules of
verified_g4c.py.  On the eight small grids of cert/regress_g4j.py it checks:
  (1) rule 0 (phase-1 M, phase-1 code path) gives the doubles W_MAC of the phase-1 Mac run of 24 November 2026
      (cert/regress_g4j.py), which the phase-1 job bhh-g4j-c08 also reproduced on mlds-deepdish5;
  (2) rule 3 (M through the new tables of rules 1 and 2) gives the same doubles;
  (3) the unchanged phase-1 routine cert/verified_g4j.V4_core gives the same doubles (same machine, same run);
  (4) rules 1 (Mfc.5t) and 2 (Mft) give the doubles W1_MAC and W2_MAC of the Mac run of 7 December 2026 (task C2);
  (5) every double of rules 1 and 2 lies in [0, V4' double), V4' from cert/results/regress_g4.out (V4_LOG).
  (6) the sum over the rows of the per-row doubles, rounded down step by step as in phase 1, is the returned value
      (rules 0 to 3), and two row shards evaluated separately give the same row doubles as one call.
The exit code is 1 when a check fails.  usage: python3 regress_g4c.py
"""
import sys
import g4c_env  # noqa: F401
import numpy as np
import numba
from verified_g4c import V4_core, r_grid_geom
from verified import dn
import verified_g4j as P1

numba.set_parallel_chunksize(1)
re = r_grid_geom(0.12, 2.0, 1.03)
cases = [(0.5, 0.0, 8, 1, 4, 0), (0.5, 0.0, 10, 2, 2, 0), (0.5, 0.0, 16, 1, 4, 0), (0.5, 0.0, 12, 3, 1, 0),
         (0.5, 0.0, 10, 1, 4, 1), (0.54, -0.08, 8, 1, 4, 1), (0.54, -0.08, 10, 2, 2, 1), (0.52, -0.03, 12, 1, 3, 1)]
V4_LOG = [3.871403127521999e-05, 0.00016745846856726091, 0.00014649638814706215, 0.0002430436813354542,
          6.820064178633801e-05, 2.4044725593217114e-05, 9.660736779243487e-05, 0.00011379383555021258]
W_MAC = [1.0198378529990442e-05, 0.0001406261076855294, 0.0001152954383001086, 0.0002201184135684962,
         3.617232778151869e-05, 6.789061438025167e-06, 7.965211206806972e-05, 7.748234903379448e-05]
# doubles of rules 1 and 2 from the first run on the Mac (Apple M5, numpy 2.3.5, numba 0.62.1), 7 December 2026,
# 5:10 PM CST (log regress_g4c_mac_first.log)
W1_MAC = [5.685023247402524e-07, 5.849270681555829e-05, 3.793175607032776e-05, 0.00013102949484222957,
          3.630143466427536e-06, 8.410749410632598e-07, 3.3832004733005665e-05, 1.7112455178203107e-05]
W2_MAC = [5.685023247402524e-07, 7.214236215066058e-05, 4.782731309913936e-05, 0.00015195599477726184,
          5.2505262031881246e-06, 3.929669678452158e-07, 3.984660284643824e-05, 1.7879285617339654e-05]

ok = {k: True for k in range(1, 7)}
w1s = []; w2s = []
for t, (kappa, c, n, q, s, rmode) in enumerate(cases):
    r = re if rmode == 1 else np.array([0.0, 1.0])
    nh = (n + 1) // 2
    allrows = np.arange(nh, dtype=np.int64)
    vals = []
    for rule in range(4):
        v, acc, info = V4_core(kappa, c, n, q, s, r, rmode, 1000, rule, allrows, 1, 0)
        vals.append(v)
        # (6) the dn chain over the rows reproduces the value
        ss = 0.0
        for i in range(nh):
            ss = dn(ss + acc[i])
        const = 0.5 * 3.141592653589793 if rmode == 1 else None
        if rmode == 1:
            if dn(dn(const * ss) / float(n * q * s) ** 4) != v:
                ok[6] = False
        # (6) two shards
        if rule in (0, 1) and nh >= 2:
            ev = np.array([i for i in range(nh) if i % 2 == 0], dtype=np.int64)
            od = np.array([i for i in range(nh) if i % 2 == 1], dtype=np.int64)
            _, a0, _ = V4_core(kappa, c, n, q, s, r, rmode, 1000, rule, ev, 1, 0)
            _, a1, _ = V4_core(kappa, c, n, q, s, r, rmode, 1000, rule, od, 1, 0)
            for i in range(nh):
                if (a0[i] if i % 2 == 0 else a1[i]) != acc[i]:
                    ok[6] = False
    vp1, _ = P1.V4_core(kappa, c, n, q, s, r, rmode, 1000)
    w1s.append(vals[1]); w2s.append(vals[2])
    print(f"kappa={kappa!r} c={c!r} n={n} q={q} s={s} rmode={rmode} rule0={vals[0]!r} rule3={vals[3]!r} "
          f"phase1_code={vp1!r} rule1_mfc5t={vals[1]!r} ({float(vals[1]).hex()}) rule2_mft={vals[2]!r} "
          f"({float(vals[2]).hex()}) V4_LOG={V4_LOG[t]!r} ratio1={vals[1] / vals[0]:.4f} ratio2={vals[2] / vals[0]:.4f}",
          flush=True)
    if vals[0] != W_MAC[t]:
        ok[1] = False
    if vals[3] != W_MAC[t]:
        ok[2] = False
    if vp1 != W_MAC[t]:
        ok[3] = False
    if W1_MAC is not None and (vals[1] != W1_MAC[t] or vals[2] != W2_MAC[t]):
        ok[4] = False
    if not (0.0 <= vals[1] < V4_LOG[t] and 0.0 <= vals[2] < V4_LOG[t]):
        ok[5] = False
print("W1 = " + repr(w1s))
print("W2 = " + repr(w2s))
print("(1) rule 0 equal to the phase-1 doubles W_MAC: " + ("yes" if ok[1] else "NO"))
print("(2) rule 3 (M through the new tables) equal to W_MAC: " + ("yes" if ok[2] else "NO"))
print("(3) cert/verified_g4j.V4_core equal to W_MAC on this machine: " + ("yes" if ok[3] else "NO"))
print("(4) rules 1 and 2 equal to the Mac doubles of 7 December: " + (("yes" if ok[4] else "NO") if W1_MAC is not None else "no reference set"))
print("(5) rules 1 and 2 in [0, V4'): " + ("yes" if ok[5] else "NO"))
print("(6) row sums and row shards consistent: " + ("yes" if ok[6] else "NO"))
if not all(ok.values()):
    sys.exit(1)
