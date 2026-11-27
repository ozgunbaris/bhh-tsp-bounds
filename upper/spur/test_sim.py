"""
test_sim.py  (test (c))

Simulation of the certified rule on continuous random strips (exponential gaps, uniform heights, exact
Euclidean edge lengths).  For every case:
  * mean exact length per point (simulation estimate with standard error from 200 batch means);
  * the verified bound g (proven upper bound of the limit of this mean);
  * the mean of the class cost bounds of the chosen edges, which estimates the value of the finite chain.
Checks:  mean length <= g + 3 standard errors,  |mean cost bound - g| <= 3 standard errors.
The difference g - mean length is the part of the bound that is lost in the cost bound (Jensen's inequality).

usage: python3 test_sim.py [points per case]
"""
import math
import sys
import time

import numpy as np

import ub_automaton as ua
import ub_classes as uc
import ub_engine as ue


def main():
    npts = int(sys.argv[1]) if len(sys.argv) > 1 else 20000000
    cases = [('early', 1, 3.0, 8, 8, 1, 0), ('early', 2, 3.0, 8, 8, 1, 0), ('late', 2, 3.0, 8, 8, 1, 0),
             ('late', 2, 3.5, 16, 16, 4, 32), ('free', 2, 3.5, 8, 8, 2, 16), ('early', 3, 5.0, 6, 6, 2, 16),
             ('late', 3, 3.0, 8, 8, 1, 0), ('late', 3, 4.25, 8, 12, 4, 32), ('late', 4, 4.5, 4, 4, 3, 24),
             # two cases with many sub-classes: the cost bound is then close to the exact expected length
             ('late', 2, 3.5, 12, 12, 8, 64), ('late', 3, 4.25, 6, 8, 6, 48)]
    allok = True
    print('test (c): simulation of the certified rule, %d points per case' % npts)
    for (rule, w, h2, Ng, Ny, sub, tail) in cases:
        t0 = time.time()
        cls = uc.make_classes(math.sqrt(h2), Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
        A = ua.build(rule, w)
        pb = ue.Problem(A, cls)
        V, info = ue.value_iteration(pb, tol=1e-10, maxsweeps=400)
        g_up, _ = ue.verified_pass(pb, V)
        rmin, rmax = ue.float_pass(pb, V)
        sm = ue.simulate(pb, V, npts, seed=20261123 + w)
        ok1 = sm['mean_len'] <= g_up + 3.0 * sm['se_len']
        ok2 = abs(sm['mean_bound'] - g_up) <= 3.0 * sm['se_bound'] + 1e-9
        allok = allok and ok1 and ok2
        fr = ' '.join('%.3f' % x for x in sm['span_freq'][1:])
        print('%-5s w=%d h2=%.2f %2dx%-2d sub=%d tail=%2d  verified g=%.6f  simulated length=%.6f +- %.6f  '
              'g - length=%+.6f (%.1f se)  mean cost bound=%.6f +- %.6f  edges per point by span: %s  %s  %.0fs'
              % (rule, w, h2, Ng, Ny, sub, tail, g_up, sm['mean_len'], sm['se_len'], g_up - sm['mean_len'],
                 (g_up - sm['mean_len']) / sm['se_len'], sm['mean_bound'], sm['se_bound'], fr,
                 'OK' if (ok1 and ok2) else 'FAIL', time.time() - t0), flush=True)
    print('RESULT:', 'simulated lengths are consistent with the verified bounds' if allok else 'FAILURE')


if __name__ == '__main__':
    main()
