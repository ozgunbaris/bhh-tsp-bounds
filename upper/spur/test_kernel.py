"""
test_kernel.py

The parallel kernel sweep_kernel against the plain reference sweep_kernel_ref (state by state, one thread):
  * float mode: min and max of r agree to 1e-12;
  * verified mode: the maximum of the upward-rounded r is the same double (bit for bit);
for random tables V >= 0 (float64 and float32) and for converged tables, all rules, w = 1..3 (and w = 4 on a
small grid), with and without sub-classes.
"""
import math
import sys
import time

import numpy as np

import ub_automaton as ua
import ub_classes as uc
import ub_engine as ue


def one(rule, w, Ng, Ny, h2, sub, tail, rng, ggrid='eq'):
    cls = uc.make_classes(math.sqrt(h2), Ng, Ny, ggrid, 'eq', sub=sub, tail=tail)
    A = ua.build(rule, w)
    pb = ue.Problem(A, cls)
    ok = True
    worst = 0.0
    tables = []
    tables.append(('random f8', rng.uniform(0.0, 3.0, size=(pb.NC, pb.F))))
    tables.append(('random f4', rng.uniform(0.0, 3.0, size=(pb.NC, pb.F)).astype(np.float32)))
    Vc, info = ue.value_iteration(pb, dtype=np.float64, tol=1e-11, maxsweeps=300)
    tables.append(('converged f8', Vc))
    tables.append(('converged f4', Vc.astype(np.float32)))
    for name, V in tables:
        Rf = pb.residual_ref(V, False)
        Rv = pb.residual_ref(V, True)
        rmin, rmax, _ = pb.sweep(V, V, False, 0.0, False)
        g_up, gmin_up = ue.verified_pass(pb, V)
        d1 = max(abs(rmin - Rf.min()), abs(rmax - Rf.max()))
        same = (g_up == Rv.max()) and (gmin_up == Rv.min())
        worst = max(worst, d1)
        if not (d1 < 1e-12 and same and g_up >= rmax):
            ok = False
            print('   MISMATCH', name, d1, g_up, Rv.max(), gmin_up, Rv.min())
    return ok, worst, pb.nstates, info['sweeps']


def main():
    rng = np.random.default_rng(2026)
    cases = []
    for rule in ('early', 'late', 'free'):
        cases += [(rule, 1, 5, 4, 3.0, 1, 0), (rule, 2, 4, 4, 3.0, 1, 0), (rule, 2, 5, 3, 4.0, 2, 6),
                  (rule, 3, 3, 4, 3.5, 1, 0), (rule, 3, 4, 3, 5.0, 2, 4)]
    cases += [('late', 4, 3, 3, 4.0, 1, 0), ('early', 4, 3, 2, 4.0, 2, 4), ('late', 2, 7, 5, 3.0, 3, 9)]
    allok = True
    t0 = time.time()
    for (rule, w, Ng, Ny, h2, sub, tail) in cases:
        ok, worst, nst, sw = one(rule, w, Ng, Ny, h2, sub, tail, rng)
        allok = allok and ok
        print('%-5s w=%d Ng=%d Ny=%d h2=%.1f sub=%d tail=%d states=%7d sweeps=%3d  max float difference %.2e  '
              'verified maximum identical: %s' % (rule, w, Ng, Ny, h2, sub, tail, nst, sw, worst, ok), flush=True)
    print('RESULT:', 'kernel agrees with the reference in all cases' if allok else 'FAILURE',
          ' (%.1fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
