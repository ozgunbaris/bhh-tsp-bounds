"""
test_spur_sim.py  (test (c) with spurs)

Simulation of the certified rule with spurs on continuous random points.

1. One long strip with independent Poisson processes in the two neighbouring strips (ub_engine.simulate_spur).
   For every case: the verified bound g, the mean exact length per point (path edges plus doubled spur
   edges), the mean of the charged cost bounds (this estimates the value of the finite chain), the fraction
   of spurred points.  Checks: mean length <= g + 3 standard errors, |mean cost bound - g| <= 3 standard
   errors, no point with a third path edge.  The same case without spurs is run for comparison.
2. Stacked strips in a box (spur_tour.build_tour): the tour of draft_spur.tex is built and its structure is
   checked: one path per strip through the points that are not spurred, doubled edges to points with larger
   first coordinate, chains of doubled edges that end at a point of a path, and a closed tour that visits
   every point exactly once and is not longer than the closed walk.

usage: python3 test_spur_sim.py [points per case in part 1]
"""
import math
import sys
import time

import numpy as np

import spur_tour
import ub_automaton as ua
import ub_classes as uc
import ub_engine as ue


def make(rule, w, h2, Ng, Ny, sub, tail, spos, emax, ke, c0, step, K):
    cls = uc.make_classes(math.sqrt(h2), Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    A = ua.build(rule, w, spos=spos)
    sp = uc.make_spur(cls, w, spos, emax, ke, c0, step, K)
    pb = ue.Problem(A, cls, sp)
    V, info = ue.value_iteration(pb, tol=1e-10, maxsweeps=400)
    g_up, _ = ue.verified_pass(pb, V)
    return pb, V, g_up


def main():
    npts = int(sys.argv[1]) if len(sys.argv) > 1 else 6000000
    cases = [('late', 2, 3.5, 8, 8, 2, 16, 1, 0, 3, '0.2', '0.05', 48),
             ('late', 3, 4.25, 4, 6, 3, 24, 2, 1, 2, '0.2', '0.02', 128),
             ('late', 3, 4.25, 6, 8, 3, 24, 2, 1, 3, '0.2', '0.02', 128),
             ('late', 3, 4.5, 4, 6, 2, 8, 3, 2, 2, '0.2', '0.05', 48),
             ('late', 4, 4.5, 3, 4, 2, 8, 3, 2, 1, '0.3', '0.04', 64),
             ('late', 4, 4.8, 4, 6, 3, 24, 3, 2, 2, '0.2', '0.02', 128),
             ('early', 3, 5.0, 4, 6, 2, 16, 1, 0, 2, '0.2', '0.05', 48),
             ('free', 3, 4.25, 3, 4, 2, 8, 2, 1, 1, '0.3', '0.05', 48)]
    allok = True
    print('test (c) with spurs, part 1: one long strip, %d points per case' % npts)
    keep = {}
    for cs in cases:
        (rule, w, h2, Ng, Ny, sub, tail, spos, emax, ke, c0, step, K) = cs
        t0 = time.time()
        pb, V, g_up = make(*cs)
        sm = ue.simulate_spur(pb, V, npts, seed=20261124 + w)
        # the same grid without spurs
        A0 = ua.build(rule, w)
        pb0 = ue.Problem(A0, pb.cls)
        V0, _ = ue.value_iteration(pb0, tol=1e-10, maxsweeps=400)
        g0, _ = ue.verified_pass(pb0, V0)
        ok1 = sm['mean_len'] <= g_up + 3.0 * sm['se_len']
        ok2 = abs(sm['mean_bound'] - g_up) <= 3.0 * sm['se_bound'] + 1e-9
        ok3 = sm['third_edges'] == 0
        ok = ok1 and ok2 and ok3
        allok = allok and ok
        print('%-5s w=%d h2=%.2f %dx%d sub=%d tail=%2d spos=%d emax=%d ke=%d K=%d  states=%d  verified g=%.6f '
              '(without spurs %.6f)  simulated length=%.6f +- %.6f  mean cost bound=%.6f +- %.6f (%.1f se from g)  '
              'spurred points %.3f %%  %s  %.0fs'
              % (rule, w, h2, Ng, Ny, sub, tail, spos, emax, ke, K, pb.nstates, g_up, g0, sm['mean_len'],
                 sm['se_len'], sm['mean_bound'], sm['se_bound'], (sm['mean_bound'] - g_up) / sm['se_bound'],
                 100.0 * sm['spur_frac'], 'OK' if ok else 'FAIL', time.time() - t0), flush=True)
        keep[cs] = (pb, V, g_up, g0)
    print('part 2: stacked strips in a box, tour of the construction')
    for cs, (tbox, K) in ((cases[1], (400.0, 60)), (cases[4], (300.0, 80)), (cases[5], (500.0, 100)),
                          (cases[0], (60.0, 7)), (cases[5], (9.0, 5)), (cases[6], (300.0, 40))):
        (rule, w, h2, Ng, Ny, sub, tail, spos, emax, ke, c0, step, Kk) = cs
        pb, V, g_up, g0 = keep[cs]
        for seed in (1, 2):
            t0 = time.time()
            r = spur_tour.build_tour(pb, V, tbox, K, 1000 * seed + w)
            ok = len(r['errors']) == 0
            allok = allok and ok
            area = tbox * K * pb.cls['h']
            print('%-5s w=%d %dx%d box %.0f x %.1f (%d strips) seed %d: %d points, %d spurred (%.3f %%), longest '
                  'chain of doubled edges %d; tour length %.2f = %.5f per unit area (closed walk %.2f; paths %.2f, '
                  'connections %.2f, doubled edges %.2f); in the strips with the rule: exact length %.5f and '
                  'cost bound %.5f per point (verified g %.5f); errors: %s  %s  %.0fs'
                  % (rule, w, Ng, Ny, tbox, K * pb.cls['h'], K, seed, r['N'], r['nspur'],
                     100.0 * r['nspur'] / max(r['N'], 1), r['longest_chain'], r['tour_len'], r['tour_len'] / area,
                     r['walk_len'], r['path_len'], r['conn_len'], r['spur_len'],
                     r['rule_len'] / max(r['n_rule_pts'], 1), r['bound_sum'] / max(r['n_rule_pts'], 1), g_up,
                     r['errors'] if r['errors'] else 'none', 'OK' if ok else 'FAIL', time.time() - t0), flush=True)
    print('RESULT:', 'simulations are consistent with the verified bounds and every tour is one closed tour'
          if allok else 'FAILURE')


if __name__ == '__main__':
    main()
