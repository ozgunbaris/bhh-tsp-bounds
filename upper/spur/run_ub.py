"""
run_ub.py

Command line for one case of the certified upper bound for the strip rules.

  python3 run_ub.py --rule early --w 2 --h2 3 --Ng 8 --Ny 8

It runs relative value iteration (float), then the verified pass (upward rounding), and appends ONE line to the
log file with: the parameters, the verified bound g, the float minimum and maximum of r, the number of sweeps
and the seconds.  With --sets the float minimum and maximum of r are also given over the states that the
certified rule can reach after arbitrarily many steps (this set contains all recurrent states).  With --sim N
the certified rule is simulated on a continuous random strip with N points.

Spurs (this copy; see draft_spur.tex): with --spur the designated present point (--spos, default w-1) may be
removed from the path of its strip and joined to a point of a neighbouring strip by a doubled edge.
  --ke      number of height classes next to each side of the strip whose points may be spurred
  --emax    number of extension pieces (default and maximum: spos-1)
  --c0, --step, --K   thresholds c0 + j*step, j = 1..K, of the spur classes (decimal strings)
The log line then has the fields spur=1, spos, emax, ke, c0, step, K and sec_spur_tables.

Kinds of numbers in the log line:
  g_verified        proven by the verified pass: beta <= g_verified (see draft_section_upper.tex)
  r_min, r_max      float values (not rounded outward)
  sim_len, sim_se   simulation estimate and its standard error
The number of threads is taken from the environment variable NUMBA_NUM_THREADS.
"""
import argparse
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--rule', default='early', choices=['early', 'late', 'free'])
    ap.add_argument('--w', type=int, default=2)
    ap.add_argument('--h2', type=float, default=None, help='square of the strip height; h = double nearest sqrt(h2)')
    ap.add_argument('--h', type=float, default=None, help='strip height as a double (overrides --h2)')
    ap.add_argument('--Ng', type=int, default=8)
    ap.add_argument('--Ny', type=int, default=8)
    ap.add_argument('--ggrid', default='eq')
    ap.add_argument('--ygrid', default='eq')
    ap.add_argument('--sub', type=int, default=1, help='sub-classes per class in the cost bound')
    ap.add_argument('--tail', type=int, default=-1,
                    help='sub-classes of the last gap class (cubic survival spacing); 0 = like the other classes; default 0 if sub = 1, else 8*sub')
    ap.add_argument('--dtype', default='f8', choices=['f4', 'f8'])
    ap.add_argument('--tol', type=float, default=1e-10)
    ap.add_argument('--maxsweeps', type=int, default=5000)
    ap.add_argument('--maxseconds', type=float, default=1500.0)
    ap.add_argument('--sets', action='store_true')
    ap.add_argument('--sim', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--log', default=os.path.join(HERE, 'logs', 'run_ub.log'))
    ap.add_argument('--saveV', default='')
    ap.add_argument('--loadV', default='')
    ap.add_argument('--tag', default='')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--noverify', action='store_true', help='skip the verified pass (timing runs only)')
    ap.add_argument('--inplace', action='store_true', help='value iteration with one table (half the memory)')
    ap.add_argument('--spur', action='store_true', help='spur choices (doubled edges to the neighbouring strips)')
    ap.add_argument('--spos', type=int, default=-1, help='present index of the designated point (default w-1)')
    ap.add_argument('--emax', type=int, default=-1, help='extension pieces (default spos-1)')
    ap.add_argument('--ke', type=int, default=1, help='height classes with spurs next to each side of the strip')
    ap.add_argument('--c0', default='0.1', help='thresholds of the spur classes: c0 + j*step, j = 1..K')
    ap.add_argument('--step', default='0.02')
    ap.add_argument('--K', type=int, default=128)
    args = ap.parse_args(argv)

    import numba
    import ub_classes
    import ub_automaton
    import ub_engine

    t_start = time.time()
    if args.h is not None:
        h = float(args.h)
    else:
        h2 = 3.0 if args.h2 is None else args.h2
        h = math.sqrt(h2)
    tail = args.tail if args.tail >= 0 else (0 if args.sub == 1 else 8 * args.sub)
    cls = ub_classes.make_classes(h, args.Ng, args.Ny, args.ggrid, args.ygrid, sub=args.sub, tail=tail)
    sp = None
    t_sp = 0.0
    if args.spur:
        spos = args.spos if args.spos >= 1 else args.w - 1
        emax = args.emax if args.emax >= 0 else spos - 1
        t0s = time.time()
        sp = ub_classes.make_spur(cls, args.w, spos, emax, args.ke, args.c0, args.step, args.K,
                                  verbose=args.verbose)
        t_sp = time.time() - t0s
        A = ub_automaton.build(args.rule, args.w, spos=spos)
    else:
        A = ub_automaton.build(args.rule, args.w)
    pb = ub_engine.Problem(A, cls, sp)
    dtype = np.float32 if args.dtype == 'f4' else np.float64
    t_setup = time.time() - t_start
    if args.verbose:
        print('%s  states=%d (F=%d, NC=%d)  threads=%d  setup %.1fs'
              % (ub_automaton.describe(A), pb.nstates, pb.F, pb.NC, numba.get_num_threads(), t_setup), flush=True)
    V0 = None
    if args.loadV:
        V0 = np.load(args.loadV)
        if V0.shape != (pb.NC, pb.F):
            raise ValueError('loaded table has the wrong shape')
    V, info = ub_engine.value_iteration(pb, dtype=dtype, tol=args.tol, maxsweeps=args.maxsweeps,
                                        maxseconds=args.maxseconds, V0=V0, verbose=args.verbose,
                                        inplace=args.inplace)
    t1 = time.time()
    rmin, rmax = ub_engine.float_pass(pb, V)
    t2 = time.time()
    c2 = time.process_time()
    if args.noverify:
        g_up, rmin_up = float('nan'), float('nan')
    else:
        g_up, rmin_up = ub_engine.verified_pass(pb, V)
    t3 = time.time()
    c3 = time.process_time()
    fields = [
        ('date', time.strftime('%Y-%m-%dT%H:%M:%S')),
        ('rule', args.rule), ('w', args.w), ('h2', '%.6g' % (h * h)), ('h', repr(h)),
        ('Ng', args.Ng), ('Ny', args.Ny), ('ggrid', args.ggrid), ('ygrid', args.ygrid), ('sub', args.sub), ('tail', tail),
        ('frontier_live', pb.F), ('states', pb.nstates), ('dtype', args.dtype), ('inplace', int(args.inplace)),
        ('spur', int(args.spur)),
        ('sweeps', info['sweeps']),
        ('g_verified', repr(g_up)),
        # repr gives the shortest decimal that converts back to the double; it can lie below the double by up to
        # half a spacing.  The decimal string of the next double is above g_up; quote this field as the bound.
        ('g_quote', repr(math.nextafter(g_up, math.inf))),
        ('r_min', '%.12f' % rmin), ('r_max', '%.12f' % rmax),
    ]
    if args.spur:
        fields += [('spos', sp['spos']), ('emax', sp['emax']), ('ke', sp['ke']), ('c0', sp['c0']),
                   ('step', sp['step']), ('K', sp['K']), ('spur_rows', sp['nrow'])]
    if args.sets:
        ps = ub_engine.policy_sets(pb, V, verbose=args.verbose)
        fields += [('n_reach', ps['n_reach']), ('n_late', ps['n_late']),
                   ('r_min_late', '%.12f' % ps['rmin_late']), ('r_max_late', '%.12f' % ps['rmax_late']),
                   ('g_verified_reach', repr(ps['g_up_reach'])), ('g_verified_late', repr(ps['g_up_late']))]
    if args.sim > 0:
        if args.spur:
            sm = ub_engine.simulate_spur(pb, V, args.sim, seed=args.seed)
            fields += [('sim_spur_frac', '%.6f' % sm['spur_frac'])]
        else:
            sm = ub_engine.simulate(pb, V, args.sim, seed=args.seed)
        fields += [('sim_points', sm['npoints']), ('sim_len', '%.6f' % sm['mean_len']),
                   ('sim_se', '%.6f' % sm['se_len']), ('sim_bound', '%.6f' % sm['mean_bound']),
                   ('sim_bound_se', '%.6f' % sm['se_bound'])]
    t4 = time.time()
    fields += [('sec_vi', '%.1f' % info['seconds_vi']), ('sec_float_pass', '%.1f' % (t2 - t1)),
               ('sec_verified', '%.1f' % (t3 - t2)), ('sec_tables', '%.1f' % pb.sec_tables),
               ('sec_spur_tables', '%.1f' % t_sp),
               ('sec_total', '%.1f' % (t4 - t_start)),
               ('cpu_vi', '%.1f' % info['cpu_vi']), ('cpu_verified', '%.1f' % (c3 - c2)),
               ('cpu_tables', '%.1f' % pb.cpu_tables), ('table_MB', '%.1f' % (V.nbytes / 1e6)),
               ('threads', numba.get_num_threads())]
    if args.tag:
        fields.append(('tag', args.tag))
    line = ' '.join('%s=%s' % (k, v) for k, v in fields)
    print(line, flush=True)
    if args.log:
        os.makedirs(os.path.dirname(args.log), exist_ok=True)
        with open(args.log, 'a') as fh:
            fh.write(line + '\n')
    if args.saveV:
        np.save(args.saveV, V)
    return dict(fields), V, pb


if __name__ == '__main__':
    main()
