"""
engine_v2 copy (10 December 2026): adds --subspan m1,..,m5 and --tailspan T1,..,T5 (finer cost bound, sub-classes
per span; rs_engine.build_cost_tables_ref_spans) and, only when they are given, the log fields subspan and tailspan.
Without them the program is the original explore3/P1_lookahead/engine/run_rs.py.

run_rs.py (explore3/P1_lookahead/engine, 10 December 2026): copy of upper/u2/run_ub.py for the verified engine for
revelation schedules (rs_engine.py).  Added options:
  --LY n    lookahead cells of the height of the next arrival (1 = none; 2 = the next-height bit)
  --r n     fine cells of the leaving height per class (1 = none; 2 = the height-only leaving refinement)
  --rg n    fine cells of the leaving gap per class (u2_refine option; 1 = none)
Schedule S0 is --LY 1 --r 1 (the U2 structure), schedule S1 is --LY 2 --r 2.  Added log fields: LY, r, rg,
n_oldest_open, peak memory as before.  The rest of this docstring is that of upper/u2/run_ub.py.

run_ub.py (upper/u2, plan U2 of phase 2; 7 December 2026, from a copy of upper/spur_refl/run_ub.py)

Command line for one case of the certified upper bound with lumped and reflected stored tables.

  python3 run_ub.py --rule late --w 5 --h2 5.25 --Ng 6 --Ny 10 --sub 6 --tail 16 --spur --spos 2 --emax 1 \
                    --ke 2 --c0 0.1 --step 0.01 --K 256 --dtype f4 --tol 1e-8 --maxseconds 300000

It runs relative value iteration (float, two tables, stored states only), the float pass, and the verified pass,
and appends ONE line to the log file.  The verified pass visits every state (f, c) of the full table, c < NC,
f < F, with Vfull(f, c) = V[lpos(f, c)] (ub_engine.py); its maximum is g_verified.  With --verify both (default) a
second verified pass visits every lumped state; its maximum g_verified_lumped must equal g_verified (field
verify_match); with --verify lumped only this pass runs (its bound rests on the lumping lemma of README.md).

Options of this copy:
  --nolump    store every configuration (no lumping)
  --norefl    store both reflection halves
  --verify    full | lumped | both   (default both)
  --floatpass lumped | full          (default lumped; the float pass is a diagnostic, not part of the proof)
The one-table option --inplace of the earlier engines is not offered (it diverged).
  --maxseconds  time limit of the value iteration in seconds (default: none).  Until 7 December 2026 (task B6)
              the default was 1500 s, which would stop a 6 x 10 run after about 3 sweeps.  The field vi_stop
              says why the iteration stopped (tol, stall, maxseconds, maxsweeps); after maxseconds or maxsweeps
              the bound is valid but not converged, and a WARNING line is printed.

Kinds of numbers in the log line:
  g_verified           proven by the verified pass over every state of the full table: beta <= g_verified
  g_verified_lumped    the same maximum over the lumped states (equal to g_verified by the lumping lemma)
  r_min, r_max         float values (not rounded outward)
  V_max                largest entry of the stored table (= largest entry of the full table)
  lean32_margin        LEAN32_LIMIT - (V_max + g_quote), LEAN32_LIMIT = (2^32 - 1)/10^8 = 42.94967295, the largest
                       32-bit Lean entry at scale 10^8.  The phase-1 Lean iteration subtracts the smallest entry of
                       the previous table, not of the new one, so its entries are about V_max + g, and during the
                       sweeps they can be slightly larger (4 x 4: 10.448 against V_max + g = 10.389, run by B3,
                       check/logs/guard_4x4.json).  V_max_ok_lean32 = 1 if V_max + g_quote < LEAN32_LIMIT / 2
                       (a factor 2 for that excess); otherwise a WARNING line is printed.  An overflow can only
                       make the Lean check fail, never certify a wrong bound.  The Lean run must still report the
                       largest entry of its own tables.
  peak_rss_MB          peak resident memory of the process (getrusage)
The number of threads is taken from the environment variable NUMBA_NUM_THREADS.
"""
import argparse
import math
import os
import resource
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN32_LIMIT = (2 ** 32 - 1) / 1e8      # 42.94967295: largest 32-bit Lean entry at scale 10^8


def peak_rss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # macOS reports bytes, Linux kilobytes
    return r / 1e6 if sys.platform == 'darwin' else r * 1024 / 1e6


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--rule', default='late', choices=['early', 'late', 'free'])
    ap.add_argument('--w', type=int, default=5)
    ap.add_argument('--h2', type=float, default=None, help='square of the strip height; h = double nearest sqrt(h2)')
    ap.add_argument('--h', type=float, default=None, help='strip height as a double (overrides --h2)')
    ap.add_argument('--Ng', type=int, default=4)
    ap.add_argument('--Ny', type=int, default=6)
    ap.add_argument('--ggrid', default='eq')
    ap.add_argument('--ygrid', default='eq')
    ap.add_argument('--sub', type=int, default=1, help='sub-classes per class in the cost bound')
    ap.add_argument('--tail', type=int, default=-1,
                    help='sub-classes of the last gap class (cubic survival spacing); 0 = like the other classes; default 0 if sub = 1, else 8*sub')
    ap.add_argument('--dtype', default='f4', choices=['f4', 'f8'])
    ap.add_argument('--tol', type=float, default=1e-8)
    ap.add_argument('--maxsweeps', type=int, default=5000)
    ap.add_argument('--maxseconds', type=float, default=math.inf,
                    help='time limit of the value iteration in seconds (default: none); see vi_stop in the log')
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--log', default=os.path.join(HERE, 'logs', 'runs.log'))
    ap.add_argument('--saveV', default='')
    ap.add_argument('--loadV', default='')
    ap.add_argument('--tag', default='')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--noverify', action='store_true', help='skip the verified passes (timing runs only)')
    ap.add_argument('--nolump', action='store_true', help='store every configuration (no lumping)')
    ap.add_argument('--norefl', action='store_true', help='store both reflection halves')
    ap.add_argument('--verify', default='both', choices=['full', 'lumped', 'both'])
    ap.add_argument('--floatpass', default='lumped', choices=['lumped', 'full'])
    ap.add_argument('--spur', action='store_true', help='spur choices (doubled edges to the neighbouring strips)')
    ap.add_argument('--spos', type=int, default=-1, help='present index of the designated point (default w-1)')
    ap.add_argument('--emax', type=int, default=-1, help='extension pieces (default spos-1)')
    ap.add_argument('--ke', type=int, default=1, help='height classes with spurs next to each side of the strip')
    ap.add_argument('--c0', default='0.1', help='thresholds of the spur classes: c0 + j*step, j = 1..K')
    ap.add_argument('--step', default='0.02')
    ap.add_argument('--K', type=int, default=128)
    ap.add_argument('--LY', type=int, default=1, help='lookahead cells of the height of the next arrival')
    ap.add_argument('--r', type=int, default=1, help='fine cells of the leaving height per class')
    ap.add_argument('--rg', type=int, default=1, help='fine cells of the leaving gap per class')
    ap.add_argument('--subspan', default='', help='engine_v2: finer cost bound, sub-classes per span, e.g. '
                    '24,24,12,8,6 (default: --sub for every span)')
    ap.add_argument('--tailspan', default='', help='engine_v2: last-class sub-classes per span, e.g. '
                    '48,48,24,16,16 (needed with --subspan)')
    args = ap.parse_args(argv)

    import numba
    import rs_classes as ub_classes
    import ub_automaton
    import rs_engine as ub_engine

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
    ref = ub_classes.make_refine(cls, args.r, args.rg)
    look = ub_classes.make_lookahead(cls, args.LY)
    span_cls = None
    t_span = 0.0
    if args.subspan or args.tailspan:
        t0c = time.time()
        subs = [int(x) for x in args.subspan.split(',')]
        tails = [int(x) for x in args.tailspan.split(',')]
        if len(subs) != args.w or len(tails) != args.w:
            raise ValueError('--subspan and --tailspan need one number per span 1..w')
        span_cls = ub_classes.make_span_classes(cls, subs, tails, args.r, args.rg)
        t_span = time.time() - t0c
    pb = ub_engine.Problem(A, cls, sp, lump=not args.nolump, refl=not args.norefl, refine=ref, look=look,
                           span_cls=span_cls)
    dtype = np.float32 if args.dtype == 'f4' else np.float64
    t_setup = time.time() - t_start
    if args.verbose:
        print('%s  full states=%d lumped=%d stored=%d (F=%d, NC=%d)  threads=%d  setup %.1fs'
              % (ub_automaton.describe(A), pb.nstates, pb.nlumped, pb.NV, pb.F, pb.NC, numba.get_num_threads(),
                 t_setup), flush=True)
    V0 = None
    if args.loadV:
        V0 = np.load(args.loadV)
        if V0.shape != (pb.NV,):
            raise ValueError('loaded table has the wrong shape')
    V, info = ub_engine.value_iteration(pb, dtype=dtype, tol=args.tol, maxsweeps=args.maxsweeps,
                                        maxseconds=args.maxseconds, V0=V0, verbose=args.verbose)
    vmax = float(V.max())
    sweep_secs = [hh[4] for hh in info['hist']]
    rss_vi = peak_rss_mb()
    t1 = time.time()
    c1 = time.process_time()
    rmin, rmax = ub_engine.float_pass(pb, V, vmode=2 if args.floatpass == 'lumped' else 1)
    t2 = time.time()
    cpu_float = time.process_time() - c1
    g_up = rmin_up = g_lump = rmin_lump = float('nan')
    sec_full = sec_lump = float('nan')
    cpu_full = cpu_lump = float('nan')
    if not args.noverify:
        if args.verify in ('full', 'both'):
            ta, ca = time.time(), time.process_time()
            g_up, rmin_up = ub_engine.verified_pass(pb, V, vmode=1)
            sec_full, cpu_full = time.time() - ta, time.process_time() - ca
        if args.verify in ('lumped', 'both'):
            ta, ca = time.time(), time.process_time()
            g_lump, rmin_lump = ub_engine.verified_pass(pb, V, vmode=2)
            sec_lump, cpu_lump = time.time() - ta, time.process_time() - ca
    if args.verify == 'lumped':
        g_quote_src = g_lump
    else:
        g_quote_src = g_up
    match = int(g_up == g_lump and rmin_up == rmin_lump) if args.verify == 'both' and not args.noverify else -1
    vi_stop = info['stop']
    # margin of the 32-bit Lean entries; without a verified pass the float maximum of r stands in for g
    g_for_margin = g_quote_src if math.isfinite(g_quote_src) else rmax
    lean32_margin = LEAN32_LIMIT - (vmax + g_for_margin)
    lean32_ok = int(vmax + g_for_margin < 0.5 * LEAN32_LIMIT)
    fields = [
        ('date', time.strftime('%Y-%m-%dT%H:%M:%S%z')),
        ('rule', args.rule), ('w', args.w), ('h2', '%.6g' % (h * h)), ('h', repr(h)),
        ('Ng', args.Ng), ('Ny', args.Ny), ('ggrid', args.ggrid), ('ygrid', args.ygrid), ('sub', args.sub),
        ('tail', tail), ('LY', pb.nLY), ('r', pb.r), ('rg', pb.rg), ('n_oldest_open', int(pb.oo.sum())),
        ('frontier_live', pb.F), ('states', pb.nstates), ('lumped_states', pb.nlumped),
        ('stored', pb.NV), ('dtype', args.dtype), ('lump', int(pb.lump)), ('refl', int(pb.refl)),
        ('relevance_checks', pb.n_relevance_checks), ('spur', int(args.spur)),
        ('sweeps', info['sweeps']),
        ('vi_stop', vi_stop),
        ('span_last', '%.3e' % (info['rmax_last'] - info['rmin_last'])),
        ('maxseconds', repr(args.maxseconds)),
        ('g_verified', repr(g_up)),
        ('g_verified_lumped', repr(g_lump)),
        ('verify_match', match),
        ('verify_mode', args.verify),
        # repr gives the shortest decimal that converts back to the double; it can lie below the double by up to
        # half a spacing.  The decimal string of the next double is above the bound; quote this field.
        ('g_quote', repr(math.nextafter(g_quote_src, math.inf))),
        ('r_min', '%.12f' % rmin), ('r_max', '%.12f' % rmax),
        ('rmin_verified', repr(rmin_up)),
        ('V_max', repr(vmax)), ('lean32_margin', '%.6f' % lean32_margin), ('V_max_ok_lean32', lean32_ok),
    ]
    if args.spur:
        fields += [('spos', sp['spos']), ('emax', sp['emax']), ('ke', sp['ke']), ('c0', sp['c0']),
                   ('step', sp['step']), ('K', sp['K']), ('spur_rows', sp['nrow'])]
    t4 = time.time()
    fields += [('sec_vi', '%.1f' % info['seconds_vi']),
               ('sec_sweep_mean', '%.2f' % (float(np.mean(sweep_secs)) if sweep_secs else float('nan'))),
               ('sec_sweep_min', '%.2f' % (float(np.min(sweep_secs)) if sweep_secs else float('nan'))),
               ('sec_float_pass', '%.1f' % (t2 - t1)), ('cpu_float_pass', '%.1f' % cpu_float),
               ('sec_verified_full', '%.1f' % sec_full), ('sec_verified_lumped', '%.1f' % sec_lump),
               ('sec_tables', '%.1f' % pb.sec_tables), ('sec_spur_tables', '%.1f' % t_sp),
               ('sec_total', '%.1f' % (t4 - t_start)),
               ('cpu_vi', '%.1f' % info['cpu_vi']), ('cpu_verified_full', '%.1f' % cpu_full),
               ('cpu_verified_lumped', '%.1f' % cpu_lump),
               ('cpu_tables', '%.1f' % pb.cpu_tables), ('table_MB', '%.1f' % (V.nbytes / 1e6)),
               ('peak_rss_MB_after_vi', '%.0f' % rss_vi), ('peak_rss_MB', '%.0f' % peak_rss_mb()),
               ('threads', numba.get_num_threads())]
    if span_cls is not None:
        fields += [('subspan', args.subspan), ('tailspan', args.tailspan), ('sec_span_classes', '%.1f' % t_span)]
    if args.tag:
        fields.append(('tag', args.tag))
    line = ' '.join('%s=%s' % (k, v) for k, v in fields)
    print(line, flush=True)
    if args.log:
        os.makedirs(os.path.dirname(os.path.abspath(args.log)), exist_ok=True)
        with open(args.log, 'a') as fh:
            fh.write(line + '\n')
    if args.saveV:
        np.save(args.saveV, V)
    if vi_stop in ('maxseconds', 'maxsweeps'):
        print('WARNING: the value iteration stopped at the limit %s after %d sweeps (span %.3e); g_verified is a '
              'valid bound for this table but not the converged value' % (vi_stop, info['sweeps'],
                                                                         info['rmax_last'] - info['rmin_last']),
              flush=True)
    if not lean32_ok:
        print('WARNING: V_max + g = %.6f is not below half of the 32-bit Lean limit %.8f'
              % (vmax + g_for_margin, LEAN32_LIMIT), flush=True)
    if match == 0:
        print('ERROR: the verified pass over the lumped states differs from the pass over every state', flush=True)
        sys.exit(2)
    return dict(fields), V, pb


if __name__ == '__main__':
    main()
