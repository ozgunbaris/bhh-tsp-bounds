"""
ub_check.py  (independent check of the upper bound, explore/independent_checks/upper_bound)

Independent checker of the certificate of Theorem 10.13 (eq. (ub:eq:certspur)) of paper/bhh_bounds.tex for
a table V saved by the engine (upper/spur_final/run_ub.py --saveV).  The checker rebuilds from the paper:
the classes, sub-classes and their moments (classes_check.py), the late-decision automaton with spurs
(automaton_check.py), the cost bounds Xi and the spur tables R_J, Theta_J (classes_check.py, kernels_check.py),
and it computes with upward rounding an upper bound of
    max over all states s of [ sum_{a,b} p_a pi_b ( (1-R_J)(c0 + V(Phi0)) + R_J (c1 + V(Phi1)) + Theta_J ) - V(s) ]
for its own rule (minimising choices, J = number of thresholds below A - B).  This number is a certified g:
beta <= g, under the assumptions on the arithmetic stated in the output of the task.

From the engine it uses only the table V (np.load) and two documented conventions of its file layout:
    V has the shape (NC, F); the class configuration c is the mixed-radix number with the digits
    y_w, g_{w-1}, y_{w-1}, ..., g_1, y_1 (y_1 least significant; radix Ny for y, Ng for g) (Section 10.9,
    paragraph "Memory layout"); the frontier states are in the sorted order of their codes (compare_order.py).

usage (the options mean the same as for run_ub.py):
  python3 ub_check.py --V table.npy --rule late --w 5 --h2 5 --Ng 6 --Ny 8 --sub 3 --tail 12 --spur --spos 2 \
      --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 [--engine-log results/ub_log.txt] [--log check_log.txt]
"""
import argparse
import itertools
import math
import os
import sys
import time

from fractions import Fraction as Fr_

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import automaton_check as AC        # noqa: E402
import classes_check as CC          # noqa: E402


def parse_log_line(line):
    out = {}
    for tok in line.split():
        if '=' in tok:
            k, v = tok.split('=', 1)
            out[k] = v
    return out


def find_engine_line(path, want):
    """last line of an engine log whose parameters equal those of this check"""
    if not path or not os.path.exists(path):
        return None
    hit = None
    for line in open(path):
        f = parse_log_line(line)
        if 'g_verified' not in f:
            continue
        if all(f.get(k) == v for k, v in want.items()):
            hit = f
    return hit


def ulp(x):
    return math.nextafter(x, math.inf) - x


def make_cost_tables(ci, Ng, Ny, w, direction=1.0):
    """upper doubles (direction +1.0, from upper class data) or lower doubles (direction -1.0, from lower class
    data) of Xi(gamma_x, ..., gamma_{w-1}; eta_x, eta_w) for all spans k = 1..w.
    Layout: Tflat[toff[k] + (t * Ny + y_newer) * Ny + y_older], t = mixed-radix index of the k gap classes
    (the gap next to the newer end point most significant)."""
    import kernels_check as KC
    nsub = np.array(ci['nsub'], dtype=np.int64)
    mu = np.array(ci['mu'])
    sg = np.array(ci['sg'])
    om = np.array(ci['om'])
    Hq = np.array(ci['H'])
    toff = np.zeros(w + 1, dtype=np.int64)
    parts = []
    off = 0
    for k in range(1, w + 1):
        msets = list(itertools.combinations_with_replacement(range(Ng), k))
        arr = np.array(msets, dtype=np.int64)
        out = np.zeros((len(msets), Ny, Ny))
        KC.xi_multisets(arr, nsub, mu, sg, om, Hq, ci['wm2'], out, float(direction))
        pos = {ms: i for i, ms in enumerate(msets)}
        Tk = np.empty((Ng ** k, Ny, Ny))
        for t, tup in enumerate(itertools.product(range(Ng), repeat=k)):
            Tk[t] = out[pos[tuple(sorted(tup))]]
        toff[k] = off
        parts.append(Tk.ravel())
        off += Tk.size
    Tflat = np.concatenate(parts)
    if not (np.all(np.isfinite(Tflat)) and np.all(Tflat >= 0)):
        raise ValueError('cost tables not finite and >= 0')
    return Tflat, toff


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--V', required=True, help='table saved by run_ub.py --saveV (.npy)')
    ap.add_argument('--rule', default='late', choices=['late'])
    ap.add_argument('--w', type=int, default=2)
    ap.add_argument('--h2', default='3')
    ap.add_argument('--Ng', type=int, default=8)
    ap.add_argument('--Ny', type=int, default=8)
    ap.add_argument('--sub', type=int, default=1)
    ap.add_argument('--tail', type=int, default=-1)
    ap.add_argument('--spur', action='store_true')
    ap.add_argument('--spos', type=int, default=-1)
    ap.add_argument('--emax', type=int, default=-1)
    ap.add_argument('--ke', type=int, default=1)
    ap.add_argument('--c0', default='0.1')
    ap.add_argument('--step', default='0.02')
    ap.add_argument('--K', type=int, default=128)
    ap.add_argument('--mmap', action='store_true', help='memory-map the table instead of reading it')
    ap.add_argument('--chunks', type=int, default=0, help='number of work chunks (default 64 per thread)')
    ap.add_argument('--engine-log', default='', help='engine log to compare with (last line with equal parameters)')
    ap.add_argument('--engine-g', default='', help='engine g_verified as a decimal string (instead of --engine-log)')
    ap.add_argument('--engine-rmax', default='', help='engine r_max as printed (instead of --engine-log)')
    ap.add_argument('--log', default='', help='file to which the result line is appended')
    ap.add_argument('--tag', default='')
    ap.add_argument('--store-r', action='store_true', help='keep r(s) of every state (small grids, for tests)')
    ap.add_argument('--weighted', action='store_true',
                    help='one weight per (a, b) as in Section 10.9 step (4), also when all weights are equal')
    ap.add_argument('--lower', action='store_true',
                    help='also compute a lower bound of the smallest certificate value for this table (second pass)')
    ap.add_argument('--bound', default='',
                    help='decimal bound to confirm (the value stated in the paper); compared exactly with g_check')
    ap.add_argument('--expect-g', default='',
                    help='g_verified of an earlier engine run as logged; compared with the engine value found')
    args = ap.parse_args(argv)

    import numba
    import kernels_check as KC

    t_start = time.time()
    w, Ng, Ny, m = args.w, args.Ng, args.Ny, args.sub
    T = args.tail if args.tail >= 0 else (0 if m == 1 else 8 * m)
    if args.spur:
        d = args.spos if args.spos >= 1 else w - 1
        E = args.emax if args.emax >= 0 else d - 1
        if not (1 <= d <= w and 0 <= E <= d - 1 and 1 <= args.ke <= Ny // 2):
            raise ValueError('spur parameters outside the range of Theorem 10.13')
    else:
        d, E = 0, 0
    # ------------------------------------------------------------------ class data
    cl = CC.Classes(args.h2, Ng, Ny, m, T)
    ci = cl.cost_inputs()
    nsub = np.array(ci['nsub'], dtype=np.int64)
    mu = np.array(ci['mu'])
    sg = np.array(ci['sg'])
    om = np.array(ci['om'])
    Hq = np.array(ci['H'])
    wab = np.array(ci['wab'])
    for arr in (mu, sg, om, Hq, wab):
        if not (np.all(np.isfinite(arr)) and np.all(arr >= 0)):
            raise ValueError('class data not finite and >= 0')
    t_cls = time.time() - t_start
    # ------------------------------------------------------------------ cost tables
    t0 = time.time()
    Tflat, toff = make_cost_tables(ci, Ng, Ny, w)
    t_cost = time.time() - t0
    # ------------------------------------------------------------------ automaton
    A = AC.build(w, d)
    F = len(A['live'])
    eset = {}
    es_list = []
    ch_ptr = [0]
    ch_es = []
    ch_next = []
    for f in range(F):
        for X, nxt in A['choices'][f]:
            if X not in eset:
                eset[X] = len(es_list)
                es_list.append(X)
            ch_es.append(eset[X])
            ch_next.append(nxt)
        ch_ptr.append(len(ch_es))
    es_p1 = np.array([X[0] if len(X) >= 1 else -1 for X in es_list], dtype=np.int64)
    es_p2 = np.array([X[1] if len(X) >= 2 else -1 for X in es_list], dtype=np.int64)
    ch_ptr = np.array(ch_ptr, dtype=np.int64)
    ch_es = np.array(ch_es, dtype=np.int64)
    ch_next = np.array(ch_next, dtype=np.int64)
    spur_to = np.array(A['spur_to'] if args.spur else [-1] * F, dtype=np.int64)
    # ------------------------------------------------------------------ spur tables
    t0 = time.time()
    if args.spur:
        sp = CC.spur_tables(cl, d, E, args.ke, args.c0, args.step, args.K, verbose=True)
        R0 = np.array(sp['R0'])
        R1 = np.array(sp['R1'])
        TH = np.array(sp['TH'])
        rowbase = np.array(sp['rowbase'], dtype=np.int64)
        theta_d = np.array(sp['theta_d'])
        nrow = sp['nrow']
        for arr in (R0, R1, TH):
            if not (np.all(np.isfinite(arr)) and np.all(arr >= 0)):
                raise ValueError('spur tables not finite and >= 0')
    else:
        R0 = np.ones((1, 1))
        R1 = np.zeros((1, 1))
        TH = np.zeros((1, 1))
        rowbase = -np.ones((Ny, 1), dtype=np.int64)
        theta_d = np.array([-np.inf])
        nrow = 0
    t_spur = time.time() - t0
    # ------------------------------------------------------------------ table V
    t0 = time.time()
    P = Ng * Ny
    NC = Ny * P ** (w - 1)
    V = np.load(args.V, mmap_mode='r' if args.mmap else None)
    if V.shape != (NC, F):
        raise ValueError('table has shape %s, expected (%d, %d)' % (V.shape, NC, F))
    if V.dtype not in (np.float32, np.float64):
        raise ValueError('table dtype %s' % V.dtype)
    if args.mmap:
        V = np.asarray(V)
    t_load = time.time() - t0
    # ------------------------------------------------------------------ certificate
    t0 = time.time()
    nth = numba.get_num_threads()
    nchunk = args.chunks if args.chunks > 0 else 64 * nth
    NL = NC // P
    nchunk = max(1, min(nchunk, NL))
    out_max = np.full(nchunk, -np.inf)
    out_arg = np.full(nchunk, -1, dtype=np.int64)
    out_min = np.full(nchunk, np.inf)
    out_bad = np.zeros(nchunk, dtype=np.int64)
    out_cnt = np.zeros(nchunk, dtype=np.int64)
    out_nsp = np.zeros(nchunk, dtype=np.int64)
    Rout = np.full((NC, F), np.nan) if args.store_r else np.zeros((1, 1))
    # equal weights: p_a pi_b are equal as exact rationals, so one multiplication per state suffices
    equal_w = (not args.weighted) and len(set(Fr_(cl.p[a] * cl.pi[b]) for a in range(Ng) for b in range(Ny))) == 1
    KC.cert_pass(V, w, Ng, Ny, d, E, args.ke, Tflat, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1, es_p2,
                 rowbase, R0, R1, TH, theta_d, wab, equal_w, nchunk, out_max, out_arg, out_min, out_bad, out_cnt,
                 out_nsp, bool(args.store_r), Rout, 0, nchunk)
    t_cert = time.time() - t0
    nbad = int(out_bad.sum())
    ncnt = int(out_cnt.sum())
    if nbad or ncnt != NC * F:
        raise ValueError('refused: %d entries of V or results are negative or not finite, %d states counted of %d'
                         % (nbad, ncnt, NC * F))
    i = int(np.argmax(out_max))
    g = float(out_max[i])
    if not math.isfinite(g):
        raise ValueError('maximum is not finite')
    print('upper pass: g_check=%r (%s), all %d states, after %.1f s' % (g, g.hex(), ncnt, t_cert), flush=True)
    g_lower = None
    t_lower = 0.0
    if args.lower:
        t0 = time.time()
        cil = cl.cost_inputs(lower=True)
        Tlo, toff2 = make_cost_tables(cil, Ng, Ny, w, direction=-1.0)
        if not np.array_equal(toff, toff2):
            raise AssertionError
        if args.spur:
            LO = np.array(sp['LO'])
            R0lo, R1lo, THlo = (np.ascontiguousarray(LO[:, :, i]) for i in range(3))
        else:
            R0lo, R1lo, THlo = R0, R1, TH
        wablo = np.array(cil['wab'])
        lo_max = np.full(nchunk, -np.inf)
        lo_bad = np.zeros(nchunk, dtype=np.int64)
        KC.cert_pass_lower(V, w, Ng, Ny, d, E, args.ke, Tflat, Tlo, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1,
                           es_p2, rowbase, R0lo, R1lo, THlo, theta_d, wablo, equal_w, nchunk, lo_max, lo_bad, 0, nchunk)
        if int(lo_bad.sum()):
            raise ValueError('lower pass: entries of V or results negative or not finite')
        g_lower = float(lo_max.max())
        t_lower = time.time() - t0
        print('lower pass: g_lower=%r (%s) after %.1f s' % (g_lower, g_lower.hex(), t_lower), flush=True)
    arg = int(out_arg[i])
    c_arg, f_arg = divmod(arg, F)
    # digits of c_arg, y_1 least significant
    x = c_arg
    ys, gs = [], []
    for k in range(1, w + 1):
        ys.append(x % Ny)
        x //= Ny
        if k <= w - 1:
            gs.append(x % Ng)
            x //= Ng
    fields = [
        ('date', time.strftime('%Y-%m-%dT%H:%M:%S')), ('check', 'ub_check'),
        ('rule', 'late'), ('w', w), ('h2', '%.6g' % (cl.h * cl.h)), ('h', repr(cl.h)), ('Ng', Ng), ('Ny', Ny),
        ('sub', m), ('tail', T), ('frontier_live', F), ('states', NC * F), ('dtype', V.dtype.name),
        ('spur', int(args.spur)),
    ]
    if args.spur:
        fields += [('spos', d), ('emax', E), ('ke', args.ke), ('c0', args.c0), ('step', args.step), ('K', args.K),
                   ('spur_rows', nrow)]
    fields += [
        ('g_check', repr(g)), ('g_check_quote', repr(math.nextafter(g, math.inf))), ('g_check_hex', g.hex()),
        ('r_min_check', '%.12f' % float(out_min.min())),
        ('argmax_frontier', ''.join(str(t) for t in A['codes'][f_arg])),
        ('argmax_y', ','.join(str(t) for t in ys)), ('argmax_g', ','.join(str(t) for t in gs)),
        ('spur_terms', int(out_nsp.sum())), ('equal_weights', int(equal_w)),
    ]
    if g_lower is not None:
        fields += [('g_lower', repr(g_lower)), ('g_lower_hex', g_lower.hex()),
                   ('g_check_minus_g_lower', '%.3e' % (g - g_lower))]
    want = {'w': str(w), 'Ng': str(Ng), 'Ny': str(Ny), 'sub': str(m), 'tail': str(T), 'spur': str(int(args.spur)),
            'h': repr(cl.h)}
    if args.spur:
        want.update({'spos': str(d), 'emax': str(E), 'ke': str(args.ke), 'c0': args.c0, 'step': args.step,
                     'K': str(args.K)})
    eng = find_engine_line(args.engine_log, want)
    eg = None
    ermax = None
    if eng is not None:
        eg = float(eng['g_verified'])
        ermax = eng.get('r_max')
    if args.engine_g:
        eg = float(args.engine_g)
    if args.engine_rmax:
        ermax = args.engine_rmax
    if eg is not None:
        fields += [('engine_g_verified', repr(eg)), ('diff_ulps', '%.1f' % ((g - eg) / ulp(eg))),
                   ('diff', '%.3e' % (g - eg))]
    if ermax is not None:
        # information only: r_max is a float maximum computed with the engine's own upper cost tables, whose
        # entries exceed the exact costs by up to about 3e-11 relative, so it is not a lower bound of the
        # certificate value and g_check may lie below it
        fields += [('engine_r_max', ermax), ('check_minus_engine_r_max', '%.3e' % (g - float(ermax)))]
    # acceptance rule: g_check <= the stated bound (exact comparison) confirms the bound; g_lower <= g_check and
    # g_lower <= engine g_verified are necessary for the two programs to be correct
    tests = []
    if args.bound:
        fields += [('bound', args.bound)]
        tests.append(('g_check_le_bound', Fr_(g) <= Fr_(args.bound)))
    if args.engine_log or args.engine_g:
        tests.append(('engine_value_found', eg is not None))
    if g_lower is not None:
        tests.append(('g_lower_le_g_check', g_lower <= g))
        if eg is not None:
            tests.append(('g_lower_le_engine_g', g_lower <= eg))
    fields += [(k, int(v)) for k, v in tests]
    if args.expect_g and eg is not None:
        # reproduction of an earlier run (information for the record; not part of the acceptance rule)
        fields += [('expected_g', args.expect_g), ('engine_g_equals_expected', int(eg == float(args.expect_g)))]
    if tests:
        fields += [('acceptance', 'PASS' if all(v for _, v in tests) else 'FAIL')]
    fields += [('sec_classes', '%.1f' % t_cls), ('sec_cost_tables', '%.1f' % t_cost),
               ('sec_spur_tables', '%.1f' % t_spur), ('sec_load', '%.1f' % t_load), ('sec_cert', '%.1f' % t_cert),
               ('sec_lower', '%.1f' % t_lower),
               ('sec_total', '%.1f' % (time.time() - t_start)), ('threads', nth), ('chunks', nchunk)]
    if args.tag:
        fields.append(('tag', args.tag))
    line = ' '.join('%s=%s' % (k, v) for k, v in fields)
    print(line, flush=True)
    if args.log:
        os.makedirs(os.path.dirname(os.path.abspath(args.log)), exist_ok=True)
        with open(args.log, 'a') as fh:
            fh.write(line + '\n')
    if tests:
        print('ACCEPTANCE %s: %s' % ('PASS' if all(v for _, v in tests) else 'FAIL',
                                     ', '.join('%s=%d' % (k, int(v)) for k, v in tests)), flush=True)
    res = dict(fields)
    if args.store_r:
        res['_R'] = Rout
        res['_V'] = V
        res['_tables'] = dict(Tflat=Tflat, toff=toff, R0=R0, R1=R1, TH=TH, rowbase=rowbase, codes=A['codes'])
    return res


if __name__ == '__main__':
    # exit code 3 when the acceptance rule fails, so that the job counts the command as failed
    sys.exit(3 if main().get('acceptance') == 'FAIL' else 0)
