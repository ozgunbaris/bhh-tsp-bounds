"""
time_prod.py  (independent check of the upper bound; run-time estimate)

Times the two certificate loops of the checker on the production grid (w = 5, h^2 = 5, 6 x 8 classes, m = 3,
T = 12, spurs d = 2, E = 1, k_e = 2, thresholds 0.1 + 0.01 j, j = 1..256) for a fraction of the configurations.
The table V is not available on the Mac (27 GB), so the loops read a stand-in table: one random row of 159
single-precision values repeated for all configurations (a view with row stride 0).  The arithmetic per state is
the same as in the real run; memory traffic is smaller, which the real run adds (two reads of the table, about
54 GB in all).  The printed numbers are estimates for the full run.

usage: python3 time_prod.py [fraction of the chunks, default 0.004]
"""
import itertools
import os
import sys
import time
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def main():
    frac = float(sys.argv[1]) if len(sys.argv) > 1 else 0.004
    import numba
    import automaton_check as AC
    import classes_check as CC
    import kernels_check as KC
    import ub_check
    w, Ng, Ny, m, T, d, E, ke = 5, 6, 8, 3, 12, 2, 1, 2
    t0 = time.time()
    cl = CC.Classes('5', Ng, Ny, m, T)
    ci = cl.cost_inputs()
    cil = cl.cost_inputs(lower=True)
    Tup, toff = ub_check.make_cost_tables(ci, Ng, Ny, w, 1.0)
    Tlo, _ = ub_check.make_cost_tables(cil, Ng, Ny, w, -1.0)
    t_tab = time.time() - t0
    t0 = time.time()
    sp = CC.spur_tables(cl, d, E, ke, '0.1', '0.01', 256)
    t_sp = time.time() - t0
    A = AC.build(w, d)
    F = len(A['live'])
    eset, es_list, ch_ptr, ch_es, ch_next = {}, [], [0], [], []
    for fi in range(F):
        for X, nxt in A['choices'][fi]:
            if X not in eset:
                eset[X] = len(es_list)
                es_list.append(X)
            ch_es.append(eset[X])
            ch_next.append(nxt)
        ch_ptr.append(len(ch_es))
    es_p1 = np.array([X[0] if len(X) >= 1 else -1 for X in es_list], dtype=np.int64)
    es_p2 = np.array([X[1] if len(X) >= 2 else -1 for X in es_list], dtype=np.int64)
    ch_ptr, ch_es, ch_next = (np.array(x, dtype=np.int64) for x in (ch_ptr, ch_es, ch_next))
    spur_to = np.array(A['spur_to'], dtype=np.int64)
    R0, R1, TH = np.array(sp['R0']), np.array(sp['R1']), np.array(sp['TH'])
    LO = np.array(sp['LO'])
    R0lo, R1lo, THlo = (np.ascontiguousarray(LO[:, :, i]) for i in range(3))
    rowbase = np.array(sp['rowbase'], dtype=np.int64)
    theta_d = np.array(sp['theta_d'])
    wab = np.array(ci['wab'])
    wablo = np.array(cil['wab'])
    P = Ng * Ny
    NC = Ny * P ** (w - 1)
    NL = NC // P
    rng = np.random.default_rng(1)
    row = (rng.random(F) * 10).astype(np.float32)
    V = np.lib.stride_tricks.as_strided(row, shape=(NC, F), strides=(0, 4))
    nth = numba.get_num_threads()
    nchunk = 64 * 6 * 16
    nrun = max(nth, int(round(frac * nchunk)))
    res = {}
    for name in ('compile', 'upper', 'lower'):
        lo, hi = (0, nth) if name == 'compile' else (nth, nth + nrun)
        outs = [np.full(nchunk, -np.inf), np.full(nchunk, -1, dtype=np.int64), np.full(nchunk, np.inf),
                np.zeros(nchunk, dtype=np.int64), np.zeros(nchunk, dtype=np.int64), np.zeros(nchunk, dtype=np.int64)]
        t0 = time.time()
        if name in ('compile', 'upper'):
            KC.cert_pass(V, w, Ng, Ny, d, E, ke, Tup, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1, es_p2,
                         rowbase, R0, R1, TH, theta_d, wab, True, nchunk, *outs, False, np.zeros((1, 1)), lo,
                         lo + 1 if name == 'compile' else hi)
        if name in ('compile', 'lower'):
            KC.cert_pass_lower(V, w, Ng, Ny, d, E, ke, Tup, Tlo, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1, es_p2,
                               rowbase, R0lo, R1lo, THlo, theta_d, wablo, True, nchunk, np.full(nchunk, -np.inf),
                               np.zeros(nchunk, dtype=np.int64), lo, lo + 1 if name == 'compile' else hi)
        res[name] = time.time() - t0
    full_up = res['upper'] * nchunk / nrun
    full_lo = res['lower'] * nchunk / nrun
    print('threads %d; tables %.1f s, spur tables %.1f s, compile and one chunk %.1f s' % (nth, t_tab, t_sp, res['compile']))
    print('%d of %d chunks: upper loop %.1f s, lower loop %.1f s' % (nrun, nchunk, res['upper'], res['lower']))
    print('estimate for all %d states with %d threads of this machine: upper %.0f s, lower %.0f s'
          % (NC * F, nth, full_up, full_lo))
    print('thread-seconds: upper %.0f, lower %.0f' % (full_up * nth, full_lo * nth))


if __name__ == '__main__':
    main()
