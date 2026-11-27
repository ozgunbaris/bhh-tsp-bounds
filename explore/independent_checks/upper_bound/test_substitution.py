"""
test_substitution.py  (independent check of the upper bound; diagnostic)

Locates the per-state differences between the checker and the engine.  The checker's certificate loop
(kernels_check.cert_pass) is run three times on the same table V:
    own      the checker's own cost tables, spur tables and weights
    eng_c    the engine's cost tables (ub_engine.build_cost_tables) in place of the checker's
    eng_all  the engine's cost tables, spur tables (ub_classes.make_spur) and weights (Problem.wab)
and r(s) is compared state by state with the engine's reference sweep (Problem.residual_ref(V, True)).
The engine's tables are mapped with the layouts stated in the engine's docstrings.

usage: python3 test_substitution.py <case of test_vs_engine.py> [--maxonly]
With --maxonly the per-state arrays and the reference sweep are skipped (large grids), and the three maxima
are compared with the engine's logged g_verified.
"""
import math
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
ENGINE = os.path.join(ROOT, 'upper', 'spur_final')
sys.path.insert(0, HERE)


def main():
    import test_vs_engine as TV
    import automaton_check as AC
    import classes_check as CC
    import kernels_check as KC
    import ub_check
    case = sys.argv[1]
    maxonly = '--maxonly' in sys.argv
    o = TV.opts(case)
    f = {}
    for i, x in enumerate(o):
        if x.startswith('--') and i + 1 < len(o) and not o[i + 1].startswith('--'):
            f[x] = o[i + 1]
    w, Ng, Ny, m, T = int(f['--w']), int(f['--Ng']), int(f['--Ny']), int(f['--sub']), int(f['--tail'])
    d, E, ke, c0, step, K = int(f['--spos']), int(f['--emax']), int(f['--ke']), f['--c0'], f['--step'], int(f['--K'])
    vfile = os.path.join(HERE, 'tables', 'V_sub_%s.npy' % case)
    cmd = [sys.executable, '-B', 'run_ub.py'] + o + ['--saveV', vfile, '--log', os.path.join(HERE, 'logs', 'engine_runs.log'),
                                                   '--tag', 'subst-' + case]
    rr = subprocess.run(cmd, cwd=ENGINE, env=TV.env(), check=True, capture_output=True, text=True)
    eng_g = float([t.split('=')[1] for t in rr.stdout.strip().splitlines()[-1].split() if t.startswith('g_verified=')][0])
    V = np.load(vfile)
    # ---------------------------------------------------------------- checker data
    cl = CC.Classes(f['--h2'], Ng, Ny, m, T)
    ci = cl.cost_inputs()
    Tflat, toff = ub_check.make_cost_tables(ci, Ng, Ny, w)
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
    sp = CC.spur_tables(cl, d, E, ke, c0, step, K)
    R0, R1, TH = np.array(sp['R0']), np.array(sp['R1']), np.array(sp['TH'])
    rowbase = np.array(sp['rowbase'], dtype=np.int64)
    theta_d = np.array(sp['theta_d'])
    wab = np.array(ci['wab'])
    # ---------------------------------------------------------------- engine data through its interface
    sys.path.insert(0, ENGINE)
    import ub_automaton
    import ub_classes
    import ub_engine
    ecls = ub_classes.make_classes(math.sqrt(float(f['--h2'])), Ng, Ny, 'eq', 'eq', sub=m, tail=T)
    esp = ub_classes.make_spur(ecls, w, d, E, ke, c0, step, K)
    EA = ub_automaton.build('late', w, spos=d)
    pb = ub_engine.Problem(EA, ecls, esp)
    Reng = None if maxonly else pb.residual_ref(V, True)
    # engine cost tables in the checker layout
    Te = Tflat.copy()
    for k in range(1, w + 1):
        if pb.tab_base[k] < 0:
            continue
        for t in range(Ng ** k):
            tup = []
            x = t
            for _ in range(k):
                tup.append(x % Ng)
                x //= Ng
            tup.reverse()
            rest = 0
            for l in range(k - 1, 0, -1):
                rest = rest * Ng + tup[l]
            for yn in range(Ny):
                for yo in range(Ny):
                    Te[toff[k] + (t * Ny + yn) * Ny + yo] = pb.ctab[pb.tab_base[k] + ((rest * Ny + yo) * Ng + tup[0]) * Ny + yn]
    # engine spur tables in the checker row order
    tab = np.asarray(esp['tab'])
    soff = [int(x) for x in esp['soff']]
    nb = int(esp['nb'])
    R0e, R1e, THe = R0.copy(), R1.copy(), TH.copy()
    for ri, (e, digs, b) in enumerate(sp['rows']):
        code = 0
        for g in digs:
            code = code * Ng + g
        bidx = b if b < ke else ke + (Ny - 1 - b)
        er = (soff[e] + code) * nb + bidx
        R0e[ri], R1e[ri], THe[ri] = tab[er, :, 0], tab[er, :, 1], tab[er, :, 2]
    wabe = np.asarray(pb.wab, dtype=np.float64).ravel()
    if wabe.size != wab.size:
        raise SystemExit('weights of the engine have another size')
    nchunk = 64
    NC = V.shape[0]
    results = []
    for name, (TT, r0, r1, th, ww) in (('own', (Tflat, R0, R1, TH, wab)), ('eng_c', (Te, R0, R1, TH, wab)),
                                        ('eng_all', (Te, R0e, R1e, THe, wabe))):
        outs = [np.full(nchunk, -np.inf), np.full(nchunk, -1, dtype=np.int64), np.full(nchunk, np.inf),
                np.zeros(nchunk, dtype=np.int64), np.zeros(nchunk, dtype=np.int64), np.zeros(nchunk, dtype=np.int64)]
        Rout = np.zeros((1, 1)) if maxonly else np.full((NC, F), np.nan)
        # equal_w = False: the weighted sum of Section 10.9, step (4), one weight per (a, b)
        KC.cert_pass(V, w, Ng, Ny, d, E, ke, TT, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1, es_p2,
                     rowbase, r0, r1, th, theta_d, ww, False, nchunk, *outs, not maxonly, Rout, 0, nchunk)
        if maxonly:
            g = float(outs[0].max())
            line = ('case=%s tables=%s max_r=%r engine_g_verified=%r difference %.3e (%.0f spacings of g)'
                    % (case, name, g, eng_g, g - eng_g, (g - eng_g) / (math.nextafter(eng_g, math.inf) - eng_g)))
            print(line, flush=True)
            results.append(line)
            continue
        lhs = Reng + V.astype(np.float64)
        dif = (Rout - Reng) / np.spacing(lhs)
        line = ('case=%s tables=%s max_r=%r engine_max=%r per-state difference in spacings of the left side: '
                'min %.1f max %.1f, states equal %d of %d'
                % (case, name, float(Rout.max()), float(Reng.max()), dif.min(), dif.max(), int(np.sum(Rout == Reng)), Rout.size))
        print(line, flush=True)
        results.append(line)
    with open(os.path.join(HERE, 'logs', 'test_substitution.log'), 'a') as fh:
        for line in results:
            fh.write(line + '\n')
    os.remove(vfile)


if __name__ == '__main__':
    main()
