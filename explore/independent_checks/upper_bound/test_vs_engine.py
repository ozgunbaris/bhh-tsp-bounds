"""
test_vs_engine.py  (independent check of the upper bound)

For one small grid: runs the engine upper/spur_final/run_ub.py with --saveV into this folder, runs the checker
ub_check.py on the saved table, compares the two certified values, and deletes the table.
With --perstate it also compares r(s) state by state with the engine's plain reference sweep
(ub_engine.Problem.residual_ref(V, True)), called through the interface that run_ub.py uses.

usage: python3 test_vs_engine.py <case> [--perstate] [--keep] [--lower]
cases: see CASES below.  Logs: logs/engine_runs.log (engine lines), logs/check_runs.log (checker lines),
logs/test_vs_engine.log (one summary line per case).
"""
import math
import os
import subprocess
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
ENGINE = os.path.join(ROOT, 'upper', 'spur_final')
sys.path.insert(0, HERE)

COMMON = ['--rule', 'late', '--h2', '5', '--sub', '3', '--spur', '--step', '0.01', '--K', '256']
CASES = {
    'w5_2x4_ke1': ['--w', '5', '--Ng', '2', '--Ny', '4', '--tail', '12', '--spos', '2', '--emax', '1', '--ke', '1', '--c0', '0.1',
                   '--dtype', 'f8'],
    'w5_2x4_ke2': ['--w', '5', '--Ng', '2', '--Ny', '4', '--tail', '12', '--spos', '2', '--emax', '1', '--ke', '2', '--c0', '0.1',
                   '--dtype', 'f8'],
    'w5_3x4_ke1': ['--w', '5', '--Ng', '3', '--Ny', '4', '--tail', '12', '--spos', '2', '--emax', '1', '--ke', '1', '--c0', '0.1',
                   '--dtype', 'f8'],
    'w5_3x4_ke2': ['--w', '5', '--Ng', '3', '--Ny', '4', '--tail', '12', '--spos', '2', '--emax', '1', '--ke', '2', '--c0', '0.1',
                   '--dtype', 'f8'],
    'w5_2x8_ke2_f4': ['--w', '5', '--Ng', '2', '--Ny', '8', '--tail', '12', '--spos', '2', '--emax', '1', '--ke', '2', '--c0', '0.1',
                      '--dtype', 'f4'],
    'w4_3x8_ke2': ['--w', '4', '--Ng', '3', '--Ny', '8', '--tail', '24', '--spos', '2', '--emax', '1', '--ke', '2', '--c0', '0.2',
                   '--dtype', 'f8'],
    'w4_4x6_ke2': ['--w', '4', '--Ng', '4', '--Ny', '6', '--tail', '24', '--spos', '2', '--emax', '1', '--ke', '2', '--c0', '0.1',
                   '--dtype', 'f8'],
    'w5_3x4_d3e2': ['--w', '5', '--Ng', '3', '--Ny', '4', '--tail', '12', '--spos', '3', '--emax', '2', '--ke', '1', '--c0', '0.1',
                    '--dtype', 'f8'],
    'w3_4x6_d2': ['--w', '3', '--Ng', '4', '--Ny', '6', '--tail', '24', '--spos', '2', '--emax', '1', '--ke', '2', '--c0', '0.2',
                  '--dtype', 'f8'],
}


def opts(case):
    return COMMON + CASES[case]


def env():
    e = dict(os.environ)
    e['NUMBA_NUM_THREADS'] = e.get('NUMBA_NUM_THREADS', '2')
    e['OMP_NUM_THREADS'] = e.get('OMP_NUM_THREADS', '2')
    e['PYTHONDONTWRITEBYTECODE'] = '1'
    return e


def main():
    case = sys.argv[1]
    perstate = '--perstate' in sys.argv
    keep = '--keep' in sys.argv
    lower = '--lower' in sys.argv
    os.makedirs(os.path.join(HERE, 'logs'), exist_ok=True)
    os.makedirs(os.path.join(HERE, 'tables'), exist_ok=True)
    vfile = os.path.join(HERE, 'tables', 'V_%s.npy' % case)
    o = opts(case)
    t0 = time.time()
    cmd = [sys.executable, '-B', 'run_ub.py'] + o + ['--saveV', vfile, '--log', os.path.join(HERE, 'logs', 'engine_runs.log'),
                                                   '--tag', 'check-' + case]
    r = subprocess.run(cmd, cwd=ENGINE, env=env(), capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout, r.stderr)
        raise SystemExit('engine failed')
    eng_line = r.stdout.strip().splitlines()[-1]
    t_eng = time.time() - t0
    import ub_check
    copts = [x for i, x in enumerate(o) if not (x == '--dtype' or (i > 0 and o[i - 1] == '--dtype'))]
    res = ub_check.main(['--V', vfile] + copts + ['--engine-log', os.path.join(HERE, 'logs', 'engine_runs.log'),
                                                  '--log', os.path.join(HERE, 'logs', 'check_runs.log'),
                                                  '--tag', case] + (['--store-r'] if perstate else [])
                       + (['--lower'] if lower else []))
    summary = [('case', case), ('g_check', res['g_check']), ('engine_g', res.get('engine_g_verified')),
               ('diff_ulps', res.get('diff_ulps')), ('check_ge_engine_r_max', res.get('check_ge_engine_r_max')),
               ('sec_engine', '%.1f' % t_eng), ('sec_check', res['sec_total'])]
    if lower:
        summary += [('g_lower', res['g_lower']), ('g_check_minus_g_lower', res['g_check_minus_g_lower']),
                    ('engine_minus_g_lower', '%.3e' % (float(res['engine_g_verified']) - float(res['g_lower'])))]
    if perstate:
        sys.path.insert(0, ENGINE)
        import ub_automaton
        import ub_classes
        import ub_engine
        f = {}
        for i, x in enumerate(o):
            if x.startswith('--') and i + 1 < len(o) and not o[i + 1].startswith('--'):
                f[x] = o[i + 1]
        w = int(f['--w'])
        h = math.sqrt(float(f['--h2']))
        spos = int(f['--spos'])
        emax = int(f['--emax'])
        cls = ub_classes.make_classes(h, int(f['--Ng']), int(f['--Ny']), 'eq', 'eq', sub=int(f['--sub']),
                                      tail=int(f['--tail']))
        sp = ub_classes.make_spur(cls, w, spos, emax, int(f['--ke']), f['--c0'], f['--step'], int(f['--K']))
        A = ub_automaton.build('late', w, spos=spos)
        pb = ub_engine.Problem(A, cls, sp)
        V = np.load(vfile)
        Reng = pb.residual_ref(V, True)
        Rchk = res['_R']
        Vd = V.astype(np.float64)
        # compare r(s) + V(s), the left side of the certificate, in units of its spacing of doubles
        lhs_e = Reng + Vd
        sp_ = np.spacing(np.maximum(lhs_e, 1e-300))
        dif = (Rchk - Reng) / sp_
        summary += [('perstate_states', Reng.size),
                    ('perstate_engine_max', repr(float(Reng.max()))),
                    ('perstate_diff_ulps_of_lhs_min', '%.1f' % float(dif.min())),
                    ('perstate_diff_ulps_of_lhs_max', '%.1f' % float(dif.max())),
                    ('perstate_diff_abs_max', '%.3e' % float(np.abs(Rchk - Reng).max())),
                    ('perstate_check_below_engine', int(np.sum(Rchk < Reng))),
                    ('perstate_V_max', '%.6g' % float(Vd.max()))]
    line = ' '.join('%s=%s' % kv for kv in summary)
    print(line, flush=True)
    with open(os.path.join(HERE, 'logs', 'test_vs_engine.log'), 'a') as fh:
        fh.write(time.strftime('%Y-%m-%dT%H:%M:%S') + ' ' + line + '\n')
    if not keep:
        os.remove(vfile)


if __name__ == '__main__':
    main()
