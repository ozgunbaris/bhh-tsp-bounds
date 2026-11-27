"""
test_negative.py  (independent check of the upper bound)

Negative controls: the agreement of the checker with the engine is not automatic.  On one table saved by the
engine (grid 2 x 4, w = 5, spurs d = 2, E = 1, k_e = 2) the checker is run
    base      with the options of the engine run,
    swapped   with the two frontier columns 0 and 1 of V exchanged (a wrong order of the frontier states),
    shifted   with the configuration axis of V rolled by one (a wrong layout of the class configurations),
    ke1       with k_e = 1 instead of 2 (other spur tables),
    nospur    without spurs,
and the differences from the engine's g_verified are printed.  Every perturbed run must differ from the engine's
value by much more than the base run does.

usage: python3 test_negative.py
"""
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def main():
    import test_vs_engine as TV
    import ub_check
    case = 'w5_2x4_ke2'
    o = TV.opts(case)
    vfile = os.path.join(HERE, 'tables', 'V_neg_%s.npy' % case)
    cmd = [sys.executable, '-B', 'run_ub.py'] + o + ['--saveV', vfile, '--log', os.path.join(HERE, 'logs', 'engine_runs.log'),
                                                   '--tag', 'negative-' + case]
    r = subprocess.run(cmd, cwd=TV.ENGINE, env=TV.env(), check=True, capture_output=True, text=True)
    eng_g = float([t.split('=')[1] for t in r.stdout.strip().splitlines()[-1].split() if t.startswith('g_verified=')][0])
    copts = [x for i, x in enumerate(o) if not (x == '--dtype' or (i > 0 and o[i - 1] == '--dtype'))]
    V = np.load(vfile)
    variants = {}
    Vs = V.copy()
    Vs[:, [0, 1]] = Vs[:, [1, 0]]
    variants['swapped'] = (Vs, copts)
    variants['shifted'] = (np.roll(V, 1, axis=0), copts)
    ke1 = list(copts)
    ke1[ke1.index('--ke') + 1] = '1'
    variants['ke1'] = (V, ke1)
    nos = [x for x in copts if x != '--spur']
    variants['nospur'] = (V, nos)
    lines = []
    res = ub_check.main(['--V', vfile] + copts)
    base = float(res['g_check'])
    lines.append('base     g_check=%r engine=%r difference %.3e' % (base, eng_g, base - eng_g))
    ok = True
    for name, (VV, oo) in variants.items():
        p = os.path.join(HERE, 'tables', 'V_neg_%s.npy' % name)
        np.save(p, VV)
        rr = ub_check.main(['--V', p] + oo)
        g = float(rr['g_check'])
        lines.append('%-8s g_check=%r engine=%r difference %.3e' % (name, g, eng_g, g - eng_g))
        ok &= abs(g - eng_g) > 1000 * max(abs(base - eng_g), 1e-15)
        os.remove(p)
    os.remove(vfile)
    for ln in lines:
        print(ln)
    print('ALL PERTURBATIONS DETECTED' if ok else 'SOME PERTURBATION NOT DETECTED')
    with open(os.path.join(HERE, 'logs', 'test_negative.log'), 'w') as fh:
        fh.write('\n'.join(lines) + '\n' + ('ALL PERTURBATIONS DETECTED' if ok else 'SOME PERTURBATION NOT DETECTED') + '\n')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
