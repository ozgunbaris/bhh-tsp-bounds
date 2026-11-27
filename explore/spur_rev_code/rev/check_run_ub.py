"""
check_run_ub.py  (review code)

Runs run_ub.py of the folder under test as a program with --spur and compares the printed g_verified with the
maximum over ALL states of the replica rvs.SpurCase.rhat_rep_spur for the saved table (the replica gets the
parameters from the command line of this script, not from the program), and the printed fields with the options.
usage: python3 check_run_ub.py <folder>
"""
import math
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
folder = os.path.abspath(sys.argv[1])
SRC = os.path.join(os.path.dirname(HERE), 'src')
LOGS = os.path.join(os.path.dirname(HERE), 'logs')
sys.path.insert(0, HERE)
sys.path.insert(0, SRC)
import ub_classes as uc          # noqa: E402   (unmutated copies for the replica's tables)
import ub_automaton as ua        # noqa: E402
import ub_engine as ue           # noqa: E402
import rvs                       # noqa: E402

# (argv, expected: rule, w, Ng, Ny, h2, m, T, d, E, ke, c0, step, K)
runs = [
    (['--rule', 'late', '--w', '3', '--h2', '4.25', '--Ng', '3', '--Ny', '4', '--sub', '2', '--spur', '--spos', '3',
      '--emax', '1', '--ke', '2', '--c0', '0.2', '--step', '0.05', '--K', '40'],
     ('late', 3, 3, 4, 4.25, 2, 16, 3, 1, 2, '0.2', '0.05', 40)),
    (['--rule', 'late', '--w', '3', '--h2', '5', '--Ng', '2', '--Ny', '4', '--spur', '--ke', '2', '--c0', '0.3',
      '--step', '0.04', '--K', '30', '--dtype', 'f4'],
     ('late', 3, 2, 4, 5.0, 1, 0, 2, 1, 2, '0.3', '0.04', 30)),
    (['--rule', 'late', '--w', '2', '--h2', '3.5', '--Ng', '3', '--Ny', '4', '--sub', '2', '--tail', '3', '--spur'],
     ('late', 2, 3, 4, 3.5, 2, 3, 1, 0, 1, '0.1', '0.02', 128)),
]
allok = True
for k, (argv, exp) in enumerate(runs):
    vfile = os.path.join(LOGS, 'runub_V_%d.npy' % k)
    cmd = [sys.executable, os.path.join(folder, 'run_ub.py')] + argv + ['--saveV', vfile, '--log', os.path.join(LOGS, 'runub_check.log')]
    env = dict(os.environ)
    env['PYTHONPATH'] = SRC          # modules that the folder under test does not hold come from the copy in src
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=folder, env=env)
    if r.returncode != 0:
        allok = False
        print('run_ub.py %s: ERROR %s' % (' '.join(argv), r.stderr.strip().splitlines()[-1][:200] if r.stderr.strip() else ''))
        continue
    fields = dict(f.split('=', 1) for f in r.stdout.strip().splitlines()[-1].split() if '=' in f)
    V = np.load(vfile)
    os.remove(vfile)
    (rule, w, Ng, Ny, h2, m, T, d, E, ke, c0, step, K) = exp
    cs = rvs.SpurCase((uc, ua, ue), rule, w, math.sqrt(h2), Ng, Ny, m, T, d, E, ke, c0, step, K)
    best = -math.inf
    for c in range(cs.NC):
        for f in range(cs.F):
            best = max(best, cs.rhat_rep_spur(V, f, c))
    msgs = []
    if V.shape != (cs.NC, cs.F) or V.min() < 0:
        msgs.append('table')
    if fields.get('g_verified') != repr(best):
        msgs.append('g_verified %s, replica maximum %r' % (fields.get('g_verified'), best))
    if fields.get('g_quote') != repr(math.nextafter(best, math.inf)):
        msgs.append('g_quote')
    want = {'spur': '1', 'spos': str(d), 'emax': str(E), 'ke': str(ke), 'c0': c0, 'step': step, 'K': str(K),
            'sub': str(m), 'tail': str(T), 'w': str(w), 'Ng': str(Ng), 'Ny': str(Ny), 'states': str(cs.NC * cs.F)}
    for kk, vv in want.items():
        if fields.get(kk) != vv:
            msgs.append('field %s=%s (expected %s)' % (kk, fields.get(kk), vv))
    ok = not msgs
    allok = allok and ok
    print('run_ub.py %s: g_verified=%s, replica maximum over %d states %r  %s'
          % (' '.join(argv), fields.get('g_verified'), cs.NC * cs.F, best, 'OK' if ok else 'FAIL: ' + '; '.join(msgs)), flush=True)
print('RESULT run_ub:', 'all checks passed' if allok else 'FAILURE')
sys.exit(0 if allok else 1)
