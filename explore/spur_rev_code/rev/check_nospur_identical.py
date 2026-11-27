"""
check_nospur_identical.py  (review code)

Without spur tables the copy in <new> must behave as the engine in <base>.  For every configuration the script
compares, bit for bit: all arrays of make_classes, the automaton tables, the cost tables, the weights, the table V
of the value iteration (same number of sweeps), the float pass, g_verified and the verified minimum for the
converged table and for a random table, and the per-state values of sweep_kernel_ref.
Part 2 runs run_ub.py of both folders as programs (without --spur) and compares the saved tables and the log
fields that do not contain times.
usage: python3 check_nospur_identical.py <base folder> <new folder> [quick]
"""
import importlib.util
import math
import os
import subprocess
import sys
import time

import numpy as np

base_dir = os.path.abspath(sys.argv[1])
new_dir = os.path.abspath(sys.argv[2])
quick = len(sys.argv) > 3 and sys.argv[3] == 'quick'
HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(os.path.dirname(HERE), 'logs')


def load(folder, name, tag):
    spec = importlib.util.spec_from_file_location('%s_%s' % (name, tag), os.path.join(folder, name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    sys.modules['%s_%s' % (name, tag)] = mod
    spec.loader.exec_module(mod)
    return mod


B = [load(base_dir, n, 'base') for n in ('ub_classes', 'ub_automaton', 'ub_engine')]
N = [load(new_dir, n, 'new') for n in ('ub_classes', 'ub_automaton', 'ub_engine')]


def same_dict(d0, d1, skip=('iv',)):
    bad = []
    for k in d0:
        if k in skip:
            continue
        if k not in d1:
            bad.append(k)
            continue
        a, b = d0[k], d1[k]
        if isinstance(a, np.ndarray):
            if not (a.dtype == b.dtype and a.shape == b.shape and np.array_equal(a, b)):
                bad.append(k)
        elif isinstance(a, (list, tuple, int, float, str, bool)):
            if a != b:
                bad.append(k)
    return bad


cases = [
    ('late', 2, 6, 6, 3.5, 2, 16, 'f8'),
    ('late', 2, 8, 8, 3.0, 1, 0, 'f8'),
    ('late', 2, 12, 16, 3.25, 4, 32, 'f4'),
    ('late', 3, 4, 6, 4.25, 3, 24, 'f8'),
    ('late', 3, 6, 8, 4.25, 3, 24, 'f8'),
    ('late', 3, 5, 5, 4.0, 2, 8, 'f4'),
    ('late', 4, 3, 4, 4.5, 3, 24, 'f8'),
    ('late', 4, 4, 4, 4.5, 3, 24, 'f8'),
    ('late', 4, 3, 4, 5.0, 2, 8, 'f4'),
    ('late', 4, 3, 6, 5.0, 3, 24, 'f8'),
    ('late', 5, 2, 3, 4.5, 3, 12, 'f8'),
    ('late', 5, 2, 2, 5.0, 1, 0, 'f8'),
    ('early', 3, 4, 4, 3.0, 1, 0, 'f8'),
    ('early', 4, 3, 3, 4.0, 2, 6, 'f8'),
    ('free', 3, 3, 3, 4.0, 2, 4, 'f8'),
    ('late', 1, 6, 5, 3.0, 2, 8, 'f8'),
]
if quick:
    cases = [cases[0], cases[3], cases[8], cases[11], cases[12]]
rng = np.random.default_rng(99)
allok = True
t00 = time.time()
for (rule, w, Ng, Ny, h2, sub, tail, dt) in cases:
    t0 = time.time()
    dtype = np.float32 if dt == 'f4' else np.float64
    h = math.sqrt(h2)
    msgs = []
    c0 = B[0].make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    c1 = N[0].make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    bad = same_dict(c0, c1)
    if bad:
        msgs.append('class tables %s' % bad[:4])
    A0 = B[1].build(rule, w)
    A1 = N[1].build(rule, w)
    bad = same_dict(A0, A1, skip=('choices', 'completions'))
    if bad or A0['choices'] != A1['choices'] or A0['states'] != A1['states']:
        msgs.append('automaton tables %s' % bad[:4])
    if not (A1.get('spos') == 0 and np.all(A1['spur_to'] < 0)):
        msgs.append('spur transitions without spos')
    p0 = B[2].Problem(A0, c0)
    p1 = N[2].Problem(A1, c1)
    if not (np.array_equal(p0.ctab, p1.ctab) and np.array_equal(p0.wab, p1.wab) and np.array_equal(p0.tab_base, p1.tab_base)):
        msgs.append('cost tables or weights')
    V0, i0 = B[2].value_iteration(p0, dtype=dtype, tol=1e-10, maxsweeps=400)
    V1, i1 = N[2].value_iteration(p1, dtype=dtype, tol=1e-10, maxsweeps=400)
    if not (V0.dtype == V1.dtype and np.array_equal(V0, V1) and i0['sweeps'] == i1['sweeps']
            and i0['rmin_last'] == i1['rmin_last'] and i0['rmax_last'] == i1['rmax_last']):
        msgs.append('table V of the value iteration')
    f0 = B[2].float_pass(p0, V0)
    f1 = N[2].float_pass(p1, V1)
    g0 = B[2].verified_pass(p0, V0)
    g1 = N[2].verified_pass(p1, V0)
    if f0 != f1:
        msgs.append('float pass')
    if g0 != g1:
        msgs.append('g_verified %r != %r' % (g0[0], g1[0]))
    Vr = rng.uniform(0.0, 2.0, size=V0.shape).astype(dtype)
    gr0 = B[2].verified_pass(p0, Vr)
    gr1 = N[2].verified_pass(p1, Vr)
    if gr0 != gr1:
        msgs.append('g_verified of a random table')
    # in-place value iteration with one thread order is timing dependent; not compared.
    nref = p0.nstates
    if nref <= 700000:
        R0 = p0.residual_ref(Vr, True)
        R1 = p1.residual_ref(Vr, True)
        if not np.array_equal(R0, R1):
            msgs.append('sweep_kernel_ref')
        # per-state values of the parallel kernel (the kernel writes the rounded sums)
        S0 = np.empty((p0.NC, p0.F))
        S1 = np.empty((p0.NC, p0.F))
        p0.sweep(Vr, S0, True, 0.0, True)
        p1.sweep(Vr, S1, True, 0.0, True)
        if not np.array_equal(S0, S1):
            msgs.append('per-state sums of sweep_kernel')
    ok = not msgs
    allok = allok and ok
    print('%-5s w=%d %dx%d h2=%.2f sub=%d tail=%d %s: states=%8d sweeps=%3d g_verified=%r (random table %r)  %s  (%.0fs)'
          % (rule, w, Ng, Ny, h2, sub, tail, dt, p0.nstates, i0['sweeps'], g0[0], gr0[0],
             'IDENTICAL' if ok else 'DIFFERENT: ' + '; '.join(msgs), time.time() - t0), flush=True)

# ---------------------------------------------------------------------------------------------- part 2
runs = [
    ['--rule', 'late', '--w', '3', '--h2', '4.25', '--Ng', '4', '--Ny', '6', '--sub', '3'],
    ['--rule', 'late', '--w', '4', '--h2', '4.5', '--Ng', '3', '--Ny', '4', '--sub', '3', '--tail', '24'],
    ['--rule', 'late', '--w', '2', '--h2', '3.5', '--Ng', '6', '--Ny', '6', '--sub', '2', '--dtype', 'f4'],
    ['--rule', 'late', '--w', '5', '--h2', '4.5', '--Ng', '2', '--Ny', '3', '--sub', '2', '--tail', '6', '--sets'],
]
if quick:
    runs = runs[:2]
skipf = ('date', 'sec_', 'cpu_', 'threads', 'tag', 'spur=')
for k, argv in enumerate(runs):
    outs = []
    vs = []
    for tag, folder in (('base', base_dir), ('new', new_dir)):
        vfile = os.path.join(LOGS, 'nospur_V_%s_%d.npy' % (tag, k))
        logf = os.path.join(LOGS, 'nospur_run_%s.log' % tag)
        cmd = [sys.executable, os.path.join(folder, 'run_ub.py')] + argv + ['--saveV', vfile, '--log', logf]
        env = dict(os.environ)
        env['NUMBA_CACHE_DIR'] = os.path.join(os.path.dirname(HERE), 'nbcache', 'nospur_runs')
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=folder, env=env)
        if r.returncode != 0:
            outs.append('ERROR ' + r.stderr[-300:])
            vs.append(None)
            continue
        line = r.stdout.strip().splitlines()[-1]
        outs.append(' '.join(f for f in line.split() if not f.startswith(skipf)))
        vs.append(np.load(vfile))
        os.remove(vfile)
    ok = (outs[0] == outs[1] and vs[0] is not None and vs[1] is not None and vs[0].dtype == vs[1].dtype
          and np.array_equal(vs[0], vs[1]))
    allok = allok and ok
    gv = [f for f in outs[1].split() if f.startswith('g_verified=')]
    print('run_ub.py %s: %s  log fields and saved table %s' % (' '.join(argv), gv[0] if gv else outs[1][:200],
                                                               'IDENTICAL' if ok else 'DIFFERENT'), flush=True)
    if not ok:
        print('   base:', outs[0][:400])
        print('   new :', outs[1][:400])
print('RESULT no-spur comparison:', 'identical in all configurations' if allok else 'DIFFERENCE',
      '(%.0fs)' % (time.time() - t00))
sys.exit(0 if allok else 1)
