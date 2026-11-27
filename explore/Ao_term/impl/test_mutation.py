"""Rounding-direction test of aoverified.py by single-site mutation.

For every call up(...), dn(...), dnp(...) in aoverified.py (including the dn inside dnp), a copy of the module is
written in which only that call is replaced by a step that is about 10^6 times larger in the same direction
(x +- |x| 1e-6 +- 1e-280).  If the call is correctly directed, enlarging it can only move every lower bound down
and every upper bound up.  mut_harness.py evaluates a fixed set of lens areas, corners, exponentials, cell
probabilities, level sums, tails and level values; a mutant whose output moves in the unsafe direction marks a
wrongly directed site.  Sites whose enlargement changes no output are listed as not exercised.

Controls at the end: three copies with one deliberately wrong direction must be flagged by the same procedure.
Semantic mutations (wrong sign, missing terms, wrong shift) are tested separately in test_semantic.py.

usage: python3 test_mutation.py workdir
"""
import os
import re
import sys
import json
import subprocess
import time

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = sys.argv[1]
os.makedirs(WORK, exist_ok=True)
SRC = open(os.path.join(HERE, 'aoverified.py')).read()

BIG = '''
@njit(inline='always')
def UP_BIG(x):
    return x + abs(x) * 1e-6 + 1e-280


@njit(inline='always')
def DN_BIG(x):
    return x - abs(x) * 1e-6 - 1e-280


@njit(inline='always')
def DNP_BIG(x):
    y = x - abs(x) * 1e-6 - 1e-280
    return y if y > 0.0 else 0.0
'''


def prepare(src):
    src = src.replace('cache=True', 'cache=False').replace('parallel=True', 'parallel=False')
    # verified.py is found through the project's cert/ folder
    src = src.replace('HERE = os.path.dirname(os.path.abspath(__file__))',
                      'HERE = %r' % HERE)
    anchor = 'from verified import up, dn, expneg, lens_bounds, PI_LO, PI_HI  # noqa: E402\n'
    assert anchor in src
    return src.replace(anchor, anchor + BIG)


def run(name, src):
    path = os.path.join(WORK, name + '.py')
    open(path, 'w').write(src)
    env = dict(os.environ, NUMBA_NUM_THREADS='1', OMP_NUM_THREADS='1')
    r = subprocess.run([sys.executable, os.path.join(HERE, 'mut_harness.py'), WORK, name],
                       capture_output=True, text=True, env=env)
    if r.returncode != 0:
        return None, r.stderr[-2000:]
    return json.loads(r.stdout.strip().splitlines()[-1]), ''


# sites: every up( dn( dnp( call except the definition line of dnp
sites = []
for m in re.finditer(r'\b(up|dn|dnp)\(', SRC):
    line_start = SRC.rfind('\n', 0, m.start()) + 1
    line = SRC[line_start:SRC.find('\n', m.start())]
    if line.lstrip().startswith('def '):
        continue
    if line.lstrip().startswith('from verified import'):
        continue
    sites.append((m.start(), m.group(1), SRC.count('\n', 0, m.start()) + 1, line.strip()))
print(f'{len(sites)} rounding sites in aoverified.py', flush=True)

base, err = run('aom_base', prepare(SRC))
assert base is not None, err
# the base copy (no cache, no parallel loop) must reproduce the real module bit for bit
real, err = subprocess.run([sys.executable, os.path.join(HERE, 'mut_harness.py'), HERE, 'aoverified'],
                           capture_output=True, text=True).stdout, None
real = json.loads(real.strip().splitlines()[-1])
assert real == base, 'base copy differs from the module'
print(f'base outputs: {len(base)} values (lo and hi), identical to the module', flush=True)

viol = []; quiet = []; moved = 0
t0 = time.time()
for n, (pos, fn, lineno, line) in enumerate(sites):
    rep = {'up': 'UP_BIG(', 'dn': 'DN_BIG(', 'dnp': 'DNP_BIG('}[fn]
    msrc = SRC[:pos] + rep + SRC[pos + len(fn) + 1:]
    outs, err = run('aom_%03d' % n, prepare(msrc))
    if outs is None:
        viol.append((n, lineno, line, 'crash: ' + err[-300:]))
        continue
    bad = 0; changed = 0
    for (bv, d), (mv, _) in zip(base, outs):
        b = float.fromhex(bv); x = float.fromhex(mv)
        if x != b:
            changed += 1
        if (d == 'lo' and x > b) or (d == 'hi' and x < b):
            bad += 1
    if bad:
        viol.append((n, lineno, line, f'{bad} outputs moved in the unsafe direction'))
    elif changed == 0:
        quiet.append((n, lineno, line))
    else:
        moved += 1
    if n % 10 == 0:
        print(f'  site {n}: line {lineno} [{time.time() - t0:.0f}s]', flush=True)
print(f'RESULT: {len(sites)} sites; safe and exercised {moved}; not exercised {len(quiet)}; '
      f'violations {len(viol)}', flush=True)
for v in viol:
    print('  VIOLATION', v)
for q in quiet:
    print('  not exercised: line %d: %s' % (q[1], q[2]))

# Controls: a copy with one deliberately wrong direction must be flagged by the same procedure.
controls = [('Xl = dnp(Dl + gl); Xh = up(Dh + gh)', 'Xl = up(Dl + gl); Xh = up(Dh + gh)', 'Xl = UP_BIG(Dl + gl); Xh = up(Dh + gh)'),
            ('tul = dnp(plo * pa1l); tuh = up(phi * pa1h)', 'tul = dnp(plo * pa1l); tuh = dnp(phi * pa1h)',
             'tul = dnp(plo * pa1l); tuh = DNP_BIG(phi * pa1h)'),
            ('ml = dnp(dnp(dnp(TL[i + 1, j, 0]', 'ml = up(dnp(dnp(TL[i + 1, j, 0]', 'ml = UP_BIG(dnp(dnp(TL[i + 1, j, 0]')]
for old, wrong, wrong_big in controls:
    assert SRC.count(old) == 1, old
    b1, e1 = run('aom_ctrl_a', prepare(SRC.replace(old, wrong)))
    b2, e2 = run('aom_ctrl_b', prepare(SRC.replace(old, wrong_big)))
    bad = sum(1 for (x1, d), (x2, _) in zip(b1, b2)
              if (d == 'lo' and float.fromhex(x2) > float.fromhex(x1)) or (d == 'hi' and float.fromhex(x2) < float.fromhex(x1)))
    print(f'CONTROL wrong direction "{wrong[:40]}...": {bad} outputs moved in the unsafe direction '
          f'({"flagged" if bad else "NOT FLAGGED"})', flush=True)
