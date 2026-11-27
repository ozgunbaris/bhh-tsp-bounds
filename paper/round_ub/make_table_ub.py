"""
make_table_ub.py

Prints the rows of Table ub:tab:values of paper/round_ub/bhh_bounds.tex from the logged runs, with the verified
double g_verified rounded UPWARD to seven decimals.  The rounding is exact: Decimal(float) is the exact value of the
double, as in upper/engine/make_table.py.  The script also checks that rounding g_quote gives the same digits.

Sources (read only):
  node jobs   upper/cluster/results/bhh-ub-*_stdout*.txt   (machine name from the job status file; the tolerance
              and the archive hash come from the command and hash lines of the job output)
  Mac runs    upper/engine/logs/run_ub.log (tag row-6x6) and upper/spur/logs/values.log (w = 4, grid 3 x 8,
              spurs); these logs do not record the tolerance, and run_ub.py has the default 1e-10.

usage: python3 make_table_ub.py          (run from any folder; paths are relative to this file)
"""
import os
import re
from decimal import Decimal, ROUND_CEILING

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
RES = os.path.join(ROOT, 'upper', 'cluster', 'results')

# (job output, status file, tags to keep)
JOBS = (('bhh-ub-w4c_75d54e84_stdout.txt', 'bhh-ub-w4c_75d54e84_status.txt', ('check1', 'check2', 'check3', 'row-6x6', '12x16')),
        ('bhh-ub-w5a_97e878d4_stdout.txt', 'bhh-ub-w5a_97e878d4_status.txt', ('w5-4x6', 'w5-5x7')),
        ('bhh-ub-w5c_fb156db7_stdout.txt', 'bhh-ub-w5c_fb156db7_status.txt', ('w5-6x8',)),
        ('bhh-ub-s4a_da6fa1f4_stdout_partial_2259.txt', 'bhh-ub-s4a_da6fa1f4_status.txt', ('s-4x6',)),
        ('bhh-ub-s4b_b6ab9d9a_stdout.txt', 'bhh-ub-s4b_b6ab9d9a_status.txt', ('s-12x16',)),
        ('bhh-ub-s5a_b9c7b4c2_stdout.txt', 'bhh-ub-s5a_b9c7b4c2_status.txt', ('s5-6x8',)))
NODE_NAMES = {'mlds-deepdish5': 'node', 'mlds-deepdish2': 'deepdish2', 'mlds-deepdish4': 'deepdish4'}
MAC = ((os.path.join(ROOT, 'upper', 'engine', 'logs', 'run_ub.log'), lambda d: d.get('tag') == 'row-6x6' and d['sub'] == '3'),
       (os.path.join(ROOT, 'upper', 'spur', 'logs', 'values.log'),
        lambda d: d['w'] == '4' and d['Ng'] == '3' and d['Ny'] == '8' and d.get('spur') == '1' and d.get('ke') == '2'))


def parse(line):
    return dict(tok.split('=', 1) for tok in line.split() if '=' in tok)


def up7(x):
    return str(Decimal(float(x)).quantize(Decimal('0.0000001'), rounding=ROUND_CEILING))


def node_of(status):
    for l in open(os.path.join(RES, status)):
        m = re.match(r'Node Name\s*=\s*(\S+)', l)
        if m:
            return NODE_NAMES.get(m.group(1), m.group(1))
    raise RuntimeError('no node name in ' + status)


rows = []
for out, status, keep in JOBS:
    machine = node_of(status)
    tol, archive = '1e-10', '?'
    for l in open(os.path.join(RES, out)):
        if l.startswith('=== results/'):
            break
        if l.startswith('source archive sha256'):
            archive = l.split()[-1][:8]
        elif l.startswith('=== command:'):
            cmd = l.split('|')[0].split()
            tol = cmd[cmd.index('--tol') + 1] if '--tol' in cmd else '1e-10'
        elif l.startswith('date='):
            d = parse(l)
            if d.get('tag') in keep:
                rows.append(dict(d, machine=machine, tol=tol, archive=archive))
for path, ok in MAC:
    last = None
    for l in open(path):
        if l.startswith('date='):
            d = parse(l)
            if ok(d):
                last = d
    rows.append(dict(last, machine='Mac', tol='1e-10', archive='--'))


def fmt_int(n):
    return '{:,}'.format(int(n)).replace(',', '{,}')


def key(d):
    return (d.get('spur', '0') == '1', int(d['w']), int(d['states']), d['machine'] != 'Mac')


for d in sorted(rows, key=key):
    if up7(d['g_verified']) != up7(d['g_quote']):
        raise AssertionError('rounding of g_verified and g_quote differ for ' + d['tag'])
    sec = float(d['sec_total'])
    spur = ('$(%s,%s,%s,%s)$' % (d['spos'], d['emax'], d['ke'], d['c0'])) if d.get('spur') == '1' else '--'
    cells = (d['w'], d['h2'], '$%s\\times%s$' % (d['Ng'], d['Ny']), '(%s,%s)' % (d['sub'], d['tail']), spur,
             's' if d['dtype'] == 'f4' else 'd', fmt_int(d['states']),
             '$10^{%d}$' % round(__import__('math').log10(float(d['tol']))), d['sweeps'], up7(d['g_verified']),
             '$<1$' if sec < 1 else fmt_int(round(sec)), d['machine'], d['archive'])
    print(' & '.join(cells) + '\\\\'
          + '   %% g_verified=%s g_quote=%s threads=%s' % (d['g_verified'], d['g_quote'], d['threads']))
