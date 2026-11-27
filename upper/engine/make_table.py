"""
make_table.py

Reads the log lines written by run_ub.py: the stdout of the job bhh-ub-w4c in ../cluster/results (machine "node";
the tolerance comes from the command line above each log line) and logs/run_ub.log (machine "Mac"; this log does
not record the tolerance, and the script takes the default 1e-10 of run_ub.py).  If a case occurs twice on one
machine, the last run counts.  The script prints
  * a plain table: rule, w, h^2, Ng, Ny, sub, tail, V, states, tol, sweeps, verified g, float r_min/r_max,
    simulation, seconds, machine, tag;
  * with --tex: the rows of Table ub:tab:values of paper/bhh_bounds.tex (and it replaces the rows of
    draft_section_upper.tex in this folder when --write is given).
The verified g is printed rounded UPWARD to 7 decimals, so that the printed number is still an upper bound.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = ((os.path.join(HERE, 'logs', 'run_ub.log'), 'Mac'),
           (os.path.join(HERE, '..', 'cluster', 'results', 'bhh-ub-w4c_75d54e84_stdout.txt'), 'node'))


def parse(line):
    d = {}
    for tok in line.split():
        if '=' in tok:
            k, v = tok.split('=', 1)
            d[k] = v
    return d


def up7(x):
    """decimal string with 7 digits that is >= x (exact: Decimal(float) is the exact value of the double)"""
    from decimal import Decimal, ROUND_CEILING
    return str(Decimal(float(x)).quantize(Decimal('0.0000001'), rounding=ROUND_CEILING))


def main():
    rows_all = []
    for path, machine in SOURCES:
        tol = '1e-10'                                        # default of run_ub.py
        for l in open(path):
            if l.startswith('=== results/'):                 # the job's copy of its log file repeats the lines above
                break
            if l.startswith('=== command:'):
                cmd = l.split('|')[0].split()
                tol = cmd[cmd.index('--tol') + 1] if '--tol' in cmd else '1e-10'
            elif l.startswith('date='):
                rows_all.append(dict(parse(l), machine=machine, tol=tol))
    # a case that was run more than once on one machine: the last run counts (it used the final version of the programs)
    last = {}
    for k, d in enumerate(rows_all):
        key = (d['machine'], d['rule'], d['w'], d['h'], d['Ng'], d['Ny'], d.get('sub', '1'), d.get('tail', '0'),
               d['dtype'], d.get('ggrid', 'eq'), d.get('ygrid', 'eq'), d.get('inplace', '0'))
        last[key] = k
    rows = [d for k, d in enumerate(rows_all) if k in set(last.values())]
    fmt = '%-5s %1s %5s %3s %3s %3s %4s %1s %10s %5s %6s %10s %14s %14s %19s %8s %-7s  %s'
    print(fmt % ('rule', 'w', 'h^2', 'Ng', 'Ny', 'sub', 'tail', 'V', 'states', 'tol', 'sweeps', 'g(proven)',
                 'r_min(float)', 'r_max(float)', 'simulated length', 'seconds', 'machine', 'tag'))
    for d in rows:
        sim = ('%s+-%s' % (d['sim_len'], d['sim_se'])) if 'sim_len' in d else '-'
        print(fmt % (d['rule'], d['w'], d['h2'], d['Ng'], d['Ny'], d.get('sub', '1'), d.get('tail', '0'),
                     's' if d['dtype'] == 'f4' else 'd', d['states'], d['tol'], d['sweeps'], up7(d['g_verified']),
                     d['r_min'], d['r_max'], sim, d['sec_total'], d['machine'], d.get('tag', '')))
    if '--tex' in sys.argv:
        keep = ('check1', 'check2', 'check3', 'row-6x6', '12x16')
        lines = []
        for d in sorted(rows, key=lambda d: (int(d['w']), d['rule'] != 'early', d.get('sub', '1') != '1',
                                             int(d['states']), -float(d['g_verified']))):
            if d.get('tag', '') not in keep:
                continue
            sec = float(d['sec_total'])
            lines.append(' & '.join((d['rule'], d['w'], d['h2'], '$%s\\times%s$' % (d['Ng'], d['Ny']), d.get('sub', '1'),
                                     d.get('tail', '0'), 's' if d['dtype'] == 'f4' else 'd',
                                     '{:,}'.format(int(d['states'])).replace(',', '{,}'),
                                     '$10^{%d}$' % round(math.log10(float(d['tol']))), d['sweeps'],
                                     up7(d['g_verified']), '$<1$' if sec < 1 else '{:,.0f}'.format(sec).replace(',', '{,}'),
                                     d['machine'])) + '\\\\')
        body = '\n'.join(lines)
        print(body)
        if '--write' in sys.argv:
            tex = os.path.join(HERE, 'draft_section_upper.tex')
            s = open(tex).read()
            a = s.index('% TABLE-ROWS')
            b = s.index('\\bottomrule', a)
            s = s[:a] + '% TABLE-ROWS\n' + body + '\n' + s[b:]
            open(tex, 'w').write(s)


if __name__ == '__main__':
    main()
