"""mut_summary.py (review code): which checks flagged each mutant; reads ../logs/mut_<id>.log"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(os.path.dirname(HERE), 'logs')
sys.path.insert(0, HERE)
import mutate
det = 0
rows = []
for (mid, fname, old, new, occ, kind, note) in mutate.M:
    p = os.path.join(LOGS, 'mut_%s.log' % mid)
    if not os.path.exists(p):
        rows.append((mid, fname, kind, note, 'NOT RUN'))
        continue
    txt = open(p).read()
    tags = []
    parts = re.split(r'^---- ', txt, flags=re.M)[1:]
    for part in parts:
        head = part.splitlines()[0]
        tag = head.split()[0]
        code = int(head.split()[2])
        if code == 0:
            continue
        found = set()
        for key, pat in (('K1', r'K1 '), ('K2', r'K2 replica'), ('K3', r'K3 r-hat below'), ('K3t', r'K3 r-hat exceeds'),
                         ('K4', r'K4 guards.*FAIL'), ('T1', r'T1 .*not contain[^:]*: [1-9]'), ('T2', r'T2 .*FAIL'),
                         ('T2below', r'entries of tab below'), ('automaton', r'DIFFERENT|automaton tables differ'),
                         ('exception', r'EXCEPTION|Traceback|ERROR|raised'), ('timeout', r'TIMEOUT'),
                         ('g_verified', r'FAIL: .*g_verified'), ('field', r'FAIL: .*field')):
            if re.search(pat, part):
                found.add(key)
        tags.append('%s(%s)' % (tag, ','.join(sorted(found)) or 'exit %d' % code))
    if tags:
        det += 1
    rows.append((mid, fname, kind, note, ' '.join(tags) if tags else 'NOT DETECTED'))
for r in rows:
    print('%-4s %-15s %-8s %-78s %s' % r)
print('mutants %d, detected %d, not detected %d, not run %d'
      % (len(rows), det, sum(1 for r in rows if r[4] == 'NOT DETECTED'), sum(1 for r in rows if r[4] == 'NOT RUN')))
