"""Reviewer's summary of mutation_results.jsonl: which tests detect each mutant."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
rows = [json.loads(l) for l in open(os.path.join(HERE, 'mutation_results.jsonl'))]
ref = [r for r in rows if r['name'] == 'none'][0]['regress_digest']
nd = 0
for r in rows:
    mine = []; auth = []
    for k in ('rev_elem', 'rev_union', 'rev_cells_A', 'rev_cells_B', 'rev_incl_A', 'rev_incl_B'):
        if r[k] != 0:
            mine.append('%s=%s' % (k, str(r[k])[:30]))
    for e in r['rev_enum']:
        if isinstance(e, str):
            mine.append('rev_enum-ERROR')
        elif abs(e[0]) > 1e-7 or e[1] > 1e-13 or e[2] != 'True':
            mine.append('rev_enum(%.1e,%.1e,%s)' % tuple(e))
    for k in ('author_test_elementary', 'author_test_cells_mp', 'author_test_cell_domination'):
        if r[k] != 'PASS':
            auth.append(k.replace('author_', '') + ':' + r[k][:12])
    dig = 'changed' if r['regress_digest'] != ref else 'same'
    if str(r['regress_digest']).startswith('ERROR'):
        dig = 'ERROR'
    if not mine and not auth and r['name'] != 'none':
        nd += 1
    print('%-30s digest %-7s | reviewer: %s | author: %s | %s' % (r['name'], dig, ', '.join(mine) if mine else '-', ', '.join(auth) if auth else '-', r.get('rev_elem_groups') or ''))
print('mutants: %d, not detected by any value test (digest aside): %d' % (len(rows) - 1, nd))
