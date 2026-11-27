"""
compare_order.py  (independent check of the upper bound)

Compares the automaton of automaton_check.py with the tables that the engine's ub_automaton.build returns.
This is the only place where the check imports a module of the engine, and it uses only the documented
outputs of build (docstring of ub_automaton.py): the list 'states' (index order of the axis F of the table V),
'spur_to', and the choices 'ch_ptr', 'ch_es', 'ch_next' with the edge sets 'es_n', 'es_p' and 'pairs'.

usage: python3 compare_order.py <folder of ub_automaton.py> [w d] ...      (default: w,d = 4,2 and 5,2)
Exit code 0 if the live states (with their order), the allowed choices (edge sets and next states) and the
spur transitions agree.
"""
import os
import sys

import automaton_check as AC


def compare(engine_dir, w, d):
    sys.path.insert(0, os.path.abspath(engine_dir))
    import ub_automaton as UA
    E = UA.build('late', w, spos=d)
    mine = AC.build(w, d)
    ok = True
    eng_states = [tuple(int(x) for x in s) for s in E['states']]
    if eng_states != mine['codes']:
        print('w=%d d=%d: live state lists differ (%d engine, %d check)' % (w, d, len(eng_states), len(mine['codes'])))
        return False
    pairs = [tuple(int(x) for x in p) for p in E['pairs']]
    nch = 0
    for f in range(len(eng_states)):
        eng = set()
        for q in range(int(E['ch_ptr'][f]), int(E['ch_ptr'][f + 1])):
            es = int(E['ch_es'][q])
            edges = frozenset(pairs[int(E['es_p'][es, t])] for t in range(int(E['es_n'][es])))
            eng.add((edges, int(E['ch_next'][q])))
        chk = set()
        for X, nxt in mine['choices'][f]:
            chk.add((frozenset((x, w) for x in X), nxt))
        nch += len(chk)
        if eng != chk:
            print('w=%d d=%d: choices of state %s differ' % (w, d, eng_states[f]))
            print('   engine only', sorted(eng - chk, key=str))
            print('   check only ', sorted(chk - eng, key=str))
            ok = False
    eng_spur = [int(x) for x in E['spur_to']]
    if eng_spur != mine['spur_to']:
        print('w=%d d=%d: spur transitions differ' % (w, d))
        ok = False
    print('w=%d d=%d: live states %d, allowed choices %d, states with a spur %d, start index %d (engine %d): %s'
          % (w, d, len(eng_states), nch, mine['n_spur'], mine['start'], int(E['start']), 'equal' if ok else 'DIFFERENT'))
    return ok and mine['start'] == int(E['start'])


if __name__ == '__main__':
    engine_dir = sys.argv[1]
    rest = [int(x) for x in sys.argv[2:]]
    cases = list(zip(rest[0::2], rest[1::2])) if rest else [(4, 2), (5, 2)]
    allok = all([compare(engine_dir, w, d) for w, d in cases])
    print('ORDER AND TABLES EQUAL' if allok else 'ORDER OR TABLES DIFFER')
    sys.exit(0 if allok else 1)
