"""
check_spur_automaton.py  (review code)

Compares the tables of ub_automaton.build(rule, w, spos=d) with the tables that my_spur_automaton.py derives from
explicit graphs: live states, start state, allowed choices (edge set, next state), the map spur_to, and the
arrays that the engine reads (ch_ptr, ch_es, ch_next, es_n, es_ns, es_p, pair_i, pair_j).

usage: python3 check_spur_automaton.py <folder with ub_automaton.py> [quick]
"""
import importlib.util
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import my_automaton as ma
import my_spur_automaton as msa


def load(folder, name):
    spec = importlib.util.spec_from_file_location(name + '_under_test', os.path.join(folder, name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def compare(ua, rule, w, d, params):
    A = ua.build(rule, w, spos=d)
    t = msa.tables(rule, w, d, **params)
    code_states = [ma.from_code_state(s) for s in A['states']]
    fidx = {s: k for k, s in enumerate(code_states)}
    errs = []
    if set(code_states) != t['live']:
        errs.append('live sets differ: code only %s, review only %s'
                    % (sorted(map(str, set(code_states) - t['live']))[:4], sorted(map(str, t['live'] - set(code_states)))[:4]))
    if code_states[A['start']] != t['start']:
        errs.append('start state')
    if t['conflicts'] or t['missing']:
        errs.append('exploration: conflicts %d, not expanded %d' % (t['conflicts'], len(t['missing'])))
    nch = 0
    nsp = 0
    for f, s in enumerate(code_states):
        if s not in t['live']:
            continue
        mine = set((tuple(sorted(es)), f2) for (es, f2) in t['allowed'][s])
        code = set((tuple(sorted(es)), code_states[k]) for (es, k) in A['choices'][f])
        if mine != code:
            errs.append('choices of %s differ' % (s,))
        nch += len(code)
        # arrays of the engine
        dec = []
        for q in range(int(A['ch_ptr'][f]), int(A['ch_ptr'][f + 1])):
            e = int(A['ch_es'][q])
            es = tuple((int(A['pair_i'][p]), int(A['pair_j'][p])) for p in A['es_p'][e, :int(A['es_n'][e])])
            ns = int(A['es_ns'][e])
            if any(pr[0] == 0 for pr in es[:ns]) or any(pr[0] != 0 for pr in es[ns:]):
                errs.append('order of the edges of an edge set')
            dec.append((tuple(sorted(es)), code_states[int(A['ch_next'][q])]))
        if set(dec) != code or len(dec) != len(code):
            errs.append('engine arrays of %s differ from the choices' % (s,))
        sp_code = int(A['spur_to'][f])
        sp_mine = t['spur_to'][s]
        if (sp_code < 0) != (sp_mine is None) or (sp_code >= 0 and code_states[sp_code] != sp_mine):
            errs.append('spur_to of %s: code %s, review %s' % (s, code_states[sp_code] if sp_code >= 0 else None, sp_mine))
        if sp_code >= 0:
            nsp += 1
    extra = ''
    if t['live_draft'] != t['live']:
        extra = '  [sentence of the draft gives %d states]' % len(t['live_draft'])
    print('%-5s w=%d d=%d: live %d, choices %d, spur states %d, configurations explored %d  %s%s'
          % (rule, w, d, len(code_states), nch, nsp, t['nconf'], 'EQUAL' if not errs else 'DIFFERENT: ' + '; '.join(errs[:3]),
             extra), flush=True)
    return not errs


def main():
    folder = sys.argv[1]
    quick = len(sys.argv) > 2 and sys.argv[2] == 'quick'
    ua = load(folder, 'ub_automaton')
    t0 = time.time()
    ok = True
    cases = []
    for w in (2, 3, 4):
        for d in range(1, w + 1):
            cases.append(('late', w, d, dict(per_state=6, walks=150, walk_len=30)))
    for w in (2, 3, 4):
        for d in range(1, w + 1):
            cases.append(('early', w, d, dict(per_state=6, walks=150, walk_len=30)))
    for w in (2, 3):
        for d in range(1, w + 1):
            cases.append(('free', w, d, dict(per_state=4, walks=60, walk_len=20)))
    if quick:
        cases = [c for c in cases if (c[0] == 'late' and c[1] <= 3) or (c[0] in ('early', 'free') and c[1] == 2)]
        cases.append(('late', 4, 2, dict(per_state=3, walks=40, walk_len=25)))
    for (rule, w, d, params) in cases:
        try:
            ok = compare(ua, rule, w, d, params) and ok
        except Exception as ex:                                 # a mutated copy may fail inside build
            ok = False
            print('%-5s w=%d d=%d: EXCEPTION %s: %s' % (rule, w, d, type(ex).__name__, ex), flush=True)
    print('RESULT automaton:', 'all tables equal' if ok else 'DIFFERENCE', '(%.0fs)' % (time.time() - t0))
    return ok


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
