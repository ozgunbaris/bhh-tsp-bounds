"""Semantic mutation test: each mutant changes one piece of the mathematics of aoverified.py; test_mp.py (40-digit
references) must report at least one failure for every mutant and none for the unmutated copy.

usage: python3 test_semantic.py workdir [n_random]
"""
import os
import re
import sys
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = sys.argv[1]
NR = sys.argv[2] if len(sys.argv) > 2 else '120'
os.makedirs(WORK, exist_ok=True)
SRC = open(os.path.join(HERE, 'aoverified.py')).read()

MUTANTS = {
    'S1_ie_sign': ('ph = up(up(up(TH[i, j, 0] + TH[i + 1, j + 1, 0]) + TH[i + 1, j, 1]) + TH[i, j + 1, 1])',
                   'ph = up(up(up(TH[i, j, 0] + TH[i + 1, j + 1, 0]) + TH[i + 1, j, 0]) + TH[i, j + 1, 1])'),
    'S2_partner_not_counted': ('cap = cc[1] - cc[6]', 'cap = cc[1]'),
    'S3_gamma_not_in_exponent': ('Xl = dnp(Dl + gl); Xh = up(Dh + gh)', 'Xl = Dl; Xh = Dh'),
    'S4_o_never_in_B(x,v)': ('nmax = 1 if d30 <= v30 else 2', 'nmax = 2'),
    'S5_lens_containment_max': ('m = (r30 if r30 < v30 else v30) * S30', 'm = (r30 if r30 > v30 else v30) * S30'),
    'S6_threshold_without_eps': ('v30 = Fv[il] - EPS30 - sb * SH', 'v30 = Fv[il] - sb * SH'),
    'S7_first_dcell_skipped': ('if A[i] > l_u:\n                        continue',
                               'if A[i] >= l_u:\n                        continue'),
    'S8_weight_without_h2': ('w = up(PI_HI * (hh * (2.0 * lo_ + hh)))', 'w = up(PI_HI * (hh * (2.0 * lo_)))'),
    'S9_tail_without_factor': ('return up(up(up(kappa * fac) * e) * pol)', 'return up(up(kappa * e) * pol)'),
    'S10_second_power_wrong': ('pb2l = dnp(dnp(bl * bl) * 0.5); pb2h = up(up(bh * bh) * 0.5)',
                               'pb2l = dnp(bl * bl); pb2h = up(bh * bh)'),
    'S11_Q2_missing': ('Q2l = dnp(Q1l + dnp(dnp(gl * gl) * 0.5)); Q2h = up(Q1h + up(up(gh * gh) * 0.5))',
                       'Q2l = Q1l; Q2h = Q1h'),
    # mutants of the code review (G1, T1, G2, W2) that the first version of test_mp.py did not catch, and two
    # further swaps of a lower and an upper bound
    'S12_tail_no_kappa_guard': ('    if fac < kappa:\n        fac = kappa\n', ''),
    'S13_tail_not_added': ('Ehi = up(Efin[i, j, k] + Tk[k])', 'Ehi = Efin[i, j, k]'),
    'S14_no_v_clamp': ('                if v30 < 0:\n                    v30 = 0\n', ''),
    'S15_alpha_bounds_swapped': ('pa1l = al; pa1h = ah', 'pa1l = ah; pa1h = al'),
    'S16_beta_bounds_swapped': ('pb1l = bl; pb1h = bh', 'pb1l = bh; pb1h = bl'),
    'S17_Q1_bounds_swapped': ('Q1l = dnp(1.0 + gl); Q1h = up(1.0 + gh)', 'Q1l = dnp(1.0 + gh); Q1h = up(1.0 + gl)'),
}


def prepare(src, name):
    src = src.replace('cache=True', 'cache=False').replace('parallel=True', 'parallel=False')
    src = src.replace('HERE = os.path.dirname(os.path.abspath(__file__))', 'HERE = %r' % HERE)
    path = os.path.join(WORK, name + '.py')
    open(path, 'w').write(src)


def failures(name):
    env = dict(os.environ, AO_PATH=WORK, AO_MODULE=name, NUMBA_NUM_THREADS='1', OMP_NUM_THREADS='1')
    r = subprocess.run([sys.executable, os.path.join(HERE, 'test_mp.py'), NR], capture_output=True, text=True, env=env)
    m = re.search(r'TOTAL FAILURES: (\d+)', r.stdout)
    lines = [ln for ln in r.stdout.splitlines() if re.search(r'failures [1-9]', ln)]
    return (int(m.group(1)) if m else -1), lines, r.stderr[-500:]


prepare(SRC, 'aos_base')
f, lines, err = failures('aos_base')
print(f'unmutated copy: {f} failures', flush=True)
caught = 0
for name, (old, new) in MUTANTS.items():
    assert SRC.count(old) >= 1, name
    prepare(SRC.replace(old, new), 'aos_' + name)
    f, lines, err = failures('aos_' + name)
    ok = f > 0
    caught += ok
    print(f'{name}: {f} failures ({"caught" if ok else "NOT CAUGHT"}); ' + ' | '.join(x.strip() for x in lines)[:300]
          + ('' if f >= 0 else ' crash: ' + err), flush=True)
print(f'RESULT: {caught} of {len(MUTANTS)} semantic mutants caught')
