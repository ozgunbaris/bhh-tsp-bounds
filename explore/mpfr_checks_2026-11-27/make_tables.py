"""Prints the result tables of report.md from logs/check1_results.json and logs/check2_results.json."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
r1 = json.load(open(os.path.join(HERE, "logs", "check1_results.json")))
order = ['expneg', 'atan_small', 'atan_v', 'atan_d', 'acos_v', 'acos_d', 'erf', 'erfc_large', 'gamma_z', 'pow', 'HI',
         'Q', 'tail3', 'edge', 'pw', 'sqrt']


def g(x):
    if x is None or (isinstance(x, (int, float)) and x < 0):
        return "none"
    return "%.2e" % x


def inp(v):
    if v is None:
        return ""
    v = v if isinstance(v, (list, tuple)) else [v]
    return ", ".join(("%.17g" % t) if isinstance(t, float) else str(t) for t in v[1:])


print("| Quantity | Inputs | In run range | Violations in run range | Violations outside | Undecided at 256 bits | "
      "Largest relative width in run range (input) | Largest relative width, all inputs with exact value >= 2^-1022 (input) |")
print("|---|---|---|---|---|---|---|---|")
tot = 0
fams = set()
for fam in order:
    for q, d in r1.items():
        if d['family'] != fam:
            continue
        fams.add(fam)
        tot += d['inputs'] if q in ('expneg (verified.py)',) or True else 0
        vin = d['violations_in_run_range']
        vout = d['violations'] - vin
        print("| `%s` | %d | %d | %d | %d | %d | %s (%s) | %s (%s) |" % (
            q, d['inputs'], d['inputs_in_run_range'], vin, vout, d['undecided_at_256'],
            g(d['max_rel_width_run_range']), inp(d['max_rel_width_run_range_input']),
            g(d['max_rel_width']), inp(d['max_rel_width_input'])))
print()
print("families:", len(fams), " quantities:", sum(1 for d in r1.values()),
      " inputs per family:", sorted(set(d['inputs'] for d in r1.values())))
print("direct-call samples:", sorted(set((d['family'], d['direct_call_sample'], d['direct_call_differences']) for d in r1.values())))
print("seconds (production, mpfr) per family:", sorted(set((d['family'], d['seconds_production'], d['seconds_mpfr']) for d in r1.values())))
print("lower end 0 / reference below normal:", [(q, d['inputs_with_lower_end_0'], d['inputs_with_reference_below_normal']) for q, d in r1.items()])
for q, d in r1.items():
    if d['violations']:
        print("violations of", q, d['violations'], d['violation_samples'][:3])
p2 = os.path.join(HERE, "logs", "check2_results.json")
if os.path.exists(p2):
    r2 = json.load(open(p2))
    print()
    print("| Array | Side | Entries | Failures | Undecided | Entries one step beyond the smallest safe double | Exact value 0 |")
    print("|---|---|---|---|---|---|---|")
    for a in r2['arrays']:
        print("| `%s` | %s | %d | %d | %d | %d | %d |" % (a['array'], 'upper' if a['side'] == 'up' else 'lower', a['entries'],
                                                    a['failures'], a['undecided'], a['entries_one_step_beyond'],
                                                    a['entries_with_exact_value_0']))
    print("total", r2['entries'], "failures", r2['failures'], "max rel width", r2['max_rel_width_spur_ref_320'])
