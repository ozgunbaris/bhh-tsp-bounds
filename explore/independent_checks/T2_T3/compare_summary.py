"""
Summary of a file written by compare_cells.py: per family the ratio of the interval value (cell_iv.py) to the
production value, the number of cells where the interval value is below the production value, and the check that
both values are at most the smallest exact value over the 9 points of the cell.

    python3 compare_summary.py <file.jsonl>
"""
import sys, json
from mpmath import mp, mpf

mp.dps = 30
recs = [json.loads(l) for l in open(sys.argv[1])]
print(f"{sys.argv[1]}: {len(recs)} cells; interval time {sum(r['seconds_iv'] for r in recs):.0f} s; union fallbacks "
      f"{sum(r['union_fallbacks'] for r in recs)}; choice (A) uses {sum(r['choiceA'] for r in recs)}")
for fam in recs[0]["prod"]:
    rat = []
    below = 0
    over_exact_prod = over_exact_iv = 0
    npos = 0
    worst_margin = None
    for r in recs:
        p = mpf(float.fromhex(r["prod"][fam]))
        v = mpf(r["iv"][fam])
        F = mpf(r["Fmin"][fam][0]); er = mpf(r["Fmin"][fam][1])
        if p > F + er:
            over_exact_prod += 1
        if v > F + er:
            over_exact_iv += 1
        if p <= 0:
            continue
        npos += 1
        q = v / p
        rat.append(q)
        if v < p:
            below += 1
        if F > 0:
            m = (F - v) / F
            worst_margin = m if worst_margin is None or m < worst_margin else worst_margin
    rat.sort()
    print(f"[{fam}] cells with production value > 0: {npos}; interval/production ratio: min {mp.nstr(rat[0] - 1, 3)} + 1, "
          f"median {mp.nstr(rat[len(rat) // 2] - 1, 3)} + 1, max {mp.nstr(rat[-1] - 1, 3)} + 1; "
          f"interval value below production value: {below}")
    print(f"      values above the exact minimum over 9 points: production {over_exact_prod}, interval {over_exact_iv}; "
          f"smallest relative margin (Fmin - interval)/Fmin: {mp.nstr(worst_margin, 4)}")
