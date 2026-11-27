"""
Summary of an audit file written by audit.py.

    python3 summarize.py <file.jsonl> [<file.jsonl> ...]

For every family (T2, or the high and low parts of T3) and every cell: v = production value, Fmin = smallest exact
value over the sampled points, err = quadrature error estimate at that point.  A cell is a violation when
v > Fmin + err, and doubtful when Fmin - err < v <= Fmin + err.  The script prints the counts, the distribution of
the ratio v / Fmin over the cells with v > 0, and the cells with the largest ratios.
"""
import sys, json
from mpmath import mp, mpf

mp.dps = 30
recs = []
for fn in sys.argv[1:]:
    for line in open(fn):
        recs.append(json.loads(line))
fams = [k for k in recs[0]["prod"].keys()]
print(f"files: {sys.argv[1:]}; cells: {len(recs)}; points: {sum(len(r['pts']) for r in recs)}")
for fam in fams:
    rows = []
    nzero = 0
    viol = 0
    doubt = 0
    npos_exact_zero_prod = 0
    nneg = 0
    vneg_min = 0.0
    for r in recs:
        v = mpf(float.fromhex(r["prod"][fam][1]))
        if v < 0:
            nneg += 1
            vneg_min = min(vneg_min, float(v))
        best = None
        for p in r["pts"]:
            F = mpf(p[fam][0]); er = mpf(p[fam][1])
            if best is None or F < best[0]:
                best = (F, er, p["kind"], p)
        F, er, kind, p = best
        if v <= 0:
            nzero += 1
            if F > 0:
                npos_exact_zero_prod += 1
            continue
        if v > F + er:
            viol += 1
        elif v > F - er:
            doubt += 1
        ratio = v / F if F > 0 else mpf('inf')
        # ratio at random points only
        Fr = [mpf(q[fam][0]) for q in r["pts"] if q["kind"] == "r"]
        rr = v / min(Fr) if Fr and min(Fr) > 0 else None
        rows.append((ratio, rr, kind, r, F, er, v))
    print(f"\n[{fam}] cells {len(recs)}: production value <= 0 in {nzero} (exact value > 0 in {npos_exact_zero_prod} of "
          f"them; negative values in {nneg}, smallest {vneg_min:.3e}), positive in {len(rows)}")
    print(f"   violations v > Fmin + err: {viol};  doubtful (|v - Fmin| <= err): {doubt}")
    if not rows:
        continue
    rs = sorted(float(x[0]) for x in rows)
    q = lambda t: rs[min(len(rs) - 1, int(t * len(rs)))]
    print(f"   ratio v/Fmin over cells with v > 0: max {rs[-1]:.9f}, quantiles 50% {q(0.5):.6f}, 90% {q(0.9):.6f}, "
          f"99% {q(0.99):.6f}, 99.9% {q(0.999):.6f}; min {rs[0]:.3e}")
    rand = [float(x[1]) for x in rows if x[1] is not None]
    if rand:
        print(f"   ratio v/F at the random points only: max {max(rand):.9f}")
    print(f"   cells with ratio > 0.999: {sum(1 for x in rs if x > 0.999)}, > 0.99: {sum(1 for x in rs if x > 0.99)}")
    errs = [float(x[5] / x[4]) for x in rows if x[4] > 0]
    print(f"   largest relative quadrature error estimate at the minimizing points: {max(errs):.2e}")
    rows.sort(key=lambda x: -x[0])
    print("   largest ratios:")
    for (ratio, rr, kind, r, F, er, v) in rows[:6]:
        print(f"     ratio {float(ratio):.9f} at {kind} point; cell ix={r['ix']} ie={r['ie']} iz={r['iz']} "
              f"zeta=[{r['z0']}, {r['z1']}]; v={float(v):.6e}; Fmin={mp.nstr(F, 12)}; err={mp.nstr(er, 2)}")
