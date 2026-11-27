"""
Recomputes the fast cell values (t3_cells.one_cell, current code) for the cells of an output file of test_cell_iv.py
and compares them with the interval values (cell_iv.py) and production values stored in that file; the interval and
production values do not depend on the fast program, so they are not recomputed.

  python3 recheck_cell_iv.py <in.jsonl> <out.jsonl>
"""
import os
import sys
import json

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
sys.path.insert(0, HERE)
import numpy as np                     # noqa: E402
from mpmath import mpf, mp             # noqa: E402
import t3_cells as TC                  # noqa: E402

mp.dps = 40
h = 2.0 ** -9
recs = [json.loads(l) for l in open(sys.argv[1])]
fo = open(sys.argv[2], "w")
rows = {"high": [], "low": []}
changed = {"high": 0, "low": 0}
for r in recs:
    z0, z1 = r["iz"] * 0.00125, (r["iz"] + 1) * 0.00125
    for part, code in (("high", 0), ("low", 1)):
        mv, cnt = TC.one_cell(code, r["ix"], r["ie"], h, z0, z1, 0.54, -0.08, 0.04, 0.005)
        old = r[part]["fast"]
        r[part]["fast_before"] = old
        r[part]["fast"] = float.hex(float(mv))
        changed[part] += old != r[part]["fast"]
        iv = mpf(r[part]["iv"])
        p = float.fromhex(r[part]["prod"])
        if iv > 0:
            rows[part].append((float((iv - mpf(float(mv))) / iv), float((iv - mpf(p)) / iv) if p > 0 else None, r["iz"],
                               float(mv), mp.nstr(iv, 8)))
    fo.write(json.dumps(r) + "\n")
fo.close()
print(f"{len(recs)} cells of {sys.argv[1]}; fast values that changed against the stored ones: high {changed['high']}, "
      f"low {changed['low']}", flush=True)
for part in ("high", "low"):
    a = rows[part]
    above = [x for x in a if x[0] < 0]
    zero = [x for x in a if x[3] == 0.0]
    pos = np.array([x[0] for x in a if x[3] > 0])
    q = np.percentile(pos, [0, 1, 10, 50, 90, 99, 100])
    pp = np.array([x[1] for x in a if x[1] is not None])
    q2 = np.percentile(pp, [0, 50, 90, 99, 100])
    print(f"[{part}] cells with interval value > 0: {len(a)}; fast above interval: {len(above)} {above[:5]}; fast = 0: "
          f"{len(zero)} {[(x[2], x[4]) for x in zero]}", flush=True)
    print(f"[{part}] fast > 0 ({pos.size} cells): (interval - fast)/interval min {q[0]:.3e}, 1% {q[1]:.3e}, 10% {q[2]:.3e}, "
          f"median {q[3]:.3e}, 90% {q[4]:.3e}, 99% {q[5]:.3e}, max {q[6]:.3e}", flush=True)
    print(f"[{part}] production ({pp.size} cells with production > 0): (interval - production)/interval min {q2[0]:.3e}, "
          f"median {q2[1]:.3e}, 90% {q2[2]:.3e}, 99% {q2[3]:.3e}, max {q2[4]:.3e}; production above interval: "
          f"{int(np.sum(pp < 0))}", flush=True)
