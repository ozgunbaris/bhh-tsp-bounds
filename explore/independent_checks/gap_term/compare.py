"""Level-by-level comparison of the independent run with the production level file.

Usage: python3 compare.py MINE_TAG PRODUCTION_NPY HEXP
Production level files (format read from the files): columns
  [level, t, dt, candidates, positive, b_j, max tail, seconds].
Checks per level:
  * production b_j <= U_j(A) (upper bound of the exact level value on the same
    cells) and <= U_j(B) (upper bound for every cell set of a correct run);
    a violation is an error of one of the two programs;
  * candidates and positive counts;
  * production max tail >= lower bound of the exact tail of the same slab.
"""
import sys
from fractions import Fraction as F

import numpy as np

import run_gap as rg

tag, prodf, hexp = sys.argv[1], sys.argv[2], int(sys.argv[3])
mine = np.load(f'results/levels_{tag}.npy')
prod = np.load(prodf)
h = 2.0 ** -hexp
nerr = 0
ncnt = 0
nlow = 0
maxrel = 0.0
first = None
print(f'{"lev":>4} {"cand":>6} {"pos":>6} {"prod b_j":>22} {"mine L_j - prod":>16} '
      f'{"U_j(A) - prod":>14} {"tail prod/mine-1":>16}')
for r in prod:
    j = int(r[0])
    m = mine[j - 1]
    assert int(m[0]) == j and abs(m[1] - r[1]) == 0
    b = r[5]
    LA, UA, UB = m[5], m[15], m[8]
    if b > UA or b > UB:
        nerr += 1
        print(f'ERROR level {j}: production {b!r} above the upper bound {UA!r} / {UB!r}')
    if b > LA:
        nlow += 1
    if int(m[3]) != int(r[3]) or int(m[4]) != int(r[4]):
        ncnt += 1
        if first is None:
            first = j
    xi = F(r[1]).limit_denominator(1 << 20)
    best = None
    for js in range(rg.NS):
        sp = (js + 1) * rg.WID
        rb = rg.rho_bar(sp, float(xi), h)
        tl, th = rg.tail(sp, xi, rb)
        if best is None or th > best[1]:
            best = (tl, th)
    tail_ok = r[6] >= best[0]
    if not tail_ok:
        nerr += 1
        print(f'ERROR level {j}: production max tail {r[6]!r} below the lower bound {best[0]!r}')
    if b > 0:
        maxrel = max(maxrel, abs(LA - b) / b)
    if j <= 5 or j % 20 == 0 or j >= len(prod) - 2:
        print(f'{j:4d} {int(r[3]):6d} {int(m[3]):6d}|{int(r[4]):6d} {int(m[4]):6d} {b:.15e} '
              f'{LA - b:+.3e} {UA - b:+.3e} {r[6] / best[1] - 1:+.2e}')
totp = 0.0
for r in prod:
    totp = float(np.nextafter(totp + r[2] * r[5], -np.inf))
print(f'levels {len(prod)}; errors {nerr}; levels with differing counts {ncnt} (first {first}); '
      f'levels with production b_j above the independent lower bound {nlow}; '
      f'max relative difference of b_j {maxrel:.2e}')
last = mine[len(prod) - 1]
print(f'production total (recomputed from its b_j, rounded down) {totp!r}')
print(f'independent lower bound after the same levels {last[11]!r}, upper bound on the same '
      f'cells {last[18]!r}, upper bound on the superset {last[12]!r}')
