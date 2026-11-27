"""Cells outside the paper choice with a positive value on the final grid (levels 1 to 4).

The final run chooses its first-level cells on the grid h = 2^-7.  This script takes the cells that
the superset track keeps after level 1 but the paper choice does not, evaluates them at
xi = 1/1024 on the grids 2^-8 and 2^-7, and recomputes the first sum of (Nbar) and P^o(C) for
a few of them with mpmath (30 digits) on the grid 2^-8.
"""
import sys
import time
from fractions import Fraction as F

import mpmath as mp
import numpy as np

import gapcore as gc
import mpref
import run_gap as rg

mp.mp.dps = 30
npick = int(sys.argv[1]) if len(sys.argv) > 1 else 3
cells = rg.enumerate_cells()
n = len(cells)
sets = np.load('results/sets_final.npz')
A2 = np.unpackbits(sets['A'][1])[:n].astype(bool)
B2 = np.unpackbits(sets['B'][1])[:n].astype(bool)
Pl, Ph = gc.cell_probs(cells[:, 0], cells[:, 1], cells[:, 2], rg.WID)
xi = F(1, 1024)
extra = np.nonzero(B2 & ~A2 & (0.5 * (Pl + Ph) > 1e-12))[0]
print(f'cells kept by the superset track after level 1 but not by the paper choice, P > 1e-12: {len(extra)}')
t0 = time.time()
res = {}
for hexp in (8, 7):
    Nl, Nh, th, _ = rg.eval_cells(extra, cells, xi, hexp)
    vlo = np.nextafter(Pl[extra] - 0.5 * Nh, -np.inf)
    vhi = np.nextafter(Ph[extra] - 0.5 * Nl, np.inf)
    res[hexp] = (Nl, Nh, vlo, vhi)
    print(f'  h = 2^-{hexp}: lower values > 0 in {int(np.sum(vlo > 0))} cells, sum of positive lower '
          f'values {np.sum(np.maximum(vlo, 0)):.6e}, largest {np.max(vlo):.3e}, '
          f'upper values > -1e-9 in {int(np.sum(vhi > -1e-9))} [{time.time() - t0:.0f}s]')
vlo8 = res[8][2]
order = np.argsort(-vlo8)
print('  largest values on 2^-8 (cell, P, value on 2^-8, value on 2^-7):')
for i in order[:10]:
    c = extra[i]
    print(f'    {tuple(int(v) for v in cells[c])} P {Pl[c]:.6e} v8 {vlo8[i]:+.4e} v7 {res[7][2][i]:+.4e}')
# mpmath recomputation for the largest cells and for two cells of the paper choice
ctrl = np.nonzero(A2)[0]
pick = [extra[i] for i in order[:npick]] + list(ctrl[[len(ctrl) // 3, 2 * len(ctrl) // 3]])
h = 2.0 ** -8
for c in pick:
    t1 = time.time()
    cell = tuple(int(v) for v in cells[c])
    js = cell[2]
    sp = (js + 1) / 16
    rb = rg.rho_bar(sp, float(xi), h)
    tl, tt = rg.tail(sp, xi, rb)
    Nl, Nh, _, _ = rg.eval_cells(np.array([c]), cells, xi, 8, with_tail=False)
    ex = mpref.nbar_first_sum_mp(cell, xi, 8, rb)
    Pex = mpref.cell_P_mp(cell)
    ok = (mp.mpf(Nl[0]) <= ex <= mp.mpf(Nh[0])) and (mp.mpf(Pl[c]) <= Pex <= mp.mpf(Ph[c]))
    vex = Pex - (ex + mp.mpf(tt)) / 2
    print(f'  cell {cell} {"outside" if c in set(extra) else "paper"}: first sum [{Nl[0]:.15e}, '
          f'{Nh[0]:.15e}] mpmath {mp.nstr(ex, 16)}; P [{Pl[c]:.15e}, {Ph[c]:.15e}] mpmath '
          f'{mp.nstr(Pex, 16)}; value with the tail bound {mp.nstr(vex, 8)}; enclosures hold: {ok} '
          f'[{time.time() - t1:.0f}s]', flush=True)
