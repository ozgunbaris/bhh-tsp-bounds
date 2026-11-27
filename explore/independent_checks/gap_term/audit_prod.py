"""Cell audit of the production routines of the gap term against the independent enclosures.

Usage: python3 audit_prod.py MINE_TAG HEXP LEVELS PROD_LEVEL_NPY
  LEVELS   comma-separated level numbers, or 'all'
Run with NUMBA_CACHE_DIR set to a folder outside cert/ and PYTHONDONTWRITEBYTECODE=1,
so that importing the production modules writes no file into cert/.

Production interface used (read from the docstrings and the main loop of cert/run_ao.py):
  A, B, S, mask = run_ao.partition(256, 256, 256)       cell edges in units of 2^-12
  Plo, Phi = aoverified.cell_probs_v(A, B, S, mask)      arrays [i, j, k]
  dcut, Tk = run_ao.dcut_and_tail(t, S, h_u)             rho-bar per slab (units 2^-12), tail per slab
  Fv = aogrid.vtable(t, h_u, int(dcut.max() // h_u) + 2)
  E = aoverified.level_E_v(Fv, h_u, ks_u, A, B, S, cand, dcut)   finite part of Nbar, upper bound
  bj, npos, pos = aoverified.level_value_v(Plo, E, Tk, cand)     value P_lo - (E + Tk[k])/2
Checks per cell: production P_lo <= independent P_hi, production P_hi >= independent P_lo,
production E >= independent lower bound of the finite part, production tail >= independent lower
bound of the tail, production rho-bar = independent rho-bar, production cell value <= independent
upper bound of the exact cell value; and b_j, positive count and positive set against the log.
"""
import os
import sys
import time
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'cert'))
sys.dont_write_bytecode = True
sys.path.insert(0, CERT)
import run_ao  # noqa: E402
import aogrid  # noqa: E402
import aoverified  # noqa: E402

sys.path.insert(0, HERE)
import gapcore as gc  # noqa: E402
import run_gap as rg  # noqa: E402

tag, hexp, lev_spec, prodf = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
which = sys.argv[5] if len(sys.argv) > 5 else 'A'      # cell set of the independent run: A or B
h_u = 2 ** (12 - hexp)
mine = np.load(os.path.join(HERE, 'results', f'levels_{tag}.npy'))
sets = np.load(os.path.join(HERE, 'results', f'sets_{tag}.npz'))
prodlog = np.load(prodf)
cells = rg.enumerate_cells()
n = len(cells)

A, B, S, mask = run_ao.partition(256, 256, 256)
assert int(mask.sum()) == n
ci, cj, ck = cells[:, 0], cells[:, 1], cells[:, 2]
assert np.all(mask[ci, cj, ck])
t0 = time.time()
Plo_p, Phi_p = aoverified.cell_probs_v(A, B, S, mask)
Pl, Ph = gc.cell_probs(ci, cj, ck, rg.WID)
bad_p = int(np.sum(Plo_p[ci, cj, ck] > Ph)) + int(np.sum(Phi_p[ci, cj, ck] < Pl))
print(f'cell probabilities: {n} cells, production bounds outside the independent enclosure: {bad_p}; '
      f'max (independent P_lo - production P_lo) {np.max(Pl - Plo_p[ci, cj, ck]):.2e}, '
      f'max (production P_lo - independent P_lo) {np.max(Plo_p[ci, cj, ck] - Pl):.2e} '
      f'[{time.time() - t0:.0f}s]', flush=True)

levels_all = [F(x).limit_denominator(1 << 20) for x in mine[:, 1]]
if lev_spec == 'all':
    todo = [int(r[0]) for r in prodlog]
else:
    todo = [int(x) for x in lev_spec.split(',')]
h = 2.0 ** -hexp
tot_bad = bad_p
for j in todo:
    t0 = time.time()
    xi = levels_all[j - 1]
    inA = np.unpackbits(sets[which][j - 1])[:n].astype(bool)
    ids = np.nonzero(inA)[0]
    cand = np.zeros(mask.shape, dtype=bool)
    cand[ci[ids], cj[ids], ck[ids]] = True
    dcut, Tk = run_ao.dcut_and_tail(xi, S, h_u)
    Fv = aogrid.vtable(xi, h_u, int(dcut.max() // h_u) + 2)
    E = aoverified.level_E_v(Fv, h_u, h_u, A, B, S, cand, dcut)
    bj, npos, pos = aoverified.level_value_v(Plo_p, E, Tk, cand)
    tp = time.time() - t0
    # independent side
    Nl, Nh, _, _ = rg.eval_cells(ids, cells, xi, hexp, with_tail=False)
    bad_rb = 0
    tl_k = np.zeros(rg.NS)
    th_k = np.zeros(rg.NS)
    for js in range(rg.NS):
        sp = (js + 1) * rg.WID
        rb = rg.rho_bar(sp, float(xi), h)
        if abs(dcut[js] / 4096 - rb) != 0:
            bad_rb += 1
        tl_k[js], th_k[js] = rg.tail(sp, xi, rb)
    bad_tail = int(np.sum(Tk[:rg.NS] < tl_k))
    Ep = E[ci[ids], cj[ids], ck[ids]]
    bad_E = int(np.sum(Ep < Nl))
    # production cell value and the independent upper bound of the exact value
    Tc = Tk[ck[ids]]
    vprod = Plo_p[ci[ids], cj[ids], ck[ids]] - 0.5 * (Ep + Tc)
    Nlo_full = np.maximum(np.nextafter(Nl + tl_k[ck[ids]], -np.inf), 0.0)
    vhi = np.nextafter(Ph[ids] - 0.5 * Nlo_full, np.inf)
    vlo = np.nextafter(Pl[ids] - 0.5 * np.nextafter(Nh + th_k[ck[ids]], np.inf), -np.inf)
    bad_v = int(np.sum(vprod > vhi))
    # positive set of production against the independent lower values
    posp = pos[ci[ids], cj[ids], ck[ids]]
    nxt = vlo > 0
    diff_pos = int(np.sum(posp != nxt))
    bonly = ''
    if which == 'B' and j == 1:
        inA1 = np.unpackbits(sets['A'][0])[:n].astype(bool)[ids]
        xs = (~inA1) & (vprod > 0)
        bonly = (f'; cells outside the paper choice: production value > 0 in {int(xs.sum())}, '
                 f'sum {float(np.sum(vprod[xs])):.6e}, independent lower values > 0 in '
                 f'{int(np.sum((~inA1) & (vlo > 0)))}, sum {float(np.sum(np.maximum(vlo[~inA1], 0))):.6e}')
    rel = Ep / np.maximum(Nh, 1e-300) - 1
    sel = Nh > 1e-12
    logged = prodlog[j - 1, 5]
    nbad = bad_rb + bad_tail + bad_E + bad_v
    tot_bad += nbad
    print(f'level {j:4d} t = {xi}: {len(ids)} cells; production b_j {float(bj)!r} (log {logged!r}, '
          f'{"equal" if float(bj) == logged else "DIFFERENT"}), positive {npos} (log {int(prodlog[j - 1, 4])}); '
          f'violations: rho-bar {bad_rb}, tail {bad_tail}, E {bad_E}, value {bad_v}; '
          f'positive sets differ in {diff_pos} cells; production E / independent E_hi - 1: '
          f'median {np.median(rel[sel]) if sel.any() else 0:.1e}, min {np.min(rel[sel]) if sel.any() else 0:.1e}, '
          f'max {np.max(rel[sel]) if sel.any() else 0:.1e}; max (v_prod - v_lo) '
          f'{np.max(vprod - vlo) if len(ids) else 0:.1e}{bonly} [{tp:.0f}s + {time.time() - t0 - tp:.0f}s]',
          flush=True)
print(f'AUDIT {tag}: levels {len(todo)}, total violations {tot_bad}')
