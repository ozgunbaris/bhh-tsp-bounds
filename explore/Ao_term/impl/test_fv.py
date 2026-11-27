"""Verified against floating point at full levels: every candidate cell of the partition (widths 1/16) at
t = 1/128 and t = 1/16 with h = ks = 2^-7.  The verified upper sums must lie above the round-to-nearest values
up to their accumulated rounding (relative 1e-9), the verified P(C) enclosures must contain the float values, and
the level values must agree to 1e-10.

usage: python3 test_fv.py
"""
import os
import sys
import time
from fractions import Fraction as Fr
import numpy as np
import numba

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aogrid import vtable  # noqa: E402
from aoverified import cell_probs_v, level_E_v, level_value_v  # noqa: E402
from aofloat import cell_probs_f, level_E_f  # noqa: E402
from run_ao import partition, dcut_and_tail  # noqa: E402

numba.set_parallel_chunksize(1)
A, B, S, mask = partition(256, 256, 256)
Pf = cell_probs_f(A, B, S, mask)
Plo, Phi = cell_probs_v(A, B, S, mask)
bad = int(((Pf < Plo) | (Pf > Phi))[mask].sum())
print(f'P(C): {int(mask.sum())} cells, float outside the verified enclosure: {bad}, max width '
      f'{(Phi - Plo)[mask].max():.2e}', flush=True)
nf = bad
for t in (Fr(1, 128), Fr(1, 16)):
    h = 32
    dc, T = dcut_and_tail(t, S, h)
    Fv = vtable(t, h, int(dc.max() // h) + 2)
    cand = mask & (Pf > 1e-12)
    t0 = time.time(); Ef = level_E_f(Fv, h, h, A, B, S, cand, dc); t1 = time.time()
    Ev = level_E_v(Fv, h, h, A, B, S, cand, dc); t2 = time.time()
    m = cand & (Ef > 1e-14)
    rel = (Ev[m] - Ef[m]) / Ef[m]
    below = int((rel < -1e-9).sum())
    nf += below
    vf = Pf - (Ef + T[None, None, :]) / 2
    bf = vf[cand & (vf > 0)].sum()
    bv, npos, pos = level_value_v(Plo, Ev, T, cand)
    nf += abs(bv - bf) > 1e-10
    print(f't = {t}: {int(cand.sum())} cells; (verified - float)/float in [{rel.min():.2e}, {rel.max():.2e}], cells '
          f'below -1e-9: {below}; level value float {bf:.12f}, verified {bv:.12f}, difference {bf - bv:.2e}; '
          f'positive cells float {int((cand & (vf > 0)).sum())}, verified {npos}; time float {t1 - t0:.0f}s, '
          f'verified {t2 - t1:.0f}s', flush=True)
print(f'RESULT: {nf} failures')
