"""Exact grid quantities for the cell bounds of (1/2) E°[A_o] (method (b) of explore/Ao_term/design).

All lengths are integers in units of U = 2^-12, so every radius, cell end and d-cell end is an exact double and
every comparison between them is exact.  Levels t are exact dyadic rationals.  vtable gives
    F[il] = floor(2^30 (l - c - t)/kappa),   l = il*h,
computed in Fractions from the exact binary64 values of kappa and c.  aoverified.level_E_v puts the partner at
d* = l + eps (eps = 2^-20) and uses the threshold
    v(l, s') = (l - c - t)/kappa - eps - s'      (s' = upper end of the D_o bin)
as the integer F[il] - 2^10 - 2^18 s'_u in units of 2^-30 (s'_u = s' in units of 2^-12).  Because 2^30 eps and
2^30 s' are integers, this integer equals floor(2^30 v) exactly, so v is rounded down to a multiple of 2^-30,
which is again an exact double.  Rounding v down is safe: P(C, D_x > v) decreases in v.
"""
from fractions import Fraction as Fr
import math
import numpy as np

KAPPA_D = 0.54                     # binary64 values used by the paper and by the user's note
C_D = -0.08
KAPPA = Fr(KAPPA_D)                # exact rationals of these doubles
C = Fr(C_D)
UBITS = 12                         # lengths in units of 2^-12
VBITS = 30                         # thresholds v in units of 2^-30
U = Fr(1, 2 ** UBITS)
INF_U = 10 ** 9                    # stands for an infinite radius (corner probability 0)


def to_u(x):
    """exact conversion of a dyadic length to units of 2^-12 (assert exactness)"""
    q = Fr(x) * 2 ** UBITS
    assert q.denominator == 1, x
    return int(q)


def vtable(t, h_u, nl):
    """F[il] = floor(2^30 (l - c - t)/kappa) for l = il*h_u units, il = 0..nl-1 (Python ints, exact)."""
    t = Fr(t)
    out = np.empty(nl, np.int64)
    for il in range(nl):
        l = Fr(il * h_u, 2 ** UBITS)
        q = (l - C - t) / KAPPA * 2 ** VBITS
        out[il] = math.floor(q)
    return out


def uniform_bounds(lo, hi, w):
    """boundaries lo, lo+w, ..., hi (units); asserts divisibility"""
    assert (hi - lo) % w == 0
    return np.arange(lo, hi + 1, w, dtype=np.int64)
