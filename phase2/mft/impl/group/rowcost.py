"""
Order of the rows for the parallel loop of V4_core (task C2).  The value of a row does not depend on the order in
which the rows are evaluated, so this module only affects the wall time: run_g4c.py passes the rows in decreasing
order of an estimated cost, so that the dynamic schedule of numba (chunk size 1) starts the largest rows first.
The cost estimate of row i is the number of coarse cells (i, j, k, l) that V4_core evaluates (orbit representative,
some pair of points within distance 1, a nonempty lens part of both squares), computed with the routines of
verified_g4c.py; it ignores the cell values.
"""
import math
import g4c_env  # noqa: F401
import numpy as np
from numba import njit
from verified_g4c import orbit_size, lens_flags_cell


@njit(cache=True)
def row_counts(n, q, s):
    m = int(math.ceil(0.8660254037844387 * n)) + 1
    nh = (n + 1) // 2
    nf = n * q; mf = m * q
    CC = np.zeros((n, 2 * m), np.int64)
    fl = np.zeros((s, s), np.uint8)
    for i in range(nf):
        for j in range(-mf, mf):
            CC[i // q, (j + mf) // q] += lens_flags_cell(nf, s, i, j, fl)
    cnt = np.zeros(nh, np.int64)
    kw = np.zeros(8, np.int64)
    for i in range(nh):
        for j in range(-m, m):
            if CC[i, j + m] == 0:
                continue
            for k in range(i, n - i):
                for l in range(-m, m):
                    if CC[k, l + m] == 0:
                        continue
                    if orbit_size(n, m, i, j, k, l, kw) == 0:
                        continue
                    di = abs(i - k); dj = abs(j - l)
                    ei = di - 1 if di > 0 else 0
                    ej = dj - 1 if dj > 0 else 0
                    if ei * ei + ej * ej >= n * n:
                        continue
                    cnt[i] += 1
    return cnt


def order_rows(rows, n, q, s):
    """rows sorted by decreasing estimated cost (ties: increasing index)"""
    cnt = row_counts(n, q, s)
    return sorted(rows, key=lambda i: (-int(cnt[i]), i)), cnt
