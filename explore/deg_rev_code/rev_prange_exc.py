"""Reviewer's check: a division by zero in a routine called from a compiled parallel loop (the structure of M_lower)."""
import numpy as np
from numba import njit, prange

@njit(cache=False)
def callee(x):
    return 2.0 / x

@njit(parallel=True, cache=False)
def outer(den, n):
    part = np.zeros(n)
    for t in prange(n):
        acc = 0.0
        for i in range(3):
            v = callee(den[t])
            if v > 0.0:
                acc = acc + v
        part[t] = acc
    s = 0.0
    for t in range(n):
        s += part[t]
    return s, part

@njit(cache=False)
def serial(den, n):
    s = 0.0
    for t in range(n):
        s += callee(den[t])
    return s

for name, f in (('serial', serial), ('parallel', outer)):
    try:
        print(name, 'result', f(np.array([1.0, 0.0, 4.0, 2.0]), 4))
    except Exception as e:
        print(name, 'raised', type(e).__name__, e)
for den in ([0.0, 1.0, 4.0, 2.0, 1.0, 1.0, 1.0, 1.0], [1.0, 1.0, 1.0, 1.0, 0.0, 1.0, 4.0, 2.0]):
    print('parallel, zero at', den.index(0.0), 'result', outer(np.array(den), 8))
