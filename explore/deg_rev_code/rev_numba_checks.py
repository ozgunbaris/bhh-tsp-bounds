"""
Reviewer's checks of the compiled arithmetic (Numba on this machine):
 (1) no merged multiply-add: a*b + c with a result that differs between separate and merged operations,
     in a plain routine, in a routine with a parallel loop, and behind the helpers up/dn of cert_copy;
 (2) up and dn of cert_copy at 0, at denormals, at infinity and at NaN;
 (3) division by zero and the square root of a negative number inside a compiled parallel loop;
 (4) comparisons with NaN.
Usage: python3 rev_numba_checks.py <module dir>
"""
import sys, math
sys.path.insert(0, sys.argv[1])
import numpy as np
from numba import njit, prange
import verified_deg as V
up = V.up; dn = V.dn


@njit
def muladd(a, b, c):
    return a * b + c


@njit
def muladd_dn(a, b, c):
    return dn(dn(a * b) + c)


@njit(parallel=True)
def muladd_par(a, b, c, n):
    out = np.zeros(n)
    for t in prange(n):
        acc = 0.0
        for i in range(3):
            acc = acc + a[t] * b[t] + c[t]
        out[t] = a[t] * b[t] + c[t]
    return out


@njit
def updn(x):
    return up(x), dn(x)


@njit(parallel=True)
def div_par(den, n):
    out = np.zeros(n)
    for t in prange(n):
        out[t] = 1.0
        out[t] = 2.0 / den[t]
    return out


@njit(parallel=True)
def sqrt_par(x, n):
    out = np.zeros(n)
    for t in prange(n):
        v = math.sqrt(x[t])
        out[t] = 5.0 if v > 0.0 else 0.0
    return out


a = 1.0 + 2.0 ** -30; b = 1.0 + 2.0 ** -30; c = -(1.0 + 2.0 ** -29)
print('(1) a*b + c: plain %r, with dn steps %r, parallel %r; a merged operation would give %r, separate operations give 0.0'
      % (muladd(a, b, c), muladd_dn(a, b, c), muladd_par(np.full(4, a), np.full(4, b), np.full(4, c), 4).tolist(), 2.0 ** -60))
print('(2) up/dn at 0: %r; at 5e-324: %r; at -5e-324: %r; at 1.0: %r; at inf: %r; at the largest double: %r; at NaN: %r'
      % (updn(0.0), updn(5e-324), updn(-5e-324), updn(1.0), updn(np.inf), updn(1.7976931348623157e308), updn(np.nan)))
try:
    r = div_par(np.array([1.0, 0.0, 4.0, 0.0]), 4)
    print('(3) division by zero inside a parallel loop: no error raised, results %r' % r.tolist())
except Exception as e:
    print('(3) division by zero inside a parallel loop raised %s: %s' % (type(e).__name__, e))
print('    square root of negative numbers inside a parallel loop, followed by "v > 0": %r' % sqrt_par(np.array([4.0, -1.0, -0.0, np.nan]), 4).tolist())
print('(4) NaN comparisons in compiled code are false: checked through acos_lo(NaN) = %r, acos_hi(NaN) = %r, atan_lo(NaN) = %r, atan_hi(NaN) = %r'
      % (V.acos_lo(np.nan), V.acos_hi(np.nan), V.atan_lo(np.nan), V.atan_hi(np.nan)))
# M_lower with unusual but admitted arguments
st = np.zeros(3)
ze = np.array([0.0, 0.02, 0.04])
for (kap, c, k, ts) in ((0.5, 0.0, 2, 0.0), (1e-9, 0.0, 2, 0.0), (0.999999, 0.0, 2, 0.0), (0.54, -1e-300, 2, 0.04), (0.54, -1e3, 2, 0.04), (0.54, -0.08, 2, 1e300),
                        (0.54, -0.08, 2, 1.1e-6), (0.54, -0.08, 1, 5.0), (0.54, -5e-324, 2, 0.04)):
    try:
        v = V.M_lower(kap, c, k, ze, ts, 0, -1, st)
        print('    M_lower(kappa=%r, c=%r, k=%d, tstep=%r) = %r, events %d' % (kap, c, k, ts, v, int(st[0])))
    except Exception as e:
        print('    M_lower(kappa=%r, c=%r, k=%d, tstep=%r) raised %s: %s' % (kap, c, k, ts, type(e).__name__, e))
