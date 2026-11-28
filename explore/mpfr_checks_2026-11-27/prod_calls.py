"""
Calls of the production routines of cert/ on arrays of inputs.

The loops run in parallel over the inputs (Numba prange, NUMBA_NUM_THREADS = 3); every iteration calls the
routines for one input only, so the threads do not change any result.

The modules are imported from the project folder cert/ itself (not from copies).  Numba compiles them from these
source files; NUMBA_CACHE_DIR points to the scratch folder, and sys.dont_write_bytecode is set, so nothing is
written into cert/.  Each wrapper below is a loop that calls one production routine per input and stores its
results; it performs no arithmetic on them.  direct_sample() repeats a sample of the calls through the Numba
dispatchers from Python, which shows that the loops return the same doubles as direct calls.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
CERT = os.path.join(ROOT, "cert")
SCRATCH = "<scratch>/" \
          "700f5ca6-8a01-4887-acc4-8631e5f4b246/scratchpad/option1/mpfr"
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(SCRATCH, "numba_cache"))
os.environ.setdefault("NUMBA_NUM_THREADS", "3")
sys.dont_write_bytecode = True
if CERT not in sys.path:
    sys.path.insert(0, CERT)

import math                              # noqa: E402
import numpy as np                       # noqa: E402
from numba import njit, prange           # noqa: E402

import verified as V                     # noqa: E402
import verified_ext as VE                # noqa: E402
import verified_ext_u3 as VU3            # noqa: E402
import verified_deg as VD                # noqa: E402
import verified_g4j as VG                # noqa: E402

MODULE_FILES = [os.path.join(CERT, f) for f in ("verified.py", "verified_ext.py", "verified_ext_u3.py",
                                                "verified_deg.py", "verified_g4j.py", "verified_union.py")]


@njit(parallel=True)
def w_expneg(x, out):
    for i in prange(x.shape[0]):
        a, b = V.expneg(x[i])
        out[0, i] = a
        out[1, i] = b


@njit(parallel=True)
def w_atan_small(x, out):
    for i in prange(x.shape[0]):
        out[0, i] = V.atan_small_lo(x[i])
        out[1, i] = V.atan_small_hi(x[i])


@njit(parallel=True)
def w_atan_v(x, out):
    for i in prange(x.shape[0]):
        out[0, i] = V.atan_lo(x[i])
        out[1, i] = V.atan_hi(x[i])


@njit(parallel=True)
def w_atan_d(x, out):
    for i in prange(x.shape[0]):
        out[0, i] = VD.atan_lo(x[i])
        out[1, i] = VD.atan_hi(x[i])


@njit(parallel=True)
def w_acos_v(x, out):
    for i in prange(x.shape[0]):
        out[0, i] = V.acos_lo(x[i])
        out[1, i] = V.acos_hi(x[i])


@njit(parallel=True)
def w_acos_d(x, out):
    for i in prange(x.shape[0]):
        out[0, i] = VD.acos_lo(x[i])
        out[1, i] = VD.acos_hi(x[i])


@njit(parallel=True)
def w_erf(x, out):
    for i in prange(x.shape[0]):
        a, b = V.erf_series(x[i])
        out[0, i] = a
        out[1, i] = b
        out[2, i] = V.erfc_lo(x[i])
        out[3, i] = V.erfc_hi(x[i])


@njit(parallel=True)
def w_erfc(x, out):
    for i in prange(x.shape[0]):
        out[0, i] = V.erfc_lo(x[i])
        out[1, i] = V.erfc_hi(x[i])


@njit(parallel=True)
def w_gamma_z(z, out):
    for i in prange(z.shape[0]):
        lo7 = np.zeros(7)
        hi7 = np.zeros(7)
        zz = z[i]
        out[0, i] = V.gamma52_lo(zz)
        out[1, i] = V.gamma52_hi(zz)
        out[2, i] = VE.gamma72_lo(zz)
        out[3, i] = VE.gamma72_hi(zz)
        out[4, i] = VU3.gamma92_lo(zz)
        out[5, i] = VU3.gamma92_hi(zz)
        out[6, i] = VU3.gamma112_lo(zz)
        out[7, i] = VU3.gamma112_hi(zz)
        VD.gamma_seq_both(zz, lo7, hi7)
        for M in range(7):
            out[8 + M, i] = lo7[M]
            out[15 + M, i] = hi7[M]


@njit(parallel=True)
def w_pow(u, out):
    for i in prange(u.shape[0]):
        uu = u[i]
        out[0, i] = V.pow_m52_lo(uu)
        out[1, i] = V.pow_m52_hi(uu)
        out[2, i] = VE.pow_m72_lo(uu)
        out[3, i] = VE.pow_m72_hi(uu)
        out[4, i] = VU3.pow_m92_lo(uu)
        out[5, i] = VU3.pow_m92_hi(uu)
        out[6, i] = VU3.pow_m112_lo(uu)
        out[7, i] = VU3.pow_m112_hi(uu)


@njit(parallel=True)
def w_HI(u, r, out):
    for i in prange(u.shape[0]):
        out[0, i] = V.H_lo(u[i], r[i])
        out[1, i] = VE.H_hi0(u[i], r[i])
        out[2, i] = VE.I7_lo(u[i], r[i])
        out[3, i] = VE.I7_hi(u[i], r[i])
        out[4, i] = VU3.I9_lo(u[i], r[i])
        out[5, i] = VU3.I9_hi(u[i], r[i])
        out[6, i] = VU3.I11_lo(u[i], r[i])


@njit(parallel=True)
def w_Q(m, x, out):
    for i in prange(x.shape[0]):
        out[0, i] = V.Q_hi(m[i], x[i])


@njit(parallel=True)
def w_tail3(a, out):
    for i in prange(a.shape[0]):
        out[0, i] = V.tail_upper(3, a[i])


@njit(parallel=True)
def w_edge(A, r, out):
    for i in prange(A.shape[0]):
        g0, g1, p = VG.edge_bounds(A[i], r[i])
        out[0, i] = g0
        out[1, i] = g1
        out[2, i] = p


@njit(parallel=True)
def w_pw(a, m, out):
    for i in prange(a.shape[0]):
        out[0, i] = VD._pw_lo(a[i], m[i])
        out[1, i] = VD._pw_hi(a[i], m[i])


@njit(parallel=True)
def w_sqrt(x, out):
    """dn(sqrt(x)) and up(sqrt(x)) with the rounding steps of verified.py, as the routines write them"""
    for i in prange(x.shape[0]):
        out[0, i] = V.dn(math.sqrt(x[i]))
        out[1, i] = V.up(math.sqrt(x[i]))


def direct_sample(kind, args, idx):
    """the same calls through the dispatchers, from Python, for the inputs with the indices idx"""
    res = []
    for i in idx:
        a = [x[i] for x in args]
        if kind == 'expneg':
            res.append(V.expneg(a[0]))
        elif kind == 'atan_small':
            res.append((V.atan_small_lo(a[0]), V.atan_small_hi(a[0])))
        elif kind == 'atan_v':
            res.append((V.atan_lo(a[0]), V.atan_hi(a[0])))
        elif kind == 'atan_d':
            res.append((VD.atan_lo(a[0]), VD.atan_hi(a[0])))
        elif kind == 'acos_v':
            res.append((V.acos_lo(a[0]), V.acos_hi(a[0])))
        elif kind == 'acos_d':
            res.append((VD.acos_lo(a[0]), VD.acos_hi(a[0])))
        elif kind == 'erf':
            res.append(tuple(V.erf_series(a[0])) + (V.erfc_lo(a[0]), V.erfc_hi(a[0])))
        elif kind == 'erfc_large':
            res.append((V.erfc_lo(a[0]), V.erfc_hi(a[0])))
        elif kind == 'gamma_z':
            lo7 = np.zeros(7); hi7 = np.zeros(7)
            VD.gamma_seq_both(a[0], lo7, hi7)
            res.append((V.gamma52_lo(a[0]), V.gamma52_hi(a[0]), VE.gamma72_lo(a[0]), VE.gamma72_hi(a[0]),
                        VU3.gamma92_lo(a[0]), VU3.gamma92_hi(a[0]), VU3.gamma112_lo(a[0]), VU3.gamma112_hi(a[0]))
                       + tuple(lo7) + tuple(hi7))
        elif kind == 'pow':
            u = a[0]
            res.append((V.pow_m52_lo(u), V.pow_m52_hi(u), VE.pow_m72_lo(u), VE.pow_m72_hi(u),
                        VU3.pow_m92_lo(u), VU3.pow_m92_hi(u), VU3.pow_m112_lo(u), VU3.pow_m112_hi(u)))
        elif kind == 'HI':
            u, r = a
            res.append((V.H_lo(u, r), VE.H_hi0(u, r), VE.I7_lo(u, r), VE.I7_hi(u, r), VU3.I9_lo(u, r),
                        VU3.I9_hi(u, r), VU3.I11_lo(u, r)))
        elif kind == 'Q':
            res.append((V.Q_hi(int(a[0]), a[1]),))
        elif kind == 'tail3':
            res.append((V.tail_upper(3, a[0]),))
        elif kind == 'edge':
            res.append(tuple(VG.edge_bounds(a[0], a[1])))
        elif kind == 'pw':
            res.append((VD._pw_lo(a[0], int(a[1])), VD._pw_hi(a[0], int(a[1]))))
        elif kind == 'sqrt':
            res.append((float(np.nextafter(math.sqrt(a[0]), -np.inf)), float(np.nextafter(math.sqrt(a[0]), np.inf))))
    return res


WRAPPERS = {'expneg': (w_expneg, 2), 'atan_small': (w_atan_small, 2), 'atan_v': (w_atan_v, 2),
            'atan_d': (w_atan_d, 2), 'acos_v': (w_acos_v, 2), 'acos_d': (w_acos_d, 2), 'erf': (w_erf, 4),
            'erfc_large': (w_erfc, 2), 'gamma_z': (w_gamma_z, 22), 'pow': (w_pow, 8), 'HI': (w_HI, 7),
            'Q': (w_Q, 1), 'tail3': (w_tail3, 1), 'edge': (w_edge, 3), 'pw': (w_pw, 2), 'sqrt': (w_sqrt, 2)}


def run(kind, args):
    f, nout = WRAPPERS[kind]
    n = args[0].shape[0]
    out = np.empty((nout, n))
    f(*args, out)
    return out
