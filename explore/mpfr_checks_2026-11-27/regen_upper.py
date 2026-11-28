"""
Regenerates the class data and the spur tables of the run of Theorem 9.1(b) (job bhh-ub-s5a) with the production
code of upper/spur, the folder whose four program files the job archive 1f96e3b2... contains, and saves every double
that the two functions return.

The job did not save these tables.  The call is the one of upper/spur/run_ub.py for the options of the job:
    h = math.sqrt(5.0)
    cls = ub_classes.make_classes(h, 6, 8, 'eq', 'eq', sub=3, tail=12)
    sp  = ub_classes.make_spur(cls, 5, 2, 1, 2, '0.1', '0.01', 256)
and the weights wab = ub_engine.weights_up(cls) of the verified pass.

Usage:  nice -n 15 python3 -B regen_upper.py OUT.npz          (MPMATH_NOGMPY=1 selects mpmath's Python backend,
                                                              which the job container had: no gmpy2 installed)
"""
import hashlib
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
SPUR = os.path.join(ROOT, "upper", "spur")
SCRATCH = "<scratch>/" \
          "700f5ca6-8a01-4887-acc4-8631e5f4b246/scratchpad/option1/mpfr"
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(SCRATCH, "numba_cache"))
os.environ.setdefault("NUMBA_NUM_THREADS", "1")
sys.dont_write_bytecode = True
sys.path.insert(0, SPUR)

import numpy as np          # noqa: E402
import mpmath               # noqa: E402
import ub_classes           # noqa: E402
import ub_engine            # noqa: E402


def main():
    out = sys.argv[1]
    t0 = time.time()
    h = math.sqrt(5.0)
    cls = ub_classes.make_classes(h, 6, 8, 'eq', 'eq', sub=3, tail=12)
    t1 = time.time()
    sp = ub_classes.make_spur(cls, 5, 2, 1, 2, '0.1', '0.01', 256)
    t2 = time.time()
    wab = ub_engine.weights_up(cls)
    data = {'h': np.array([h]), 'wab': wab}
    for k, v in cls.items():
        if isinstance(v, np.ndarray):
            data['cls_' + k] = v
    for k in ('tab', 'tab_lo', 'soff', 'gam'):
        data['sp_' + k] = sp[k]
    data['sp_nb'] = np.array([sp['nb']])
    data['sp_nrow'] = np.array([sp['nrow']])
    data['cls_sub'] = np.array([cls['sub']])
    data['cls_tail'] = np.array([cls['tail']])
    np.savez(out, **data)
    files = {f: hashlib.sha256(open(os.path.join(SPUR, f), 'rb').read()).hexdigest()
             for f in ('ub_classes.py', 'ub_engine.py', 'ub_automaton.py', 'run_ub.py')}
    print("regen_upper: mpmath %s backend %s, numpy %s; make_classes %.1f s, make_spur %.1f s; spur rows %d, "
          "max width %.3g; saved %s (sha256 %s)" % (
              mpmath.__version__, mpmath.libmp.BACKEND, np.__version__, t1 - t0, t2 - t1, sp['nrow'],
              sp['max_width'], out, hashlib.sha256(open(out, 'rb').read()).hexdigest()))
    for f, d in files.items():
        print("  upper/spur/%s sha256 %s" % (f, d))


if __name__ == "__main__":
    main()
