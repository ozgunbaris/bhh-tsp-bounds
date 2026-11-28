"""
Locates the violations of verified_deg._pw_lo / _pw_hi found by check 1 (family 'pw').

The same 10^7 inputs as check1_enclosures.py (inputs.inputs('pw', ...), same seed) are evaluated with the production
routines; for m = 2 the exact value a^2/2 is compared with each end in exact arithmetic (mpfr at 2200 bits holds
a^2 exactly for every double a).  Prints the number of violations of each end, the largest input a with a
violation, the smallest input a > 0 above it without one, and the number of inputs in [dn(2^-51), 10^3] (the
range of the runs) with a violation.

Usage (in this folder):  nice -n 15 python3 -B pw_violations.py      Output: logs/pw_violations.log
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np          # noqa: E402
import gmpy2                # noqa: E402
from gmpy2 import mpfr      # noqa: E402
import prod_calls as P      # noqa: E402
import inputs as I          # noqa: E402

gmpy2.set_context(gmpy2.context(precision=2200))


def main():
    t0 = time.time()
    G = I.run_grids()
    a, m = I.inputs('pw', G, I.NN)
    out = P.run('pw', (a, m))
    sel = np.nonzero(m == 2)[0]
    nlo = nhi = 0
    amax_lo = amax_hi = 0.0
    viol_in_run = 0
    lo_run = float(np.nextafter(2.0 ** -51, -np.inf))
    for i in sel.tolist():
        A = float(a[i])
        v = mpfr(A) * mpfr(A) / 2                      # exact
        bad = False
        if mpfr(float(out[0, i])) > v:
            nlo += 1; bad = True
            amax_lo = max(amax_lo, A)
        if mpfr(float(out[1, i])) < v:
            nhi += 1; bad = True
            amax_hi = max(amax_hi, A)
        if bad and lo_run <= A <= 1e3:
            viol_in_run += 1
    amax = max(amax_lo, amax_hi)
    above = a[(m == 2) & (a > amax)]
    line = ("pw_violations: %d inputs, %d with m = 2; violations of _pw_lo %d (largest a %r), of _pw_hi %d (largest a %r); "
            "smallest a with m = 2 above the largest violating a: %r; 2^-510.5 = %r; violations with a in "
            "[dn(2^-51), 1e3]: %d; %.0f s" % (len(a), len(sel), nlo, amax_lo, nhi, amax_hi,
                                               float(above.min()) if len(above) else None, 2.0 ** -510.5,
                                               viol_in_run, time.time() - t0))
    print(line)
    with open(os.path.join(HERE, "logs", "pw_violations.log"), "a") as f:
        f.write(time.strftime("%H:%M:%S ") + line + "\n")


if __name__ == "__main__":
    main()
