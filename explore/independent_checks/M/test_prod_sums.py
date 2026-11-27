"""
Whole sums of the independent program against production's M_lower, called through its interface
(cert/verified_deg.M_lower(kappa, c, k, zeta_edges, tstep, ia0, ia1, stats)) on small grids and small ranges of
first squares.  The production routine runs with numba.set_parallel_chunksize(1), as in cert/run_deg.py.

For each case the script prints one line with both values (hex and decimal), the relative difference
(independent - production)/production in exact rational arithmetic, both event counts and both positive counts,
and the wall times.  Each case is a string kappa:c:k:zstep:zmax:tstep:ia0:ia1 (ia1 = -1: whole list).

Rules per case (review MW-fast finding 2; the rules R4 to R6 of accept_m.py for a range):
  S1 equal event counts; S2 the exact independent value S >= the production double P; S3 (S - P)/P <= 3e-6 when
  P > 0, and S = 0 when P <= 0 (production returns -1e-323 for a range without positive cells); S4 no failures in
  the independent program and production's completed count equal to the number of first squares of the range.
Each case line ends with "-> ok" or "-> FAIL (rules)"; the script prints ALL PASS (exit code 0) or FAIL (exit
code 1).

usage: python3 test_prod_sums.py <case> [<case> ...]
"""
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.environ.get("BHH_CERT_DIR") or os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
sys.path.insert(0, HERE)
sys.path.insert(1, CERT)
import numba                     # noqa: E402
import mind_core as C            # noqa: E402
import verified_deg as P         # noqa: E402  (production, interface only)

LIMIT = Fraction(3, 10 ** 6)


def run_case(spec):
    kappa, c, k, zs, zm, ts, ia0, ia1 = spec.split(":")
    kappa, c, zs, zm, ts = float(kappa), float(c), float(zs), float(zm), float(ts)
    k, ia0, ia1 = int(k), int(ia0), int(ia1)
    G = C.Grid(kappa, c, k, zs, zm, ts)
    a1 = G.n if ia1 < 0 else ia1
    t0 = time.time()
    items, OUT, OCNT = G.run(ia0, a1)
    tm = time.time() - t0
    S = G.scale(G.total(OUT))
    ev = int(OCNT[:, 0].sum())
    po = int(OCNT[:, 1].sum())
    fa = int(OCNT[:, 2].sum())
    numba.set_parallel_chunksize(1)
    st = np.zeros(4)
    t0 = time.time()
    vp = float(P.M_lower(kappa, c, k, G.ETA, ts if c < 0 else 0.0, ia0, ia1, st))
    tp = time.time() - t0
    numba.set_parallel_chunksize(0)
    rel = (S - Fraction(vp)) / Fraction(vp) if vp > 0 else Fraction(0)
    nfirst = a1 - ia0
    bad = []
    if ev != int(st[0]):
        bad.append("S1")
    if not S >= Fraction(vp):
        bad.append("S2")
    if (vp > 0 and rel > LIMIT) or (vp <= 0 and S != 0):
        bad.append("S3")
    if fa != 0 or int(st[3]) != nfirst:
        bad.append("S4")
    print(f"CASE {spec}: indep {C.floor_double(S).hex()} = {float(S)!r} (exact >= this double), prod {vp.hex()} = "
          f"{vp!r}; (indep - prod)/prod = {float(rel):.6e}; events {ev} / {int(st[0])}, positive {po} / {int(st[1])}, "
          f"failures {fa}, completed {int(st[3])} of {nfirst}; time {tm:.1f} s / {tp:.1f} s -> "
          f"{'ok' if not bad else 'FAIL (' + ', '.join(bad) + ')'}", flush=True)
    return not bad


if __name__ == "__main__":
    nbad = sum(0 if run_case(spec) else 1 for spec in sys.argv[1:])
    print("ALL PASS" if nbad == 0 else f"FAIL ({nbad} cases)")
    sys.exit(0 if nbad == 0 else 1)
