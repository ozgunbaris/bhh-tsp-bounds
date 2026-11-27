"""
Regression of the independent program for W (wind_core.py, run_w.py) on the eight small grids of the production
script cert/regress_g4j.py (same constants, sizes and size grid r_first 0.12, r_last 2.0, ratio 1.03).

For every grid the script prints one line with the value (exact decimal rounded down and the double rounded down in
hexadecimal) and the counters, and checks:
  (1) the double equals MINE_MAC, the double of the run on the Mac (arm64) of 26 November 2026;
  (2) the counters coarse_cells, positive, fine_cells and union_cases equal PROD, the counters of the production
      routine cert/verified_g4j.V4_core on the same grid (called through its interface on the Mac; the production
      values are the doubles of the production job bhh-g4j-c08 and of cert/regress_g4j.py);
  (3) the relative excess (W_indep - W_prod) / W_prod is at most LIMIT in exact rational arithmetic.
It prints "REGRESSION EQUAL" when (1) holds on all grids, and "PRODUCTION REGRESSION PASS" when (2) and (3) hold;
the exit code is 1 when (2) or (3) fails.  A difference in (1) alone does not fail the run: it would show a
different order of operations or a different rounding on another machine and needs an explanation.

usage: python3 regress_w.py
"""
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import numba                                       # noqa: E402
import run_w as R                                  # noqa: E402

LIMIT = Fraction(2, 10 ** 7)
CASES = [(0.5, 0.0, 8, 1, 4, 0), (0.5, 0.0, 10, 2, 2, 0), (0.5, 0.0, 16, 1, 4, 0), (0.5, 0.0, 12, 3, 1, 0),
         (0.5, 0.0, 10, 1, 4, 1), (0.54, -0.08, 8, 1, 4, 1), (0.54, -0.08, 10, 2, 2, 1), (0.52, -0.03, 12, 1, 3, 1)]
# production: (value hex, [coarse_cells, positive, fine_cells, volume count, union cases x 6]) of V4_core of
# cert/verified_g4j.py through its interface on the Mac (logs/prod_regress8.jsonl); the eight doubles equal those
# printed by regress_g4j.py in the production job bhh-g4j-c08 on mlds-deepdish5.
PROD = [
    ('0x1.5633678e6e57dp-17', [933, 48, 924, 1215920, 0, 4, 4, 0, 123, 0]),
    ('0x1.26ea1112363a1p-13', [2169, 1020, 28279, 3084452, 0, 4, 32, 39, 581, 0]),
    ('0x1.e39588c2978c6p-14', [13237, 3186, 13093, 21041200, 0, 4, 81, 1, 2199, 0]),
    ('0x1.cd9f2c6698edbp-13', [4134, 2588, 250524, 1960864, 0, 4, 112, 96, 1286, 0]),
    ('0x1.2f6f7b7fefc4ap-15', [2169, 228, 2137, 3084452, 0, 4, 12, 0, 283, 0]),
    ('0x1.c79b2ff89f133p-18', [933, 728, 924, 1215920, 0, 4, 11, 42, 348, 0]),
    ('0x1.4e15cdd954209p-14', [2169, 2123, 28279, 3084452, 0, 4, 71, 109, 825, 0]),
    ('0x1.44fc09ed718cdp-14', [4134, 3415, 4058, 1960864, 0, 4, 122, 92, 1398, 0]),
]
# the doubles of this program on the Mac (arm64, Python 3.13.9, NumPy 2.3.5, Numba 0.62.1, 4 threads), 26 November 2026
MINE_MAC = ['0x1.5633678e6e657p-17', '0x1.26ea11126b4b8p-13', '0x1.e39588c29f6c0p-14', '0x1.cd9f2c66becacp-13',
            '0x1.2f6f7b7fefdedp-15', '0x1.c79b2ff89f6f5p-18', '0x1.4e15cdd9a5763p-14', '0x1.44fc09ed97afcp-14']


def main():
    numba.set_parallel_chunksize(1)
    edges = R.edges_geom(0.12, 2.0, 1.03)
    ok1 = MINE_MAC is not None
    ok2 = PROD is not None
    worst = None
    for t, (kappa, c, n, q, s, rmode) in enumerate(CASES):
        r = R.compute(kappa, c, n, q, s, edges if rmode == 1 else None)
        W = r["W"]
        mine = [r["coarse_cells"], r["positive"], r["fine_cells"], r["volume_count"]] + r["union_cases"]
        line = (f"kappa={kappa!r} c={c!r} n={n} q={q} s={s} rmode={rmode} intervals={r['intervals']} "
                f"value_decimal_down={R.dec_down(W, 25)} value_hex={r['W_double'].hex()} coarse_cells={mine[0]} "
                f"positive={mine[1]} fine_cells={mine[2]} volume_count={mine[3]} union_cases={mine[4:]}")
        if PROD is not None:
            ph, pinfo = PROD[t]
            V = Fraction(float.fromhex(ph))
            rel = (W - V) / V
            worst = rel if worst is None or rel > worst else worst
            same = mine == pinfo
            line += f" | production {float.fromhex(ph)!r} relative excess {float(rel):.3e} counters {'equal' if same else 'DIFFERENT ' + str(pinfo)}"
            if not same or rel > LIMIT:
                ok2 = False
        print(line, flush=True)
        if MINE_MAC is not None and r["W_double"].hex() != MINE_MAC[t]:
            ok1 = False
    print("REGRESSION EQUAL" if ok1 else ("REGRESSION DIFFERENT" if MINE_MAC is not None else "no Mac reference set"))
    if PROD is not None:
        print(("PRODUCTION REGRESSION PASS" if ok2 else "PRODUCTION REGRESSION FAIL")
              + f": counters equal and relative excess <= {float(LIMIT):.0e} on all grids; largest relative excess "
                f"{float(worst):.3e}")
    return 0 if ok2 else 1


if __name__ == "__main__":
    sys.exit(main())
