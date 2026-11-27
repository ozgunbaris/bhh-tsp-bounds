"""
Regression values of the independent M program, for a bit-level comparison between machines and thread counts.

The script prints
  GRID lines   six sums: the production regression cases (0.5, 0, h = 2^-2 and 2^-3) and (0.54, -0.08, h = 2^-2
               and 2^-3, steps 0.02/0.02), and two small ranges on the production steps 0.005/0.005
               (h = 2^-4, first squares 420..427; h = 2^-5, first squares 1640..1649);
  CELL lines   the 24 single cells of the "cell" lines of production's regress_deg.py (inputs copied from the
               production log), with value, radii and count limits;
  UNION lines  12 unions of B(o,1) with three disks from a fixed generator (all 7 masks);
  GAMMA lines  Gamma(7/2 + n, x) enclosures at 7 points;
then "digest <sha256>" of all value lines.  The item sums do not depend on the thread count.  With the argument
expect=<digest> it prints "REGRESSION EQUAL" or "REGRESSION DIFFERS" and exits with code 1 when they differ.

usage: python3 regress_mind.py [expect=<digest>]
"""
import hashlib
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np   # noqa: E402
import numba         # noqa: E402
import mind_core as C  # noqa: E402

CELLS = [
    (0.5, 4, (-0.15625, 0.84375), (-0.53125, -0.09375), 0.17, 0.0, 0.0, 1e+300),
    (0.54, 5, (-0.171875, 0.234375), (-0.765625, -0.484375), 0.09, 0.1200000000000001, 1.2345679012345672, 1.4814814814814807),
    (0.5, 6, (-0.6171875, 0.1953125), (-0.5859375, -0.7734375), 0.05, 0.0, 0.0, 1e+300),
    (0.54, 7, (-0.29296875, 0.40234375), (-0.37890625, -0.73046875), 0.08, 0.26000000000000023, 0.5698005698005695, 0.6172839506172836),
    (0.5, 4, (0.03125, 0.90625), (0.09375, -0.78125), 0.12, 0.0, 0.0, 1e+300),
    (0.54, 5, (-0.640625, -0.265625), (-0.109375, -0.828125), 0.04, 0.20000000000000015, 0.7407407407407404, 0.8230452674897115),
    (0.5, 6, (-0.6171875, -0.2421875), (0.1796875, -0.8984375), 0.12, 0.0, 0.0, 1e+300),
    (0.54, 7, (-0.30859375, 0.91796875), (-0.93359375, -0.69140625), 0.04, 0.26000000000000023, 0.5698005698005695, 0.6172839506172836),
    (0.5, 4, (-0.28125, 0.84375), (-0.28125, -0.71875), 0.13, 0.0, 0.0, 1e+300),
    (0.54, 5, (0.265625, 0.640625), (-0.171875, -0.953125), 0.04, 0.1200000000000001, 1.2345679012345672, 1.4814814814814807),
    (0.5, 6, (-0.9765625, -0.7578125), (-0.3828125, 0.9140625), 0.15, 0.0, 0.0, 1e+300),
    (0.54, 7, (-0.26953125, 0.72265625), (-0.98046875, -0.44140625), 0.17, 0.28000000000000025, 0.5291005291005288, 0.5698005698005695),
    (0.5, 4, (0.09375, -0.96875), (-0.03125, 0.71875), 0.03, 0.0, 0.0, 1e+300),
    (0.54, 5, (-0.578125, 0.484375), (-0.390625, -0.296875), 0.17, 0.14000000000000012, 1.0582010582010577, 1.2345679012345672),
    (0.5, 6, (0.2734375, -0.8515625), (-0.8359375, -0.2265625), 0.02, 0.0, 0.0, 1e+300),
    (0.54, 7, (-0.03515625, -0.27734375), (-0.34765625, 0.10546875), 0.1, 0.10000000000000007, 1.4814814814814807, 1.851851851851851),
    (0.5, 4, (-0.46875, 0.65625), (-0.59375, -0.65625), 0.03, 0.0, 0.0, 1e+300),
    (0.54, 5, (0.390625, 0.578125), (-0.296875, -0.921875), 0.01, 0.10000000000000007, 1.4814814814814807, 1.851851851851851),
    (0.5, 6, (-0.1328125, -0.5546875), (-0.3046875, 0.9921875), 0.03, 0.0, 0.0, 1e+300),
    (0.54, 7, (0.02734375, 0.53515625), (-0.34765625, 0.19921875), 0.04, 0.20000000000000015, 0.7407407407407404, 0.8230452674897115),
    (0.5, 4, (-0.09375, 0.46875), (0.28125, -0.71875), 0.02, 0.0, 0.0, 1e+300),
    (0.54, 5, (0.109375, -0.328125), (-0.921875, 0.296875), 0.03, 0.14000000000000012, 1.0582010582010577, 1.2345679012345672),
    (0.5, 6, (0.1640625, 0.9765625), (-0.9921875, -0.1484375), 0.04, 0.0, 0.0, 1e+300),
    (0.54, 7, (-0.62109375, 0.51953125), (-0.48828125, -0.57421875), 0.08, 0.14000000000000012, 1.0582010582010577, 1.2345679012345672),
]
GRIDS = [(0.5, 0.0, 2, 0.02, 0.3, 0.0, 0, -1), (0.5, 0.0, 3, 0.01, 0.3, 0.0, 0, -1),
         (0.54, -0.08, 2, 0.02, 0.3, 0.02, 0, -1), (0.54, -0.08, 3, 0.02, 0.3, 0.02, 0, -1),
         (0.54, -0.08, 4, 0.005, 0.3, 0.005, 420, 428), (0.54, -0.08, 5, 0.005, 0.3, 0.005, 1640, 1650)]


def main(argv):
    expect = None
    for a in argv:
        if a.startswith("expect="):
            expect = a[7:]
        else:
            print("regress_mind.py: unknown argument " + a, file=sys.stderr)
            return 2
    numba.set_parallel_chunksize(1)
    t0 = time.time()
    out = []

    def emit(s):
        out.append(s)
        print(s, flush=True)
    for (kappa, c, k, zs, zm, ts, ia0, ia1) in GRIDS:
        G = C.Grid(kappa, c, k, zs, zm, ts)
        a1 = G.n if ia1 < 0 else ia1
        items, OUT, OCNT = G.run(ia0, a1)
        V = G.scale(G.total(OUT))
        emit(f"GRID kappa={kappa!r} c={c!r} h=2^-{k} step={zs!r} tstep={ts!r} first_squares={ia0}..{a1 - 1} "
             f"value_exact_down={C.decimal_down(V, 25)} value_double_down={C.floor_double(V).hex()} "
             f"events={int(OCNT[:, 0].sum())} positive={int(OCNT[:, 1].sum())} failures={int(OCNT[:, 2].sum())}")
    for (kappa, k, a1, a2, z1, t, D0, D1) in CELLS:
        v, info = C.single_cell(kappa, a1, a2, k, z1, t, D0, D1)
        emit(f"CELL kappa={kappa!r} h=2^-{k} a1={a1} a2={a2} z1={z1!r} t={t!r} value={float(v).hex()} "
             f"rl={tuple(float(x).hex() for x in info[0:3])} ru={tuple(float(x).hex() for x in info[3:6])} "
             f"kl={tuple(int(x) for x in info[6:9])} ku={tuple(int(x) for x in info[9:12])}")
    rng = np.random.default_rng(20261126)
    for it in range(12):
        cx = np.zeros(4)
        cy = np.zeros(4)
        r = np.zeros(4)
        for j in range(1, 4):
            cx[j] = float(rng.integers(-2 ** 12, 2 ** 12)) / 2 ** 11
            cy[j] = float(rng.integers(-2 ** 12, 2 ** 12)) / 2 ** 11
            r[j] = float(rng.uniform(0.05, 2.0))
        vals = []
        for mask in range(1, 8):
            lo, hi = C.union_test(cx, cy, r, mask)
            vals.append(f"{float(lo).hex()}/{float(hi).hex()}")
        emit(f"UNION {it} " + " ".join(vals))
    g = np.zeros(16)
    for x in (0.5, 3.0, 7.9, 8.1, 20.0, 100.0, 690.0):
        C.gamma_test(x, 7, g)
        emit(f"GAMMA x={x!r} " + " ".join(float(v).hex() for v in g))
    digest = hashlib.sha256("\n".join(out).encode()).hexdigest()
    print(f"digest {digest}")
    print(f"threads {numba.get_num_threads()}, {time.time() - t0:.0f} s")
    if expect is not None:
        same = digest == expect
        print("REGRESSION EQUAL" if same else f"REGRESSION DIFFERS from the expected digest {expect}")
        return 0 if same else 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
