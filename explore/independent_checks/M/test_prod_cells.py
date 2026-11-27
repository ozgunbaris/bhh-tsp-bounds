"""
Compares single cells of the independent program (mind_core.single_cell) with production's test interface
cert/verified_deg.single_cell, called through its interface only (its body was not read).

Part A: the 24 "cell" lines of the production log snapshot (regress_deg.py on the cluster): the inputs of each line
        are passed to both programs; the line's printed value, radii and count limits are compared as well.
Part B: random cells of the production grid kappa = 0.54, c = -0.08, h = 2^-k (k = 3..7): random first square,
        random second square or mirror image, random level edge i * 0.005 (i = 1..60), random bin b of
        D_b = -c / (2 kappa b 0.005) with the shift tbar_b, both computed by mind_core.size_bins; both programs get
        the same doubles.
For every cell the script prints nothing unless the radii or count limits differ; at the end it prints the counts of
cells where the independent value is below, equal to or above the production value, the largest relative excess
(independent - production) / production, and the largest relative deficit.

Rules (review MW-fast finding 2; the cell forms of the rules R4 to R6 of accept_m.py):
  C1 production's interface returns the value of each logged cell line of part A;
  C2 events: a cell is usable in the independent program exactly when production reports status 2 in info[12]
     (production's docstring calls info[12] "status"; on 3,000 cells of h = 2^-4 the value 2 occurred exactly for
     the cells that both programs evaluate, 0 and 1 for the others);
  C3 for every usable cell the independent radii lie inside production's (r_j independent <= r_j production,
     rbar_j independent >= rbar_j production) and the count limits are equal;
  C4 the independent value is never below the production value;
  C5 the sum of the independent values of part B exceeds the sum of production's by at most the limit 3e-6 of
     accept_m.py (relative, exact arithmetic).  Single cells have no such limit: production's looser enclosure of
     the size integrals for c < 0 can make a small cell's value smaller by a large factor (largest relative excess
     8.0 in 20,024 cells), whereas the sums weight the cells as the ranges do.
The script prints one line per rule, then ALL PASS (exit code 0) or FAIL (exit code 1).

usage: python3 test_prod_cells.py <n_random> <seed> [log file]
"""
import os
import re
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.environ.get("BHH_CERT_DIR") or os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
sys.path.insert(0, HERE)
sys.path.insert(1, CERT)
import mind_core as C          # noqa: E402
import verified_deg as P       # noqa: E402  (production, interface only)

LOG = os.path.join(HERE, "production_log_bhh-deg-c08_snapshot_2026-11-26T1336Z.txt")


def prod_cell(kappa, a1, a2, k, z1, t, D0, D1):
    info = np.zeros(13)
    gmode = 0 if (D0 == 0.0 and D1 >= 1e299) else 1
    v = P.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], 2.0 ** -k, z1, t, gmode, D0, D1, info)
    return float(v), info


stats = {"below": 0, "equal": 0, "above": 0, "both0": 0, "max_ex": 0.0, "max_def": 0.0, "radii_diff": 0,
         "count_diff": 0, "n": 0, "max_abs_ex": 0.0, "logged_diff": 0, "usable_diff": 0, "sum_m": Fraction(0),
         "sum_p": Fraction(0)}
LIMIT = Fraction(3, 10 ** 6)


def compare(tag, kappa, a1, a2, k, z1, t, D0, D1, expect=None, verbose=False):
    vm, im = C.single_cell(kappa, a1, a2, k, z1, t, D0, D1)
    vp, ip = prod_cell(kappa, a1, a2, k, z1, t, D0, D1)
    stats["n"] += 1
    if expect is not None and vp != expect:
        stats["logged_diff"] += 1
        print(f"{tag}: production interface value {vp!r} differs from the logged value {expect!r}")
    usable_m = im[12] > 0
    if usable_m != (ip[12] == 2.0):
        stats["usable_diff"] += 1
        print(f"{tag}: usable in the independent program: {usable_m}, production status {ip[12]!r}")
    if tag.startswith("B"):
        stats["sum_m"] += Fraction(vm)
        stats["sum_p"] += Fraction(vp)
    kl_m = tuple(int(x) for x in im[6:9])
    ku_m = tuple(int(x) for x in im[9:12])
    kl_p = tuple(int(x) for x in ip[6:9])
    ku_p = tuple(int(x) for x in ip[9:12])
    if usable_m and (kl_m != kl_p or ku_m != ku_p):
        stats["count_diff"] += 1
        print(f"{tag}: count limits differ: indep kl={kl_m} ku={ku_m}, prod kl={kl_p} ku={ku_p}")
    if usable_m:
        rl_m, ru_m, rl_p, ru_p = im[0:3], im[3:6], ip[0:3], ip[3:6]
        bad = False
        for j in range(3):
            if rl_m[j] > rl_p[j] or ru_m[j] < ru_p[j]:
                bad = True
        if bad:
            stats["radii_diff"] += 1
            print(f"{tag}: radii of the independent program not inside production's: rl {tuple(rl_m)} vs "
                  f"{tuple(rl_p)}, ru {tuple(ru_m)} vs {tuple(ru_p)}")
    if vm == 0.0 and vp == 0.0:
        stats["both0"] += 1
    elif vm < vp:
        stats["below"] += 1
        d = (Fraction(vp) - Fraction(vm)) / Fraction(vp)
        stats["max_def"] = max(stats["max_def"], float(d))
        print(f"{tag}: independent value below production: {vm!r} < {vp!r} (relative {float(d):.3e}) "
              f"kl={kl_m} ku={ku_m}")
    elif vm == vp:
        stats["equal"] += 1
    else:
        stats["above"] += 1
        if vp > 0:
            d = (Fraction(vm) - Fraction(vp)) / Fraction(vp)
            stats["max_ex"] = max(stats["max_ex"], float(d))
        stats["max_abs_ex"] = max(stats["max_abs_ex"], vm - vp)
    if verbose:
        print(f"{tag}: indep {vm!r} prod {vp!r}")
    return vm, vp


def part_a():
    pat = re.compile(r"cell kappa=(\S+) h=2\^-(\d+) a1=\((\S+), (\S+)\) a2=\((\S+), (\S+)\) z1=(\S+) t=(\S+) "
                     r"D0=(\S+) D1=(\S+) value=(\S+) ")
    n = 0
    for line in open(LOG):
        m = pat.match(line)
        if not m:
            continue
        g = m.groups()
        kappa = float(g[0])
        k = int(g[1])
        a1 = (float(g[2]), float(g[3]))
        a2 = (float(g[4]), float(g[5]))
        z1, t, D0, D1, val = float(g[6]), float(g[7]), float(g[8]), float(g[9]), float(g[10])
        compare(f"A{n}", kappa, a1, a2, k, z1, t, D0, D1, expect=val, verbose=True)
        n += 1
    print(f"part A: {n} logged cells")


def part_b(nrand, seed):
    rng = np.random.default_rng(seed)
    kappa, c, tstep = 0.54, -0.08, 0.005
    BT, BD, NB, kind = C.size_bins(kappa, c, tstep)
    Ds = [np.inf] + [float(np.sqrt(BD[b, 1])) for b in range(1, NB + 1)]
    # D_b exactly: recompute from the same rational formula
    K = Fraction(kappa)
    Cc = Fraction(c)
    T = Fraction(tstep)
    Db = [None] + [C.floor_double(-Cc / (2 * K * b * T)) for b in range(1, NB + 1)]
    grids = {}
    for kk in range(3, 8):
        cx, cy, cn = C.disk_cells_list(kk)
        grids[kk] = (cx, cy)
    for it in range(nrand):
        kk = int(rng.integers(3, 8))
        cx, cy = grids[kk]
        i1 = int(rng.integers(len(cx)))
        i2 = int(rng.integers(len(cx)))
        mir = int(rng.integers(2))
        a1 = (float(cx[i1]), float(cy[i1]))
        a2 = (float(cx[i2]), -float(cy[i2]) if mir else float(cy[i2]))
        l = int(rng.integers(1, 61))
        z1 = l * 0.005
        b = int(rng.integers(1, 70))
        t = float(BT[b])
        D0 = Db[b]
        D1 = 1e300 if b == 1 else Db[b - 1]
        compare(f"B{it} k={kk} l={l} b={b}", kappa, a1, a2, kk, z1, t, D0, D1)


if __name__ == "__main__":
    nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261126
    t0 = time.time()
    part_a()
    part_b(nrand, seed)
    print(f"cells {stats['n']}: independent below production {stats['below']}, equal {stats['equal']}, above "
          f"{stats['above']}, both 0 {stats['both0']}; max relative excess {stats['max_ex']:.3e}, max absolute excess "
          f"{stats['max_abs_ex']:.3e}, max relative deficit {stats['max_def']:.3e}; radii not inside production's "
          f"{stats['radii_diff']}, count limits different {stats['count_diff']}; {time.time() - t0:.0f} s")
    sm, sp = stats["sum_m"], stats["sum_p"]
    ex = (sm - sp) / sp if sp > 0 else Fraction(0)
    rules = [("C1", stats["logged_diff"] == 0, f"{stats['logged_diff']} logged cells with another production value"),
             ("C2", stats["usable_diff"] == 0, f"{stats['usable_diff']} cells usable in one program only"),
             ("C3", stats["radii_diff"] == 0 and stats["count_diff"] == 0,
              f"radii not inside production's {stats['radii_diff']}, count limits different {stats['count_diff']}"),
             ("C4", stats["below"] == 0, f"independent value below production in {stats['below']} cells"),
             ("C5", sp > 0 and sm >= sp and ex <= LIMIT,
              f"part B sums: independent {float(sm):.17g}, production {float(sp):.17g}, relative excess "
              f"{float(ex):.3e} (limit {float(LIMIT):.0e})")]
    for (name, ok, text) in rules:
        print(f"{name} {'pass' if ok else 'FAIL'}: {text}")
    good = all(ok for (_, ok, _) in rules)
    print("ALL PASS" if good else "FAIL")
    sys.exit(0 if good else 1)
