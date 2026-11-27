"""
Independent lower bound for Mbar = E^o[M(o)] on the grid of cert/run_deg.py (second program for bhh-deg-c08).

  python3 run_mind.py <kappa> <c> <k> <zeta_step> <zeta_max> <tstep> [<ia0> <ia1>] [--parts N] [--label L]
                      [--log FILE] [--item-len N]

The arguments mean what they mean for cert/run_deg.py: squares of side h = 2^-k (the list of
mind_core.disk_cells_list(k), rows with y outer and x inner, equal to production's disk_cells(k)), level edges
i * zeta_step (the double product) for i = 0..i1 with i1 the integer nearest to zeta_max/zeta_step (within 1e-9)
or the next integer above, size bins with the edges -c / (2 kappa b tstep) for c < 0 (tstep unused for c = 0), and
the first squares ia0 <= ia < ia1 (default: all).  The value of a range is

    (pi kappa / 2) sum_{ia0 <= ia < ia1} sum_{ib >= ia, s} factor w(A_ia) w(A_ib^s) sum_l (eta_l - eta_{l-1}) sum_b Psi,

a lower bound of the part of Mbar that the ranges of run_deg.py add; sums over disjoint ranges that cover the list
are lower bounds of Mbar (sum_mind.py adds them exactly).

Output lines:
  GRID ...      the grid parameters, the number of squares, levels, bins, work items and threads;
  PROGRESS ...  after each of the N parts (default 20) of the work items: done items, events, elapsed seconds;
  RESULT ...    "RESULT label=L kappa=K c=C h=2^-k zeta_cells=Z (step S, last edge E) tstep=T
                first_squares=ia0..ia1-1 of n value_exact_down=D value_double_down=H (=X) events=E positive=P
                failures=F pairs=Q seconds=W cpu_seconds=U threads=N code=mind_core.py:<sha256>,...":
                D is the exact rational value rounded down to 25 significant decimals, H the largest double <= the
                exact value (hex), X its decimal repr; failures counts cells usable in the last size bin (must be 0).
The RESULT line is also appended to the log file (default results/mind_log.txt next to this file, or the file of
--log).  Exit code 0; 2 for wrong arguments; 3 if failures > 0 or the code files changed during the run.
"""
import argparse
import hashlib
import math
import os
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
CODE_FILES = [os.path.join(HERE, "mind_core.py"), os.path.join(HERE, "run_mind.py"),
              os.path.normpath(os.path.join(HERE, "..", "T", "tind_core.py")),
              os.path.normpath(os.path.join(HERE, "..", "T2_T3", "fast", "t2", "t2_core.py"))]


def code_field():
    parts = []
    for p in CODE_FILES:
        with open(p, "rb") as f:
            parts.append(os.path.basename(p) + ":" + hashlib.sha256(f.read()).hexdigest())
    return ",".join(parts)


def main(argv):
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("kappa", type=float)
    ap.add_argument("c", type=float)
    ap.add_argument("k", type=int)
    ap.add_argument("zstep", type=float)
    ap.add_argument("zmax", type=float)
    ap.add_argument("tstep", type=float)
    ap.add_argument("range", type=int, nargs="*")
    ap.add_argument("--parts", type=int, default=20)
    ap.add_argument("--label", default="run")
    ap.add_argument("--log", default=None)
    ap.add_argument("--item-len", type=int, default=None)
    a = ap.parse_args(argv)
    if not (0.0 < a.kappa < 1.0 and a.c <= 0.0):
        print("run_mind.py: requires 0 < kappa < 1 and c <= 0", file=sys.stderr)
        return 2
    if not (1 <= a.k <= 12 and a.zstep > 0.0 and 0.0 < a.zmax <= 4.0):
        print("run_mind.py: a grid argument is out of range", file=sys.stderr)
        return 2
    if a.c < 0.0 and not (a.tstep > 1e-6):
        print("run_mind.py: tstep must be positive for c < 0", file=sys.stderr)
        return 2
    if len(a.range) not in (0, 2):
        print("run_mind.py: give no range or two numbers ia0 ia1", file=sys.stderr)
        return 2
    code0 = code_field()
    import numpy as np
    import numba
    import mind_core as C
    numba.set_parallel_chunksize(1)
    G = C.Grid(a.kappa, a.c, a.k, a.zstep, a.zmax, a.tstep)
    ia0, ia1 = (a.range[0], a.range[1]) if a.range else (0, G.n)
    if not (0 <= ia0 < ia1 <= G.n):
        print(f"run_mind.py: the range must satisfy 0 <= ia0 < ia1 <= {G.n}", file=sys.stderr)
        return 2
    item_len = a.item_len if a.item_len else C.ITEM_LEN
    items = C.make_items(G.n, ia0, ia1, item_len)
    nthr = numba.get_num_threads()
    print(f"GRID label={a.label} kappa={a.kappa!r} c={a.c!r} h=2^-{a.k} squares={G.n} zeta_cells={G.NL} "
          f"(step {a.zstep!r}, last edge {float(G.ETA[-1])!r}) tstep={G.tstep!r} bins={G.NB} delta={G.delta!r} "
          f"first_squares={ia0}..{ia1 - 1} items={len(items)} item_len={item_len} threads={nthr}", flush=True)
    # compilation on a tiny piece, not timed
    tc = time.time()
    G.run(ia1 - 1, ia1, items=items[-1:])
    tc = time.time() - tc
    order_all = np.random.default_rng(20261127).permutation(len(items))
    parts = max(1, min(a.parts, len(items)))
    bounds = [round(i * len(items) / parts) for i in range(parts + 1)]
    OUT = np.zeros((len(items), 2))
    OCNT = np.zeros((len(items), C.NCNT), dtype=np.int64)
    t0 = time.time()
    c0 = time.process_time()
    for p in range(parts):
        sel = np.sort(order_all[bounds[p]:bounds[p + 1]])
        sub = items[sel]
        _, o, oc = G.run(0, 0, items=sub)
        OUT[sel] = o
        OCNT[sel] = oc
        done = bounds[p + 1]
        print(f"PROGRESS part {p + 1}/{parts}: items {done}/{len(items)}, events {int(OCNT[:, 0].sum())}, "
              f"elapsed {time.time() - t0:.0f} s", flush=True)
    wall = time.time() - t0
    cpu = time.process_time() - c0
    S = G.total(OUT)
    V = G.scale(S)
    ev = int(OCNT[:, 0].sum())
    po = int(OCNT[:, 1].sum())
    fa = int(OCNT[:, 2].sum())
    pr = int(OCNT[:, 3].sum())
    H = C.floor_double(V)
    code1 = code_field()
    line = (f"RESULT label={a.label} kappa={a.kappa!r} c={a.c!r} h=2^-{a.k} zeta_cells={G.NL} (step {a.zstep!r}, "
            f"last edge {float(G.ETA[-1])!r}) tstep={G.tstep!r} first_squares={ia0}..{ia1 - 1} of {G.n} "
            f"value_exact_down={C.decimal_down(V, 25)} value_double_down={H.hex()} (={H!r}) events={ev} "
            f"positive={po} failures={fa} pairs={pr} seconds={wall:.0f} cpu_seconds={cpu:.0f} "
            f"compile_seconds={tc:.0f} threads={nthr} code={code1}")
    print(line, flush=True)
    logf = a.log
    if logf is None:
        d = os.path.join(HERE, "results")
        os.makedirs(d, exist_ok=True)
        logf = os.path.join(d, "mind_log.txt")
    with open(logf, "a") as f:
        f.write(line + "\n")
    if fa > 0:
        print("run_mind.py: a cell was usable in the last size bin; the bin list is too short", file=sys.stderr)
        return 3
    if code1 != code0:
        print("run_mind.py: a code file changed during the run", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
