"""
Independent lower bound for T2 on a grid of Proposition prop:cells2 (t2_core.py).

usage: python3 run_t2.py <kappa> <c> <kxy> <zeta_step> <zeta_max> <d> <nring>
                         [--levels A:B] [--chunk-levels N] [--blocks NB] [--per-level] [--label TEXT]
                         [--expect DECIMAL]

  Squares of side h = 2^-(kxy+1) contained in D (exact integer test); level edges i * zeta_step for
  i = 0 .. ceil(zeta_max / zeta_step) (the construction of the production runner); level cell i is
  [zeta_i, zeta_{i+1}].  For c < 0 the cell with zeta_i = 0 is not used.  d is the strip step, nring the number of
  rings of the free areas.
  --levels A:B      only the level cells A <= i < B (default: all); the values of disjoint level ranges are lower
                    bounds of disjoint parts of the sum, so their sum is a lower bound of the whole sum
  --chunk-levels N  level cells per chunk (default 20); a PROGRESS line follows each chunk
  --blocks NB       number of square blocks (default 256); the result does not depend on the thread count
  --per-level       print one LEVEL line per level cell
  --expect X        compare the result with the decimal X in exact rational arithmetic and print
                    "ACCEPTANCE PASS" or "ACCEPTANCE FAIL" (exit code 3 on FAIL)
  --square-slice A:B:S  use only the squares A, A+S, ... below B of the list (timing samples; the value is then a
                    lower bound of a part of the sum only)

The final sum 4 pi kappa h^2 sum_l (zeta_{l+1} - zeta_l) S_l is formed in exact rational arithmetic from the
block sums S_l (doubles rounded down) with a rational lower bound of pi.  The RESULT line gives it rounded down to
25 significant digits and to a double (decimal and hexadecimal).
"""
import hashlib
import math
import os
import platform
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import numpy as np                                    # noqa: E402
import numba                                          # noqa: E402
import t2_core as C                                   # noqa: E402


def parse(argv):
    opts = {"levels": None, "chunk": 20, "blocks": 256, "per_level": False, "label": "", "expect": None,
            "slice": None}
    pos = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--square-slice":
            opts["slice"] = tuple(int(x) for x in argv[i + 1].split(":"))
            i += 2
        elif a == "--levels":
            p, q = argv[i + 1].split(":")
            opts["levels"] = (int(p), int(q))
            i += 2
        elif a == "--chunk-levels":
            opts["chunk"] = int(argv[i + 1])
            i += 2
        elif a == "--blocks":
            opts["blocks"] = int(argv[i + 1])
            i += 2
        elif a == "--per-level":
            opts["per_level"] = True
            i += 1
        elif a == "--label":
            opts["label"] = argv[i + 1]
            i += 2
        elif a == "--expect":
            opts["expect"] = argv[i + 1]
            i += 2
        else:
            pos.append(a)
            i += 1
    if len(pos) != 7:
        raise SystemExit(__doc__)
    kappa, c = float(pos[0]), float(pos[1])
    kxy = int(pos[2])
    zs, zm, d = float(pos[3]), float(pos[4]), float(pos[5])
    nring = int(pos[6])
    return kappa, c, kxy, zs, zm, d, nring, opts


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def run(kappa, c, kxy, zs, zm, d, nring, opts, out=print):
    assert 0.0 < kappa < 1.0 and c <= 0.0 and d > 0.0 and nring >= 1 and kxy >= 1
    h = 2.0 ** -(kxy + 1)
    zeta = C.zeta_edges(zs, zm)
    n = len(zeta) - 1
    A, B = opts["levels"] if opts["levels"] else (0, n)
    assert 0 <= A < B <= n
    used = [i for i in range(A, B) if not (c < 0.0 and zeta[i] <= 0.0)]
    corners = C.squares(kxy)
    sl = ""
    if opts.get("slice"):
        a, b, s = opts["slice"]
        sl = f" (square slice {a}:{b}:{s} of {len(corners)} squares)"
        corners = corners[a:b:s]
    t0 = time.time()
    SQ = C.build_rows(corners, h)
    nsq = SQ.shape[0]
    nb = opts["blocks"]
    out(f"GRID {opts['label']}{sl} kappa={kappa!r} c={c!r} h=2^-{kxy + 1} squares={nsq} zeta_cells={n} (step {zs!r}, "
        f"first edge {float(zeta[0])!r}, last edge {float(zeta[-1])!r}) levels {A}..{B - 1}: used {len(used)}, "
        f"skipped {B - A - len(used)}; cells {nsq * len(used)}; d={d!r} rings={nring} blocks={nb} "
        f"threads={numba.get_num_threads()}")
    level_sums = {}
    cnt = np.zeros(C.NCNT, dtype=np.int64)
    chunks = [used[i:i + opts["chunk"]] for i in range(0, len(used), opts["chunk"])]
    for ci, ch in enumerate(chunks):
        l0, l1 = ch[0], ch[-1] + 1
        acc, cn = C.grid_sums(kappa, c, SQ, zeta, l0, l1, d, nring, nb)
        for l in ch:
            S = Fraction(0)
            for b in range(nb):
                S += Fraction(float(acc[b, l - l0]))
            level_sums[l] = S
            if opts["per_level"]:
                part = C.total_from_levels(kappa, h, zeta, {l: S})
                out(f"LEVEL {l} [{float(zeta[l])!r}, {float(zeta[l + 1])!r}] S={C.floor_double(S).hex()} "
                    f"4pi kappa h^2 dzeta S >= {C.decimal_down(part, 20) if part > 0 else '0'}")
        cnt += cn.sum(axis=0)
        tot = C.total_from_levels(kappa, h, zeta, level_sums)
        out(f"PROGRESS chunk {ci + 1}/{len(chunks)} levels {l0}..{l1 - 1} done ({len(level_sums)}/{len(used)} "
            f"level cells): partial sum >= {C.decimal_down(tot) if tot > 0 else '0'} "
            f"({C.floor_double(tot).hex()}), {time.time() - t0:.0f} s")
    tot = C.total_from_levels(kappa, h, zeta, level_sums)
    v = C.floor_double(tot)
    secs = time.time() - t0
    out(f"RESULT T2_lower {opts['label']}{sl} kappa={kappa!r} c={c!r} h=2^-{kxy + 1} squares={nsq} levels {A}..{B - 1} "
        f"used={len(used)} cells={nsq * len(used)} d={d!r} rings={nring}: 4 pi kappa sum >= "
        f"{C.decimal_down(tot) if tot > 0 else '0'} >= {v!r} = {v.hex()}, seconds {secs:.0f}")
    out(f"COUNTERS cells {cnt[0]}, positive {cnt[1]}, strips {cnt[2]}, unions {cnt[3]}, ring sums {cnt[4]}, "
        f"I7 calls {cnt[5]}")
    return tot, v, level_sums, cnt, secs


def main():
    kappa, c, kxy, zs, zm, d, nring, opts = parse(sys.argv[1:])
    tdir = os.path.normpath(os.path.join(HERE, "..", "..", "..", "T"))
    print(f"machine {platform.machine()}, python {platform.python_version()}, numpy {np.__version__}, "
          f"numba {numba.__version__}, threads {numba.get_num_threads()}", flush=True)
    print(f"sha256 t2_core.py {sha(os.path.join(HERE, 't2_core.py'))}, run_t2.py {sha(os.path.abspath(__file__))}, "
          f"tind_core.py {sha(os.path.join(tdir, 'tind_core.py'))}", flush=True)
    tot, v, level_sums, cnt, secs = run(kappa, c, kxy, zs, zm, d, nring, opts,
                                        out=lambda s: print(s, flush=True))
    if opts["expect"] is not None:
        X = Fraction(opts["expect"])
        if tot >= X:
            print(f"ACCEPTANCE PASS: T2_lower >= {opts['expect']} in exact rational arithmetic, margin "
                  f"{C.decimal_down(tot - X, 6) if tot > X else '0'}", flush=True)
        else:
            print(f"ACCEPTANCE FAIL: T2_lower < {opts['expect']}, shortfall {C.decimal_up(X - tot, 6)}", flush=True)
            sys.exit(3)


if __name__ == "__main__":
    main()
