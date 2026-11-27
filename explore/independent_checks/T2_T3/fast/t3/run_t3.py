"""
Independent lower bound for T3 (paper/bhh_bounds.tex, Proposition prop:cells3) on a grid of squares and level cells.

usage: python3 run_t3.py <part high|low> <kappa> <c> <kxy> <zeta_step> <zeta_max> <dstep> <dbin>
                         [--cells I0:I1] [--chunks N] [--expect DECIMAL] [--label TEXT] [--out FILE.json]

  Squares of side h = 2^-(kxy+1) contained in D (Proposition prop:Tcells).  Level cells [i step, (i+1) step] for the
  integers I0 <= i < I1; the edge i step is the product of i and the double zeta_step rounded to the nearest double,
  as in the runner of the production job.  Without --cells: I0 = 0 and I1 = the integer nearest to zeta_max/step when
  the quotient lies within 1e-9 of an integer, otherwise the next integer above it.  For c < 0 the cell with the
  edge 0 is not used.  dstep = d (strip width), dbin = d_theta (bin width).
  --chunks   number of chunks of squares; a progress line with the partial sum follows each chunk
  --expect   a decimal number; the run prints "ACCEPTANCE PASS" when the lower bound is at least this number in
             exact arithmetic and "ACCEPTANCE FAIL" (exit code 3) otherwise
  --out      writes the exact lower bound (numerator and denominator) and the grid to this JSON file

Sum.  Each cell value is a double lower bound of sum_k Psi_{Z,l,k}.  The values of each level cell are added
exactly (integer arithmetic on the binary significands), the weights h^2 (zeta_l - zeta_{l-1}) are exact rationals,
and the factor 4 pi kappa uses the double nearest to pi, which is below pi, and the double kappa.  The result is the
exact rational lower bound; the run prints it rounded downward to 30 significant digits and to a double (hex).
"""
import os
import sys
import json
import math
import time
import platform
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_FLOOR

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(HERE, "numba_cache"))   # before numba is imported
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import numpy as np                      # noqa: E402
import numba                            # noqa: E402
import t3_cells as TC                   # noqa: E402
from t3_core import PI_LO               # noqa: E402


def stop(msg):
    print("run_t3.py: " + msg, file=sys.stderr, flush=True)
    sys.exit(2)


def exact_sum(vals):
    """exact sum of an array of nonnegative doubles as a Fraction"""
    v = np.asarray(vals, dtype=np.float64).ravel()
    if np.any(v < 0) or not np.all(np.isfinite(v)):
        raise ValueError("cell values must be finite and nonnegative")
    v = v[v > 0]
    if v.size == 0:
        return Fraction(0)
    m, e = np.frexp(v)                                    # v = m 2^e, 1/2 <= m < 1
    M = (m * 2.0 ** 53).astype(np.int64)                  # exact: m has at most 53 significant bits
    E = e.astype(np.int64) - 53
    if not np.array_equal(np.ldexp(M.astype(np.float64), E), v):
        raise ValueError("significand decomposition is not exact")
    order = np.argsort(E, kind="stable")
    Es = E[order]
    Ms = M[order]
    uniq, starts = np.unique(Es, return_index=True)
    hi = np.add.reduceat(Ms >> 26, starts)                # parts below 2^27: the sums stay below 2^63
    lo = np.add.reduceat(Ms & ((1 << 26) - 1), starts)
    emin = int(uniq[0])
    tot = 0
    for u, a, b in zip(uniq.tolist(), hi.tolist(), lo.tolist()):
        tot += ((int(a) << 26) + int(b)) << (u - emin)
    return Fraction(tot) * (Fraction(2) ** emin)


def frac_floor_str(q, digits=30):
    getcontext().prec = digits
    getcontext().rounding = ROUND_FLOOR
    return str(Decimal(q.numerator) / Decimal(q.denominator))


def frac_floor_double(q):
    d = float(q)
    while Fraction(d) > q:
        d = float(np.nextafter(d, -np.inf))
    return d


def level_count(zs, zm):
    q1 = zm / zs
    if abs(q1 - round(q1)) <= 1e-9 * max(1.0, abs(q1)):
        return int(round(q1))
    return int(math.ceil(q1))


def t3_sum(part, kappa, c, kxy, zs, i0, i1, dstep, dbin, chunks=1, progress=None, keep_values=False):
    """exact lower bound (Fraction) of 4 pi kappa sum_l sum_Z h^2 (zeta_l - zeta_{l-1}) Psi^{part}_{Z,l} over the
    squares of side 2^-(kxy+1) in D and the level cells i0 <= i < i1 (the cell with the edge 0 is not used); returns
    (value, info) with counters, timing and optionally the cell values"""
    code = 0 if part == "high" else 1
    edges = np.array([i * zs for i in range(0, i1 + 1)])
    if not np.all(np.diff(edges) > 0):
        raise ValueError("level edges not increasing")
    h = 2.0 ** -(kxy + 1)
    corners = TC.squares_inside(h)
    nsq = corners.shape[0]
    l0 = max(i0, 1)
    ncell = i1 - l0
    TC.grid_values(code, corners, 0, 1, h, edges, l0, l0 + 1, kappa, c, dstep, dbin)     # compilation
    t0 = time.time()
    level_sums = [Fraction(0)] * ncell
    cnt = np.zeros(TC.NCNT, dtype=np.int64)
    values = np.zeros((nsq, ncell)) if keep_values else None
    w = [Fraction(h) ** 2 * (Fraction(float(edges[l + 1])) - Fraction(float(edges[l]))) for l in range(l0, i1)]
    four_pi_kappa = 4 * Fraction(PI_LO) * Fraction(kappa)
    bounds = np.linspace(0, nsq, chunks + 1).astype(np.int64)
    positive = 0
    for ch in range(chunks):
        q0, q1 = int(bounds[ch]), int(bounds[ch + 1])
        if q1 <= q0:
            continue
        V, C = TC.grid_values(code, corners, q0, q1, h, edges, l0, i1, kappa, c, dstep, dbin)
        cnt += C.sum(axis=0)
        positive += int(np.count_nonzero(V > 0))
        for j in range(ncell):
            level_sums[j] += exact_sum(V[:, j])
        if values is not None:
            values[q0:q1] = V
        if progress is not None:
            S = four_pi_kappa * sum(wj * sj for wj, sj in zip(w, level_sums))
            progress(ch, chunks, q1, nsq, S, time.time() - t0)
    S = four_pi_kappa * sum(wj * sj for wj, sj in zip(w, level_sums))
    info = {"squares": nsq, "cells_used": [l0, i1 - 1], "ncell": ncell, "edges_first_last": [float(edges[i0]), float(edges[i1])],
            "positive_cells": positive, "counters": cnt.tolist(), "seconds": time.time() - t0,
            "threads": numba.get_num_threads(), "values": values, "level_sums": level_sums}
    return S, info


def parse(argv):
    opts = {"cells": None, "chunks": "1", "expect": None, "label": "", "out": None}
    pos = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in ("--cells", "--chunks", "--expect", "--label", "--out"):
            if i + 1 >= len(argv):
                stop("option " + a + " needs a value")
            opts[a[2:]] = argv[i + 1]
            i += 2
        elif a.startswith("--"):
            stop("unknown option " + a)
        else:
            pos.append(a)
            i += 1
    if len(pos) != 8:
        stop("eight positional arguments are required: part kappa c kxy zeta_step zeta_max dstep dbin")
    return pos, opts


def main():
    pos, opts = parse(sys.argv[1:])
    part = pos[0]
    if part not in ("high", "low"):
        stop("part must be high or low")
    kappa, c = float(pos[1]), float(pos[2])
    kxy = int(pos[3])
    zs, zm, dstep, dbin = float(pos[4]), float(pos[5]), float(pos[6]), float(pos[7])
    if not (0.5 <= kappa < 1.0):
        stop("kappa must lie in [0.5, 1), so that 1 - kappa is exact")
    if not (c < 0.0):
        stop("the routine requires c < 0")
    if not (2 <= kxy <= 12 and zs > 0.0 and zm > 0.0 and dstep > 0.0 and dbin >= 0.001):
        stop("a grid argument is out of range")
    if opts["cells"] is None:
        i0, i1 = 0, level_count(zs, zm)
    else:
        a, b = opts["cells"].split(":")
        i0, i1 = int(a), int(b)
    if not (0 <= i0 < i1 and i1 >= 2):
        stop("the level range holds no usable cell")
    chunks = int(opts["chunks"])
    numba.set_parallel_chunksize(1)
    print(f"machine {platform.machine()}, python {platform.python_version()}, numpy {np.__version__}, "
          f"numba {numba.__version__}, threads {numba.get_num_threads()}", flush=True)
    h = 2.0 ** -(kxy + 1)
    nsq = TC.squares_inside(h).shape[0]
    l0 = max(i0, 1)
    print(f"grid: part={part} kappa={kappa!r} c={c!r} h=2^-{kxy + 1} squares={nsq} level cells {i0} to {i1 - 1} "
          f"(step {zs!r}, edges {i0 * zs!r} to {i1 * zs!r}; cells used {l0} to {i1 - 1}, {i1 - l0} cells) "
          f"dstep={dstep!r} dbin={dbin!r}", flush=True)

    def progress(ch, nch, q1, nsq_, S, secs):
        if nch > 1:
            print(f"  progress {part}: chunk {ch + 1}/{nch}, squares {q1}/{nsq_}, partial sum {float(S)!r}, "
                  f"{secs:.0f} s", flush=True)
    S, info = t3_sum(part, kappa, c, kxy, zs, i0, i1, dstep, dbin, chunks, progress)
    dec = frac_floor_str(S)
    dbl = frac_floor_double(S)
    cn = info["counters"]
    print(f"RESULT T3_{part} {opts['label']} kappa={kappa!r} c={c!r} h=2^-{kxy + 1} squares={nsq} cells {l0} to {i1 - 1} "
          f"(step {zs!r}) dstep={dstep!r} dbin={dbin!r}: sum >= {dec} (rounded down), double {dbl!r} = {dbl.hex()}; "
          f"positive cells {info['positive_cells']}, terms {cn[0]}, free areas {cn[1]}, unions {cn[2]}, bins {cn[4]}, "
          f"stops {cn[3]}, strips {cn[5]}, radius failures {cn[7]}, seconds {info['seconds']:.0f}, "
          f"threads {info['threads']}", flush=True)
    if opts["out"]:
        with open(opts["out"], "w") as fo:
            json.dump({"part": part, "kappa": kappa, "c": c, "kxy": kxy, "zeta_step": zs, "cells": [l0, i1 - 1],
                       "dstep": dstep, "dbin": dbin, "squares": nsq, "numerator": str(S.numerator),
                       "denominator": str(S.denominator), "decimal_floor": dec, "double_floor_hex": dbl.hex()}, fo)
    if opts["expect"] is not None:
        ref = Fraction(opts["expect"])
        if S >= ref:
            print(f"ACCEPTANCE PASS: T3_{part} sum >= {opts['expect']} in exact arithmetic "
                  f"(margin {frac_floor_str(S - ref, 6)})", flush=True)
        else:
            print(f"ACCEPTANCE FAIL: T3_{part} sum {dec} < {opts['expect']} "
                  f"(shortfall {frac_floor_str(ref - S, 6)})", flush=True)
            sys.exit(3)


if __name__ == "__main__":
    main()
