"""
Independent lower bound of the joint group term W (wind_core.py), on the grids of the production runner
cert/run_g4j.py, with the same command line:

  python3 run_w.py <kappa> <c> <n> <q> <s> [<r_first> <r_last> <ratio>] [--expect-prod V] [--limit L]
                   [--quote D] [--label TEXT] [--chunks K] [--count-only]

  n : coarse squares of side 1/n (area bound);  q : q x q fine squares per coarse square (bound of Delta**);
  s : s x s sub-squares per fine square (volume count).
  c < 0 : size edges r_first, r_first * ratio, ... (each edge the double nearest to the previous edge times ratio)
          up to the first edge at or above r_last.  c = 0 without size arguments: closed form (rmode 0).
  --expect-prod V : V is the production double (decimal or hexadecimal) on the same grid; the program prints the
                    exact comparison and "ACCEPTANCE PASS" or "ACCEPTANCE FAIL" (exit code 3 on FAIL).  Pass means
                    (W_indep - V) / V <= L in exact rational arithmetic (default L = 2e-7) and W_indep >= 0.
  --quote D       : also states whether W_indep >= D (a decimal) in exact arithmetic (information).
  --count-only    : only the enumeration: coarse cells, fine cells with M_F > 0 and the volume count (no bound).
  --chunks K      : the work units (square of v, first index of the square of z) are cut into K chunks, and a
                    PROGRESS line follows each chunk; the result does not depend on K or on the number of threads.

The final sum pi / (2 (n q s)^4) * sum_u R_u (rmode 1) or 15 pi^{3/2} / (32 (n q s)^4) * sum_u R_u (rmode 0) is
formed in exact rational arithmetic from the unit sums R_u (doubles rounded down, one work unit = the representative
coarse cells (i, j, k, l) with fixed i, j, k) with rational lower bounds of pi and pi^{3/2}.  The line "W_indep ..."
gives the exact value rounded down to 30 significant digits (value_decimal_down) and the largest double at or below
it (value_double_down, value_hex).
"""
import hashlib
import os
import platform
import sys
import time
from decimal import Decimal, getcontext, ROUND_FLOOR
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import numpy as np                                  # noqa: E402
import numba                                        # noqa: E402
import wind_core as C                               # noqa: E402

# pi truncated after 60 decimals (a lower bound); pi^{3/2} >= PI60 * (sqrt(PI60) - 1e-70) (decimal, 90 digits)
PI60 = Decimal("3.141592653589793238462643383279502884197169399375105820974944")


def pi32_lower():
    ctx = getcontext().copy()
    ctx.prec = 90
    r = ctx.sqrt(PI60)                              # correctly rounded, error below 1e-88
    return Fraction(PI60) * (Fraction(r) - Fraction(1, 10 ** 70))


def edges_geom(rf, rl, ratio):
    e = [rf]
    while e[-1] < rl:
        e.append(e[-1] * ratio)
    return np.array(e, dtype=np.float64)


def exact_minus(a, b):
    """(lo, hi) doubles with lo <= a - b <= hi for doubles a, b"""
    d = a - b
    if Fraction(d) == Fraction(a) - Fraction(b):
        return d, d
    return float(np.nextafter(d, -np.inf)), float(np.nextafter(d, np.inf))


def level_arrays(kappa, c, edges, rmode):
    tkl, tkh = exact_minus(2.0 * kappa, 1.0)
    if rmode == 0:
        z = np.zeros(1)
        w = max(tkl, 0.0)
        return z, z.copy(), np.array([w]), np.array([max(tkh, 0.0)]), 0, np.array([0.0, 1.0])
    nt = len(edges) - 1
    splus = np.zeros(nt)
    sminus = np.zeros(nt)
    w01l = np.zeros(nt)
    w01h = np.zeros(nt)
    t0 = nt
    for t in range(nt):
        r0, r1 = float(edges[t]), float(edges[t + 1])
        if r0 > 0.0 and t0 == nt:
            t0 = t
        if c == 0.0:
            sp, sm = 0.0, 0.0
        else:
            sp = float(np.nextafter((-c) / r0, np.inf)) if r0 > 0.0 else np.inf
            sm = float(np.nextafter((-c) / r1, -np.inf))
        splus[t] = sp
        sminus[t] = sm
        w01l[t] = max(float(np.nextafter(tkl - sp, -np.inf)) if sp != 0.0 else tkl, 0.0)
        w01h[t] = max(float(np.nextafter(tkh - sm, np.inf)) if sm != 0.0 else tkh, 0.0)
    return splus, sminus, w01l, w01h, t0, edges


def double_down(F):
    x = float(F)
    if Fraction(x) > F:
        x = float(np.nextafter(x, -np.inf))
    return x


def dec_down(F, digits=30):
    if F == 0:
        return "0"
    ctx = getcontext().copy()
    ctx.prec = digits
    ctx.rounding = ROUND_FLOOR
    return str(ctx.divide(Decimal(F.numerator), Decimal(F.denominator)))


def compute(kappa, c, n, q, s, edges=None, threads=None, count_only=False, chunks=1, progress=False):
    """returns a dict with the exact value (Fraction), the double rounded down and the counters.
    count_only: only the enumeration (coarse cells, fine cells with M_F > 0, sum of M_F |Sigma C|)"""
    rmode = 0 if edges is None else 1
    if rmode == 0 and c != 0.0:
        raise ValueError("c < 0 needs size edges")
    N = n * q
    Ns = N * s
    if not (0.0 < kappa < 1.0 and c <= 0.0 and n >= 4 and q >= 1 and s >= 1 and Ns <= 8192):
        raise ValueError("argument out of range")
    omkl, omkh = exact_minus(1.0, kappa)
    tkl, tkh = exact_minus(2.0 * kappa, 1.0)
    splus, sminus, w01l, w01h, t0, ed = level_arrays(kappa, c, edges, rmode)
    if count_only:
        rmode = 2
    t_start = time.time()
    ids, lst = C.square_table(n, q * s, Ns)
    ust0 = np.zeros(6, dtype=np.int64)
    geom, Uown, Rown = C.prep_squares(n, lst, rmode, ust0)
    rect, lam, mask = C.fine_table(N, s, Ns)
    rows = [t for t in range(lst.shape[0]) if 2 * lst[t, 0] <= n - 1 and lst[t, 1] <= -1]
    units = [(t, k) for t in rows for k in range(int(lst[t, 0]), n - int(lst[t, 0]))]
    # units go to the chunks in a fixed pseudo-random order, so that every chunk has a similar mix of units
    perm = np.random.RandomState(20261127).permutation(len(units))
    nch = max(1, min(chunks, len(units)))
    total = Fraction(0)
    cnt = np.zeros(4, dtype=np.int64)
    ust = ust0.copy()
    for ch in range(nch):
        sel = perm[ch::nch]
        usv = np.array([units[x][0] for x in sel], dtype=np.int64)
        uk = np.array([units[x][1] for x in sel], dtype=np.int64)
        u_val = np.zeros(len(sel))
        u_cnt = np.zeros((len(sel), 4), dtype=np.int64)
        u_ust = np.zeros((len(sel), 6), dtype=np.int64)
        C.run_units(n, q, s, kappa, omkl, omkh, tkl, tkh, splus, sminus, w01l, w01h, t0, rmode, ed,
                    ids, lst, usv, uk, geom, Uown, Rown, rect, lam, mask, u_val, u_cnt, u_ust)
        total += sum((Fraction(float(x)) for x in u_val), Fraction(0))
        cnt += u_cnt.sum(axis=0)
        ust += u_ust.sum(axis=0)
        if progress:
            print(f"PROGRESS chunk {ch + 1}/{nch} units {len(sel)} coarse_cells {int(cnt[0])} positive {int(cnt[1])} "
                  f"fine_cells {int(cnt[2])} elapsed {time.time() - t_start:.0f} s", flush=True)
    seconds = time.time() - t_start
    if rmode == 0:
        const = 15 * pi32_lower() / (32 * Ns ** 4)
    else:
        const = Fraction(C.PI_LO) / (2 * Ns ** 4)
    W = const * total
    return {"W": W, "W_double": double_down(W), "total": total, "rows": len(rows), "units": len(units),
            "coarse_cells": int(cnt[0]), "positive": int(cnt[1]), "fine_cells": int(cnt[2]),
            "volume_count": int(cnt[3]), "volume": float(cnt[3]) / float(Ns) ** 4, "union_cases": [int(x) for x in ust],
            "squares": int(lst.shape[0]), "seconds": seconds, "rmode": rmode,
            "intervals": 0 if rmode == 0 else len(ed) - 1}


def file_hashes():
    out = []
    for f in ("wind_core.py", "run_w.py", os.path.join("..", "T", "tind_core.py")):
        p = os.path.normpath(os.path.join(HERE, f))
        out.append(os.path.basename(p) + " " + hashlib.sha256(open(p, "rb").read()).hexdigest()[:16])
    return ", ".join(out)


def main(argv):
    pos, opts = [], {"expect": None, "limit": "2e-7", "quote": None, "label": "", "count": False, "chunks": "1"}
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--count-only":
            opts["count"] = True
            i += 1
        elif a in ("--expect-prod", "--limit", "--quote", "--label", "--chunks"):
            opts[{"--expect-prod": "expect", "--limit": "limit", "--quote": "quote", "--label": "label",
                  "--chunks": "chunks"}[a]] = argv[i + 1]
            i += 2
        else:
            pos.append(a)
            i += 1
    if len(pos) not in (5, 8):
        print(__doc__)
        return 2
    kappa, c, n, q, s = float(pos[0]), float(pos[1]), int(pos[2]), int(pos[3]), int(pos[4])
    edges = edges_geom(float(pos[5]), float(pos[6]), float(pos[7])) if len(pos) == 8 else None
    numba.set_parallel_chunksize(1)
    print(f"W_indep start: machine {platform.machine()}, python {platform.python_version()}, numpy {np.__version__}, "
          f"numba {numba.__version__}, threads {numba.get_num_threads()}; files {file_hashes()}", flush=True)
    tc = time.time()
    compute(kappa, c, 4, 1, 1, None if edges is None else edges[:2].copy())      # compiles the routines
    tc = time.time() - tc
    p0 = time.process_time()
    r = compute(kappa, c, n, q, s, edges, count_only=opts["count"], chunks=int(opts["chunks"]), progress=True)
    cpu = time.process_time() - p0
    if opts["count"]:
        print(f"W_indep_counts kappa={kappa!r} c={c!r} h=1/{n} q={q} s={s} squares={r['squares']} rows={r['rows']} "
              f"coarse_cells={r['coarse_cells']} fine_cells={r['fine_cells']} volume={r['volume']:.6f} "
              f"volume_count={r['volume_count']} seconds={r['seconds']:.1f} cpu_seconds={cpu:.1f}", flush=True)
        return 0
    if edges is None:
        rtxt = "size=closed_form"
    else:
        rtxt = (f"size_intervals={len(edges) - 1} (first edge {float(edges[0])!r}, ratio {float(pos[7])!r}, "
                f"last edge {float(edges[-1]):.6f})")
    W = r["W"]
    line = (f"W_indep kappa={kappa!r} c={c!r} h=1/{n} q={q} s={s} {rtxt} threads={numba.get_num_threads()} "
            f"squares={r['squares']} rows={r['rows']} units={r['units']} coarse_cells={r['coarse_cells']} positive={r['positive']} "
            f"fine_cells={r['fine_cells']} volume={r['volume']:.6f} volume_count={r['volume_count']} "
            f"union_cases={r['union_cases']} value_decimal_down={dec_down(W)} value_double_down={r['W_double']!r} "
            f"value_hex={r['W_double'].hex()} seconds={r['seconds']:.1f} cpu_seconds={cpu:.1f} "
            f"compile_seconds={tc:.0f}" + (f" label={opts['label']}" if opts["label"] else ""))
    print(line, flush=True)
    code = 0
    if opts["quote"] is not None:
        D = Fraction(Decimal(opts["quote"]))
        print(f"QUOTE W_indep >= {opts['quote']}: {W >= D} (margin {float(W - D):.6e})", flush=True)
    if opts["expect"] is not None:
        e = opts["expect"]
        V = Fraction(float.fromhex(e)) if e.startswith(("0x", "-0x")) else Fraction(float(e))
        L = Fraction(Decimal(opts["limit"]))
        rel = (W - V) / V
        ok_up = rel <= L
        ok_nonneg = W >= 0
        print(f"COMPARE production V={float(V)!r} ({float(V).hex()}): W_indep - V = {float(W - V):.6e}, "
              f"relative {float(rel):.6e}, limit {opts['limit']}", flush=True)
        if ok_up and ok_nonneg:
            print(f"ACCEPTANCE PASS: (W_indep - V)/V <= {opts['limit']} in exact arithmetic, W_indep >= 0", flush=True)
        else:
            print(f"ACCEPTANCE FAIL: relative excess {float(rel):.6e} (limit {opts['limit']}), W_indep >= 0: {ok_nonneg}",
                  flush=True)
            code = 3
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
