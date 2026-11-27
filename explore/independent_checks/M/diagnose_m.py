"""
Diagnosis for a failure of rule R4 of accept_m.py (the event counts of a range differ between the programs).

  python3 diagnose_m.py <kappa> <c> <k> <zeta_step> <zeta_max> <tstep> <ia0> <ia1> [--tie T] [--prod] [--max N]
                        [--all]

Step 1 (with --prod): for each first square ia0 <= ia < ia1, the event count of the independent program
        (mind_core.Grid.run on ia..ia) and of production (cert/verified_deg.M_lower through its interface, as
        cert/run_deg.py calls it); prints the squares whose counts differ.  Without --prod every square of the range
        goes to step 2.
Step 2: for each first square of step 1 with different counts, the near ties of the independent program: every cell
        (second square ib >= ia, mirror flag, level, bin) is evaluated by mind_core.cell_at for all levels and all
        bins up to tbar 2.3 (no stopping rule), and a usable or unusable cell is listed when its decision of item (v)
        of Proposition prop:Mcells is within T (default 1e-12) of changing: rbar_j - r_j, rbar_j itself, or the
        difference between r_j (rbar_j) and one of the lower (upper) distance bounds that define k_j (kbar_j).
        With --prod the listed cells are also evaluated by production's single_cell (status 2 = usable, radii).
        --all sends every first square to step 2; --max limits the listed cells per first square (default 200).
The two programs' radii differ by up to 547 units in the last place (review MW-fast), which is about 1e-13 for the
radii of this grid, so T = 1e-12 covers every decision that rounding can change.  A difference of event counts in a
first square with no listed cell, or with listed cells whose usability agrees in both programs, is not explained
by rounding and needs a cell-by-cell comparison.
Output: lines "SQUARE ia events independent E production P", "TIE ia=.. ib=.. s=.. l=.. b=.. usable=.. margin=..
which=.. ..." and a final "DIAGNOSIS ..." line.  Runs one process with the threads of NUMBA_NUM_THREADS.
Cost: step 1 costs as much as the two programs' runs of the range (first square 0 of h = 2^-6: 83 s and 279 s with
4 threads on the Mac); step 2 evaluates every level and bin of the square's 13,056 pairs, about 180 million cells
(estimate: 2 minutes with 4 threads, from the 720 million cells in 418 s of test_sum_ref.py).  On the Mac use a few
first squares at a time; a whole range belongs on the cluster.
"""
import argparse
import os
import sys
import time
from fractions import Fraction

import numpy as np
from numba import njit, prange

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.environ.get("BHH_CERT_DIR") or os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
sys.path.insert(0, HERE)
import mind_core as C            # noqa: E402

TMAX = 2.3


@njit
def _bounds(SQ, r1, r2, same, delta, lob, upb):
    """the lower and upper distance bounds of item (iv) for the sites j = 1, 2, 3 (rows of lob and upb)"""
    if same:
        l12l = 0.0
        l12h = 2.0 * delta
    else:
        vx = SQ[r2, 0] - SQ[r1, 0]
        vy = SQ[r2, 1] - SQ[r1, 1]
        d2 = vx * vx + vy * vy
        l12l = np.nextafter(C._sqrt_lo(d2) - 2.0 * delta, -np.inf)
        if l12l < 0.0:
            l12l = 0.0
        l12h = np.nextafter(C._sqrt_hi(d2) + 2.0 * delta, np.inf)
    lob[0, 0] = SQ[r1, 4]
    lob[0, 1] = l12l
    lob[0, 2] = SQ[r1, 8]
    upb[0, 0] = SQ[r1, 5]
    upb[0, 1] = l12h
    upb[0, 2] = SQ[r1, 9]
    lob[1, 0] = SQ[r2, 4]
    lob[1, 1] = l12l
    lob[1, 2] = SQ[r2, 8]
    upb[1, 0] = SQ[r2, 5]
    upb[1, 1] = l12h
    upb[1, 2] = SQ[r2, 9]
    lob[2, 0] = 1.0
    lob[2, 1] = SQ[r1, 8]
    lob[2, 2] = SQ[r2, 8]
    upb[2, 0] = 1.0
    upb[2, 1] = SQ[r1, 9]
    upb[2, 2] = SQ[r2, 9]


@njit
def _margin(info, lob, upb, est):
    """distance of the cell's decision of item (v) from a change, and the code of the closest condition; when the
    program skipped the level (an upper radius <= 0, no radii written), the estimated upper radii est are used"""
    m = np.inf
    which = -1
    written = info[3] != 0.0 or info[4] != 0.0 or info[5] != 0.0
    for j in range(3):
        if not written:
            if est[j] < np.inf and abs(est[j]) < m:
                m = abs(est[j])
                which = 10 * j + 8
            continue
        rl = info[j]
        ru = info[3 + j]
        if abs(ru) < m:
            m = abs(ru)
            which = 10 * j
        if rl > 0.0 and abs(ru - rl) < m:
            m = abs(ru - rl)
            which = 10 * j + 1
        for e in range(3):
            if rl > 0.0 and abs(rl - lob[j, e]) < m:
                m = abs(rl - lob[j, e])
                which = 10 * j + 2 + e
            if abs(ru - upb[j, e]) < m:
                m = abs(ru - upb[j, e])
                which = 10 * j + 5 + e
    return m, which


@njit
def _scan_pair(SQ, ia, jb, kap, q3, delta, ETA, NL, BT, BD, KIND, NBR, tie, OUT, k0):
    """near ties of the entry jb of the first square ia; writes up to OUT.shape[0] - k0 rows (jb, l, b, usable,
    margin, which) from row k0 on; returns the number of near ties (all of them, also those not written)"""
    info = np.zeros(13)
    lob = np.empty((3, 3))
    upb = np.empty((3, 3))
    ib = ia + jb // 2
    r1 = 2 * ia
    r2 = 2 * ib + (jb & 1)
    same = ib == ia and (jb & 1) == 0
    _bounds(SQ, r1, r2, same, delta, lob, upb)
    est = np.full(3, np.inf)
    last = np.zeros(3)
    last_eta = -1.0
    cnt = 0
    for l in range(1, NL + 1):
        for b in range(1, NBR + 1):
            C.cell_at(SQ, r1, r2, same, kap, q3, delta, ETA[l], BT[b], KIND[b], BD[b, 0], BD[b, 1], BD[b, 2],
                      BD[b, 3], info)
            if b == 1:
                if info[3] != 0.0 or info[4] != 0.0 or info[5] != 0.0:
                    for j in range(3):
                        last[j] = info[3 + j]
                    last_eta = ETA[l]
                    est[:] = np.inf
                elif last_eta >= 0.0:
                    # rbar_j = 1 + beta_j/kappa - 2 eta - delta_j falls by 2 (eta_l - eta_last)
                    for j in range(3):
                        est[j] = last[j] - 2.0 * (ETA[l] - last_eta)
            m, which = _margin(info, lob, upb, est)
            if m <= tie:
                if k0 + cnt < OUT.shape[0]:
                    OUT[k0 + cnt, 0] = jb
                    OUT[k0 + cnt, 1] = l
                    OUT[k0 + cnt, 2] = b
                    OUT[k0 + cnt, 3] = info[12]
                    OUT[k0 + cnt, 4] = m
                    OUT[k0 + cnt, 5] = which
                cnt += 1
    return cnt


@njit(parallel=True)
def scan(SQ, ia, n, kap, q3, delta, ETA, NL, BT, BD, KIND, NBR, tie, OUT, NOUT):
    """near ties of the first square ia: NOUT[jb] = number of near ties of the entry jb (second square
    ia + jb // 2, mirror flag jb & 1); then the first OUT.shape[0] of them in the order of jb, l, b"""
    L = 2 * (n - ia)
    dummy = np.zeros((1, 6))
    for jb in prange(L):
        NOUT[jb] = _scan_pair(SQ, ia, jb, kap, q3, delta, ETA, NL, BT, BD, KIND, NBR, tie, dummy, 1)
    k = 0
    for jb in range(L):
        if NOUT[jb] > 0 and k < OUT.shape[0]:
            k += min(_scan_pair(SQ, ia, jb, kap, q3, delta, ETA, NL, BT, BD, KIND, NBR, tie, OUT, k), OUT.shape[0] - k)
    return k


DIST = [["rho_1", "lambda_12", "lambda_13"], ["rho_2", "lambda_12", "lambda_23"], ["rho_3 = 1", "lambda_13", "lambda_23"]]


def which_text(code):
    j, e = code // 10, code % 10
    if e == 0:
        return f"rbar_{j + 1} itself"
    if e == 1:
        return f"rbar_{j + 1} - r_{j + 1}"
    if e <= 4:
        return f"r_{j + 1} - lower bound of {DIST[j][e - 2]}"
    if e <= 7:
        return f"rbar_{j + 1} - upper bound of {DIST[j][e - 5]}"
    return f"rbar_{j + 1} itself, estimated from the last level with radii (the program skips levels with an rbar <= 0)"


def bins(kappa, c, tstep):
    if c == 0.0:
        return np.zeros(2), np.zeros((2, 4)), np.zeros(2, dtype=np.int64), [None, (0.0, 1e300)]
    K, Cc, T = Fraction(kappa), Fraction(c), Fraction(tstep)
    Ds = [None]
    Ts = [0.0]
    b = 1
    while True:
        Db = C.floor_double(-Cc / (2 * K * b * T))
        tb = C.ceil_double(-Cc / (K * Fraction(Db)))
        Ds.append(Db)
        Ts.append(tb)
        if tb > TMAX:
            break
        b += 1
    NBR = len(Ds) - 1
    BD = np.zeros((NBR + 1, 4))
    KIND = np.zeros(NBR + 1, dtype=np.int64)
    ends = [None]
    for b in range(1, NBR + 1):
        lo2 = Fraction(Ds[b]) ** 2
        BD[b, 0] = C.ceil_double(lo2)
        BD[b, 1] = C.floor_double(lo2)
        if b == 1:
            BD[b, 2] = BD[b, 3] = np.inf
            KIND[b] = 1
            ends.append((Ds[b], 1e300))
        else:
            hi2 = Fraction(Ds[b - 1]) ** 2
            BD[b, 2] = C.ceil_double(hi2)
            BD[b, 3] = C.floor_double(hi2)
            KIND[b] = 2
            ends.append((Ds[b], Ds[b - 1]))
    return np.array(Ts), BD, KIND, ends


def main(argv):
    ap = argparse.ArgumentParser()
    for nm, tp in (("kappa", float), ("c", float), ("k", int), ("zstep", float), ("zmax", float), ("tstep", float),
                   ("ia0", int), ("ia1", int)):
        ap.add_argument(nm, type=tp)
    ap.add_argument("--tie", type=float, default=1e-12)
    ap.add_argument("--prod", action="store_true")
    ap.add_argument("--max", type=int, default=200)
    ap.add_argument("--all", action="store_true")
    a = ap.parse_args(argv)
    import numba
    numba.set_parallel_chunksize(1)
    G = C.Grid(a.kappa, a.c, a.k, a.zstep, a.zmax, a.tstep)
    BT, BD, KIND, ends = bins(G.kappa, G.c, G.tstep)
    NBR = len(BT) - 1
    P = None
    if a.prod:
        sys.path.insert(1, CERT)
        import verified_deg as P  # noqa: E402  (production, interface only)
    t0 = time.time()
    todo = []
    for ia in range(a.ia0, a.ia1):
        items, OUT, OCNT = G.run(ia, ia + 1)
        e_m = int(OCNT[:, 0].sum())
        if P is not None:
            st = np.zeros(4)
            P.M_lower(G.kappa, G.c, G.k, G.ETA, G.tstep if G.c < 0 else 0.0, ia, ia + 1, st)
            e_p = int(st[0])
            print(f"SQUARE {ia} events independent {e_m} production {e_p}{'' if e_m == e_p else ' DIFFERENT'}",
                  flush=True)
            if e_m != e_p or a.all:
                todo.append(ia)
        else:
            print(f"SQUARE {ia} events independent {e_m}", flush=True)
            todo.append(ia)
    nties = 0
    nexpl = 0
    for ia in todo:
        OUTT = np.zeros((a.max, 6))
        NOUT = np.zeros(2 * (G.n - ia), dtype=np.int64)
        kk = scan(G.SQ, ia, G.n, G.kappa, G.q3, G.delta, G.ETA, G.NL, BT, BD, KIND, NBR, a.tie, OUTT, NOUT)
        nties += int(NOUT.sum())
        for q in range(kk):
            jb, l, b, us, mg, wh = OUTT[q]
            jb, l, b, wh = int(jb), int(l), int(b), int(wh)
            ib = ia + jb // 2
            s = jb & 1
            line = (f"TIE ia={ia} ib={ib} s={s} l={l} b={b} usable={int(us)} margin={mg:.3e} "
                    f"which: {which_text(wh)}")
            if P is not None:
                a1 = (float(G.SQ[2 * ia, 0]), float(G.SQ[2 * ia, 1]))
                a2 = (float(G.SQ[2 * ib + s, 0]), float(G.SQ[2 * ib + s, 1]))
                info = np.zeros(13)
                D0, D1 = ends[b]
                gmode = 0 if G.c == 0.0 else 1
                P.single_cell(G.kappa, a1[0], a1[1], a2[0], a2[1], 2.0 ** -G.k, float(G.ETA[l]), float(BT[b]), gmode,
                              D0, D1, info)
                pu = info[12] == 2.0
                nexpl += pu != (us > 0)
                line += f"; production status {info[12]!r} ({'usable' if pu else 'not usable'})"
            print(line, flush=True)
    print(f"DIAGNOSIS first squares {a.ia0}..{a.ia1 - 1}: {len(todo)} examined, near ties within {a.tie:.0e}: "
          f"{nties}{'' if P is None else f', of which listed with another usability in production: {nexpl}'}; "
          f"{time.time() - t0:.0f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
