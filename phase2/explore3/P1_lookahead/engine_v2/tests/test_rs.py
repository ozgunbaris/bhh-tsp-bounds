"""
engine_v2 copy (10 December 2026).  Changes: a schedule token "finer" runs T2 to T4 with the finer cost tables
(rs_classes.FINER_SUB / FINER_TAIL); test T6 (new) builds the tables through build_cost_tables_ref_spans with
separately made (6, 16) class data for every span and requires them equal to build_cost_tables_ref double for
double; option --noT1 skips T1.  Log: engine_v2/logs/tests.jsonl.

tests/test_rs.py (explore3/P1_lookahead/engine, 10 December 2026): tests of rs_engine.py.

T1  cost tables: the refined table of rs_engine with r = rg = 1 equals U2's table (upper/u2 copy in ref/u2) entry for
    entry (double for double, after the change of layout); with r = 2 it equals u2_refine's build_cost_tables_ref
    (copy in ref/u2_refine) double for double.
T2  layout: Problem.expand (numba, lpos0) against an independent numpy implementation of the stored layout with the
    lookahead digit (relevant digits, reflection of heights AND of the lookahead cell); every stored entry is the
    image of exactly one stored state.
T3  operator: r(s) at every state of the full table, from the fast kernel (float pass and verified pass, vmode 1),
    against an independent single-thread implementation of the operator of the module docstring of rs_engine
    (own digit decoding, own next-state encoding on the expanded full table, own indexing of the refined table, own
    spur rows and spur decision, exact-rational weights converted to the nearest doubles, plain double arithmetic).
    Random stored tables with entries up to 0.5, 3 and 20.  Pass: |kernel - reference| <= 1e-9 at every state, and
    the verified r >= reference r - 1e-12 at every state.
T4  lumped pass: the verified pass over the lumped states (vmode 2) equals the pass over every state (vmode 1) on the
    random tables (maximum and minimum, as doubles).

Usage: python3 -B tests/test_rs.py NG NY [schedules]   (schedules: list of LY,r,rg triples, default 1,1,1 2,1,1 1,2,1
2,2,1 2,3,1 2,2,2); writes one JSON line per schedule to logs/tests.jsonl.
"""
import json
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np
from numba import njit

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
import rs_classes   # noqa: E402
import rs_engine    # noqa: E402
import ub_automaton  # noqa: E402

H = math.sqrt(5.25)


def setup(Ng, Ny, LY, r, rg, lump=True, refl=True, sub=6, tail=16, ke=2, finer=False):
    cls = rs_classes.make_classes(H, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    sp = rs_classes.make_spur(cls, 5, 2, 1, ke, '0.1', '0.01', 256)
    A = ub_automaton.build('late', 5, spos=2)
    ref = rs_classes.make_refine(cls, r, rg)
    look = rs_classes.make_lookahead(cls, LY)
    span_cls = None
    if finer:
        span_cls = rs_classes.make_span_classes(cls, rs_classes.FINER_SUB, rs_classes.FINER_TAIL, r, rg)
    pb = rs_engine.Problem(A, cls, sp, lump=lump, refl=refl, refine=ref, look=look, span_cls=span_cls)
    return cls, sp, A, ref, look, pb


# ------------------------------------------------------------------------------------------------------------- T1
def t1_tables(Ng, Ny):
    out = {}
    # r = rg = 1 against U2
    sys.path.insert(0, os.path.join(HERE, 'ref', 'u2'))
    import importlib
    u2e = importlib.import_module('ub_engine')
    assert os.path.dirname(os.path.abspath(u2e.__file__)) == os.path.join(HERE, 'ref', 'u2')
    cls, sp, A, ref, look, pb = setup(Ng, Ny, 1, 1, 1)
    ctab_u2, tb_u2 = u2e.build_cost_tables(A, cls)
    w = 5
    neq = 0
    nall = 0
    for k in range(1, w + 1):
        if tb_u2[k] < 0:
            continue
        NI = Ng ** (k - 1)
        # U2: T_k[((rest*Ny + y_j)*Ng + gap_i)*Ny + y_i], rest = gaps i+1..j-1 (gap_{i+1} least significant)
        # refined: ((gL*Ny + yf)*NI + inner)*Ny + yn, inner = gaps i..j-2 (gap_i least significant), gL = gap_{j-1}
        for gl in range(Ng):
            for yf in range(Ny):
                for inner in range(NI):
                    digs = []
                    x = inner
                    for _ in range(k - 1):
                        digs.append(x % Ng)
                        x //= Ng
                    gaps = digs + [gl]                       # gap_i, ..., gap_{j-1}
                    rest = 0
                    mult = 1
                    for m_ in range(1, k):
                        rest += gaps[m_] * mult
                        mult *= Ng
                    for yn in range(Ny):
                        e_u2 = ctab_u2[tb_u2[k] + ((rest * Ny + yf) * Ng + gaps[0]) * Ny + yn]
                        e_rs = pb.ctab[pb.tab_base[k] + ((gl * Ny + yf) * NI + inner) * Ny + yn]
                        nall += 1
                        if e_u2 == e_rs:
                            neq += 1
    out['T1_r1_vs_u2'] = '%d of %d equal' % (neq, nall)
    ok1 = neq == nall
    sys.path.pop(0)
    del sys.modules['ub_engine']
    # r = 2 against u2_refine
    sys.path.insert(0, os.path.join(HERE, 'ref', 'u2_refine'))
    rfe = importlib.import_module('ub_engine')
    rfc = importlib.import_module('ub_classes')
    assert os.path.dirname(os.path.abspath(rfe.__file__)) == os.path.join(HERE, 'ref', 'u2_refine')
    cls2 = rfc.make_classes(H, Ng, Ny, 'eq', 'eq', sub=6, tail=16)
    ref2 = rfc.make_refine(cls2, 2, 1)
    ct2, tb2, NI2 = rfe.build_cost_tables_ref(A, cls2, ref2)
    _, _, _, _, _, pb2 = setup(Ng, Ny, 1, 2, 1)
    ok2 = np.array_equal(ct2, pb2.ctab) and np.array_equal(tb2, pb2.tab_base) and np.array_equal(NI2, pb2.NIr)
    ok3 = np.array_equal(ref2['wr_up'], pb2.wr)
    out['T1_r2_vs_u2_refine'] = 'equal' if ok2 else 'DIFFERENT'
    out['T1_wr_vs_u2_refine'] = 'equal' if ok3 else 'DIFFERENT'
    sys.path.pop(0)
    del sys.modules['ub_engine']
    del sys.modules['ub_classes']
    return ok1 and ok2 and ok3, out


# ------------------------------------------------------------------------------------------------------------- T2
def expand_numpy(pb, V):
    """independent layout: Vfull[c, f, l] from the definition (relevant digits, reflection of the heights and of l)"""
    w, Ng, Ny, F, nLY = pb.w, pb.Ng, pb.Ny, pb.F, pb.nLY
    NC = pb.NC
    c = np.arange(NC, dtype=np.int64)
    y = np.zeros((w + 1, NC), np.int64)
    g = np.zeros((w + 1, NC), np.int64)
    x = c.copy()
    for k in range(1, w + 1):
        y[k] = x % Ny
        x //= Ny
        if k <= w - 1:
            g[k] = x % Ng
            x //= Ng
    out = np.empty((NC, F, nLY), V.dtype)
    owner = np.zeros(pb.NV, np.int64)
    for f in range(F):
        hrel = [pb.hrel[f, k] for k in range(w + 1)]
        js = max(k for k in range(1, w + 1) if hrel[k])
        flip = (y[js] >= Ny // 2) if pb.refl else np.zeros(NC, bool)
        yy = np.where(flip, Ny - 1 - y, y)
        idx = yy[js].copy()
        for k in range(js - 1, 0, -1):
            idx = idx * Ng + g[k]
            if hrel[k]:
                idx = idx * Ny + yy[k]
        for l in range(nLY):
            ll = np.where(flip, nLY - 1 - l, l)
            pos = pb.base[f] + idx * nLY + ll
            if np.any(pos >= pb.base[f + 1]) or np.any(pos < pb.base[f]):
                raise AssertionError('position outside the block of f')
            out[:, f, l] = V[pos]
            # stored states: base configurations (irrelevant digits 0) in the stored half
            base_cfg = np.ones(NC, bool)
            for k in range(1, w + 1):
                if not hrel[k]:
                    base_cfg &= (y[k] == 0)
            for k in range(1, w):
                if k >= js:
                    base_cfg &= (g[k] == 0)
            if pb.refl:
                base_cfg &= ~flip
            np.add.at(owner, pos[base_cfg], 1)
    return out, owner


# ------------------------------------------------------------------------------------------------------------- T3
def build_ref_data(pb, cls, sp, A, ref, look):
    """arrays for the independent operator; weights from exact rationals, rounded to nearest"""
    Ng, Ny, nLY = pb.Ng, pb.Ny, pb.nLY
    I = cls['iv']
    import mpmath

    def mid(x):
        return float((mpmath.mpf(x._mpi_[0]) + mpmath.mpf(x._mpi_[1])) / 2)
    pg = np.array([mid(I['pg'][a]) for a in range(Ng)])
    u = I['u']
    width = Ny // nLY
    pc = np.zeros((nLY, Ny))
    pl = np.zeros(nLY)
    for l in range(nLY):
        lo, hi = l * width, (l + 1) * width
        pcell = Fraction(u[hi]) - Fraction(u[lo])
        pl[l] = float(pcell)
        for b in range(lo, hi):
            pc[l, b] = float((Fraction(u[b + 1]) - Fraction(u[b])) / pcell)
    R = int(ref['R'])
    wl = np.array([[float(x) for x in row] for row in ref['wr_exact']])   # (Ng, R)
    # choices: flattened edge lists
    F = A['F']
    chp = [0]
    che = []           # edges as (i) (every edge ends at w)
    chn = []
    ch_ne = [0]
    for f in range(F):
        for (es, t) in A['choices'][f]:
            for (i, j) in es:
                assert j == 5
                che.append(i)
            ch_ne.append(len(che))
            chn.append(t)
        chp.append(len(chn))
    return dict(pg=pg, pc=pc, pl=pl, wl=wl, chp=np.array(chp, np.int64), che=np.array(che if che else [0], np.int64),
                ch_ne=np.array(ch_ne, np.int64), chn=np.array(chn, np.int64),
                spur_to=np.asarray(A['spur_to'], np.int64), oo=pb.oo.copy(), stab=np.asarray(sp['tab']),
                gam=np.asarray(sp['gam']), soff=np.asarray(sp['soff'], np.int64))


@njit(cache=True)
def ref_operator(w, Ng, Ny, F, nLY, r, rg, Vf, ctab, tab_base, pg, pc, pl, wl, chp, che, ch_ne, chn, spur_to, oo,
                 spos, emax, ke, K, stab, gam, soff, nb, Rout):
    NC = Vf.shape[0]
    R = r * rg
    NYf = Ny * r
    y = np.zeros(w + 1, np.int64)
    g = np.zeros(w + 1, np.int64)
    width = Ny // nLY
    for c in range(NC):
        x = c
        for k in range(1, w + 1):
            y[k] = x % Ny
            x //= Ny
            if k <= w - 1:
                g[k] = x % Ng
                x //= Ng
        for f in range(F):
            f2 = spur_to[f]
            for l in range(nLY):
                tot = 0.0
                nlam = R if oo[f] == 1 else 1
                for lam in range(nlam):
                    wlam = wl[g[w - 1], lam] if oo[f] == 1 else 1.0
                    psi = lam // rg
                    phi = lam % rg
                    for l2 in range(nLY):
                        for a in range(Ng):
                            for b in range(l * width, (l + 1) * width):
                                wt = wlam * pl[l2] * pg[a] * pc[l, b]
                                g[0] = a
                                y[0] = b
                                # next configuration: y'_1 = b, g'_1 = a, y'_k = y_{k-1}, g'_k = g_{k-1}
                                cn = 0
                                for k in range(w, 1, -1):
                                    cn = cn * Ny + y[k - 1]
                                    cn = cn * Ng + g[k - 2]
                                cn = cn * Ny + b
                                best = np.inf
                                best2 = np.inf
                                for which in range(2):
                                    fh = f if which == 0 else f2
                                    if fh < 0:
                                        continue
                                    for q in range(chp[fh], chp[fh + 1]):
                                        cst = 0.0
                                        for t in range(ch_ne[q], ch_ne[q + 1]):
                                            i = che[t]
                                            k = w - i
                                            inner = 0
                                            mult = 1
                                            for m in range(i, w - 1):
                                                inner += g[m] * mult
                                                mult *= Ng
                                            NI = 1
                                            for _ in range(k - 1):
                                                NI *= Ng
                                            gLf = g[w - 1] * rg + phi
                                            yf = y[w] * r + psi
                                            cst += ctab[tab_base[k] + ((gLf * NYf + yf) * NI + inner) * Ny + y[i]]
                                        v = cst + Vf[cn, chn[q], l2]
                                        if which == 0:
                                            if v < best:
                                                best = v
                                        else:
                                            if v < best2:
                                                best2 = v
                                th = best
                                if f2 >= 0:
                                    # own spur row: direction of the designated point (present spos), extension
                                    bd = y[spos]
                                    dr = 0
                                    if bd < ke:
                                        dr = -1
                                    elif bd >= Ny - ke:
                                        dr = 1
                                    if dr != 0:
                                        e = 0
                                        while e < emax:
                                            bo = y[spos - 1 - e]
                                            do = 0
                                            if bo < ke:
                                                do = -1
                                            elif bo >= Ny - ke:
                                                do = 1
                                            if do == dr:
                                                break
                                            e += 1
                                        code = 0
                                        for ii in range(e + 1):
                                            code = code * Ng + g[spos - 1 - ii]
                                        bidx = bd if dr < 0 else ke + (Ny - 1 - bd)
                                        row = (soff[e] + code) * nb + bidx
                                        d = best - best2
                                        J = 0
                                        for jj in range(1, K + 1):
                                            if gam[jj] < d:
                                                J = jj
                                        if J > 0:
                                            tj = stab[row, J, 0] * best + stab[row, J, 1] * best2 + stab[row, J, 2]
                                            if tj < th:
                                                th = tj
                                tot += wt * th
                Rout[c, f, l] = tot - Vf[c, f, l]


def t3_operator(Ng, Ny, LY, r, rg, scales=(0.5, 3.0, 20.0), seed=1, lump=True, refl=True, finer=False):
    cls, sp, A, ref, look, pb = setup(Ng, Ny, LY, r, rg, lump=lump, refl=refl, finer=finer)
    D = build_ref_data(pb, cls, sp, A, ref, look)
    res = {}
    ok = True
    rng = np.random.default_rng(seed)
    t2ok = None
    for sc in scales:
        V = (rng.random(pb.NV) * sc).astype(np.float32)
        Vf, owner = expand_numpy(pb, V)
        Vk = pb.expand(V)
        if t2ok is None:
            t2ok = bool(np.array_equal(Vf, Vk)) and bool(np.all(owner == 1))
        Rref = np.empty((pb.NC, pb.F, pb.nLY))
        ref_operator(5, Ng, Ny, pb.F, pb.nLY, pb.r, pb.rg, Vf.astype(np.float64), pb.ctab, pb.tab_base, D['pg'],
                     D['pc'], D['pl'], D['wl'], D['chp'], D['che'], D['ch_ne'], D['chn'], D['spur_to'], D['oo'],
                     2, 1, int(sp['ke']), int(sp['K']), D['stab'], D['gam'], D['soff'], int(sp['nb']), Rref)
        Rver = pb.residual_full(V, True)
        Rflt = pb.residual_full(V, False)
        dver = float(np.max(np.abs(Rver - Rref)))
        dflt = float(np.max(np.abs(Rflt - Rref)))
        below = float(np.min(Rver - Rref))
        g1, m1 = rs_engine.verified_pass(pb, V, vmode=1)
        g2, m2 = rs_engine.verified_pass(pb, V, vmode=2)
        t4 = (g1 == g2) and (m1 == m2) and (g1 == float(Rver.max()))
        res['scale_%g' % sc] = dict(max_abs_verified_minus_ref=dver, max_abs_float_minus_ref=dflt,
                                    min_verified_minus_ref=below, g_vmode1=g1, g_vmode2=g2, T4=bool(t4))
        ok = ok and dver <= 1e-9 and dflt <= 1e-9 and below >= -1e-12 and t4
    res['T2_layout'] = t2ok
    ok = ok and t2ok
    res['states'] = pb.nstates
    res['stored'] = pb.NV
    return ok, res


def t6_spans(Ng, Ny):
    """tables through build_cost_tables_ref_spans with separately made (6, 16) data for every span = original"""
    out = {}
    ok = True
    for r in (1, 2):
        cls = rs_classes.make_classes(H, Ng, Ny, 'eq', 'eq', sub=6, tail=16)
        A = ub_automaton.build('late', 5, spos=2)
        ref = rs_classes.make_refine(cls, r, 1)
        c0, b0, n0 = rs_engine.build_cost_tables_ref(A, cls, ref)
        span = {}
        for k in range(1, 6):
            ck = rs_classes.make_classes(H, Ng, Ny, 'eq', 'eq', sub=6, tail=16)
            span[k] = (ck, rs_classes.make_refine(ck, r, 1))
        c1, b1, n1 = rs_engine.build_cost_tables_ref_spans(A, cls, ref, span)
        eq = bool(np.array_equal(c0, c1) and np.array_equal(b0, b1) and np.array_equal(n0, n1))
        # the finer tables: same layout, every entry below the (6, 16) entry
        sf = rs_classes.make_span_classes(cls, rs_classes.FINER_SUB, rs_classes.FINER_TAIL, r, 1)
        c2, b2, n2 = rs_engine.build_cost_tables_ref_spans(A, cls, ref, sf)
        same_layout = bool(np.array_equal(b0, b2) and np.array_equal(n0, n2) and c0.shape == c2.shape)
        below = int(np.sum(c2 <= c0))
        out['r%d' % r] = dict(spans_616_equal_original=eq, finer_same_layout=same_layout,
                              finer_entries_le_616=below, entries=int(c0.size),
                              finer_minus_616_min=float((c2 - c0).min()), finer_minus_616_max=float((c2 - c0).max()))
        ok = ok and eq and same_layout
    return ok, out


def main():
    Ng = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    Ny = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    rest = [x for x in sys.argv[3:] if x != '--noT1']
    scheds = rest if rest else ['1,1,1', '2,1,1', '1,2,1', '2,2,1', '2,3,1', '2,2,2']
    log = os.path.join(HERE, 'logs', 'tests.jsonl')
    allok = True
    t0 = time.time()
    noT1 = '--noT1' in sys.argv
    if noT1:
        ok1, o1 = True, {'skipped': True}
    else:
        ok1, o1 = t1_tables(Ng, Ny)
    line = dict(test='T1', grid='%dx%d' % (Ng, Ny), ok=bool(ok1), when=time.strftime('%Y-%m-%d %H:%M:%S'), **o1)
    print(json.dumps(line), flush=True)
    with open(log, 'a') as fh:
        fh.write(json.dumps(line) + '\n')
    allok = allok and ok1
    ok6, o6 = t6_spans(Ng, Ny)
    line = dict(test='T6', grid='%dx%d' % (Ng, Ny), ok=bool(ok6), when=time.strftime('%Y-%m-%d %H:%M:%S'), **o6)
    print(json.dumps(line), flush=True)
    with open(log, 'a') as fh:
        fh.write(json.dumps(line) + '\n')
    allok = allok and ok6
    for s in scheds:
        parts = s.split(',')
        LY, r, rg = int(parts[0]), int(parts[1]), int(parts[2])
        lump = not (len(parts) > 3 and 'nolump' in parts[3:])
        refl = not (len(parts) > 3 and 'norefl' in parts[3:])
        finer = len(parts) > 3 and 'finer' in parts[3:]
        ts = time.time()
        ok, res = t3_operator(Ng, Ny, LY, r, rg, lump=lump, refl=refl, finer=finer)
        line = dict(test='T2T3T4', grid='%dx%d' % (Ng, Ny), LY=LY, r=r, rg=rg, lump=lump, refl=refl, finer=finer,
                    boundscheck=os.environ.get('NUMBA_BOUNDSCHECK', ''), ok=bool(ok),
                    sec=round(time.time() - ts, 1), when=time.strftime('%Y-%m-%d %H:%M:%S'), **res)
        print(json.dumps(line), flush=True)
        with open(log, 'a') as fh:
            fh.write(json.dumps(line) + '\n')
        allok = allok and ok
    print('ALL PASS' if allok else 'FAILURES', 'in %.1f s' % (time.time() - t0), flush=True)
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
