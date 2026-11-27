"""
ub_engine.py

Value iteration and verified certificate for the strip rules of ub_automaton.py with the classes of
ub_classes.py.

State.  s = (f, c): f a live frontier state, c the class configuration of the window,
    c = encode(y_w, g_{w-1}, y_{w-1}, g_{w-2}, ..., g_1, y_1)     (mixed radix, y_1 least significant),
where y_k is the height class of window position k (1 = newest) and g_k the class of the gap between the
positions k and k+1.  With P = Ng*Ny the number of configurations is NC = Ny*P^(w-1).
A new gap class a and a new height class b arrive with probability p_a*pi_b.  The next configuration is
    c' = L*P + a*Ny + b,   L = c mod NL,   NL = Ny*P^(w-2)        (L drops y_w and g_{w-1}),
so the values V(f', c') for all (a, b) form one contiguous block of length P for every f'.
The table V has shape (NC, F), so the values of all frontier states of one configuration are adjacent in
memory; it may be float32 or float64.

Cost of an edge (i, j) of present points (0 = new point, k = window position k), span k = j - i:
    cost = sqrt( (sum of the class means of the gaps i..j-1)^2 + sum of their class variances
                 + (difference of the class midpoints of the heights i and j)^2 + sum of the two variances ),
an upper bound of the conditional expected length given all classes (Jensen).  Table for span k:
    T_k[ ((rest*Ny + y_j)*Ng + gap_i)*Ny + y_i ],   rest = sum_{m=i+1}^{j-1} gap_m * Ng^(m-i-1),
with gap_0 = a and y_0 = b.  All entries are rounded upward (every operation is followed by np.nextafter).
With sub-classes (see ub_classes.py) the entry is the weighted sum over the sub-class combinations of the same
expression with the moments of the sub-classes, the weights being upper bounds of the conditional
probabilities of the combinations; this is still an upper bound of the conditional expected length given the
classes, and it is smaller.

Cost of a choice = sum of the costs of its edges, added in the order of the automaton table (edges between
window points first), each addition followed by nextafter in the verified pass, in the simulation and in the
closure computations.

Certificate.  For a table V >= 0 and every state s
    r(s) = sum_{a,b} p_a pi_b min_choices [ cost(choice) + V(next) ] - V(s).
verified_pass returns a double g >= max_s r(s) computed with upward rounding:
  * m(a,b) = nextafter( min_choices fl(cost_up + V(next)) ): the step to the next double is taken after the
    minimum; this equals the minimum of the stepped sums because nextafter is nondecreasing;
  * the weights are upper bounds of p_a*pi_b; the weighted sum is accumulated with nextafter after every
    multiplication and addition (all terms are >= 0 because V >= 0, so larger weights give a larger sum);
  * r = nextafter(sum - V(s)); V(s) is read as an exact number (a float32 entry converts exactly to a double).
The value iteration itself is ordinary floating point (float32 arithmetic when the table is float32); its
result enters the proof only as the table V.

Spur choices (this copy of the engine; see draft_spur.tex).  With spur tables (ub_classes.make_spur) the
designated present point spos may be removed from the path when it is isolated.  For a frontier state f with
spur_to[f] = f2 >= 0 and a pair (a, b) let
    A = min over the choices of f  of [ cost + V(next) ],     B = min over the choices of f2 of [ cost + V(next) ].
The rule spurs the designated point when its spur class is at most J, and then takes the minimising choice of
f2; otherwise it takes the minimising choice of f.  The term of (a, b) in r(s) is
    theta = (1 - R_J) A + R_J B + S_J
with the numbers R_J, S_J of the row of the spur tables that belongs to the classes of the window and to a.
Every J in 0..K gives a rule, so the choice of J needs no proof; the engine takes the number of thresholds
below A - B.  In the verified pass
    theta_up = up( up( up(t0*up(A)) + up(t1*up(B)) ) + t2 ),     t0 >= 1 - R_J, t1 >= R_J, t2 >= S_J,
and the pass uses min(theta_up, up(A)); the second number is the bound for J = 0.  Without spur tables, and for
the states with spur_to[f] < 0, every operation is the same as in the engine without spurs.
"""
import math
import time

import numpy as np
from numba import njit, prange


@njit(inline='always')
def up(x):
    return np.nextafter(x, np.inf)


# --------------------------------------------------------------------------------------------- spur helpers
@njit(inline='always')
def spur_dir(b, Ny, ke):
    """direction of a height class: -1 lower neighbouring strip, +1 upper neighbouring strip, 0 no spur"""
    if b < ke:
        return -1
    if b >= Ny - ke:
        return 1
    return 0


@njit(cache=True)
def spur_ext(spos, emax, ke, Ny, yd):
    """number of extension pieces of the designated present point spos: the largest e <= emax such that the
    e points after it (present points spos-1, ..., spos-e) have a direction different from its own"""
    dr = spur_dir(yd[spos], Ny, ke)
    e = 0
    while e < emax and spur_dir(yd[spos - 1 - e], Ny, ke) != dr:
        e += 1
    return e


@njit(cache=True)
def spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb):
    """row of the spur tables for the designated present point spos, or -1 if its height class has no spur.
    gd[k] = class of the gap between the present points k and k+1 (k >= 1), a = class of the new gap (between
    the present points 0 and 1), yd[k] = height class of the present point k >= 1."""
    b = yd[spos]
    dr = spur_dir(b, Ny, ke)
    if dr == 0:
        return -1
    e = spur_ext(spos, emax, ke, Ny, yd)
    code = 0
    for i in range(e + 1):
        k = spos - 1 - i
        if k == 0:
            code = code * Ng + a
        else:
            code = code * Ng + gd[k]
    if dr < 0:
        bidx = b
    else:
        bidx = ke + (Ny - 1 - b)
    return (soff[e] + code) * nb + bidx


@njit(inline='always')
def spur_level(d, K, c0, step, gam):
    """number of thresholds gam[1..K] below d (float arithmetic; every value in 0..K gives a valid rule)"""
    if not (d > gam[1]):
        return 0
    J = int((d - c0) / step)
    if J > K:
        J = K
    if J < 1:
        J = 1
    while J > 1 and gam[J] >= d:
        J -= 1
    while J < K and gam[J + 1] < d:
        J += 1
    return J


@njit(inline='always')
def spur_decision(A, B, row, K, c0, step, gam, stab):
    """the level J of the certified rule (0 = no spur) and the upper bound theta_up of its term;
    A, B doubles (float minima of cost_up + V(next) for the frontier and for the frontier after the spur)"""
    au = up(A)
    if row < 0:
        return 0, au
    J = spur_level(A - B, K, c0, step, gam)
    if J == 0:
        return 0, au
    th = up(up(up(stab[row, J, 0] * au) + up(stab[row, J, 1] * up(B))) + stab[row, J, 2])
    if th < au:
        return J, th
    return 0, au


@njit(inline='always')
def spur_theta(A, B, row, K, c0, step, gam, stab):
    """float value of the term (no outward rounding), for the value iteration and the float pass"""
    if row < 0:
        return A
    J = spur_level(A - B, K, c0, step, gam)
    if J == 0:
        return A
    th = stab[row, J, 0] * A + stab[row, J, 1] * B + stab[row, J, 2]
    if th < A:
        return th
    return A


# --------------------------------------------------------------------------------------------- cost tables
@njit(cache=True)
def decode_rest(rest, k, Ng, digs):
    r = rest
    for j in range(1, k):
        digs[j] = r % Ng
        r //= Ng


@njit(parallel=True, cache=True)
def _fill_span(k, Ng, Ny, m, nsg, gsm, gsv, gsw, dms, yvs, out, base0):
    """
    Table of span k with sub-classes.  Entry for the gap classes (c_1..c_k) and the height classes (yn, yf):
        sum over gap sub-classes (i_1..i_k) and height sub-intervals (u, v) of
            prod_j gsw[c_j,i_j] * m^-2 *
            sqrt( (sum_j gsm[c_j,i_j])^2 + sum_j gsv[c_j,i_j] + dms[yn,u,yf,v]^2 + yvs[yn,u] + yvs[yf,v] ),
    every operation followed by nextafter upward.  Equal values of the height part are merged with their
    multiplicity.
    """
    nrest = 1
    for _ in range(k - 1):
        nrest *= Ng
    mm = m * m
    maxn = 1
    for a in range(Ng):
        if nsg[a] > maxn:
            maxn = nsg[a]
    maxcomb = 1
    for _ in range(k):
        maxcomb *= maxn
    for rest in prange(nrest):
        digs = np.empty(k, np.int64)
        decode_rest(rest, k, Ng, digs)
        X = np.empty(maxcomb, np.float64)
        Wt = np.empty(maxcomb, np.float64)
        D = np.empty(mm, np.float64)
        Dv = np.empty(mm, np.float64)
        Dw = np.empty(mm, np.float64)
        idx = np.empty(k, np.int64)
        for gn in range(Ng):
            digs[0] = gn
            ncomb = 1
            for j in range(k):
                ncomb *= nsg[digs[j]]
                idx[j] = 0
            for t in range(ncomb):
                Ms = 0.0
                Vs = 0.0
                wt = 1.0
                for j in range(k):
                    Ms = up(Ms + gsm[digs[j], idx[j]])
                    Vs = up(Vs + gsv[digs[j], idx[j]])
                    wt = up(wt * gsw[digs[j], idx[j]])
                X[t] = up(up(Ms * Ms) + Vs)
                Wt[t] = wt
                j = 0
                while j < k:
                    idx[j] += 1
                    if idx[j] < nsg[digs[j]]:
                        break
                    idx[j] = 0
                    j += 1
            for yf in range(Ny):
                for yn in range(Ny):
                    for u in range(m):
                        for v in range(m):
                            dy = dms[yn, u, yf, v]
                            D[u * m + v] = up(up(dy * dy) + up(yvs[yn, u] + yvs[yf, v]))
                    D.sort()
                    nd = 0
                    for z in range(mm):
                        if nd > 0 and D[z] == Dv[nd - 1]:
                            Dw[nd - 1] += 1.0
                        else:
                            Dv[nd] = D[z]
                            Dw[nd] = 1.0
                            nd += 1
                    for z in range(nd):
                        Dw[z] = up(Dw[z] / mm)          # multiplicity / m^2, rounded upward
                    acc = 0.0
                    for t in range(ncomb):
                        xt = X[t]
                        inner = 0.0
                        for z in range(nd):
                            inner = up(inner + up(Dw[z] * up(math.sqrt(up(xt + Dv[z])))))
                        acc = up(acc + up(Wt[t] * inner))
                    out[base0 + ((rest * Ny + yf) * Ng + gn) * Ny + yn] = acc


def build_cost_tables(A, cls):
    """returns (ctab, tab_base): ctab is one array with the tables of all spans that occur; tab_base[k] is the
    offset of the table of span k (or -1)"""
    w = A['w']
    Ng, Ny = cls['Ng'], cls['Ny']
    m = int(cls['sub'])
    spans = sorted(set(int(j - i) for i, j in zip(A['pair_i'], A['pair_j'])))
    tab_base = -np.ones(w + 2, dtype=np.int64)
    tot = 0
    for k in spans:
        tab_base[k] = tot
        tot += Ng ** k * Ny * Ny
    ctab = np.empty(max(tot, 1), dtype=np.float64)
    for name in ('gsm_up', 'gsv_up', 'gsw_up', 'dms_up', 'yvs_up'):
        if not (np.all(np.isfinite(cls[name])) and np.all(cls[name] >= 0.0)):
            raise ValueError('class data must be finite and >= 0')
    for k in spans:
        _fill_span(k, Ng, Ny, m, cls['nsg'], cls['gsm_up'], cls['gsv_up'], cls['gsw_up'], cls['dms_up'],
                   cls['yvs_up'], ctab, tab_base[k])
    return ctab, tab_base


def weights_up(cls):
    """upper bounds of p_a*pi_b, index a*Ny + b"""
    Ng, Ny = cls['Ng'], cls['Ny']
    wab = np.empty(Ng * Ny)
    for a in range(Ng):
        for b in range(Ny):
            wab[a * Ny + b] = np.nextafter(cls['pg_up'][a] * cls['py_up'][b], np.inf)
    return wab


def sizes(w, Ng, Ny):
    P = Ng * Ny
    if w == 1:
        return 1, Ny, Ny            # NL, NH, NC
    NL = Ny * P ** (w - 2)
    return NL, P, NL * P


# --------------------------------------------------------------------------------------------- sweep kernels
@njit(cache=True)
def decode_low(L, w, Ng, Ny, gd, yd):
    """digits of the low group L = encode(y_{w-1}, g_{w-2}, ..., g_1, y_1): fills yd[1..w-1], gd[1..w-2]"""
    r = L
    for k in range(1, w):
        yd[k] = r % Ny
        r //= Ny
        if k <= w - 2:
            gd[k] = r % Ng
            r //= Ng


@njit(cache=True)
def n_low(w, Ng, Ny):
    P = Ng * Ny
    if w == 1:
        return 1, Ny
    NL = Ny
    for _ in range(w - 2):
        NL *= P
    return NL, P


@njit(fastmath=True, cache=True)
def wsum(wab, minv, P):
    """sum of wab*minv in double precision; fastmath lets the compiler reorder the additions (float pass and
    value iteration only, never the verified pass)"""
    s = 0.0
    for ab in range(P):
        s += wab[ab] * minv[ab]
    return s


@njit(parallel=True, cache=True)
def sweep_kernel(w, Ng, Ny, F, V, Vnew, do_write, shift, verified,
                 ctab, tab_base, pair_i, pair_j, es_n, es_ns, es_buf, nbuf, es_p, ch_ptr, ch_es, ch_next, wab,
                 spos, emax, ke, K, c0, step, gam, stab, soff, nb, spur_to,
                 rmin_L, rmax_L, vmin_L):
    """
    One pass over all states.  r(s) = (TV)(s) - V(s); rmin_L[L], rmax_L[L] receive the minimum and maximum of r
    over the states of the low group L.  If do_write, Vnew(s) = (TV)(s) - shift and vmin_L[L] is the minimum of
    the written values.  If verified, the pass uses upward rounding as described in the module docstring and
    rmax_L holds upper bounds; ctab must then be the float64 table.
    The working precision of the minimisation is the dtype of ctab.
    """
    P = Ng * Ny
    npairs = pair_i.shape[0]
    nes = es_n.shape[0]
    NL, NH = n_low(w, Ng, Ny)
    nbf = nbuf if nbuf > 0 else 1
    for L in prange(NL):
        gd = np.zeros(w + 1, np.int64)
        yd = np.zeros(w + 1, np.int64)
        decode_low(L, w, Ng, Ny, gd, yd)
        Vn = np.empty((F, P), ctab.dtype)
        if w == 1:
            for f in range(F):
                for a in range(Ng):
                    for b in range(Ny):
                        Vn[f, a * Ny + b] = V[b, f]
        else:
            base = L * P
            for ab in range(P):
                for f in range(F):
                    Vn[f, ab] = V[base + ab, f]
        psc = np.zeros(npairs, np.float64)
        poff = np.zeros(npairs, np.int64)
        sc = np.zeros(nes, ctab.dtype)
        ec = np.empty((nbf, P), ctab.dtype)
        MA = np.empty((F, P), ctab.dtype)
        tv = np.empty(P, ctab.dtype)
        rowa = -np.ones(Ng, np.int64)
        lmin = np.inf
        lmax = -np.inf
        lnan = False
        lvmin = np.inf
        for hi in range(NH):
            if w == 1:
                yd[1] = hi
                c = hi
            else:
                yd[w] = hi // Ng
                gd[w - 1] = hi % Ng
                c = hi * NL + L
            for p in range(npairs):
                i = pair_i[p]
                j = pair_j[p]
                rest = 0
                mult = 1
                for m in range(i + 1, j):
                    rest += gd[m] * mult
                    mult *= Ng
                off = tab_base[j - i] + (rest * Ny + yd[j]) * P
                if i == 0:
                    poff[p] = off
                else:
                    psc[p] = ctab[off + gd[i] * Ny + yd[i]]
            for e in range(nes):
                n = es_n[e]
                ns = es_ns[e]
                s0 = 0.0
                if ns > 0:
                    s0 = psc[es_p[e, 0]]
                    for t in range(1, ns):
                        if verified:
                            s0 = up(s0 + psc[es_p[e, t]])
                        else:
                            s0 = s0 + psc[es_p[e, t]]
                sc[e] = s0
                k = es_buf[e]
                if k >= 0:
                    o1 = poff[es_p[e, ns]]
                    if ns > 0:
                        if verified:
                            for ab in range(P):
                                ec[k, ab] = up(s0 + ctab[o1 + ab])
                        else:
                            for ab in range(P):
                                ec[k, ab] = sc[e] + ctab[o1 + ab]
                    else:
                        for ab in range(P):
                            ec[k, ab] = ctab[o1 + ab]
                    for t in range(ns + 1, n):
                        o2 = poff[es_p[e, t]]
                        if verified:
                            for ab in range(P):
                                ec[k, ab] = up(ec[k, ab] + ctab[o2 + ab])
                        else:
                            for ab in range(P):
                                ec[k, ab] = ec[k, ab] + ctab[o2 + ab]
            for f in range(F):
                minv = MA[f]
                q0 = ch_ptr[f]
                q1 = ch_ptr[f + 1]
                for q in range(q0, q1):
                    e = ch_es[q]
                    vrow = Vn[ch_next[q]]
                    k = es_buf[e]
                    if es_n[e] == es_ns[e]:
                        cs = sc[e]
                        if q == q0:
                            for ab in range(P):
                                minv[ab] = cs + vrow[ab]
                        else:
                            for ab in range(P):
                                minv[ab] = min(minv[ab], cs + vrow[ab])
                    elif k < 0:
                        o1 = poff[es_p[e, 0]]
                        crow = ctab[o1:o1 + P]
                        if q == q0:
                            for ab in range(P):
                                minv[ab] = crow[ab] + vrow[ab]
                        else:
                            for ab in range(P):
                                minv[ab] = min(minv[ab], crow[ab] + vrow[ab])
                    else:
                        erow = ec[k]
                        if q == q0:
                            for ab in range(P):
                                minv[ab] = erow[ab] + vrow[ab]
                        else:
                            for ab in range(P):
                                minv[ab] = min(minv[ab], erow[ab] + vrow[ab])
            if spos > 0:
                for a in range(Ng):
                    rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)
            for f in range(F):
                minv = MA[f]
                f2 = spur_to[f]
                vs = np.float64(V[c, f])
                if f2 < 0:
                    if verified:
                        s = 0.0
                        for ab in range(P):
                            s = up(s + up(wab[ab] * up(np.float64(minv[ab]))))
                        rr = up(s - vs)
                    else:
                        s = wsum(wab, minv, P)
                        rr = s - vs
                else:
                    m2 = MA[f2]
                    if verified:
                        s = 0.0
                        for a in range(Ng):
                            row = rowa[a]
                            for b in range(Ny):
                                ab = a * Ny + b
                                J, th = spur_decision(np.float64(minv[ab]), np.float64(m2[ab]), row, K, c0, step,
                                                      gam, stab)
                                s = up(s + up(wab[ab] * th))
                        rr = up(s - vs)
                    else:
                        for a in range(Ng):
                            row = rowa[a]
                            for b in range(Ny):
                                ab = a * Ny + b
                                tv[ab] = spur_theta(np.float64(minv[ab]), np.float64(m2[ab]), row, K, c0, step,
                                                    gam, stab)
                        s = wsum(wab, tv, P)
                        rr = s - vs
                if rr < lmin:
                    lmin = rr
                if rr > lmax:
                    lmax = rr
                if rr != rr:
                    lnan = True
                if do_write:
                    val = s - shift
                    Vnew[c, f] = val
                    if val < lvmin:
                        lvmin = val
        rmin_L[L] = lmin
        rmax_L[L] = np.nan if lnan else lmax      # an undefined r(s) makes the maximum undefined
        vmin_L[L] = lvmin


@njit(cache=True)
def sweep_kernel_ref(w, Ng, Ny, F, V, verified, ctab, tab_base, pair_i, pair_j, es_n, es_p,
                     ch_ptr, ch_es, ch_next, wab, spos, emax, ke, K, c0, step, gam, stab, soff, nb, spur_to, R):
    """
    Plain reference implementation (one thread, state by state, no shared buffers): R[c, f] = r(f, c), with
    upward rounding if verified.  Used by the tests to check sweep_kernel.
    """
    npairs = pair_i.shape[0]
    NL, NH = n_low(w, Ng, Ny)
    NC = NL * NH
    gap = np.zeros(w + 1, np.int64)
    hgt = np.zeros(w + 1, np.int64)
    pc = np.zeros(npairs)
    for c in range(NC):
        # decode c = encode(y_w, g_{w-1}, y_{w-1}, ..., g_1, y_1)
        r = c
        for k in range(1, w + 1):
            hgt[k] = r % Ny
            r //= Ny
            if k <= w - 1:
                gap[k] = r % Ng
                r //= Ng
        for f in range(F):
            s = 0.0
            for a in range(Ng):
                for b in range(Ny):
                    gap[0] = a
                    hgt[0] = b
                    # next configuration: encode(y_{w-1}, g_{w-2}, ..., y_1, a, b)
                    cn = 0
                    for k in range(w - 1, 0, -1):
                        cn = cn * Ny + hgt[k]
                        cn = cn * Ng + gap[k - 1]
                    cn = cn * Ny + b
                    for p in range(npairs):
                        i = pair_i[p]
                        j = pair_j[p]
                        rest = 0
                        mult = 1
                        for m in range(i + 1, j):
                            rest += gap[m] * mult
                            mult *= Ng
                        pc[p] = ctab[tab_base[j - i] + ((rest * Ny + hgt[j]) * Ng + gap[i]) * Ny + hgt[i]]
                    best = np.inf
                    for q in range(ch_ptr[f], ch_ptr[f + 1]):
                        e = ch_es[q]
                        n = es_n[e]
                        cst = 0.0
                        if n > 0:
                            cst = pc[es_p[e, 0]]
                            for t in range(1, n):
                                if verified:
                                    cst = up(cst + pc[es_p[e, t]])
                                else:
                                    cst = cst + pc[es_p[e, t]]
                        tv = cst + np.float64(V[cn, ch_next[q]])
                        if tv < best:
                            best = tv
                    f2 = spur_to[f]
                    if f2 >= 0:
                        # the same minimum for the frontier state after the spur of the designated point
                        best2 = np.inf
                        for q in range(ch_ptr[f2], ch_ptr[f2 + 1]):
                            e = ch_es[q]
                            n = es_n[e]
                            cst = 0.0
                            if n > 0:
                                cst = pc[es_p[e, 0]]
                                for t in range(1, n):
                                    if verified:
                                        cst = up(cst + pc[es_p[e, t]])
                                    else:
                                        cst = cst + pc[es_p[e, t]]
                            tv = cst + np.float64(V[cn, ch_next[q]])
                            if tv < best2:
                                best2 = tv
                        row = spur_row(spos, emax, ke, Ng, Ny, gap, hgt, a, soff, nb)
                        if verified:
                            J, th = spur_decision(best, best2, row, K, c0, step, gam, stab)
                            s = up(s + up(wab[a * Ny + b] * th))
                        else:
                            s += wab[a * Ny + b] * spur_theta(best, best2, row, K, c0, step, gam, stab)
                    elif verified:
                        s = up(s + up(wab[a * Ny + b] * up(best)))
                    else:
                        s += wab[a * Ny + b] * best
            if verified:
                R[c, f] = up(s - np.float64(V[c, f]))
            else:
                R[c, f] = s - np.float64(V[c, f])


@njit(parallel=True, cache=True)
def masked_kernel(w, Ng, Ny, F, V, ctab, tab_base, pair_i, pair_j, es_n, es_p,
                  ch_ptr, ch_es, ch_next, wab, spos, emax, ke, K, c0, step, gam, stab, soff, nb, spur_to,
                  mask_in, mask_out, do_image, verified, rmin_L, rmax_L, cnt_L):
    """
    Pass over the states with mask_in = 1 (ctab must be the float64 table).
    If do_image: mask_out[next state] = 1 for every (a, b), where the next state is the one chosen by the
    certified rule (first minimiser of fl(cost_up + V(next)), same numbers as in the verified pass).  With
    spurs, both next states are marked when the level J of the rule is positive (with and without the spur).
    Also returns per low group the minimum and maximum of r over the masked states (verified rounding if asked)
    and the number of masked states.
    """
    P = Ng * Ny
    npairs = pair_i.shape[0]
    nes = es_n.shape[0]
    NL, NH = n_low(w, Ng, Ny)
    for L in prange(NL):
        gd = np.zeros(w + 1, np.int64)
        yd = np.zeros(w + 1, np.int64)
        decode_low(L, w, Ng, Ny, gd, yd)
        Vn = np.empty((F, P), np.float64)
        if w == 1:
            for f in range(F):
                for a in range(Ng):
                    for b in range(Ny):
                        Vn[f, a * Ny + b] = V[b, f]
        else:
            base = L * P
            for ab in range(P):
                for f in range(F):
                    Vn[f, ab] = V[base + ab, f]
        pc = np.empty((npairs, P), np.float64)
        ec = np.empty((nes, P), np.float64)
        MA = np.empty((F, P), np.float64)
        AF = np.empty((F, P), np.int64)
        rowa = -np.ones(Ng, np.int64)
        lmin = np.inf
        lmax = -np.inf
        lnan = False
        lcnt = 0
        for hi in range(NH):
            if w == 1:
                yd[1] = hi
                c = hi
            else:
                yd[w] = hi // Ng
                gd[w - 1] = hi % Ng
                c = hi * NL + L
            anyin = False
            for f in range(F):
                if mask_in[c, f] != 0:
                    anyin = True
            if not anyin:
                continue
            for p in range(npairs):
                i = pair_i[p]
                j = pair_j[p]
                rest = 0
                mult = 1
                for m in range(i + 1, j):
                    rest += gd[m] * mult
                    mult *= Ng
                off = tab_base[j - i] + (rest * Ny + yd[j]) * P
                if i == 0:
                    for ab in range(P):
                        pc[p, ab] = ctab[off + ab]
                else:
                    v = ctab[off + gd[i] * Ny + yd[i]]
                    for ab in range(P):
                        pc[p, ab] = v
            for e in range(nes):
                n = es_n[e]
                if n == 0:
                    for ab in range(P):
                        ec[e, ab] = 0.0
                else:
                    p0 = es_p[e, 0]
                    for ab in range(P):
                        ec[e, ab] = pc[p0, ab]
                    for t in range(1, n):
                        p1 = es_p[e, t]
                        for ab in range(P):
                            ec[e, ab] = up(ec[e, ab] + pc[p1, ab])
            for f in range(F):
                if mask_in[c, f] == 0 and spos == 0:
                    continue
                minv = MA[f]
                argf = AF[f]
                q0 = ch_ptr[f]
                q1 = ch_ptr[f + 1]
                e = ch_es[q0]
                f2 = ch_next[q0]
                for ab in range(P):
                    minv[ab] = ec[e, ab] + Vn[f2, ab]
                    argf[ab] = f2
                for q in range(q0 + 1, q1):
                    e = ch_es[q]
                    f2 = ch_next[q]
                    for ab in range(P):
                        t = ec[e, ab] + Vn[f2, ab]
                        if t < minv[ab]:
                            minv[ab] = t
                            argf[ab] = f2
            if spos > 0:
                for a in range(Ng):
                    rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)
            for f in range(F):
                if mask_in[c, f] == 0:
                    continue
                lcnt += 1
                minv = MA[f]
                argf = AF[f]
                fs = spur_to[f]
                vs = np.float64(V[c, f])
                if do_image:
                    if w == 1:
                        for ab in range(P):
                            mask_out[ab % Ny, argf[ab]] = 1
                    else:
                        base = L * P
                        for ab in range(P):
                            mask_out[base + ab, argf[ab]] = 1
                if fs < 0:
                    if verified:
                        s = 0.0
                        for ab in range(P):
                            s = up(s + up(wab[ab] * up(minv[ab])))
                        rr = up(s - vs)
                    else:
                        s = 0.0
                        for ab in range(P):
                            s += wab[ab] * minv[ab]
                        rr = s - vs
                else:
                    s = 0.0
                    base = L * P
                    for ab in range(P):
                        row = rowa[ab // Ny]
                        J, th = spur_decision(minv[ab], MA[fs, ab], row, K, c0, step, gam, stab)
                        if do_image and J > 0:
                            mask_out[base + ab, AF[fs, ab]] = 1
                        if verified:
                            s = up(s + up(wab[ab] * th))
                        else:
                            s += wab[ab] * spur_theta(minv[ab], MA[fs, ab], row, K, c0, step, gam, stab)
                    if verified:
                        rr = up(s - vs)
                    else:
                        rr = s - vs
                if rr < lmin:
                    lmin = rr
                if rr > lmax:
                    lmax = rr
                if rr != rr:
                    lnan = True
        rmin_L[L] = lmin
        rmax_L[L] = np.nan if lnan else lmax      # an undefined r(s) makes the maximum undefined
        cnt_L[L] = lcnt


# --------------------------------------------------------------------------------------------- drivers
class Problem:
    """tables of one case (rule, w, classes)"""

    def __init__(self, A, cls, spur=None):
        """spur: None, or the dict of ub_classes.make_spur for the same classes; the automaton A must then be
        built with the same designated index spos.  The constructor refuses spur tables whose entries h, Ng, Ny,
        ggrid and ygrid, stored by make_spur, differ from those of cls."""
        self.A = A
        self.cls = cls
        self.spur = spur
        self.w = A['w']
        self.Ng = cls['Ng']
        self.Ny = cls['Ny']
        self.F = A['F']
        self.P = self.Ng * self.Ny
        self.NL, self.NH, self.NC = sizes(self.w, self.Ng, self.Ny)
        self.nstates = self.F * self.NC
        t0 = time.time()
        c0 = time.process_time()
        self.ctab, self.tab_base = build_cost_tables(A, cls)
        self.sec_tables = time.time() - t0
        self.cpu_tables = time.process_time() - c0
        self.ctab32 = None
        self.wab = weights_up(cls)
        if spur is None:
            if int(A.get('spos', 0)) != 0:
                raise ValueError('the automaton has spur transitions but no spur tables were given')
            self.sp = (0, 0, 0, 0, 0.0, 1.0, np.zeros(2), np.zeros((1, 1, 3)), np.zeros(2, dtype=np.int64), 1,
                       -np.ones(self.F, dtype=np.int64))
        else:
            if self.w < 2:
                raise ValueError('spurs need a window w >= 2')
            # The spur tables depend on the classes only through h, Ng, Ny and the two grids, because sub-classes do
            # not enter them.  make_spur stores these five parameters in its dict.  A value computed with tables for
            # other classes does not prove the certificate inequality for the classes of this case, so such tables
            # are refused (review explore/spur_rev_code/REPORT.md, finding 1).
            for key in ('h', 'Ng', 'Ny', 'ggrid', 'ygrid'):
                if key not in spur or key not in cls or not (spur[key] == cls[key]):
                    raise ValueError('spur tables were made for other classes (%s: tables %r, classes %r)'
                                     % (key, spur.get(key), cls.get(key)))
            if int(A.get('spos', 0)) != int(spur['spos']) or spur['spos'] < 1:
                raise ValueError('automaton and spur tables use different designated points')
            if spur['tab'].shape != (spur['nrow'], spur['K'] + 1, 3):
                raise ValueError('spur tables have the wrong shape')
            if not (spur['emax'] <= spur['spos'] - 1 and 2 * spur['ke'] <= self.Ny):
                raise ValueError('spur parameters out of range')
            if spur['nrow'] != int(spur['soff'][spur['emax'] + 1]) * spur['nb'] or spur['nb'] != 2 * spur['ke']:
                raise ValueError('spur tables do not fit the row layout')
            if int(spur['soff'][spur['emax'] + 1]) != sum(self.Ng ** (e + 1) for e in range(spur['emax'] + 1)):
                raise ValueError('spur tables were made for another number of gap classes')
            self.sp = (int(spur['spos']), int(spur['emax']), int(spur['ke']), int(spur['K']), float(spur['c0_f']),
                       float(spur['step_f']), np.ascontiguousarray(spur['gam'], dtype=np.float64),
                       np.ascontiguousarray(spur['tab'], dtype=np.float64),
                       np.ascontiguousarray(spur['soff'], dtype=np.int64), int(spur['nb']),
                       np.ascontiguousarray(A['spur_to'], dtype=np.int64))
        self.auto = (A['pair_i'], A['pair_j'], A['es_n'], A['es_ns'], A['es_buf'], int(A['nbuf']), A['es_p'],
                     A['ch_ptr'], A['ch_es'], A['ch_next'], self.wab) + self.sp
        self.auto_ref = (A['pair_i'], A['pair_j'], A['es_n'], A['es_p'], A['ch_ptr'], A['ch_es'], A['ch_next'],
                         self.wab) + self.sp

    def sweep(self, V, Vnew, do_write, shift, verified, single=False):
        """single=True: the minimisation runs in float32 (value iteration with a float32 table only)"""
        rmin_L = np.empty(self.NL)
        rmax_L = np.empty(self.NL)
        vmin_L = np.empty(self.NL)
        ctab = self.ctab
        if single:
            if verified:
                raise ValueError('the verified pass runs in double precision')
            if self.ctab32 is None:
                self.ctab32 = self.ctab.astype(np.float32)
            ctab = self.ctab32
        sweep_kernel(self.w, self.Ng, self.Ny, self.F, V, Vnew, do_write, shift, verified, ctab, self.tab_base,
                     *self.auto, rmin_L, rmax_L, vmin_L)
        return float(rmin_L.min()), float(rmax_L.max()), float(vmin_L.min())

    def residual_ref(self, V, verified):
        R = np.empty((self.NC, self.F))
        sweep_kernel_ref(self.w, self.Ng, self.Ny, self.F, V, verified, self.ctab, self.tab_base,
                         *self.auto_ref, R)
        return R


def value_iteration(pb, dtype=np.float64, tol=1e-9, maxsweeps=5000, maxseconds=1e18, V0=None, verbose=False,
                    log=None, single=None, inplace=False):
    """
    Relative value iteration V <- TV - shift.  Stops when max r - min r < tol, or when the span
    max r - min r has not improved during 6 sweeps (float32 tables stall near 1e-6), or at the limits.
    Returns (V, info); V >= 0 with minimum 0.
    inplace=False: two tables (the new table is computed from the old one).
    inplace=True : one table; a sweep overwrites the table while it reads it, so a state may already see new
                   values of other states.  With several threads the result then depends on the timing of the
                   threads.  This halves the memory.  The table is only a candidate for the certificate, and
                   the float pass and the verified pass that follow are exact for whatever table comes out.
                   The values of r printed during the sweeps are then only indications.
    """
    F, NC = pb.F, pb.NC
    V = np.zeros((NC, F), dtype=dtype) if V0 is None else np.array(V0, dtype=dtype)
    Vnew = V if inplace else np.empty((NC, F), dtype=dtype)
    if single is None:
        single = (dtype == np.float32)
    shift = 0.0
    t0 = time.time()
    c0 = time.process_time()
    hist = []
    rmin = rmax = float('nan')
    sweeps = 0
    best_span = float('inf')
    since_best = 0
    for it in range(1, maxsweeps + 1):
        rmin, rmax, vmin = pb.sweep(V, Vnew, True, shift, False, single=single)
        V, Vnew = Vnew, V
        sweeps = it
        if inplace:
            # one table: the shift follows the estimate of the chain value only (recentring by the minimum
            # of a table that mixes old and new values makes the iteration unstable)
            shift = 0.5 * (rmin + rmax)
        else:
            # the written table is TV - old shift with minimum vmin; the next shift recentres it near 0
            shift = vmin + 0.5 * (rmin + rmax)
        el = time.time() - t0
        hist.append((it, rmin, rmax, el))
        if verbose or log is not None:
            msg = 'sweep %4d  r in [%.12f, %.12f]  span %.3e  %.1fs' % (it, rmin, rmax, rmax - rmin, el)
            if verbose:
                print(msg, flush=True)
            if log is not None:
                log.write(msg + '\n')
                log.flush()
        span = rmax - rmin
        if span < tol:
            break
        if span < 0.7 * best_span:
            best_span = span
            since_best = 0
        else:
            since_best += 1
            if since_best >= 6 and span < 1e-3:
                break
        if el > maxseconds:
            break
    V -= V.min()
    np.maximum(V, 0, out=V)
    info = {'sweeps': sweeps, 'rmin_last': rmin, 'rmax_last': rmax, 'seconds_vi': time.time() - t0,
            'cpu_vi': time.process_time() - c0, 'hist': hist}
    return V, info


def float_pass(pb, V):
    """float minimum and maximum of r over all states (double precision arithmetic, no outward rounding)"""
    rmin, rmax, _ = pb.sweep(V, V, False, 0.0, False)
    return rmin, rmax


def verified_pass(pb, V):
    """returns g_up >= max_s r(s) (upward rounding) and the minimum over s of the upward-rounded r"""
    if not (V.dtype == np.float32 or V.dtype == np.float64):
        raise ValueError('V must be float32 or float64')
    if V.shape != (pb.NC, pb.F):
        raise ValueError('V has the wrong shape')
    if not np.all(np.isfinite(V)):
        raise ValueError('V must be finite')
    if float(V.min()) < 0.0:
        raise ValueError('V must be >= 0')
    for name in ('pg_up', 'py_up'):
        if not (np.all(np.isfinite(pb.cls[name])) and np.all(pb.cls[name] >= 0.0)):
            raise ValueError('class data must be finite and >= 0')
    if not (np.all(np.isfinite(pb.ctab)) and np.all(pb.ctab >= 0.0) and np.all(pb.wab >= 0.0)):
        raise ValueError('cost tables must be finite and >= 0')
    if not (np.all(np.isfinite(pb.sp[7])) and np.all(pb.sp[7] >= 0.0)):
        raise ValueError('spur tables must be finite and >= 0')
    rmin, rmax, _ = pb.sweep(V, V, False, 0.0, True)
    if not math.isfinite(rmax):
        raise ValueError('the verified maximum of r is not a finite number')
    return rmax, rmin


def policy_sets(pb, V, maxiter=10000, verbose=False):
    """
    Closure computations for the certified rule (first minimiser, verified rounding of the costs).
      reach : all states that the rule can reach from the start frontier (any class configuration)
      late  : the states of reach that have arbitrarily long histories inside reach (decreasing iteration of
              the image); this set contains every recurrent state that can be reached from the start.
    Returns dict with the masks, counts, the float min and max of r over 'late' and the verified max over
    'reach' and over 'late'.
    """
    F, NC, NL = pb.F, pb.NC, pb.NL
    A = pb.A
    args = (pb.ctab, pb.tab_base) + pb.auto_ref
    d1 = np.empty(NL)
    d2 = np.empty(NL)
    cnt = np.empty(NL, dtype=np.int64)
    reach = np.zeros((NC, F), dtype=np.uint8)
    reach[:, A['start']] = 1
    n_prev = int(reach.sum())
    it = 0
    while True:
        it += 1
        out = reach.copy()
        masked_kernel(pb.w, pb.Ng, pb.Ny, F, V, *args, reach, out, True, False, d1, d2, cnt)
        n = int(out.sum())
        reach = out
        if verbose:
            print('  reach iteration %d: %d states' % (it, n), flush=True)
        if n == n_prev or it >= maxiter:
            break
        n_prev = n
    late = reach.copy()
    n_prev = int(late.sum())
    it2 = 0
    while True:
        it2 += 1
        out = np.zeros((NC, F), dtype=np.uint8)
        masked_kernel(pb.w, pb.Ng, pb.Ny, F, V, *args, late, out, True, False, d1, d2, cnt)
        n = int(out.sum())
        late = out
        if verbose:
            print('  image iteration %d: %d states' % (it2, n), flush=True)
        if n == n_prev or it2 >= maxiter:
            break
        n_prev = n
    res = {'n_reach': int(reach.sum()), 'n_late': int(late.sum()), 'iters_reach': it, 'iters_late': it2}
    r1 = np.empty(NL)
    r2 = np.empty(NL)
    none = np.zeros((1, 1), dtype=np.uint8)
    masked_kernel(pb.w, pb.Ng, pb.Ny, F, V, *args, late, none, False, False, r1, r2, cnt)
    res['rmin_late'] = float(r1.min())
    res['rmax_late'] = float(r2.max())
    masked_kernel(pb.w, pb.Ng, pb.Ny, F, V, *args, late, none, False, True, r1, r2, cnt)
    res['g_up_late'] = float(r2.max())
    masked_kernel(pb.w, pb.Ng, pb.Ny, F, V, *args, reach, none, False, True, r1, r2, cnt)
    res['g_up_reach'] = float(r2.max())
    res['reach'] = reach
    res['late'] = late
    return res


# --------------------------------------------------------------------------------------------- simulation
@njit(cache=True)
def simulate_kernel(npoints, seed, h, qf, tf, w, Ng, Ny, F, V, ctab, tab_base, pair_i, pair_j, es_n, es_p,
                    ch_ptr, ch_es, ch_next, start_f, n0, nbatch):
    """
    Runs the certified rule on a continuous random strip: gaps exponential with rate h, heights uniform on
    [0, h).  The choice at every arrival is the first minimiser of fl(cost_up + V(next)), the same numbers as
    in the verified pass.  Returns per batch: sum of exact edge lengths, sum of the cost bounds of the chosen
    edges, number of arrivals; and the number of edges of every span.
    """
    np.random.seed(seed)
    P = Ng * Ny
    npairs = pair_i.shape[0]
    xs = np.zeros(w + 1)            # coordinates of the present points, index = present index
    ys = np.zeros(w + 1)
    gd = np.zeros(w + 2, np.int64)
    yd = np.zeros(w + 2, np.int64)
    pcv = np.zeros(npairs)
    blen = np.zeros(nbatch)
    bbnd = np.zeros(nbatch)
    bcnt = np.zeros(nbatch)
    spans = np.zeros(w + 1)
    # start: n0 real points, positions 1..n0 (position n0 is the first point of the strip)
    x = 0.0
    for k in range(n0, 0, -1):
        g = -math.log(1.0 - np.random.random()) / h
        x += g
        y = h * np.random.random()
        xs[k] = x
        ys[k] = y
        b = np.searchsorted(tf, y, side='right') - 1
        if b > Ny - 1:
            b = Ny - 1
        yd[k] = b
        if k < n0:
            a = np.searchsorted(qf, g, side='right') - 1
            gd[k] = a               # gap between positions k and k+1
    f = start_f
    per = npoints // nbatch
    for bt in range(nbatch):
        sl = 0.0
        sb = 0.0
        for _ in range(per):
            g = -math.log(1.0 - np.random.random()) / h
            x += g
            y = h * np.random.random()
            a = np.searchsorted(qf, g, side='right') - 1
            b = np.searchsorted(tf, y, side='right') - 1
            if b > Ny - 1:
                b = Ny - 1
            xs[0] = x
            ys[0] = y
            gd[0] = a
            yd[0] = b
            # class configuration index of the next window
            if w == 1:
                cn = b
            else:
                Lc = 0
                for k in range(w - 1, 0, -1):
                    Lc = Lc * Ny + yd[k]
                    if k >= 2:
                        Lc = Lc * Ng + gd[k - 1]
                cn = Lc * P + a * Ny + b
            for p in range(npairs):
                i = pair_i[p]
                j = pair_j[p]
                rest = 0
                mult = 1
                for m in range(i + 1, j):
                    rest += gd[m] * mult
                    mult *= Ng
                pcv[p] = ctab[tab_base[j - i] + ((rest * Ny + yd[j]) * Ng + gd[i]) * Ny + yd[i]]
            best = np.inf
            bq = -1
            bcost = 0.0
            for q in range(ch_ptr[f], ch_ptr[f + 1]):
                e = ch_es[q]
                n = es_n[e]
                cst = 0.0
                if n > 0:
                    cst = pcv[es_p[e, 0]]
                    for t in range(1, n):
                        cst = up(cst + pcv[es_p[e, t]])
                tv = cst + np.float64(V[cn, ch_next[q]])
                if tv < best:
                    best = tv
                    bq = q
                    bcost = cst
            e = ch_es[bq]
            for t in range(es_n[e]):
                p = es_p[e, t]
                i = pair_i[p]
                j = pair_j[p]
                sl += math.sqrt((xs[i] - xs[j]) ** 2 + (ys[i] - ys[j]) ** 2)
                spans[j - i] += 1.0
            sb += bcost
            f = ch_next[bq]
            for k in range(w, 0, -1):
                xs[k] = xs[k - 1]
                ys[k] = ys[k - 1]
                yd[k] = yd[k - 1]
                gd[k] = gd[k - 1]
        blen[bt] = sl
        bbnd[bt] = sb
        bcnt[bt] = per
    return blen, bbnd, bcnt, spans


def simulate(pb, V, npoints, seed=1, nbatch=200):
    """mean exact length per point of the certified rule, its standard error (batch means), and the mean of
    the cost bounds of the chosen edges (this estimates the value of the finite chain)"""
    A, cls = pb.A, pb.cls
    if pb.spur is not None:
        raise ValueError('use simulate_spur for a case with spur tables')
    blen, bbnd, bcnt, spans = simulate_kernel(npoints, seed, cls['h'], cls['q_float'], cls['t_float'], pb.w,
                                              pb.Ng, pb.Ny, pb.F, V, pb.ctab, pb.tab_base, A['pair_i'],
                                              A['pair_j'], A['es_n'], A['es_p'], A['ch_ptr'], A['ch_es'],
                                              A['ch_next'], A['start'], A['n0'], nbatch)
    ml = blen / bcnt
    mb = bbnd / bcnt
    return {'mean_len': float(ml.mean()), 'se_len': float(ml.std(ddof=1) / math.sqrt(nbatch)),
            'mean_bound': float(mb.mean()), 'se_bound': float(mb.std(ddof=1) / math.sqrt(nbatch)),
            'npoints': int(bcnt.sum()), 'span_freq': (spans / bcnt.sum()).tolist()}


# --------------------------------------------------------------------------------------------- simulation with spurs
@njit(cache=True)
def _first_above(XO, x):
    """first index k with XO[k] > x (XO increasing)"""
    lo = 0
    hi = XO.shape[0]
    while lo < hi:
        md = (lo + hi) // 2
        if XO[md] <= x:
            lo = md + 1
        else:
            hi = md
    return lo


@njit(cache=True)
def run_strip_kernel(X, Y, XU, YU, XD, YD, qf, tf, w, Ng, Ny, F, V, ctab, tab_base, pair_i, pair_j, es_n, es_p,
                     ch_ptr, ch_es, ch_next, start_f, n0,
                     spos, emax, ke, K, c0, step, gam, stab, soff, nb, spur_to, o_f, tau2_f, gm_f, gv_f,
                     adj, sp_side, sp_idx, bnd, tru):
    """
    Runs the certified rule on one strip up to the arrival of its last point.
      X, Y      points of the strip in increasing order of X; Y = height above the lower side, in [0, h)
      XU, YU    points of the upper neighbouring strip in increasing order of XU; YU = height above the common
                side (the upper side of the strip)
      XD, YD    points of the lower neighbouring strip; YD = depth below the common side (the lower side)
    Point i is the present point t - i at the arrival of point t (0-based).  The decisions are those of the
    verified pass: first minimiser of fl(cost_up + V(next)) for the frontier state and for the frontier state
    after the spur, level J from spur_decision, and a spur when the spur class of the designated point is at
    most J.  The spur class is computed with float data (class boundaries and moments rounded to doubles).
    Output: adj[i, 0..1] neighbours of i on the path (-1: none), sp_side[i] = +1/-1 if i is joined to a point of
    the upper/lower strip and 0 otherwise, sp_idx[i] index of that point, bnd[t] and tru[t] = cost bound and
    exact length of what is added at the arrival of t.  Returns the last frontier state.
    """
    n = X.shape[0]
    P = Ng * Ny
    npairs = pair_i.shape[0]
    ga = np.zeros(n, np.int64)
    yb = np.zeros(n, np.int64)
    for i in range(n):
        g = X[i] - (X[i - 1] if i > 0 else 0.0)
        a = np.searchsorted(qf, g, side='right') - 1
        if a < 0:
            a = 0
        ga[i] = a
        b = np.searchsorted(tf, Y[i], side='right') - 1
        if b > Ny - 1:
            b = Ny - 1
        if b < 0:
            b = 0
        yb[i] = b
    gd = np.zeros(w + 2, np.int64)
    yd = np.zeros(w + 2, np.int64)
    pcv = np.zeros(npairs)
    f = start_f
    for t in range(n0, n):
        for k in range(0, w + 1):
            if t - k >= 0:
                gd[k] = ga[t - k]
                yd[k] = yb[t - k]
            else:
                gd[k] = 0
                yd[k] = 0
        a = gd[0]
        b = yd[0]
        if w == 1:
            cn = b
        else:
            Lc = 0
            for k in range(w - 1, 0, -1):
                Lc = Lc * Ny + yd[k]
                if k >= 2:
                    Lc = Lc * Ng + gd[k - 1]
            cn = Lc * P + a * Ny + b
        for p in range(npairs):
            i = pair_i[p]
            j = pair_j[p]
            rest = 0
            mult = 1
            for m in range(i + 1, j):
                rest += gd[m] * mult
                mult *= Ng
            pcv[p] = ctab[tab_base[j - i] + ((rest * Ny + yd[j]) * Ng + gd[i]) * Ny + yd[i]]
        best = np.inf
        bq = -1
        bcost = 0.0
        for q in range(ch_ptr[f], ch_ptr[f + 1]):
            e = ch_es[q]
            cst = 0.0
            if es_n[e] > 0:
                cst = pcv[es_p[e, 0]]
                for u in range(1, es_n[e]):
                    cst = up(cst + pcv[es_p[e, u]])
            tv = cst + np.float64(V[cn, ch_next[q]])
            if tv < best:
                best = tv
                bq = q
                bcost = cst
        f2 = spur_to[f] if spos > 0 else -1
        if f2 >= 0:
            best2 = np.inf
            bq2 = -1
            bcost2 = 0.0
            for q in range(ch_ptr[f2], ch_ptr[f2 + 1]):
                e = ch_es[q]
                cst = 0.0
                if es_n[e] > 0:
                    cst = pcv[es_p[e, 0]]
                    for u in range(1, es_n[e]):
                        cst = up(cst + pcv[es_p[e, u]])
                tv = cst + np.float64(V[cn, ch_next[q]])
                if tv < best2:
                    best2 = tv
                    bq2 = q
                    bcost2 = cst
            row = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)
            J, th = spur_decision(best, best2, row, K, c0, step, gam, stab)
            if J > 0:
                # spur class of the designated point i0 = t - spos
                i0 = t - spos
                bcl = yd[spos]
                dr = spur_dir(bcl, Ny, ke)
                ext = spur_ext(spos, emax, ke, Ny, yd)
                if dr < 0:
                    bidx = bcl
                else:
                    bidx = ke + (Ny - 1 - bcl)
                o = o_f[bidx]
                tau2 = tau2_f[bidx]
                cmin = np.inf
                jmin = -1
                mp = 0.0
                vp = 0.0
                for p in range(ext + 1):
                    ia = i0 + p                               # anchor of piece p
                    cp = gd[spos - 1 - p]                     # class of the gap after the anchor
                    xa = X[ia]
                    xe = xa + qf[cp]
                    if dr > 0:
                        k = _first_above(XU, xa)
                        while k < XU.shape[0] and XU[k] <= xe:
                            dx = mp + (XU[k] - xa)
                            dy = o + YU[k]
                            cc = 2.0 * math.sqrt(dx * dx + vp + dy * dy + tau2)
                            if cc < cmin:
                                cmin = cc
                                jmin = k
                            k += 1
                    else:
                        k = _first_above(XD, xa)
                        while k < XD.shape[0] and XD[k] <= xe:
                            dx = mp + (XD[k] - xa)
                            dy = o + YD[k]
                            cc = 2.0 * math.sqrt(dx * dx + vp + dy * dy + tau2)
                            if cc < cmin:
                                cmin = cc
                                jmin = k
                            k += 1
                    mp += gm_f[cp]
                    vp += gv_f[cp]
                if jmin >= 0 and cmin <= gam[J]:
                    jc = 1                                    # spur class: smallest j with cmin <= gam[j]
                    while gam[jc] < cmin:
                        jc += 1
                    sp_side[i0] = dr
                    sp_idx[i0] = jmin
                    bnd[t] += gam[jc]
                    if dr > 0:
                        ddx = XU[jmin] - X[i0]
                        ddy = (tf[Ny] - Y[i0]) + YU[jmin]
                    else:
                        ddx = XD[jmin] - X[i0]
                        ddy = Y[i0] + YD[jmin]
                    tru[t] += 2.0 * math.sqrt(ddx * ddx + ddy * ddy)
                    f = f2
                    bq = bq2
                    bcost = bcost2
        e = ch_es[bq]
        for u in range(es_n[e]):
            p = es_p[e, u]
            i = t - pair_i[p]
            j = t - pair_j[p]
            tru[t] += math.sqrt((X[i] - X[j]) ** 2 + (Y[i] - Y[j]) ** 2)
            if adj[i, 0] < 0:
                adj[i, 0] = j
            elif adj[i, 1] < 0:
                adj[i, 1] = j
            else:
                adj[i, 2] += 1                               # error counter: a third edge
            if adj[j, 0] < 0:
                adj[j, 0] = i
            elif adj[j, 1] < 0:
                adj[j, 1] = i
            else:
                adj[j, 2] += 1
        bnd[t] += bcost
        f = ch_next[bq]
    return f


def run_strip(pb, V, X, Y, XU, YU, XD, YD):
    """the certified rule on one strip with the given neighbouring strips (see run_strip_kernel).  Returns a
    dict with adj (n x 3; the third column counts attempts to give a point a third edge and must be 0),
    sp_side, sp_idx, bnd, tru and the last frontier state."""
    A, cls = pb.A, pb.cls
    n = len(X)
    adj = -np.ones((n, 3), dtype=np.int64)
    adj[:, 2] = 0
    sp_side = np.zeros(n, dtype=np.int64)
    sp_idx = -np.ones(n, dtype=np.int64)
    bnd = np.zeros(n)
    tru = np.zeros(n)
    sp = pb.spur
    if sp is None:
        extra = (np.zeros(1), np.zeros(1), np.zeros(1), np.zeros(1))
    else:
        extra = (sp['o_f'], sp['tau2_f'], sp['gm_f'], sp['gv_f'])
    c = np.ascontiguousarray
    f = run_strip_kernel(c(X, dtype=np.float64), c(Y, dtype=np.float64), c(XU, dtype=np.float64),
                         c(YU, dtype=np.float64), c(XD, dtype=np.float64), c(YD, dtype=np.float64),
                         cls['q_float'], cls['t_float'], pb.w, pb.Ng, pb.Ny, pb.F, V, pb.ctab, pb.tab_base,
                         A['pair_i'], A['pair_j'], A['es_n'], A['es_p'], A['ch_ptr'], A['ch_es'], A['ch_next'],
                         A['start'], A['n0'], *pb.sp, *extra, adj, sp_side, sp_idx, bnd, tru)
    return {'adj': adj, 'sp_side': sp_side, 'sp_idx': sp_idx, 'bnd': bnd, 'tru': tru, 'f_last': int(f)}


def simulate_spur(pb, V, npoints, seed=1, nbatch=200):
    """
    One long strip with independent Poisson processes in the two neighbouring strips.  Returns the mean exact
    length per point (path edges plus doubled spur edges), the mean of the charged cost bounds (this estimates
    the value of the finite chain), their standard errors from batch means, and the fraction of spurred points.
    """
    cls = pb.cls
    h = cls['h']
    rng = np.random.default_rng(seed)
    X = np.cumsum(rng.exponential(1.0 / h, size=npoints))
    Y = rng.uniform(0.0, h, size=npoints)
    Y = np.minimum(Y, np.nextafter(h, 0.0))
    L = X[-1] + 1.0
    nbr = []
    for _ in range(2):
        m = rng.poisson(L * h)
        xo = np.sort(rng.uniform(0.0, L, size=m))
        yo = rng.uniform(0.0, h, size=m)
        nbr.append((xo, yo))
    r = run_strip(pb, V, X, Y, nbr[0][0], nbr[0][1], nbr[1][0], nbr[1][1])
    n0 = pb.A['n0']
    per = (npoints - n0) // nbatch
    tb = r['tru'][n0:n0 + per * nbatch].reshape(nbatch, per).mean(axis=1)
    bb = r['bnd'][n0:n0 + per * nbatch].reshape(nbatch, per).mean(axis=1)
    return {'mean_len': float(tb.mean()), 'se_len': float(tb.std(ddof=1) / math.sqrt(nbatch)),
            'mean_bound': float(bb.mean()), 'se_bound': float(bb.std(ddof=1) / math.sqrt(nbatch)),
            'npoints': per * nbatch, 'spur_frac': float(np.mean(r['sp_side'] != 0)),
            'third_edges': int(r['adj'][:, 2].sum()), 'run': r, 'X': X, 'Y': Y, 'nbr': nbr}
