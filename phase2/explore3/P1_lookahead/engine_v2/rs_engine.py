"""
engine_v2 copy (explore3/P1_lookahead/engine_v2, 10 December 2026, Chicago time).  The only change against
explore3/P1_lookahead/engine/rs_engine.py is the FINER COST BOUND, an option that is off by default:
  build_cost_tables_ref_spans (new) fills the refined table of span k with the sub-classes of its own class data
  cls_k = make_classes(..., sub=m_k, tail=T_k) and fine cells ref_k = make_refine(cls_k, r, rg), by the unchanged
  kernel _fill_span_ref; Problem(..., span_cls=None) takes the dict k -> (cls_k, ref_k).  The table layout, the
  weights, the spur tables and the sweep kernel are unchanged, so the option changes only the entries of the cost
  table.  The Jensen lemma (phase-1 Lemma U2, Corollary Y1.V of theorem/THEOREM_Y1.md) holds for any sub-classes
  of the revealed cells, also for sub-classes that depend on the span; the function checks that every span uses the
  same classes, the same fine cells of the leaving height (as exact fractions of the class) and the same fine-cell
  probabilities as the main class data.  With span_cls=None every operation is that of the original file.
The docstring of the original follows.
-----------------------------------------------------------------------------------------------------------------
rs_engine.py (explore3/P1_lookahead/engine, written 10 December 2026, Chicago time): verified engine for REVELATION
SCHEDULES, a copy-and-extend of the U2 engine upper/u2/ub_engine.py (lumping, reflection, two tables, verified pass
over every state of the full table) with two revealed variables beyond the U2 classes:

  (LY) the cell of the height of the NEXT arrival in a partition of [0, h) into nLY cells (unions of Ny/nLY
       consecutive height classes), revealed at an arrival BEFORE the decision and stored with the state until the
       point arrives; when it arrives its class is revealed with the conditional class probability;
  (r)  the fine cell of the height of the LEAVING point (present index w), r cells per class (unions of the m height
       sub-intervals of the cost bound), revealed just before the decision and never stored (u2_refine); the
       u2_refine option rg (fine cells of the leaving gap) is carried along unchanged but not used by the runs.
With nLY = 1 and r = rg = 1 every operation of every pass is the operation of upper/u2/ub_engine.py (schedule S0).

State.  s = (f, c, l): f a live frontier state, c = encode(y_w, g_{w-1}, ..., g_1, y_1) the classes of the window
(as in U2), l < nLY the stored lookahead cell of the height of the next arrival.  Full table: F * NC * nLY states.

Arrival.  Given s, the arrival reveals: the gap class a of the new point (probability p_a), its height class b in
cell l (probability pi_b / P(cell l), zero outside cell l), the lookahead cell l2 of the next arrival (probability
P(cell l2)), the fine cell lam of the leaving point (probability wr[g_{w-1}, lam], u2_refine), and the spur class of
the designated point.  The rule chooses with all of these; the next state is (f', c', l2) with c' = L*P + a*Ny + b
as in U2.

Certificate (the inequality that the verified pass checks at every state s of the full table):
    r(s) = sum_lam wr[lam] * sum_l2 PL[l2] * sum_{a, b in cell l} WC[l, a*Ny+b] * theta(s; a, b, l2, lam)  -  V(s),
    theta = the phase-1 spur term min(theta_J, A) with A = min over the choices of f of [ cost^lam + V(f', c', l2) ]
            and B the same for f2 = spur_to[f]; cost^lam uses the refined Jensen table (u2_refine) of the fine cell
            lam of the leaving height (with r = rg = 1 these are the U2 table entries, double for double),
where wr, PL, WC are upper bounds of the exact probabilities (rs_classes.make_refine, make_lookahead), every operation
is rounded upward, and V(s) = V[lpos(f, c, l)] is read from the stored table.  The verified pass returns
g >= max_s r(s).  Theorem Y1 (explore3/Y5_info_design/NOTES.md Section 7, with the corrected conditioning of its check)
turns this inequality into beta <= g.  For S0 (nLY = 1, r = rg = 1) it is the U2 inequality, which the Lean library
upper/u2/lean2 proves sound (upper_of_certifyU2).

Order of the sums (fixed, so that nLY = 1, r = 1 reproduces U2 and nLY = 1, r > 1 reproduces u2_refine):
    s_{lam,l2,l}  = sum over (a, b) in the order a*Ny+b of up(WC*theta_up)     (U2's sum, with WC = wab when nLY = 1)
    T_{lam,l}     = s_{lam,0,l} if nLY = 1, else up(...up(up(PL[0]*s_{lam,0,l}) + up(PL[1]*s_{lam,1,l}))...)
    S_l           = T_{0,l} if R = 1 or the oldest position is closed (oo[f] = 0; then theta does not depend on lam
                    and the exact weights sum to 1), else up(...up(up(wr[0]*T_{0,l}) + up(wr[1]*T_{1,l}))...)
    r             = up(S_l - V(s)).

Stored table (lumping and reflection as in U2).  Frontier state f owns the block base[f] .. base[f+1]-1 of the flat
array; inside the block the state (f, c, l) has the index idx_f(c) * nLY + l, with idx_f(c) the U2 index of the
relevant digits.  Reflection (refl): a configuration whose oldest relevant height y_jstar is >= Ny/2 is read at the
configuration with every relevant height b replaced by Ny-1-b AND the lookahead cell l replaced by nLY-1-l (the
reflection of the strip maps the cell l of the next height to the cell nLY-1-l).  The lookahead cell is relevant for
every f (the next point becomes window position 1, whose height is always relevant); the fine cell of the leaving
point is never stored.  As in U2, the verified pass over the full table uses no lumping lemma and no symmetry: it
evaluates r(s) at every s = (f, c, l), c < NC, f < F, l < nLY, with Vfull(f, c, l) = V[lpos(f, c, l)].

The docstring of upper/u2/ub_engine.py follows; it describes the parts that are unchanged.
-----------------------------------------------------------------------------------------------------------------
ub_engine.py (upper/u2, plan U2 of phase 2; written 7 December 2026 from a copy of upper/spur_refl/ub_engine.py)

Value iteration and verified certificate for the strip rules of ub_automaton.py with the classes of ub_classes.py,
with two reductions of the STORED table: lumping and reflection.  The certificate itself is unchanged: the
verified pass (vmode 1) evaluates r(s) at every state s = (f, c) of the full table, c < NC, f < F, exactly as
upper/spur_final/ub_engine.py does, and the full table is the expansion of the stored table defined below.

State.  s = (f, c): f a live frontier state, c the class configuration of the window,
    c = encode(y_w, g_{w-1}, y_{w-1}, g_{w-2}, ..., g_1, y_1)     (mixed radix, y_1 least significant),
where y_k is the height class of window position k (1 = newest) and g_k the class of the gap between the
positions k and k+1.  With P = Ng*Ny the number of configurations is NC = Ny*P^(w-1).
A new gap class a and a new height class b arrive with probability p_a*pi_b.  The next configuration is
    c' = L*P + a*Ny + b,   L = c mod NL,   NL = Ny*P^(w-2)        (L drops y_w and g_{w-1}).

Relevant digits (lumping).  For a frontier state f let hrel[f, k] = 1 for the window positions k whose label is
not closed, for k = 1, and (with spurs) for spos - emax <= k <= spos when spur_to[f] >= 0; let jstar[f] be the
largest k with hrel[f, k] = 1.  The relevant digits of f are the heights y_k with hrel[f, k] = 1 and the gaps g_k
with k < jstar[f].  Problem.__init__ checks by enumeration of the automaton that (i) every edge of every choice of
f and of spur_to[f] uses only relevant digits of f and the new classes (a, b), (ii) the spur row of f uses only
relevant digits of f and a, and (iii) every relevant digit of every next state is a relevant digit of f or one of
(a, b).  With --nolump every digit is relevant (hrel = 1, jstar = w).

Stored table.  V is one flat array; frontier state f owns the block base[f] .. base[f+1]-1.  Inside the block a
configuration is indexed by its relevant digits in the order of c (y_jstar most significant, y_1 least):
    idx_f(c) = mixed radix of (y_jstar, g_{jstar-1}, [y_{jstar-1}], ..., g_1, y_1),   [y_k] only if hrel[f, k] = 1.
Reflection (refl): the stored block keeps only the configurations with y_jstar < Ny/2 (the first half of the
block); a configuration with y_jstar >= Ny/2 is read at the configuration with every relevant height b replaced
by Ny - 1 - b (gap classes unchanged).  The function lpos below computes base[f] + idx_f(c) with this rule.

Full table that a stored table stands for:  Vfull(f, c) = V[lpos(f, c)] for every c < NC and f < F.
No symmetry of the model and no lumping lemma is used by the verified pass of vmode 1: it evaluates the phase-1
certificate inequality on Vfull state by state.

Visits of the sweep kernel (vmode):
  0  stored states: f with the base configurations (every digit that is not relevant for f equals 0) in the
     stored reflection half; the value iteration writes Vnew at these states only;
  1  every state (f, c) of the full table (float pass or verified pass of the certificate);
  2  every lumped state: base configurations in both reflection halves (a check that equals vmode 1 by the
     lumping lemma of README.md; it is about 2.9 times cheaper and is reported as g_verified_lumped).

Cost of an edge (i, j) of present points (0 = new point, k = window position k), span k = j - i:
    cost = sqrt( (sum of the class means of the gaps i..j-1)^2 + sum of their class variances
                 + (difference of the class midpoints of the heights i and j)^2 + sum of the two variances ),
an upper bound of the conditional expected length given all classes (Jensen).  Table for span k:
    T_k[ ((rest*Ny + y_j)*Ng + gap_i)*Ny + y_i ],   rest = sum_{m=i+1}^{j-1} gap_m * Ng^(m-i-1),
with gap_0 = a and y_0 = b.  All entries are rounded upward (every operation is followed by np.nextafter).
With sub-classes (see ub_classes.py) the entry is the weighted sum over the sub-class combinations of the same
expression with the moments of the sub-classes, the weights being upper bounds of the conditional
probabilities of the combinations.
[P1 engine: the sweeps use the refined table of u2_refine (build_cost_tables_ref, layout
 ((gLf*NYf + yf)*NI + inner)*Ny + yn), whose entries with r = rg = 1 are the entries above, double for double.]

Cost of a choice = sum of the costs of its edges, added in the order of the automaton table (edges between
window points first), each addition followed by nextafter in the verified pass.

Certificate.  For a table V >= 0 and every state s
    r(s) = sum_{a,b} p_a pi_b min_choices [ cost(choice) + V(next) ] - V(s).
verified_pass returns a double g >= max_s r(s) computed with upward rounding:
  * m(a,b) = nextafter( min_choices fl(cost_up + V(next)) );
  * the weights are upper bounds of p_a*pi_b; the weighted sum is accumulated with nextafter after every
    multiplication and addition (all terms are >= 0 because V >= 0);
  * r = nextafter(sum - V(s)); V(s) is read as an exact number (a float32 entry converts exactly to a double).
The value iteration itself is ordinary floating point; its result enters the proof only as the table V.

Spur choices (see draft_spur.tex).  With spur tables (ub_classes.make_spur) the designated present point spos may
be removed from the path when it is isolated.  For a frontier state f with spur_to[f] = f2 >= 0 and a pair (a, b)
    A = min over the choices of f  of [ cost + V(next) ],     B = min over the choices of f2 of [ cost + V(next) ],
    theta = (1 - R_J) A + R_J B + S_J,
and in the verified pass theta_up = up( up( up(t0*up(A)) + up(t1*up(B)) ) + t2 ), and the pass uses
min(theta_up, up(A)).  Every operation is the same as in upper/spur_final/ub_engine.py.
"""
import math
import time

import numba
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




# --------------------------------------------------------------------------------------------- refined cost tables (u2_refine)
@njit(parallel=True, cache=True)
def _fill_span_ref(k, Ng, Ny, my, nsg, gsm, gsv, gsw, rg, ngg, gidx, gwc, r, ngy, yidx, dms, yvs, out, base0):
    """
    Refined table of span k for an edge whose older end is the leaving point (present index w).  Index
        ((gLf*NYf + yf)*NI + inner)*Ny + yn,   NYf = Ny*r, NI = Ng^(k-1),
    gLf = aL*rg + phi: class aL and fine cell phi of the leaving gap (the gap next to the older end, the last
    gap of the edge); yf = bL*r + psi: class bL and fine cell psi of the leaving height; inner = the k-1 other
    gap classes, the gap next to the newer end least significant; yn = height class of the newer end.
    Entry: the sum (ub:eq:kb) over the sub-classes of the inner gaps (weights omega), over the sub-classes of the
    fine gap cell (conditional weights gwc = omega/W), over the my sub-intervals u of the newer height (weight
    1/my) and over the sub-intervals v of the fine height cell (weight 1/ngy[psi]); every operation rounded
    upward.  With r = rg = 1 every entry equals the entry of _fill_span for the same classes, double for double.
    """
    NGf = Ng * rg
    NYf = Ny * r
    NI = 1
    for _ in range(k - 1):
        NI *= Ng
    maxn = 1
    for a in range(Ng):
        if nsg[a] > maxn:
            maxn = nsg[a]
    maxcomb = 1
    for _ in range(k):
        maxcomb *= maxn
    maxv = 1
    for p in range(r):
        if ngy[p] > maxv:
            maxv = ngy[p]
    for idx0 in prange(NGf * NI):
        gLf = idx0 // NI
        inner = idx0 % NI
        aL = gLf // rg
        phi = gLf % rg
        digs = np.empty(k, np.int64)
        rr = inner
        for j in range(k - 1):
            digs[j] = rr % Ng
            rr //= Ng
        digs[k - 1] = aL
        X = np.empty(maxcomb, np.float64)
        Wt = np.empty(maxcomb, np.float64)
        D = np.empty(my * maxv, np.float64)
        Dv = np.empty(my * maxv, np.float64)
        Dw = np.empty(my * maxv, np.float64)
        idx = np.zeros(k, np.int64)
        ncomb = 1
        for j in range(k - 1):
            ncomb *= nsg[digs[j]]
        nlast = ngg[aL, phi]
        ncomb *= nlast
        for t in range(ncomb):
            Ms = 0.0
            Vs = 0.0
            wt = 1.0
            for j in range(k):
                if j < k - 1:
                    sc = idx[j]
                    Ms = up(Ms + gsm[digs[j], sc])
                    Vs = up(Vs + gsv[digs[j], sc])
                    wt = up(wt * gsw[digs[j], sc])
                else:
                    sc = gidx[aL, phi, idx[j]]
                    Ms = up(Ms + gsm[aL, sc])
                    Vs = up(Vs + gsv[aL, sc])
                    wt = up(wt * gwc[aL, phi, idx[j]])
            X[t] = up(up(Ms * Ms) + Vs)
            Wt[t] = wt
            j = 0
            while j < k:
                idx[j] += 1
                lim = nsg[digs[j]] if j < k - 1 else nlast
                if idx[j] < lim:
                    break
                idx[j] = 0
                j += 1
        for yf in range(NYf):
            bL = yf // r
            psi = yf % r
            nv = ngy[psi]
            nn = my * nv
            for yn in range(Ny):
                for u in range(my):
                    for vi in range(nv):
                        v = yidx[psi, vi]
                        dy = dms[yn, u, bL, v]
                        D[u * nv + vi] = up(up(dy * dy) + up(yvs[yn, u] + yvs[bL, v]))
                Ds = np.sort(D[:nn])
                nd = 0
                for z in range(nn):
                    if nd > 0 and Ds[z] == Dv[nd - 1]:
                        Dw[nd - 1] += 1.0
                    else:
                        Dv[nd] = Ds[z]
                        Dw[nd] = 1.0
                        nd += 1
                for z in range(nd):
                    Dw[z] = up(Dw[z] / nn)          # multiplicity / (my * nv), rounded upward
                acc = 0.0
                for t in range(ncomb):
                    xt = X[t]
                    inn = 0.0
                    for z in range(nd):
                        inn = up(inn + up(Dw[z] * up(math.sqrt(up(xt + Dv[z])))))
                    acc = up(acc + up(Wt[t] * inn))
                out[base0 + ((gLf * NYf + yf) * NI + inner) * Ny + yn] = acc


def build_cost_tables_ref(A, cls, ref):
    """refined tables of all spans of the pairs (i, w); returns (ctabR, tabR_base, NI) with NI[k] = Ng^(k-1)"""
    w = A['w']
    Ng, Ny = cls['Ng'], cls['Ny']
    my = int(cls['sub_y'])
    r, rg = int(ref['r']), int(ref['rg'])
    if not np.all(A['pair_j'] == w):
        raise ValueError('the refined engine needs a rule whose edges all end at the leaving point (late rule)')
    spans = sorted(set(int(w - i) for i in A['pair_i']))
    tab_base = -np.ones(w + 2, dtype=np.int64)
    NI = np.ones(w + 2, dtype=np.int64)
    tot = 0
    for k in spans:
        tab_base[k] = tot
        NI[k] = Ng ** (k - 1)
        tot += (Ng * rg) * (Ny * r) * Ng ** (k - 1) * Ny
    ctab = np.empty(max(tot, 1), dtype=np.float64)
    for name in ('gsm_up', 'gsv_up', 'gsw_up', 'dms_up', 'yvs_up'):
        if not (np.all(np.isfinite(cls[name])) and np.all(cls[name] >= 0.0)):
            raise ValueError('class data must be finite and >= 0')
    if not (np.all(np.isfinite(ref['gwc_up'])) and np.all(ref['gwc_up'] >= 0.0)):
        raise ValueError('refinement data must be finite and >= 0')
    for k in spans:
        _fill_span_ref(k, Ng, Ny, my, cls['nsg'], cls['gsm_up'], cls['gsv_up'], cls['gsw_up'], rg, ref['ngg'],
                       ref['gidx'], ref['gwc_up'], r, ref['ngy'], ref['yidx'], cls['dms_up'], cls['yvs_up'], ctab,
                       tab_base[k])
    return ctab, tab_base, NI


def build_cost_tables_ref_spans(A, cls, ref, span_cls):
    """
    Finer cost bound (engine_v2).  span_cls: dict k -> (cls_k, ref_k) for some spans k; the other spans use (cls,
    ref).  Same layout and same kernel as build_cost_tables_ref; the table of span k is filled with the sub-class
    data of cls_k and the fine cells of ref_k.  Returns (ctabR, tabR_base, NI) as build_cost_tables_ref.
    Checks (each failure raises): every cls_k has the classes of cls (h, grid, class probabilities, moments and
    midpoints equal as doubles); ref_k has the r, rg of ref; rg = 1; r divides the height sub-intervals of span k;
    the fine cells of the leaving height are the same fractions of the class as in ref, and the exact fine-cell
    probabilities are those of ref (the sweep uses ref['wr_up']).
    """
    from fractions import Fraction
    w = A['w']
    Ng, Ny = cls['Ng'], cls['Ny']
    r, rg = int(ref['r']), int(ref['rg'])
    if not np.all(A['pair_j'] == w):
        raise ValueError('the refined engine needs a rule whose edges all end at the leaving point (late rule)')
    if rg != 1:
        raise ValueError('the finer cost bound is implemented for rg = 1 only')
    spans = sorted(set(int(w - i) for i in A['pair_i']))
    for k in span_cls:
        if int(k) not in spans:
            raise ValueError('span %r does not occur in the rule' % (k,))
    my0 = int(cls['sub_y'])
    frac0 = [Fraction(int(ref['ycut'][p]), my0) for p in range(r + 1)]
    data = {}
    for k in spans:
        ck, rk = span_cls.get(k, (cls, ref))
        for key in ('h', 'Ng', 'Ny', 'ggrid', 'ygrid'):
            if not (ck[key] == cls[key]):
                raise ValueError('span %d: class data made for other classes (%s)' % (k, key))
        for key in ('pg_lo', 'pg_up', 'gm_lo', 'gm_up', 'gv_lo', 'gv_up', 'py_lo', 'py_up', 'ym_lo', 'ym_up',
                    'yv_lo', 'yv_up'):
            if not np.array_equal(ck[key], cls[key]):
                raise ValueError('span %d: class data differ from the main classes (%s)' % (k, key))
        if int(rk['r']) != r or int(rk['rg']) != rg:
            raise ValueError('span %d: fine cells (r, rg) differ from the main schedule' % k)
        myk = int(ck['sub_y'])
        if myk % r != 0:
            raise ValueError('span %d: r must divide the height sub-intervals' % k)
        frack = [Fraction(int(rk['ycut'][p]), myk) for p in range(r + 1)]
        if frack != frac0:
            raise ValueError('span %d: the fine cells of the leaving height differ from those of the schedule' % k)
        if [list(x) for x in rk['wr_exact']] != [list(x) for x in ref['wr_exact']]:
            raise ValueError('span %d: fine-cell probabilities differ from those of the schedule' % k)
        for name in ('gsm_up', 'gsv_up', 'gsw_up', 'dms_up', 'yvs_up'):
            if not (np.all(np.isfinite(ck[name])) and np.all(ck[name] >= 0.0)):
                raise ValueError('class data must be finite and >= 0')
        if not (np.all(np.isfinite(rk['gwc_up'])) and np.all(rk['gwc_up'] >= 0.0)):
            raise ValueError('refinement data must be finite and >= 0')
        data[k] = (ck, rk)
    tab_base = -np.ones(w + 2, dtype=np.int64)
    NI = np.ones(w + 2, dtype=np.int64)
    tot = 0
    for k in spans:
        tab_base[k] = tot
        NI[k] = Ng ** (k - 1)
        tot += (Ng * rg) * (Ny * r) * Ng ** (k - 1) * Ny
    ctab = np.empty(max(tot, 1), dtype=np.float64)
    for k in spans:
        ck, rk = data[k]
        _fill_span_ref(k, Ng, Ny, int(ck['sub_y']), ck['nsg'], ck['gsm_up'], ck['gsv_up'], ck['gsw_up'], rg,
                       rk['ngg'], rk['gidx'], rk['gwc_up'], r, rk['ngy'], rk['yidx'], ck['dms_up'], ck['yvs_up'],
                       ctab, tab_base[k])
    return ctab, tab_base, NI


# --------------------------------------------------------------------------------------------- layout of the stored table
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
    NL = Ny
    for _ in range(w - 2):
        NL *= P
    return NL, P


# --------------------------------------------------------------------------------------------- layout with the lookahead digit (P1)
@njit(inline='always')
def lpos0(f, gd, yd, Ny, Ng, Nyh, refl, jstar, hrel, base, nLY):
    """(base[f] + idx_f(c) * nLY, flip) for the state (f, c, .), c given by its digits yd[1..w], gd[1..w-1]: idx_f(c)
    is U2's index of the relevant digits of f, with every relevant height b replaced by Ny - 1 - b when refl and
    y_jstar >= Ny/2 (then flip is True and the lookahead cell l is stored at nLY - 1 - l)"""
    j = jstar[f]
    y = yd[j]
    flip = refl and y >= Nyh
    if flip:
        y = Ny - 1 - y
    idx = np.int64(y)
    for k in range(j - 1, 0, -1):
        idx = idx * Ng + gd[k]
        if hrel[f, k] != 0:
            y = yd[k]
            if flip:
                y = Ny - 1 - y
            idx = idx * Ny + y
    return base[f] + idx * nLY, flip


@njit(parallel=True, cache=True)
def expand_kernel(w, Ng, Ny, F, V, refl, jstar, hrel, base, nLY, Vfull):
    """Vfull[c, f, l] = V[lpos(f, c, l)] for every c < NC (tests and small grids only)"""
    NL, P = n_low(w, Ng, Ny)
    NH = P
    Nyh = Ny // 2
    for L in prange(NL):
        gd = np.zeros(w + 1, np.int64)
        yd = np.zeros(w + 1, np.int64)
        decode_low(L, w, Ng, Ny, gd, yd)
        for hi in range(NH):
            yd[w] = hi // Ng
            gd[w - 1] = hi % Ng
            c = hi * NL + L
            for f in range(F):
                p0, flip = lpos0(f, gd, yd, Ny, Ng, Nyh, refl, jstar, hrel, base, nLY)
                for l in range(nLY):
                    ll = nLY - 1 - l if flip else l
                    Vfull[c, f, l] = V[p0 + ll]


@njit(fastmath=True, cache=True)
def wsum(wab, minv, P):
    """sum of wab*minv in double precision; fastmath lets the compiler reorder the additions (float pass and
    value iteration only, never the verified pass)"""
    s = 0.0
    for ab in range(P):
        s += wab[ab] * minv[ab]
    return s


# --------------------------------------------------------------------------------------------- sweep kernel (P1)
@njit(parallel=True, cache=True)
def sweep_kernel(w, Ng, Ny, F, V, Vnew, do_write, shift, verified,
                 ctab, tab_base, NI, r, rg, wr, oo, nLY, wly, wcond,
                 pair_i, pair_j, es_n, es_ns, es_buf, nbuf, es_p, ch_ptr, ch_es, ch_next, wab,
                 spos, emax, ke, K, c0, step, gam, stab, soff, nb, spur_to,
                 jstar, hrel, base, refl, vmode,
                 rmin_L, rmax_L, vmin_L, cnt_L, want_r, rout):
    """
    One pass of the operator of the module docstring.  V (and Vnew) are stored tables (flat, layout of lpos0 with the
    lookahead digit least significant).  r(s) = (TV)(s) - V(s); rmin_L[L], rmax_L[L] receive the minimum and maximum
    of r over the visited states of the low group L, cnt_L[L] their number.  If do_write (vmode 0 only),
    Vnew(s) = (TV)(s) - shift at the stored states and vmin_L[L] is the minimum of the written values.  If verified,
    the pass uses upward rounding and rmax_L holds upper bounds; ctab must then be the float64 table.  vmode: 0 stored
    states, 1 every state of the full table, 2 every lumped state (both halves).  If want_r (tests, vmode 1 only),
    rout[(c*F + f)*nLY + l] = r(f, c, l).
    ctab is the refined table of u2_refine (build_cost_tables_ref); r, rg, wr, oo as in u2_refine's sweep_kernel_rf;
    nLY, wly (upper bounds of the lookahead cell probabilities) and wcond (upper bounds of p_a * pi_b / P(cell l),
    zero outside cell l) describe the lookahead cells.  With nLY = 1 the weights wab are used and every operation is
    that of upper/u2/ub_engine.py (R = 1) or of u2_refine's sweep_kernel_rf (R > 1).
    """
    P = Ng * Ny
    npairs = pair_i.shape[0]
    nes = es_n.shape[0]
    NL, NH = n_low(w, Ng, Ny)
    nbf = nbuf if nbuf > 0 else 1
    Nyh = Ny // 2
    R = r * rg
    NYf = Ny * r
    for L in prange(NL):
        gd = np.zeros(w + 1, np.int64)
        yd = np.zeros(w + 1, np.int64)
        decode_low(L, w, Ng, Ny, gd, yd)
        lmin = np.inf
        lmax = -np.inf
        lnan = False
        lvmin = np.inf
        lcnt = 0
        # frontier states whose irrelevant digits among those of L are 0 (and, in vmode 0, whose oldest relevant
        # height, if it is a digit of L, lies in the stored half)  [U2, unchanged]
        okL = np.zeros(F, np.uint8)
        nok = 0
        for f in range(F):
            ok = True
            if vmode != 1:
                j = jstar[f]
                for k in range(1, w):
                    if hrel[f, k] == 0 and yd[k] != 0:
                        ok = False
                for k in range(1, w - 1):
                    if k >= j and gd[k] != 0:
                        ok = False
                if vmode == 0 and refl and j <= w - 1 and yd[j] >= Nyh:
                    ok = False
            if ok:
                okL[f] = 1
                nok += 1
        if nok > 0:
            # values of the next states: Vn[f'*nLY + l2, a*Ny + b] = Vfull(f', L*P + a*Ny + b, l2)
            Vn = np.empty((F * nLY, P), ctab.dtype)
            for f2 in range(F):
                j2 = jstar[f2]
                if j2 == 1:
                    for a in range(Ng):
                        for b in range(Ny):
                            bb = b
                            fl = False
                            if refl and b >= Nyh:
                                bb = Ny - 1 - b
                                fl = True
                            for l2 in range(nLY):
                                ll = nLY - 1 - l2 if fl else l2
                                Vn[f2 * nLY + l2, a * Ny + b] = V[base[f2] + bb * nLY + ll]
                else:
                    # digits of the next configuration: y'_1 = b, g'_1 = a, y'_k = yd[k-1], g'_k = gd[k-1] (k >= 2)
                    y = yd[j2 - 1]
                    flip = refl and y >= Nyh
                    if flip:
                        y = Ny - 1 - y
                    idx = np.int64(y)
                    for k in range(j2 - 1, 1, -1):
                        idx = idx * Ng + gd[k - 1]
                        if hrel[f2, k] != 0:
                            y = yd[k - 1]
                            if flip:
                                y = Ny - 1 - y
                            idx = idx * Ny + y
                    hb = base[f2] + idx * P * nLY
                    for a in range(Ng):
                        for b in range(Ny):
                            bb = Ny - 1 - b if flip else b
                            for l2 in range(nLY):
                                ll = nLY - 1 - l2 if flip else l2
                                Vn[f2 * nLY + l2, a * Ny + b] = V[hb + (a * Ny + bb) * nLY + ll]
            psc = np.zeros(npairs, np.float64)
            poff = np.zeros(npairs, np.int64)
            sc = np.zeros(nes, ctab.dtype)
            ec = np.empty((nbf, P), ctab.dtype)
            MA = np.empty((F, P), ctab.dtype)
            tv = np.empty(P, ctab.dtype)
            thv = np.empty(P, np.float64)
            rowa = -np.ones(Ng, np.int64)
            act = np.zeros(F, np.uint8)
            need = np.zeros(F, np.uint8)
            TT = np.zeros((F, nLY), np.float64)
            SS = np.zeros((F, nLY), np.float64)
            for hi in range(NH):
                yd[w] = hi // Ng
                gd[w - 1] = hi % Ng
                nact = 0
                for f in range(F):
                    a_f = okL[f] != 0
                    if a_f and vmode != 1:
                        if jstar[f] == w:
                            if vmode == 0 and refl and yd[w] >= Nyh:
                                a_f = False
                        elif hi != 0:
                            a_f = False
                    act[f] = 1 if a_f else 0
                    need[f] = act[f]
                    if a_f:
                        nact += 1
                if nact == 0:
                    continue
                for f in range(F):
                    if act[f] != 0 and spur_to[f] >= 0:
                        need[spur_to[f]] = 1
                if spos > 0:
                    for a in range(Ng):
                        rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)
                for lam in range(R):
                    psi = lam // rg
                    phi = lam % rg
                    gLf = gd[w - 1] * rg + phi
                    yf = yd[w] * r + psi
                    # pair costs with the refined table (u2_refine): every edge ends at the leaving point w
                    for p in range(npairs):
                        i = pair_i[p]
                        k = w - i
                        if i == 0:
                            rest = 0
                            mult = 1
                            for m in range(1, w - 1):
                                rest += gd[m] * mult
                                mult *= Ng
                            poff[p] = tab_base[k] + ((gLf * NYf + yf) * NI[k] + rest * Ng) * Ny
                        else:
                            inner = 0
                            mult = 1
                            for m in range(i, w - 1):
                                inner += gd[m] * mult
                                mult *= Ng
                            psc[p] = ctab[tab_base[k] + ((gLf * NYf + yf) * NI[k] + inner) * Ny + yd[i]]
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
                        kb = es_buf[e]
                        if kb >= 0:
                            o1 = poff[es_p[e, ns]]
                            if ns > 0:
                                if verified:
                                    for ab in range(P):
                                        ec[kb, ab] = up(s0 + ctab[o1 + ab])
                                else:
                                    for ab in range(P):
                                        ec[kb, ab] = sc[e] + ctab[o1 + ab]
                            else:
                                for ab in range(P):
                                    ec[kb, ab] = ctab[o1 + ab]
                            for t in range(ns + 1, n):
                                o2 = poff[es_p[e, t]]
                                if verified:
                                    for ab in range(P):
                                        ec[kb, ab] = up(ec[kb, ab] + ctab[o2 + ab])
                                else:
                                    for ab in range(P):
                                        ec[kb, ab] = ec[kb, ab] + ctab[o2 + ab]
                    wl = wr[gd[w - 1], lam]
                    for l2 in range(nLY):
                        # minima over the choices with the values of the next states in lookahead cell l2
                        for f in range(F):
                            if need[f] == 0:
                                continue
                            if lam > 0 and oo[f] == 0:
                                continue
                            minv = MA[f]
                            q0 = ch_ptr[f]
                            q1 = ch_ptr[f + 1]
                            for q in range(q0, q1):
                                e = ch_es[q]
                                vrow = Vn[ch_next[q] * nLY + l2]
                                kb = es_buf[e]
                                if es_n[e] == es_ns[e]:
                                    cs = sc[e]
                                    if q == q0:
                                        for ab in range(P):
                                            minv[ab] = cs + vrow[ab]
                                    else:
                                        for ab in range(P):
                                            minv[ab] = min(minv[ab], cs + vrow[ab])
                                elif kb < 0:
                                    o1 = poff[es_p[e, 0]]
                                    crow = ctab[o1:o1 + P]
                                    if q == q0:
                                        for ab in range(P):
                                            minv[ab] = crow[ab] + vrow[ab]
                                    else:
                                        for ab in range(P):
                                            minv[ab] = min(minv[ab], crow[ab] + vrow[ab])
                                else:
                                    erow = ec[kb]
                                    if q == q0:
                                        for ab in range(P):
                                            minv[ab] = erow[ab] + vrow[ab]
                                    else:
                                        for ab in range(P):
                                            minv[ab] = min(minv[ab], erow[ab] + vrow[ab])
                        # terms theta(a, b) and their weighted sums for every current lookahead cell l
                        for f in range(F):
                            if act[f] == 0:
                                continue
                            if lam > 0 and oo[f] == 0:
                                continue
                            minv = MA[f]
                            f2 = spur_to[f]
                            if f2 < 0:
                                if verified:
                                    for ab in range(P):
                                        thv[ab] = up(np.float64(minv[ab]))
                            else:
                                m2 = MA[f2]
                                if verified:
                                    for a in range(Ng):
                                        row = rowa[a]
                                        for b in range(Ny):
                                            ab = a * Ny + b
                                            J, th = spur_decision(np.float64(minv[ab]), np.float64(m2[ab]), row, K,
                                                                  c0, step, gam, stab)
                                            thv[ab] = th
                                else:
                                    for a in range(Ng):
                                        row = rowa[a]
                                        for b in range(Ny):
                                            ab = a * Ny + b
                                            tv[ab] = spur_theta(np.float64(minv[ab]), np.float64(m2[ab]), row, K,
                                                                c0, step, gam, stab)
                            for lb in range(nLY):
                                if verified:
                                    s = 0.0
                                    if nLY == 1:
                                        for ab in range(P):
                                            s = up(s + up(wab[ab] * thv[ab]))
                                    else:
                                        for ab in range(P):
                                            wc = wcond[lb, ab]
                                            if wc > 0.0:
                                                s = up(s + up(wc * thv[ab]))
                                else:
                                    if nLY == 1:
                                        if f2 < 0:
                                            s = wsum(wab, minv, P)
                                        else:
                                            s = wsum(wab, tv, P)
                                    else:
                                        if f2 < 0:
                                            s = wsum(wcond[lb], minv, P)
                                        else:
                                            s = wsum(wcond[lb], tv, P)
                                if nLY == 1:
                                    TT[f, lb] = s
                                elif l2 == 0:
                                    if verified:
                                        TT[f, lb] = up(wly[0] * s)
                                    else:
                                        TT[f, lb] = wly[0] * s
                                else:
                                    if verified:
                                        TT[f, lb] = up(TT[f, lb] + up(wly[l2] * s))
                                    else:
                                        TT[f, lb] = TT[f, lb] + wly[l2] * s
                    # sum over the fine cells of the leaving point (u2_refine's order)
                    for f in range(F):
                        if act[f] == 0:
                            continue
                        if lam > 0 and oo[f] == 0:
                            continue
                        for lb in range(nLY):
                            t = TT[f, lb]
                            if R == 1 or oo[f] == 0:
                                SS[f, lb] = t
                            elif lam == 0:
                                if verified:
                                    SS[f, lb] = up(wl * t)
                                else:
                                    SS[f, lb] = wl * t
                            else:
                                if verified:
                                    SS[f, lb] = up(SS[f, lb] + up(wl * t))
                                else:
                                    SS[f, lb] = SS[f, lb] + wl * t
                c = hi * NL + L
                for f in range(F):
                    if act[f] == 0:
                        continue
                    p0, flip = lpos0(f, gd, yd, Ny, Ng, Nyh, refl, jstar, hrel, base, nLY)
                    for lb in range(nLY):
                        lcnt += 1
                        ll = nLY - 1 - lb if flip else lb
                        ps = p0 + ll
                        vs = np.float64(V[ps])
                        s = SS[f, lb]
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
                        if want_r:
                            rout[(np.int64(c) * F + f) * nLY + lb] = rr
                        if do_write:
                            val = s - shift
                            Vnew[ps] = val
                            if val < lvmin:
                                lvmin = val
        rmin_L[L] = lmin
        rmax_L[L] = np.nan if lnan else lmax      # an undefined r(s) makes the maximum undefined
        vmin_L[L] = lvmin
        cnt_L[L] = lcnt


# --------------------------------------------------------------------------------------------- relevance (lumping)
def relevance(A, spur, lump):
    """hrel (F x (w+1), 0/1) and jstar (F) as in the module docstring; with lump = False every digit is relevant"""
    from ub_automaton import C_
    w, F = A['w'], A['F']
    spur_to = np.asarray(A['spur_to'], dtype=np.int64)
    spos = int(spur['spos']) if spur is not None else 0
    emax = int(spur['emax']) if spur is not None else 0
    hrel = np.zeros((F, w + 1), dtype=np.int64)
    jstar = np.zeros(F, dtype=np.int64)
    for f, s in enumerate(A['states']):
        for k in range(1, w + 1):
            if (not lump) or s[k - 1] != C_ or k == 1 or (spos > 0 and spur_to[f] >= 0 and spos - emax <= k <= spos):
                hrel[f, k] = 1
        jstar[f] = max(k for k in range(1, w + 1) if hrel[f, k])
    return hrel, jstar


def check_relevance(A, spur, hrel, jstar):
    """Enumeration of the facts (i), (ii), (iii) of the module docstring.  Returns the number of checked items;
    raises ValueError at the first violation.  Present index 0 = new point (always available), present index
    k >= 1 = window position k; gap index 0 = new gap a, gap index k >= 1 = g_k."""
    w, F = A['w'], A['F']
    spur_to = np.asarray(A['spur_to'], dtype=np.int64)
    spos = int(spur['spos']) if spur is not None else 0
    emax = int(spur['emax']) if spur is not None else 0
    nchk = 0

    def hok(f, k):
        return k == 0 or hrel[f, k] == 1

    def gok(f, k):
        return k == 0 or (1 <= k < jstar[f])

    for f in range(F):
        heads = [f]
        if spos > 0 and spur_to[f] >= 0:
            heads.append(int(spur_to[f]))
        for fc in heads:
            for (es, t) in A['choices'][fc]:
                for (i, j) in es:
                    nchk += 1
                    if not (hok(f, i) and hok(f, j)):
                        raise ValueError('lumping: edge (%d,%d) of a choice of frontier %d uses an irrelevant height' % (i, j, f))
                    for m in range(i, j):
                        if not gok(f, m):
                            raise ValueError('lumping: edge (%d,%d) of frontier %d spans an irrelevant gap %d' % (i, j, f, m))
                # (iii) next state t: position k of t is present index k-1 of this step
                for k in range(1, w + 1):
                    if hrel[t, k]:
                        nchk += 1
                        if not hok(f, k - 1):
                            raise ValueError('lumping: next state %d of frontier %d needs the height of present %d' % (t, f, k - 1))
                for k in range(1, int(jstar[t])):
                    nchk += 1
                    if not gok(f, k - 1):
                        raise ValueError('lumping: next state %d of frontier %d needs the gap of present %d' % (t, f, k - 1))
        if spos > 0 and spur_to[f] >= 0:
            # (ii) spur row: heights spos, spos-1, ..., spos-emax; gaps spos-1, ..., spos-1-emax (0 = a)
            for k in range(spos - emax, spos + 1):
                nchk += 1
                if not hok(f, k):
                    raise ValueError('lumping: spur row of frontier %d needs the height of position %d' % (f, k))
            for k in range(spos - 1 - emax, spos):
                nchk += 1
                if not gok(f, k):
                    raise ValueError('lumping: spur row of frontier %d needs the gap %d' % (f, k))
        if hrel[f, 1] != 1:
            raise ValueError('lumping: the height of position 1 must be relevant')
    return nchk


# --------------------------------------------------------------------------------------------- drivers
class Problem:
    """tables of one case (rule, w, classes, revelation schedule) and the layout of the stored table"""

    def __init__(self, A, cls, spur=None, lump=True, refl=True, refine=None, look=None, span_cls=None):
        """spur: None, or the dict of rs_classes.make_spur for the same classes; the automaton A must then be
        built with the same designated index spos.  lump, refl: reductions of the stored table (module docstring).
        refine: None (r = rg = 1) or the dict of rs_classes.make_refine (fine cells of the leaving point, u2_refine).
        look: None (nLY = 1) or the dict of rs_classes.make_lookahead (cells of the height of the next arrival).
        span_cls (engine_v2): None (default, the original tables), or dict k -> (cls_k, ref_k) of the finer cost
        bound (build_cost_tables_ref_spans)."""
        self.A = A
        self.cls = cls
        self.spur = spur
        self.w = A['w']
        self.Ng = cls['Ng']
        self.Ny = cls['Ny']
        self.F = A['F']
        self.P = self.Ng * self.Ny
        if self.w < 2:
            raise ValueError('this engine needs a window w >= 2')
        if A['rule'] != 'late':
            raise ValueError('the engine uses the refined table of u2_refine, which needs the late rule')
        self.NL, self.NH, self.NC = sizes(self.w, self.Ng, self.Ny)
        # ---- revelation schedule
        import rs_classes
        if refine is None:
            refine = rs_classes.make_refine(cls, 1, 1)
        if look is None:
            look = rs_classes.make_lookahead(cls, 1)
        self.ref = refine
        self.look = look
        self.r = int(refine['r'])
        self.rg = int(refine['rg'])
        self.nLY = int(look['nLY'])
        if self.nLY > 1 and self.Ny % self.nLY != 0:
            raise ValueError('nLY must divide Ny')
        spos_a = int(A.get('spos', 0))
        if self.r * self.rg > 1:
            if spos_a > self.w - 1:
                raise ValueError('the refinement needs the designated index d <= w - 1')
            if spur is not None and int(spur['emax']) > int(spur['spos']) - 1:
                raise ValueError('the refinement needs E <= d - 1')
        self.nstates = self.F * self.NC * self.nLY                 # states of the full table
        # oldest position open (label not closed) per frontier state (u2_refine)
        self.oo = np.array([1 if st[self.w - 1] != 0 else 0 for st in A['states']], dtype=np.int64)
        st_to = np.asarray(A['spur_to'])
        for f in range(self.F):
            if st_to[f] >= 0 and self.oo[st_to[f]] != self.oo[f]:
                raise AssertionError('a spur changes the label of the oldest position')
        for f in range(self.F):
            if self.oo[f] == 0:
                q0, q1 = int(A['ch_ptr'][f]), int(A['ch_ptr'][f + 1])
                if q1 - q0 != 1 or int(A['es_n'][A['ch_es'][q0]]) != 0:
                    raise AssertionError('a state with a closed oldest point must have one empty choice')
        if not np.all(np.asarray(A['pair_j']) == self.w):
            raise AssertionError('every edge of the late rule must end at the leaving point')
        t0 = time.time()
        c0 = time.process_time()
        self.span_cls = span_cls
        if span_cls is None:
            self.ctab, self.tab_base, self.NIr = build_cost_tables_ref(A, cls, refine)
        else:
            self.ctab, self.tab_base, self.NIr = build_cost_tables_ref_spans(A, cls, refine, span_cls)
        self.sec_tables = time.time() - t0
        self.cpu_tables = time.process_time() - c0
        self.ctab32 = None
        self.wab = weights_up(cls)
        self.wr = np.ascontiguousarray(refine['wr_up'], dtype=np.float64)
        self.wly = np.ascontiguousarray(look['pl_up'], dtype=np.float64)
        self.wcond = np.ascontiguousarray(look['wcond_up'], dtype=np.float64)
        if self.nLY == 1 and not np.array_equal(self.wcond[0], self.wab):
            raise AssertionError('with one lookahead cell the weights must be those of U2')
        for name, arr in (('fine-cell', self.wr), ('lookahead', self.wly), ('conditional class', self.wcond)):
            if not (np.all(np.isfinite(arr)) and np.all(arr >= 0.0)):
                raise ValueError('%s weights must be finite and >= 0' % name)
        if spur is None:
            if int(A.get('spos', 0)) != 0:
                raise ValueError('the automaton has spur transitions but no spur tables were given')
            self.sp = (0, 0, 0, 0, 0.0, 1.0, np.zeros(2), np.zeros((1, 1, 3)), np.zeros(2, dtype=np.int64), 1,
                       -np.ones(self.F, dtype=np.int64))
        else:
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
            # as in upper/spur_final: spur tables made for other classes are refused
            for key in ('h', 'Ng', 'Ny', 'ggrid', 'ygrid'):
                if key not in spur or key not in cls or not (spur[key] == cls[key]):
                    raise ValueError('spur tables were made for other classes (%s: tables %r, classes %r)'
                                     % (key, spur.get(key), cls.get(key)))
            self.sp = (int(spur['spos']), int(spur['emax']), int(spur['ke']), int(spur['K']), float(spur['c0_f']),
                       float(spur['step_f']), np.ascontiguousarray(spur['gam'], dtype=np.float64),
                       np.ascontiguousarray(spur['tab'], dtype=np.float64),
                       np.ascontiguousarray(spur['soff'], dtype=np.int64), int(spur['nb']),
                       np.ascontiguousarray(A['spur_to'], dtype=np.int64))
        self.sched = (self.NIr, self.r, self.rg, self.wr, self.oo, self.nLY, self.wly, self.wcond)
        self.auto = (A['pair_i'], A['pair_j'], A['es_n'], A['es_ns'], A['es_buf'], int(A['nbuf']), A['es_p'],
                     A['ch_ptr'], A['ch_es'], A['ch_next'], self.wab) + self.sp
        self.chunk = 16                                     # low groups per chunk of the dynamic schedule
        self.set_layout(lump, refl)

    def set_layout(self, lump, refl):
        if refl:
            if self.Ny % 2 != 0:
                raise ValueError('reflected tables need an even number of height classes')
            if str(self.cls.get('ygrid', '')) != 'eq':
                raise ValueError('reflected tables need the equal height grid (ygrid eq), whose classes are symmetric')
            if int(self.cls['sub_y']) % self.r != 0:
                raise ValueError('reflected tables with the refinement need r to divide the height sub-intervals')
        self.lump = bool(lump)
        self.refl = bool(refl)
        self.hrel, self.jstar = relevance(self.A, self.spur, self.lump)
        self.n_relevance_checks = check_relevance(self.A, self.spur, self.hrel, self.jstar)
        F, Ng, Ny = self.F, self.Ng, self.Ny
        size_full = np.zeros(F, dtype=np.int64)
        for f in range(F):
            nh = int(self.hrel[f, 1:].sum())
            size_full[f] = Ny ** nh * Ng ** (int(self.jstar[f]) - 1)
        self.size_full = size_full                          # lumped configurations of f (both halves)
        self.size_stored = (size_full // 2 if self.refl else size_full.copy()) * self.nLY
        self.base = np.zeros(F + 1, dtype=np.int64)
        self.base[1:] = np.cumsum(self.size_stored)
        self.NV = int(self.base[F])                         # entries of the stored table
        self.nlumped = int(size_full.sum()) * self.nLY      # lumped states (both halves)

    def sweep(self, V, Vnew, do_write, shift, verified, single=False, vmode=0, rout=None):
        """single=True: the minimisation runs in float32 (value iteration with a float32 table only).
        vmode 0 visits the stored states (the only mode that may write), 1 every state of the full table,
        2 every lumped state.  rout (tests, vmode 1): array of F*NC*nLY doubles that receives r at every state.
        Returns (min r, max r, min written value, number of visited states)."""
        if V.ndim != 1 or V.shape[0] != self.NV:
            raise ValueError('V must be the flat stored table of %d entries' % self.NV)
        if do_write:
            if vmode != 0:
                raise ValueError('only vmode 0 writes')
            if Vnew.ndim != 1 or Vnew.shape[0] != self.NV or Vnew.dtype != V.dtype:
                raise ValueError('Vnew must have the layout of V')
            if np.shares_memory(V, Vnew):
                raise ValueError('the value iteration needs two tables (the one-table variant diverged)')
        if vmode not in (0, 1, 2):
            raise ValueError('vmode must be 0, 1 or 2')
        want_r = rout is not None
        if want_r:
            if vmode != 1 or rout.shape != (self.nstates,) or rout.dtype != np.float64:
                raise ValueError('rout needs vmode 1 and F*NC*nLY doubles')
        else:
            rout = np.zeros(1)
        rmin_L = np.empty(self.NL)
        rmax_L = np.empty(self.NL)
        vmin_L = np.empty(self.NL)
        cnt_L = np.zeros(self.NL, dtype=np.int64)
        ctab = self.ctab
        if single:
            if verified:
                raise ValueError('the verified pass runs in double precision')
            if self.ctab32 is None:
                self.ctab32 = self.ctab.astype(np.float32)
            ctab = self.ctab32
        # The work per low group L varies with the number of its zero digits (lumping), so the low groups are handed
        # to the threads in chunks of CHUNK (dynamic schedule); every L is computed by the same code either way.
        old_chunk = numba.get_parallel_chunksize()
        numba.set_parallel_chunksize(self.chunk)
        try:
            sweep_kernel(self.w, self.Ng, self.Ny, self.F, V, Vnew, do_write, shift, verified, ctab, self.tab_base,
                         *self.sched, *self.auto, self.jstar, self.hrel, self.base, self.refl, vmode, rmin_L, rmax_L,
                         vmin_L, cnt_L, want_r, rout)
        finally:
            numba.set_parallel_chunksize(old_chunk)
        self.last_perL = (rmin_L, rmax_L)
        return float(rmin_L.min()), float(rmax_L.max()), float(vmin_L.min()), int(cnt_L.sum())

    def expected_count(self, vmode):
        if vmode == 0:
            return self.NV
        if vmode == 1:
            return self.nstates
        return self.nlumped

    def expand(self, V):
        """full table (NC, F, nLY) of the stored table V (small grids only)"""
        Vfull = np.empty((self.NC, self.F, self.nLY), dtype=V.dtype)
        expand_kernel(self.w, self.Ng, self.Ny, self.F, V, self.refl, self.jstar, self.hrel, self.base, self.nLY,
                      Vfull)
        return Vfull

    def residual_full(self, V, verified):
        """r at every state of the full table, array of shape (NC, F, nLY) (tests and small grids only)"""
        rout = np.empty(self.nstates)
        _, _, _, cnt = self.sweep(V, V, False, 0.0, verified, vmode=1, rout=rout)
        if cnt != self.nstates:
            raise RuntimeError('the pass visited %d states, expected %d' % (cnt, self.nstates))
        return rout.reshape(self.NC, self.F, self.nLY)


def value_iteration(pb, dtype=np.float64, tol=1e-9, maxsweeps=5000, maxseconds=1e18, V0=None, verbose=False,
                    log=None, single=None):
    """
    Relative value iteration V <- TV - shift on the stored states, with two tables (the new table is computed from
    the old one).  Stops when max r - min r < tol, or when the span has not improved during 6 sweeps (float32
    tables stall near 1e-6), or at the limits.  Returns (V, info); V >= 0 with minimum 0.  info['stop'] names the
    reason: 'tol', 'stall', 'maxseconds' or 'maxsweeps' (B6, 7 December 2026: a run stopped by a limit gives a
    valid but unconverged bound, so the caller must be able to tell).
    """
    NV = pb.NV
    V = np.zeros(NV, dtype=dtype) if V0 is None else np.array(V0, dtype=dtype)
    if V.shape != (NV,):
        raise ValueError('start table has the wrong shape')
    Vnew = np.empty(NV, dtype=dtype)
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
    stop = 'maxsweeps'
    for it in range(1, maxsweeps + 1):
        ts = time.time()
        rmin, rmax, vmin, cnt = pb.sweep(V, Vnew, True, shift, False, single=single, vmode=0)
        if cnt != NV:
            raise RuntimeError('the sweep visited %d states, the stored table has %d' % (cnt, NV))
        V, Vnew = Vnew, V
        sweeps = it
        shift = vmin + 0.5 * (rmin + rmax)
        el = time.time() - t0
        hist.append((it, rmin, rmax, el, time.time() - ts))
        if verbose or log is not None:
            msg = 'sweep %4d  r in [%.12f, %.12f]  span %.3e  %.1fs' % (it, rmin, rmax, rmax - rmin, el)
            if verbose:
                print(msg, flush=True)
            if log is not None:
                log.write(msg + '\n')
                log.flush()
        span = rmax - rmin
        if span < tol:
            stop = 'tol'
            break
        if span < 0.7 * best_span:
            best_span = span
            since_best = 0
        else:
            since_best += 1
            if since_best >= 6 and span < 1e-3:
                stop = 'stall'
                break
        if el > maxseconds:
            stop = 'maxseconds'
            break
    del Vnew
    V -= V.min()
    np.maximum(V, 0, out=V)
    info = {'sweeps': sweeps, 'rmin_last': rmin, 'rmax_last': rmax, 'seconds_vi': time.time() - t0,
            'cpu_vi': time.process_time() - c0, 'hist': hist, 'stop': stop}
    return V, info


def float_pass(pb, V, vmode=2):
    """float minimum and maximum of r (double precision arithmetic, no outward rounding); vmode 2 (every lumped
    state) by default, vmode 1 for every state of the full table"""
    if V.shape != (pb.NV,):
        raise ValueError('V has the wrong shape')
    rmin, rmax, _, cnt = pb.sweep(V, V, False, 0.0, False, vmode=vmode)
    if cnt != pb.expected_count(vmode):
        raise RuntimeError('float pass visited %d states, expected %d' % (cnt, pb.expected_count(vmode)))
    return rmin, rmax


def verified_pass(pb, V, vmode=1):
    """returns g_up >= max_s r(s) (upward rounding) and the minimum over s of the upward-rounded r.  vmode 1
    (default): every state of the full table Vfull(f, c, l) = V[lpos(f, c, l)], c < NC, f < F, l < nLY.  vmode 2: every lumped
    state (equal to vmode 1 by the lumping lemma of README.md)."""
    if not (V.dtype == np.float32 or V.dtype == np.float64):
        raise ValueError('V must be float32 or float64')
    if V.shape != (pb.NV,):
        raise ValueError('V has the wrong shape')
    if not np.all(np.isfinite(V)):
        raise ValueError('V must be finite')
    if float(V.min()) < 0.0:
        raise ValueError('V must be >= 0')
    if vmode not in (1, 2):
        raise ValueError('the verified pass visits every state (vmode 1) or every lumped state (vmode 2)')
    for name in ('pg_up', 'py_up'):
        if not (np.all(np.isfinite(pb.cls[name])) and np.all(pb.cls[name] >= 0.0)):
            raise ValueError('class data must be finite and >= 0')
    if not (np.all(np.isfinite(pb.ctab)) and np.all(pb.ctab >= 0.0) and np.all(pb.wab >= 0.0)):
        raise ValueError('cost tables must be finite and >= 0')
    if not (np.all(np.isfinite(pb.sp[7])) and np.all(pb.sp[7] >= 0.0)):
        raise ValueError('spur tables must be finite and >= 0')
    for name, arr in (('fine-cell', pb.wr), ('lookahead', pb.wly), ('conditional class', pb.wcond)):
        if not (np.all(np.isfinite(arr)) and np.all(arr >= 0.0)):
            raise ValueError('%s weights must be finite and >= 0' % name)
    rmin, rmax, _, cnt = pb.sweep(V, V, False, 0.0, True, vmode=vmode)
    if cnt != pb.expected_count(vmode):
        raise RuntimeError('verified pass visited %d states, expected %d' % (cnt, pb.expected_count(vmode)))
    if not math.isfinite(rmax):
        raise ValueError('the verified maximum of r is not a finite number')
    return rmax, rmin
