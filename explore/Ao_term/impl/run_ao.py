"""Verified lower bound for (1/2) E°[A_o] by Jensen clipping on a partition in (r1, r2, D_o) (method (b)).

Statement.  For t > 0 let N_t = #{j : z(o, j) < t} under the Palm measure (origin o added to a Poisson process
of intensity 1; d3 and y computed with o included), and f(t) = E°[(1 - N_t/2)_+].  Then
    (1/2) E°[A_o] = int_0^inf f(t) dt                                     (user's eq. (cost))
and for every level grid 0 = t_0 < t_1 < ... and every choice of disjoint cells S_j,
    (1/2) E°[A_o] >= sum_j (t_j - t_{j-1}) max(0, sum_{C in S_j} [P(C) - E°[N_{t_j} ; C]/2]).
Proof: (1 - n/2)_+ >= (1 - n/2) 1_A for every event A and n >= 0, with A = union of S_j; f is nonincreasing
because N_t is nondecreasing in t, so each interval is bounded below by its right endpoint; f >= 0.

Upper bound of E°[N_t ; C] (C = {a0 <= r1 < a1, b0 <= r2 < b1, s0 < D_o <= s1}).  Mecke and rotation
invariance give E°[N_t ; C] = int 2 pi d P_d(z(o,x) < t, C) dd with a partner x at distance d counted in C.
z(o,x) < t <=> D_o + D_x > (d - c - t)/kappa.  Split d into cells [l, l+h] and D_o into bins (s, s+ks] (all
boundaries multiples of h, so the partner never crosses a boundary radius inside its d-cell and the cell and bin
events are the same at every position in (l, l+h)).  Put the partner at d* = l + eps (eps = 2^-20).  Every
distance from x changes by at most |d - d*|, hence D_x(d*) >= D_x(d) - |d - d*|, and for all d in [l, l+h]
    (d - c - t)/kappa - |d - d*| >= (l - c - t)/kappa - eps          (because 1/kappa > 1).
With D_o <= s + ks in the bin, z(o,x) < t at d implies D_x(d*) > v := (l - c - t)/kappa - eps - (s + ks).
So P_d(z < t, C, bin) <= P_{d*}(C, bin, D_x > v), and v may be rounded down.  The d-cells run from l = a0
(P_d = 0 for d < a0) to dcut; for d >= dcut, z < t and D_o <= s1 force D_x > g(d) = (d - c - t)/kappa - s1,
so P_d <= P(at most 2 background points in B(x, g(d))) and (substitution u = pi g^2, d/g decreasing when
c + t + kappa s1 > 0, d/g <= kappa otherwise)
    int_{dcut}^inf 2 pi d P_d dd <= kappa max(kappa, dcut/g(dcut)) e^{-u}(u^2/2 + 2u + 3),  u = pi g(dcut)^2.
The tail bound T_k of the D_o slice k = (s0, s1] is added to the upper bound of every cell of that slice.  Each
cell needs a bound for its own E°[N_t ; C] only, and T_k bounds the part d >= dcut of E°[N_t ; D_o <= s1], which
contains the part d >= dcut of E°[N_t ; C] for every cell C of the slice.

From (1/2) E°[A_o] to beta.  Theorem B3 of paper/bhh_bounds.tex gives beta >= B3.  The potentials y, the costs
z(x,j) = (|xj| - y(x) - y(j))_+ and A_x (sum of the two smallest z(x,j) over j in P minus x) are computed in the
whole process P, as Step 1 of Theorems B2 and B3 does for closedness and potentials.
(a) Take N_t >= 5 and a shortest tour H through X_t.  Since |uv| = y(u) + y(v) - w(u,v) + z(u,v), the first step
    of the proof of Lemma lem:tour drops exactly sum_{e in H} z(e), and the later steps of Lemmas lem:tour and
    lem:weighted bound only the sum of w over the pairs outside H.  So L(X_t) >= R_t + sum_{e in H} z(e) with R_t
    of Theorem B3.  Each x in X_t has two different tour neighbours, which lie in P minus x, so their two costs
    sum to at least A_x.  Each tour edge has two ends, so sum_{e in H} z(e) >= (1/2) sum_{x in X_t} A_x, and R_t
    may be increased by this sum.
(b) The Mecke formula (eq. (mecke) of the paper) with k = 1 holds for every measurable function f >= 0.  With
    translation invariance it gives E sum_{x in X_t} A_x/2 = t^2 E°[A_o]/2 for every t; no boundedness is needed.
(c) Since y >= c/2 and c < 0, z(x,j) <= |xj| - c, hence A_x <= d1(x) + d2(x) - 2c <= 2 (d2(x) - c).  Under P°
    the variable pi d2^2 has the Gamma(2,1) law, so E°[A_o] <= 2 (3/4 - c) and E°[(d2 - c)^2] are finite.  On
    {N_t <= 4} the added sum is at most sum_{x in X_t} (d2(x) - c).  By Mecke with k = 1 and Cauchy-Schwarz its
    expectation on that event is at most t^2 E°[(d2 - c)^2]^{1/2} P(Poi(t^2) <= 3)^{1/2}, which is o(t^2).
    This is the estimate of Step 5 of the paper with one more term.
Hence beta >= B3 + (1/2) E°[A_o], and the RESULT of this program is a lower bound for (1/2) E°[A_o].

Output: each level line gives b_j and the running total also as float.hex (exact doubles).  The RESULT line gives
the total, its hex form and the exact rational sum of (t_j - t_{j-1}) max(0, b_j), which is at least the total.

usage: python3 run_ao.py h_u ks_u w1_u w2_u w3_u levels nlev_max [prescreen_h_u] [tag]
       lengths in units of 2^-12; levels 'T1:D1,T2:D2,...' (dyadic steps D_i on (T_{i-1}, T_i]) or one step D
"""
import os
import sys
import time
import math
from fractions import Fraction as Fr
import numpy as np
import numba

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aogrid import vtable, KAPPA, C, KAPPA_D  # noqa: E402
from aofloat import cell_probs_f, level_E_f, tail_f  # noqa: E402
from aoverified import cell_probs_v, level_E_v, tail_hi, level_value_v, add_level, up  # noqa: E402

AMAX = Fr(5, 2); BMAX = Fr(11, 4); SMAX = Fr(3)          # ranges of the partition in r1, r2, D_o
TAIL_TOL = 1e-14


def partition(w1, w2, w3):
    A = np.arange(0, int(AMAX * 4096) + 1, w1, dtype=np.int64)
    B = np.arange(0, int(BMAX * 4096) + 1, w2, dtype=np.int64)
    S = np.arange(0, int(SMAX * 4096) + 1, w3, dtype=np.int64)
    na, nb, ns = len(A) - 1, len(B) - 1, len(S) - 1
    i = np.arange(na)[:, None, None]; j = np.arange(nb)[None, :, None]; k = np.arange(ns)[None, None, :]
    mask = (A[i] < B[j + 1]) & (B[j] < S[k + 1]) & (A[i] < S[k + 1])
    return A, B, S, mask


def dcut_and_tail(t, S, h_u):
    """per D_o cell k: the smallest multiple of h with float tail below TAIL_TOL, and the verified tail bound"""
    ns = len(S) - 1
    dcut = np.zeros(ns, np.int64); T = np.zeros(ns)
    for k in range(ns):
        s1 = Fr(int(S[k + 1]), 4096)
        l_u = int(S[k + 1])
        while tail_f(l_u / 4096, float(t), float(s1)) > TAIL_TOL:
            l_u += h_u
        l_u = -(-l_u // h_u) * h_u
        g = (Fr(l_u, 4096) - C - t) / KAPPA - s1
        assert g > 0
        glo = math.floor(g * 2 ** 30) / 2 ** 30          # exact double, at most g
        dcut[k] = l_u
        T[k] = tail_hi(l_u / 4096, glo, KAPPA_D)
    return dcut, T


def level_schedule(spec):
    """'T1:D1,T2:D2,...': steps D1 on (0, T1], D2 on (T1, T2], ...; a single fraction D means steps D up to 1.
    Returns the exact levels t_1 < t_2 < ... (Fractions)."""
    if ':' not in spec:
        spec = '1:' + spec
    out = []; t = Fr(0)
    for seg in spec.split(','):
        T, D = (Fr(x) for x in seg.split(':'))
        assert D > 0 and D.denominator & (D.denominator - 1) == 0, 'steps must be dyadic'
        assert (T - t) % D == 0, 'segment ends must be multiples of their step'
        while t < T:
            t += D
            out.append(t)
    return out


def main():
    h_u, ks_u, w1, w2, w3 = (int(x) for x in sys.argv[1:6])
    spec = sys.argv[6]; nlev = int(sys.argv[7])
    pre_h = int(sys.argv[8]) if len(sys.argv) > 8 else h_u
    tag = sys.argv[9] if len(sys.argv) > 9 else ''
    levels = level_schedule(spec)[:nlev]
    assert h_u % 2 == 0 and ks_u % h_u == 0 and w1 % h_u == 0 and w2 % h_u == 0 and w3 % ks_u == 0
    numba.set_parallel_chunksize(1)
    A, B, S, mask = partition(w1, w2, w3)
    for X in (A, B, S):
        assert np.all(X % h_u == 0) and X.max() < 2 ** 15
    print(f'run_ao {tag}: h = {h_u}/4096, ks = {ks_u}/4096, widths {w1}, {w2}, {w3} /4096, levels {spec} '
          f'({len(levels)} at most), kappa = {KAPPA_D!r}, c = {float(C)!r}, threads {numba.get_num_threads()}',
          flush=True)
    T0 = time.time()
    Plo, Phi = cell_probs_v(A, B, S, mask)
    Pf = cell_probs_f(A, B, S, mask)
    tot_hi = 0.0
    for x in Phi[mask]:
        tot_hi = up(tot_hi + x)
    print(f'cells {int(mask.sum())}; sum of P_hi over all cells {tot_hi:.12f} (the cells cover r1 < {float(AMAX)}, '
          f'r2 < {float(BMAX)}, D_o <= {float(SMAX)}); max |P_float - P_lo| {np.abs(Pf - Plo)[mask].max():.2e} '
          f'[{time.time() - T0:.0f}s]', flush=True)
    # prescreen at the first level (float, any selection is valid)
    t1 = levels[0]
    dcut, Tk = dcut_and_tail(t1, S, pre_h)
    Fv = vtable(t1, pre_h, int(dcut.max() // pre_h) + 2)
    t0 = time.time()
    Ef = level_E_f(Fv, pre_h, pre_h, A, B, S, mask & (Pf > 1e-12), dcut)
    valf = Pf - Ef / 2
    cand = mask & (Pf > 1e-12) & (valf > -1e-9)
    print(f'prescreen (float, h = {pre_h}/4096) at t = {t1}: {int(cand.sum())} candidate cells, float value of '
          f'the positive ones {valf[cand & (valf > 0)].sum():.8f} [{time.time() - t0:.0f}s]', flush=True)
    total = 0.0
    exact = Fr(0)
    rows = []
    tprev = Fr(0)
    for j, t in enumerate(levels, 1):
        t0 = time.time()
        dcut, Tk = dcut_and_tail(t, S, h_u)
        Fv = vtable(t, h_u, int(dcut.max() // h_u) + 2)
        E = level_E_v(Fv, h_u, ks_u, A, B, S, cand, dcut)
        bj, npos, pos = level_value_v(Plo, E, Tk, cand)
        bj = float(bj)
        total = float(add_level(total, float(t - tprev), bj))
        exact += (t - tprev) * Fr(max(bj, 0.0))
        rows.append((j, float(t), float(t - tprev), int(cand.sum()), npos, bj, Tk.max(), time.time() - t0))
        print(f'level {j:4d} t = {t} = {float(t):.6f}: candidates {int(cand.sum()):6d}, positive {npos:6d}, '
              f'b_j >= {bj:.12e} = {bj.hex()}, max tail {Tk.max():.1e}, running total {total:.12e} = '
              f'{total.hex()} [{time.time() - t0:.0f}s]', flush=True)
        tprev = t
        if npos == 0:
            break
        cand = pos
    ex_dn = math.floor(exact * 10 ** 19)
    print(f'RESULT {tag}: (1/2) E°[A_o] >= {total!r}  (h = {h_u}/4096, ks = {ks_u}/4096, widths {w1},{w2},{w3}/4096, '
          f'levels {spec}, {len(rows)} levels used, last t = {float(tprev):.6f}, {time.time() - T0:.0f}s); '
          f'total = {total.hex()}; exact rational sum of dt*max(0,b_j) rounded down 0.{ex_dn:019d} '
          f'(>= total: {exact >= Fr(total)})', flush=True)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    np.save(os.path.join(HERE, 'results', f'levels_{tag or "run"}.npy'), np.array(rows))


if __name__ == '__main__':
    main()
