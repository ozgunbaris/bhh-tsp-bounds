"""
kernels_check.py  (independent check of the upper bound)

Compiled loops of the checker, with upward rounding: every floating-point operation whose result enters the
bound is followed by np.nextafter(., +inf) (the function up).  All operands are finite and nonnegative, and
+, *, sqrt are nondecreasing in nonnegative arguments, so every computed double is >= the exact value of the
expression it stands for.  No loop is compiled with fastmath.

xi_multisets   the cost bound Xi of Definition ub:def:kappa (eq. (ub:eq:kb)) for every multiset of gap classes:
               Xi = sum_{i_1} w_1 sum_{i_2} w_2 ... sum_{i_k} w_k [ (1/m^2) sum_{u,v} sqrt(Q) ],
               Q = (sum_l mu_l)^2 + sum_l var_l + H(b,u,b',v),  H = (c_{b,u}-c_{b',v})^2 + tau_b^2 + tau_{b'}^2.
               Xi is symmetric in the gap classes (Q depends on the multiset of the sub-classes) and in (b, b'),
               so one value per multiset and unordered pair (b, b') is computed.
cert_pass      for every state s = (f, c) the upward rounded value of
               sum_{a,b} p_a pi_b [ term(s, a, b) ] - V(s),
               term = A                                      if no spur is possible or J = 0,
                    = min(A, R0_J A + R1_J B + TH_J)         otherwise,
               A = min over the allowed choices of f of (cost + V(next)), B = the same for the state after the
               spur, J = number of thresholds below A - B (any J gives a rule; the choice needs no proof).
               The maximum over all states is the certified g of Theorem 10.13 (eq. (ub:eq:certspur)).
"""
import numpy as np
from numba import njit, prange


@njit(inline='always')
def up(x):
    return np.nextafter(x, np.inf)


@njit(inline='always')
def dn(x):
    return np.nextafter(x, -np.inf)


@njit(inline='always')
def rd(x, direction):
    """step to the adjacent double in the direction +1.0 (upward) or -1.0 (downward)"""
    return np.nextafter(x, direction * np.inf)


@njit(parallel=True)
def xi_multisets(msets, nsub, mu, sg, om, H, wm2, out, direction):
    """direction = +1.0: upper bounds of Xi from upper data; -1.0: lower bounds from lower data"""
    nM = msets.shape[0]
    k = msets.shape[1]
    Ny = H.shape[0]
    m = H.shape[1]
    for t in prange(nM):
        cls = msets[t]
        idx = np.zeros(k, np.int64)
        acc = np.zeros((k, Ny, Ny))
        done = False
        while not done:
            smu = 0.0
            ssg = 0.0
            for l in range(k):
                smu = rd(smu + mu[cls[l], idx[l]], direction)
                ssg = rd(ssg + sg[cls[l], idx[l]], direction)
            G = rd(rd(smu * smu, direction) + ssg, direction)
            wl = om[cls[k - 1], idx[k - 1]]
            for b in range(Ny):
                for b2 in range(b, Ny):
                    s = 0.0
                    for u in range(m):
                        for v in range(m):
                            s = rd(s + rd(np.sqrt(rd(G + H[b, u, b2, v], direction)), direction), direction)
                    s = rd(wm2 * s, direction)
                    acc[k - 1, b, b2] = rd(acc[k - 1, b, b2] + rd(wl * s, direction), direction)
            # next combination of sub-classes; a finished level is folded into the level above
            l = k - 1
            while True:
                idx[l] += 1
                if idx[l] < nsub[cls[l]]:
                    break
                idx[l] = 0
                if l == 0:
                    done = True
                    break
                wv = om[cls[l - 1], idx[l - 1]]
                for b in range(Ny):
                    for b2 in range(b, Ny):
                        acc[l - 1, b, b2] = rd(acc[l - 1, b, b2] + rd(wv * acc[l, b, b2], direction), direction)
                        acc[l, b, b2] = 0.0
                l -= 1
        for b in range(Ny):
            for b2 in range(b, Ny):
                out[t, b, b2] = acc[0, b, b2]
                out[t, b2, b] = acc[0, b, b2]


@njit(inline='always')
def dirn(b, Ny, ke):
    if b < ke:
        return -1
    if b >= Ny - ke:
        return 1
    return 0


@njit(parallel=True)
def cert_pass(V, w, Ng, Ny, d, E, ke, Tflat, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1, es_p2,
              rowbase, R0, R1, TH, theta_d, wab, equal_w, nchunk, out_max, out_arg, out_min, out_bad, out_cnt,
              out_nsp, store_r, Rout, chunk_lo, chunk_hi):
    """processes the chunks chunk_lo <= t < chunk_hi of nchunk chunks of the configurations (all: 0, nchunk)"""
    F = V.shape[1]
    P = Ng * Ny
    NL = Ny
    for _ in range(w - 2):
        NL *= P
    K = R0.shape[1] - 1
    nes = es_p1.shape[0]
    chunk = (NL + nchunk - 1) // nchunk
    for t in prange(chunk_lo, chunk_hi):
        L0 = t * chunk
        L1 = min(NL, L0 + chunk)
        Afl = np.empty(F)
        Aup = np.empty(F)
        LHS = np.empty(F)
        ecost = np.empty(nes)
        e = np.empty(w)
        gd = np.zeros(w, np.int64)          # gd[k] = class of the gap between window positions k and k+1
        yd = np.zeros(w + 1, np.int64)      # yd[k] = height class of window position k
        best = -np.inf
        bestarg = -1
        minr = np.inf
        bad = 0
        cnt = 0
        nsp = 0
        for L in range(L0, L1):
            x = L
            for k in range(1, w):
                yd[k] = x % Ny
                x //= Ny
                if k <= w - 2:
                    gd[k] = x % Ng
                    x //= Ng
            for hi in range(P):
                gd[w - 1] = hi % Ng
                yd[w] = hi // Ng
                c = hi * NL + L
                # costs of the edges (xx, w), xx = 1..w-1: gaps g_xx..g_{w-1}, heights y_xx and y_w
                pw = 1
                tix = 0
                for xx in range(w - 1, 0, -1):
                    tix = gd[xx] * pw + tix
                    pw *= Ng
                    kk = w - xx
                    e[xx] = Tflat[toff[kk] + (tix * Ny + yd[xx]) * Ny + yd[w]]
                for f in range(F):
                    LHS[f] = 0.0
                ddir = 0
                if d >= 1:
                    ddir = dirn(yd[d], Ny, ke)
                for a in range(Ng):
                    tix0 = a * pw + tix
                    row = -1
                    if ddir != 0:
                        ee = 0
                        for i in range(1, E + 1):
                            if dirn(yd[d - i], Ny, ke) == ddir:
                                break
                            ee = i
                        rr = 0
                        for l in range(ee + 1):
                            kg = d - 1 - l
                            gk = a if kg == 0 else gd[kg]
                            rr = rr * Ng + gk
                        row = rowbase[yd[d], ee] + rr
                    for b in range(Ny):
                        e[0] = Tflat[toff[w] + (tix0 * Ny + b) * Ny + yd[w]]
                        for q in range(nes):
                            p1 = es_p1[q]
                            p2 = es_p2[q]
                            if p1 < 0:
                                ecost[q] = 0.0
                            elif p2 < 0:
                                ecost[q] = e[p1]
                            else:
                                ecost[q] = up(e[p1] + e[p2])
                        vr = L * P + a * Ny + b
                        for f in range(F):
                            bst = np.inf
                            for q in range(ch_ptr[f], ch_ptr[f + 1]):
                                v = ecost[ch_es[q]] + np.float64(V[vr, ch_next[q]])
                                if v < bst:
                                    bst = v
                            Afl[f] = bst
                            # up(min_q fl(v_q)) = min_q up(fl(v_q)) because up is nondecreasing
                            Aup[f] = up(bst)
                        wv = wab[a * Ny + b]
                        for f in range(F):
                            term = Aup[f]
                            f2 = spur_to[f]
                            if f2 >= 0 and row >= 0:
                                D = Afl[f] - Afl[f2]
                                lo = 0
                                hj = K
                                while lo < hj:
                                    mid = (lo + hj + 1) // 2
                                    if theta_d[mid] < D:
                                        lo = mid
                                    else:
                                        hj = mid - 1
                                J = lo
                                if J >= 1:
                                    br = up(up(up(R0[row, J] * Aup[f]) + up(R1[row, J] * Aup[f2])) + TH[row, J])
                                    if br < term:
                                        term = br
                                        nsp += 1
                            if equal_w:
                                LHS[f] = up(LHS[f] + term)
                            else:
                                LHS[f] = up(LHS[f] + up(wv * term))
                if equal_w:
                    # all p_a pi_b are equal (checked exactly): sum_{a,b} w term = w sum_{a,b} term
                    for f in range(F):
                        LHS[f] = up(wab[0] * LHS[f])
                for f in range(F):
                    vs = np.float64(V[c, f])
                    if not (vs >= 0.0) or vs == np.inf:
                        bad += 1
                    r = np.nextafter(LHS[f] - vs, np.inf)
                    if not (r == r) or r == np.inf:
                        bad += 1
                    if store_r:
                        Rout[c, f] = r
                    if r > best:
                        best = r
                        bestarg = c * F + f
                    if r < minr:
                        minr = r
                    cnt += 1
        out_max[t] = best
        out_arg[t] = bestarg
        out_min[t] = minr
        out_bad[t] = bad
        out_cnt[t] = cnt
        out_nsp[t] = nsp


@njit(parallel=True)
def cert_pass_lower(V, w, Ng, Ny, d, E, ke, Tup, Tlo, toff, ch_ptr, ch_es, ch_next, spur_to, es_p1, es_p2,
                    rowbase, R0lo, R1lo, THlo, theta_d, wablo, equal_w, nchunk, out_max, out_bad, chunk_lo, chunk_hi):
    """lower bound of g* = max_s [ sum_{a,b} p_a pi_b min over (sigma0, sigma1, J) of the bracket - V(s) ],
    the smallest value of the certificate over all rules of the family for the table V.
    A_lo, B_lo are downward rounded minima over the choices with the lower cost tables; A_up, B_up are upward
    rounded values of the choices that attain these minima, so they bound the exact minima from above.
    The exact minimising J lies between J(A_lo - B_up) and J(A_up - B_lo), J(D) = #{j : theta_j < D}; the
    candidates are widened by one on each side (rounding of the difference and of theta_j), and J = 0 is always a
    candidate.  Every operation that enters the bound is followed by a step downward."""
    F = V.shape[1]
    P = Ng * Ny
    NL = Ny
    for _ in range(w - 2):
        NL *= P
    K = R0lo.shape[1] - 1
    nes = es_p1.shape[0]
    chunk = (NL + nchunk - 1) // nchunk
    for t in prange(chunk_lo, chunk_hi):
        L0 = t * chunk
        L1 = min(NL, L0 + chunk)
        Aup = np.empty(F)
        Alo = np.empty(F)
        LHS = np.empty(F)
        ecu = np.empty(nes)
        ecl = np.empty(nes)
        eu = np.empty(w)
        el = np.empty(w)
        gd = np.zeros(w, np.int64)
        yd = np.zeros(w + 1, np.int64)
        best = -np.inf
        bad = 0
        for L in range(L0, L1):
            x = L
            for k in range(1, w):
                yd[k] = x % Ny
                x //= Ny
                if k <= w - 2:
                    gd[k] = x % Ng
                    x //= Ng
            for hi in range(P):
                gd[w - 1] = hi % Ng
                yd[w] = hi // Ng
                c = hi * NL + L
                pw = 1
                tix = 0
                for xx in range(w - 1, 0, -1):
                    tix = gd[xx] * pw + tix
                    pw *= Ng
                    kk = w - xx
                    ii = toff[kk] + (tix * Ny + yd[xx]) * Ny + yd[w]
                    eu[xx] = Tup[ii]
                    el[xx] = Tlo[ii]
                for f in range(F):
                    LHS[f] = 0.0
                ddir = 0
                if d >= 1:
                    ddir = dirn(yd[d], Ny, ke)
                for a in range(Ng):
                    tix0 = a * pw + tix
                    row = -1
                    if ddir != 0:
                        ee = 0
                        for i in range(1, E + 1):
                            if dirn(yd[d - i], Ny, ke) == ddir:
                                break
                            ee = i
                        rr = 0
                        for l in range(ee + 1):
                            kg = d - 1 - l
                            gk = a if kg == 0 else gd[kg]
                            rr = rr * Ng + gk
                        row = rowbase[yd[d], ee] + rr
                    for b in range(Ny):
                        ii = toff[w] + (tix0 * Ny + b) * Ny + yd[w]
                        eu[0] = Tup[ii]
                        el[0] = Tlo[ii]
                        for q in range(nes):
                            p1 = es_p1[q]
                            p2 = es_p2[q]
                            if p1 < 0:
                                ecu[q] = 0.0
                                ecl[q] = 0.0
                            elif p2 < 0:
                                ecu[q] = eu[p1]
                                ecl[q] = el[p1]
                            else:
                                ecu[q] = up(eu[p1] + eu[p2])
                                ecl[q] = dn(el[p1] + el[p2])
                        vr = L * P + a * Ny + b
                        for f in range(F):
                            bl = np.inf
                            ql = -1
                            for q in range(ch_ptr[f], ch_ptr[f + 1]):
                                xl = ecl[ch_es[q]] + np.float64(V[vr, ch_next[q]])
                                if xl < bl:
                                    bl = xl
                                    ql = q
                            Alo[f] = dn(bl)
                            # the exact minimum over the choices is at most the exact value of the choice ql
                            Aup[f] = up(ecu[ch_es[ql]] + np.float64(V[vr, ch_next[ql]]))
                        wv = wablo[a * Ny + b]
                        for f in range(F):
                            tl = Alo[f]
                            f2 = spur_to[f]
                            if f2 >= 0 and row >= 0:
                                Dlo = Alo[f] - Aup[f2]
                                Dhi = Aup[f] - Alo[f2]
                                lo = 0
                                hj = K
                                while lo < hj:
                                    mid = (lo + hj + 1) // 2
                                    if theta_d[mid] < Dlo:
                                        lo = mid
                                    else:
                                        hj = mid - 1
                                J1 = lo - 1
                                # J(Dhi) >= J(Dlo) because Dhi >= Dlo; count further thresholds below Dhi
                                while lo < K and theta_d[lo + 1] < Dhi:
                                    lo += 1
                                J2 = lo + 1
                                if J1 < 1:
                                    J1 = 1
                                if J2 > K:
                                    J2 = K
                                for J in range(J1, J2 + 1):
                                    br = dn(dn(dn(R0lo[row, J] * Alo[f]) + dn(R1lo[row, J] * Alo[f2])) + THlo[row, J])
                                    if br < tl:
                                        tl = br
                            if equal_w:
                                LHS[f] = dn(LHS[f] + tl)
                            else:
                                LHS[f] = dn(LHS[f] + dn(wv * tl))
                if equal_w:
                    for f in range(F):
                        LHS[f] = dn(wablo[0] * LHS[f])
                for f in range(F):
                    vs = np.float64(V[c, f])
                    if not (vs >= 0.0) or vs == np.inf:
                        bad += 1
                    r = np.nextafter(LHS[f] - vs, -np.inf)
                    if not (r == r):
                        bad += 1
                    if r > best:
                        best = r
        out_max[t] = best
        out_bad[t] = bad
