"""Verified evaluation of the cell bounds of method (b) for (1/2) E°[A_o] (directed rounding).

Every floating-point operation whose result is not exact is followed by a step to the neighbouring double in the
safe direction (up/dn of cert/verified.py, i.e. np.nextafter).  exp and acos come from cert/verified.py (expneg,
lens_bounds), which builds them from + - * / sqrt with explicit truncation bounds.  Lower bounds of
nonnegative quantities are clamped at 0 (dnp).

Mathematics (statement and proof of the level bound: run_ao.py):
  corner phi(a, b, s) = P(N(a) <= 0, N(b) <= 1, N(s) <= 2 [, #background in B(x, v) <= nmax]),
  N(rho) = number of background points plus the partner x in B(o, rho), nmax = 2 - 1{|ox| <= v}.
  With the active radii sorted, rho_1 < ... < rho_n, the counts in annulus_i n B(x,v) (area alpha_i),
  annulus_i minus B(x,v) (beta_i) and B(x,v) minus B(o, rho_n) (gamma) are independent Poisson variables, so
      phi = exp(-X) * poly(alpha, beta, gamma),   X = sum alpha + sum beta + gamma = |B(o, rho_n) u B(x, v)|,
  with a polynomial of nonnegative coefficients (recursion over the annuli; the caps bound the counts).
  Both factors are bounded separately: poly increases in every area, exp(-X) decreases in X, so
      lo = exp(-X_hi) * poly(lower areas),  hi = exp(-X_lo) * poly(upper areas),
  each product rounded outward.  X depends only on rho_n, so exp(-X) is cached per radius.
  A (sub)cell probability is the alternating sum of 8 corners (inclusion-exclusion; {N(a1) <= 0} is contained
  in {N(a0) <= 0} for a0 < a1, likewise for b and s).  Its upper bound is the sum of the upper bounds of the
  + corners minus the sum of the lower bounds of the - corners.

Lengths: integers in units of 2^-12 (radii, cells, d) and 2^-30 (partner position, thresholds v); all exact
doubles; all branch decisions (partner inside B(o, r), o inside B(x, v), lens cases) are exact integer tests.
"""
import os
import sys
import numpy as np
from numba import njit, prange

HERE = os.path.dirname(os.path.abspath(__file__))
_CERT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "cert"))
# on the Mac: the project's cert/; on a cluster node the sources of cert/ are unpacked in the working directory
sys.path.insert(0, _CERT if os.path.exists(os.path.join(_CERT, "verified.py")) else os.getcwd())
from verified import up, dn, expneg, lens_bounds, PI_LO, PI_HI  # noqa: E402

S12 = 2.0 ** -12
S30 = 2.0 ** -30
SH = 262144                     # 2^(30-12): units of 2^-12 -> units of 2^-30
EPS30 = 1024                    # partner offset eps = 2^-20 inside its d-cell, in units of 2^-30
INFK = 1 << 40                  # a key at or above INFK stands for an infinite radius


@njit(inline='always')
def dnp(x):
    """rounded-down lower bound of a nonnegative quantity, clamped at 0"""
    y = dn(x)
    return y if y > 0.0 else 0.0


@njit(cache=True)
def lens_enc30(d30, r30, v30):
    """(lo, hi) for |B(o, r) n B(x, v)|, |ox| = d; integer inputs in units of 2^-30 (below 2^40, so exact
    doubles after scaling).  The three cases are decided exactly in integers."""
    if r30 <= 0 or v30 <= 0:
        return 0.0, 0.0
    if d30 >= r30 + v30:
        return 0.0, 0.0
    diff = r30 - v30 if r30 > v30 else v30 - r30
    if d30 <= diff:
        m = (r30 if r30 < v30 else v30) * S30
        return dnp(PI_LO * dnp(m * m)), up(PI_HI * up(m * m))
    return lens_bounds(r30 * S30, v30 * S30, d30 * S30)


@njit(cache=True)
def poly_corner(key1, k1, q1l, q1h, L1l, L1h, x1,
                key2, k2, q2l, q2h, L2l, L2h, x2,
                key3, k3, q3l, q3h, L3l, L3h, x3,
                nmax, gl, gh, with_x, wb):
    """(lo, hi) of the polynomial factor of P(N(r_i) <= k_i, i = 1, 2, 3 [, #background in B(x,v) <= nmax]).
    key: integer giving the exact order of the radii (<= 0: no constraint; >= INFK: probability 0);
    q = r^2 enclosure; L = |B(o, r) n B(x, v)| enclosure; x = 1 if the partner lies in B(o, r);
    [gl, gh] = enclosure of gamma = |B(x, v) minus B(o, r_max)|.
    lo uses the lower area bounds, hi the upper ones (the polynomial increases in every area).
    wb: work buffer of shape (2, 2, 3, 3) = [cur/next][lo/hi][count][count in V]."""
    if key1 >= INFK or key2 >= INFK or key3 >= INFK:
        return 0.0, 0.0
    c1 = (key1, k1, q1l, q1h, L1l, L1h, x1)
    c2 = (key2, k2, q2l, q2h, L2l, L2h, x2)
    c3 = (key3, k3, q3l, q3h, L3l, L3h, x3)
    if c2[0] < c1[0]:
        c1, c2 = c2, c1
    if c3[0] < c2[0]:
        c2, c3 = c3, c2
        if c2[0] < c1[0]:
            c1, c2 = c2, c1
    for a in range(2):
        for c in range(3):
            for cv in range(3):
                wb[0, a, c, cv] = 0.0
    wb[0, 0, 0, 0] = 1.0
    wb[0, 1, 0, 0] = 1.0
    cur = 0
    pql = 0.0; pqh = 0.0
    pLl = 0.0; pLh = 0.0
    pkey = 0
    for step in range(3):
        cc = c1 if step == 0 else (c2 if step == 1 else c3)
        key = cc[0]
        if key <= 0:
            continue
        cap = cc[1] - cc[6]
        if cap < 0:
            return 0.0, 0.0
        if key == pkey:
            for a in range(2):
                for c in range(cap + 1, 3):
                    for cv in range(3):
                        wb[cur, a, c, cv] = 0.0
            continue
        dql = dnp(cc[2] - pqh)
        dqh = up(cc[3] - pql)
        Al = dnp(PI_LO * dql)
        Ah = up(PI_HI * dqh)
        if with_x:
            al = dnp(cc[4] - pLh)
            ah = up(cc[5] - pLl)
            if ah > Ah:
                ah = Ah
        else:
            al = 0.0
            ah = 0.0
        bl = dnp(Al - ah)
        bh = up(Ah - al)
        pa1l = al; pa1h = ah
        pa2l = dnp(dnp(al * al) * 0.5); pa2h = up(up(ah * ah) * 0.5)
        pb1l = bl; pb1h = bh
        pb2l = dnp(dnp(bl * bl) * 0.5); pb2h = up(up(bh * bh) * 0.5)
        nx = 1 - cur
        for a in range(2):
            for c in range(3):
                for cv in range(3):
                    wb[nx, a, c, cv] = 0.0
        for c in range(cap + 1):
            for cv in range(nmax + 1):
                plo = wb[cur, 0, c, cv]
                phi = wb[cur, 1, c, cv]
                if phi == 0.0:
                    continue
                for u in range(cap - c + 1):
                    if cv + u > nmax:
                        break
                    if u == 0:
                        tul = plo; tuh = phi
                    elif u == 1:
                        tul = dnp(plo * pa1l); tuh = up(phi * pa1h)
                    else:
                        tul = dnp(plo * pa2l); tuh = up(phi * pa2h)
                    for w in range(cap - c - u + 1):
                        if w == 0:
                            tl = tul; th = tuh
                        elif w == 1:
                            tl = dnp(tul * pb1l); th = up(tuh * pb1h)
                        else:
                            tl = dnp(tul * pb2l); th = up(tuh * pb2h)
                        i2 = c + u + w; j2 = cv + u
                        oh = wb[nx, 1, i2, j2]
                        if oh == 0.0:
                            wb[nx, 0, i2, j2] = tl
                            wb[nx, 1, i2, j2] = th
                        else:
                            wb[nx, 0, i2, j2] = dnp(wb[nx, 0, i2, j2] + tl)
                            wb[nx, 1, i2, j2] = up(oh + th)
        cur = nx
        pql = cc[2]; pqh = cc[3]
        pLl = cc[4]; pLh = cc[5]
        pkey = key
    rl = 0.0; rh = 0.0
    if with_x:
        Q1l = dnp(1.0 + gl); Q1h = up(1.0 + gh)
        Q2l = dnp(Q1l + dnp(dnp(gl * gl) * 0.5)); Q2h = up(Q1h + up(up(gh * gh) * 0.5))
        for c in range(3):
            for cv in range(nmax + 1):
                plo = wb[cur, 0, c, cv]
                phi = wb[cur, 1, c, cv]
                if phi == 0.0:
                    continue
                m = nmax - cv
                if m == 0:
                    tl = plo; th = phi
                elif m == 1:
                    tl = dnp(plo * Q1l); th = up(phi * Q1h)
                else:
                    tl = dnp(plo * Q2l); th = up(phi * Q2h)
                rl = dnp(rl + tl)
                rh = up(rh + th)
    else:
        for c in range(3):
            for cv in range(3):
                if wb[cur, 1, c, cv] != 0.0:
                    rl = dnp(rl + wb[cur, 0, c, cv])
                    rh = up(rh + wb[cur, 1, c, cv])
    return rl, rh


@njit(cache=True)
def exp_union(ql, qh, Vl, Vh, Ll, Lh, with_x):
    """(lo, hi) of exp(-X), X = |B(o, r) u B(x, v)| = pi r^2 + pi v^2 - L (with_x) or pi r^2;
    [ql, qh] encloses r^2, [Vl, Vh] encloses pi v^2, [Ll, Lh] encloses L.  Also returns gamma bounds."""
    Dl = dnp(PI_LO * ql); Dh = up(PI_HI * qh)
    if with_x:
        gl = dnp(Vl - Lh); gh = up(Vh - Ll)
        if gh < 0.0:
            gh = 0.0
        Xl = dnp(Dl + gl); Xh = up(Dh + gh)
    else:
        gl = 0.0; gh = 0.0
        Xl = Dl; Xh = Dh
    el, _ = expneg(Xh)
    _, eh = expneg(Xl)
    return el, eh, gl, gh


@njit(cache=True)
def corner_full_v(ka, kb, kc, d30, v30, with_x):
    """(lo, hi) of one corner P(N(a) <= 0, N(b) <= 1, N(s) <= 2 [, D_x > v]) from the same building blocks as
    level_E_v (test entry point).  Keys a, b, s in units of 2^-12 (0: no constraint, INFK: infinite);
    partner distance d30 and threshold v30 in units of 2^-30."""
    if ka >= INFK or kb >= INFK or kc >= INFK:
        return 0.0, 0.0
    wb = np.zeros((2, 2, 3, 3))
    ra = ka * S12; rb = kb * S12; rc = kc * S12
    if with_x:
        Lal, Lah = lens_enc30(d30, ka * SH, v30)
        Lbl, Lbh = lens_enc30(d30, kb * SH, v30)
        Lcl, Lch = lens_enc30(d30, kc * SH, v30)
        v = v30 * S30
        Vl = dnp(PI_LO * dnp(v * v)); Vh = up(PI_HI * up(v * v))
        nmax = 1 if d30 <= v30 else 2
        xa = 1 if d30 <= ka * SH else 0
        xb = 1 if d30 <= kb * SH else 0
        xc = 1 if d30 <= kc * SH else 0
    else:
        Lal = 0.0; Lah = 0.0; Lbl = 0.0; Lbh = 0.0; Lcl = 0.0; Lch = 0.0
        Vl = 0.0; Vh = 0.0; nmax = 2; xa = 0; xb = 0; xc = 0
    km = kc; Lml = Lcl; Lmh = Lch
    if kb > km:
        km = kb; Lml = Lbl; Lmh = Lbh
    if ka > km:
        km = ka; Lml = Lal; Lmh = Lah
    rm = km * S12
    el, eh, gl, gh = exp_union(rm * rm, rm * rm, Vl, Vh, Lml, Lmh, with_x)
    pl, ph = poly_corner(ka, 0, ra * ra, ra * ra, Lal, Lah, xa,
                         kb, 1, rb * rb, rb * rb, Lbl, Lbh, xb,
                         kc, 2, rc * rc, rc * rc, Lcl, Lch, xc,
                         nmax, gl, gh, with_x, wb)
    return dnp(pl * el), up(ph * eh)


@njit(parallel=True, cache=True)
def cell_probs_v(A, B, S, mask):
    """(P_lo, P_hi) for every cell with mask[i, j, k]; no partner.  Boundaries in units of 2^-12; an entry
    INFK makes the cell open."""
    na = len(A) - 1; nb = len(B) - 1; ns = len(S) - 1
    Plo = np.zeros((na, nb, ns)); Phi = np.zeros((na, nb, ns))
    for k in prange(ns):
        wb = np.zeros((2, 2, 3, 3))
        for i in range(na):
            for j in range(nb):
                if not mask[i, j, k]:
                    continue
                spl = 0.0; sph = 0.0; sml = 0.0; smh = 0.0
                for ia in range(2):
                    ka = A[i + ia]
                    for ib in range(2):
                        kb = B[j + ib]
                        for js in range(2):
                            kc = S[k + js]
                            if ka >= INFK or kb >= INFK or kc >= INFK:
                                continue
                            km = ka if ka > kb else kb
                            if kc > km:
                                km = kc
                            xa = ka * S12; xb = kb * S12; xc = kc * S12; xm = km * S12
                            qm = xm * xm                       # exact squares (keys below 2^15)
                            el, eh, gl, gh = exp_union(qm, qm, 0.0, 0.0, 0.0, 0.0, False)
                            pl, ph = poly_corner(ka, 0, xa * xa, xa * xa, 0.0, 0.0, 0,
                                                 kb, 1, xb * xb, xb * xb, 0.0, 0.0, 0,
                                                 kc, 2, xc * xc, xc * xc, 0.0, 0.0, 0,
                                                 2, 0.0, 0.0, False, wb)
                            lo = dnp(pl * el); hi = up(ph * eh)
                            if (ia + ib + js) % 2 == 0:
                                spl = dnp(spl + lo); sph = up(sph + hi)
                            else:
                                sml = dnp(sml + lo); smh = up(smh + hi)
                lo = dn(spl - smh)
                Plo[i, j, k] = lo if lo > 0.0 else 0.0
                Phi[i, j, k] = up(sph - sml)
    return Plo, Phi


@njit(cache=True)
def _corner_at(ia_, jb_, js, A, B, sa, sb, d30, nmax, Vl, Vh,
               LAl, LAh, LBl, LBh, LSl, LSh, EAl, EAh, EBl, EBh, ESl, ESh, stEA, stEB, stES, it, qA, qB, qS, wb):
    """(lo, hi) of the corner (A[ia_], B[jb_], s_js) with the partner at d30 (lens caches filled by the caller;
    exponential caches filled here on demand)."""
    ka = A[ia_]; kb = B[jb_]
    kc = sa if js == 0 else sb
    if ka >= INFK or kb >= INFK:
        return 0.0, 0.0
    # the largest active radius decides the exponent
    km = kc; src = 2
    if kb > km:
        km = kb; src = 1
    if ka > km:
        km = ka; src = 0
    if src == 0:
        if stEA[ia_] != it:
            el, eh, gl, gh = exp_union(qA[ia_], qA[ia_], Vl, Vh, LAl[ia_], LAh[ia_], True)
            EAl[ia_, 0] = el; EAh[ia_, 0] = eh; EAl[ia_, 1] = gl; EAh[ia_, 1] = gh
            stEA[ia_] = it
        el = EAl[ia_, 0]; eh = EAh[ia_, 0]; gl = EAl[ia_, 1]; gh = EAh[ia_, 1]
    elif src == 1:
        if stEB[jb_] != it:
            el, eh, gl, gh = exp_union(qB[jb_], qB[jb_], Vl, Vh, LBl[jb_], LBh[jb_], True)
            EBl[jb_, 0] = el; EBh[jb_, 0] = eh; EBl[jb_, 1] = gl; EBh[jb_, 1] = gh
            stEB[jb_] = it
        el = EBl[jb_, 0]; eh = EBh[jb_, 0]; gl = EBl[jb_, 1]; gh = EBh[jb_, 1]
    else:
        if stES[js] != it:
            el, eh, gl, gh = exp_union(qS[js], qS[js], Vl, Vh, LSl[js], LSh[js], True)
            ESl[js, 0] = el; ESh[js, 0] = eh; ESl[js, 1] = gl; ESh[js, 1] = gh
            stES[js] = it
        el = ESl[js, 0]; eh = ESh[js, 0]; gl = ESl[js, 1]; gh = ESh[js, 1]
    xa = 1 if d30 <= ka * SH else 0
    xb = 1 if d30 <= kb * SH else 0
    xc = 1 if d30 <= kc * SH else 0
    pl, ph = poly_corner(ka, 0, qA[ia_], qA[ia_], LAl[ia_], LAh[ia_], xa,
                         kb, 1, qB[jb_], qB[jb_], LBl[jb_], LBh[jb_], xb,
                         kc, 2, qS[js], qS[js], LSl[js], LSh[js], xc,
                         nmax, gl, gh, True, wb)
    return dnp(pl * el), up(ph * eh)


@njit(parallel=True, cache=True)
def level_E_v(Fv, h_u, ks_u, A, B, S, cand, dcut_u):
    """Upper bounds of the finite part of the upper sums for E[N_t ; C]: d-cells [l, l+h] with
    A[i] <= l < dcut_u[k], partner at l + 2^-20, fine D_o bins (s, s+ks] inside (S[k], S[k+1]],
    threshold v = floor_{2^-30}((l - c - t)/kappa - 2^-20 - (s+ks)); Fv[il] = floor(2^30 (l - c - t)/kappa)
    for l = il*h_u.  All boundaries are multiples of h_u and ks_u is a multiple of h_u (the caller asserts
    this).  Returns E_hi[i, j, k] (0 for non-candidates)."""
    na = len(A) - 1; nb = len(B) - 1; ns = len(S) - 1
    E = np.zeros((na, nb, ns))
    for k in prange(ns):
        cnt = 0
        for i in range(na):
            for j in range(nb):
                if cand[i, j, k]:
                    cnt += 1
        if cnt == 0:
            continue
        ci = np.empty(cnt, np.int64); cj = np.empty(cnt, np.int64)
        acc = np.zeros(cnt)
        cnt = 0
        amin = INFK
        for i in range(na):
            for j in range(nb):
                if cand[i, j, k]:
                    ci[cnt] = i; cj[cnt] = j; cnt += 1
                    if A[i] < amin:
                        amin = A[i]
        wb = np.zeros((2, 2, 3, 3))
        qA = np.zeros(na + 1); qB = np.zeros(nb + 1); qS = np.zeros(2)
        for i in range(na + 1):
            if A[i] < INFK:
                x = A[i] * S12
                qA[i] = x * x                       # exact: keys below 2^15
        for j in range(nb + 1):
            if B[j] < INFK:
                x = B[j] * S12
                qB[j] = x * x
        LAl = np.zeros(na + 1); LAh = np.zeros(na + 1); LBl = np.zeros(nb + 1); LBh = np.zeros(nb + 1)
        LSl = np.zeros(2); LSh = np.zeros(2)
        EAl = np.zeros((na + 1, 2)); EAh = np.zeros((na + 1, 2)); EBl = np.zeros((nb + 1, 2)); EBh = np.zeros((nb + 1, 2))
        ESl = np.zeros((2, 2)); ESh = np.zeros((2, 2))
        stLA = np.full(na + 1, -1, np.int64); stLB = np.full(nb + 1, -1, np.int64)
        stEA = np.full(na + 1, -1, np.int64); stEB = np.full(nb + 1, -1, np.int64); stES = np.full(2, -1, np.int64)
        TL = np.zeros((na + 1, nb + 1, 2)); TH = np.zeros((na + 1, nb + 1, 2))
        stT = np.full((na + 1, nb + 1), -1, np.int64)
        s0 = S[k]; s1 = S[k + 1]
        nbins = (s1 - s0) // ks_u
        il0 = amin // h_u
        il1 = dcut_u[k] // h_u
        it = 0
        hh = h_u * S12
        for ibin in range(nbins):
            sa = s0 + ibin * ks_u
            sb = sa + ks_u
            xs = sa * S12; xs2 = sb * S12
            qS[0] = xs * xs; qS[1] = xs2 * xs2
            for il in range(il0, il1):
                it += 1
                l_u = il * h_u
                d30 = l_u * SH + EPS30
                v30 = Fv[il] - EPS30 - sb * SH
                if v30 < 0:
                    v30 = 0
                v = v30 * S30
                Vl = dnp(PI_LO * dnp(v * v)); Vh = up(PI_HI * up(v * v))
                nmax = 1 if d30 <= v30 else 2
                lo, hi = lens_enc30(d30, sa * SH, v30)
                LSl[0] = lo; LSh[0] = hi
                lo, hi = lens_enc30(d30, sb * SH, v30)
                LSl[1] = lo; LSh[1] = hi
                lo_ = l_u * S12
                w = up(PI_HI * (hh * (2.0 * lo_ + hh)))     # pi((l+h)^2 - l^2); the product is exact
                for q in range(cnt):
                    i = ci[q]; j = cj[q]
                    if A[i] > l_u:
                        continue
                    for di in range(2):
                        ii = i + di
                        if stLA[ii] != it:
                            if A[ii] < INFK:
                                lo, hi = lens_enc30(d30, A[ii] * SH, v30)
                            else:
                                lo = 0.0; hi = 0.0
                            LAl[ii] = lo; LAh[ii] = hi; stLA[ii] = it
                    for dj in range(2):
                        jj = j + dj
                        if stLB[jj] != it:
                            if B[jj] < INFK:
                                lo, hi = lens_enc30(d30, B[jj] * SH, v30)
                            else:
                                lo = 0.0; hi = 0.0
                            LBl[jj] = lo; LBh[jj] = hi; stLB[jj] = it
                    for di in range(2):
                        for dj in range(2):
                            ii = i + di; jj = j + dj
                            if stT[ii, jj] != it:
                                for js in range(2):
                                    lo, hi = _corner_at(ii, jj, js, A, B, sa, sb, d30, nmax, Vl, Vh,
                                                        LAl, LAh, LBl, LBh, LSl, LSh, EAl, EAh, EBl, EBh, ESl, ESh,
                                                        stEA, stEB, stES, it, qA, qB, qS, wb)
                                    TL[ii, jj, js] = lo; TH[ii, jj, js] = hi
                                stT[ii, jj] = it
                    # + corners: (i,j,s) (i+1,j+1,s) (i+1,j,s2) (i,j+1,s2); - corners: the other four
                    ph = up(up(up(TH[i, j, 0] + TH[i + 1, j + 1, 0]) + TH[i + 1, j, 1]) + TH[i, j + 1, 1])
                    ml = dnp(dnp(dnp(TL[i + 1, j, 0] + TL[i, j + 1, 0]) + TL[i, j, 1]) + TL[i + 1, j + 1, 1])
                    Uh = up(ph - ml)
                    if Uh > 0.0:
                        acc[q] = up(acc[q] + up(w * Uh))
        for q in range(cnt):
            E[ci[q], cj[q], k] = acc[q]
    return E


@njit(cache=True)
def tail_hi(dcut, glo, kappa):
    """Upper bound of int_{d >= dcut} 2 pi d P_d(z(o,x) < t, D_o <= s1) dd given a lower bound glo > 0 of
    g = (dcut - c - t)/kappa - s1:   kappa * max(kappa, dcut/g) * e^{-u} (u^2/2 + 2u + 3),  u = pi g^2.
    The expression decreases in g, so the lower bound glo may be used; dcut is an exact double."""
    u = dnp(PI_LO * dnp(glo * glo))
    _, e = expneg(u)
    pol = up(up(up(0.5 * up(u * u)) + up(2.0 * u)) + 3.0)
    fac = up(dcut / glo)
    if fac < kappa:
        fac = kappa
    return up(up(up(kappa * fac) * e) * pol)


@njit(cache=True)
def level_value_v(Plo, Efin, Tk, cand):
    """Level bound: E_hi = Efin + Tk[k] (finite part plus tail), value of a cell P_lo - E_hi/2; the sum over the
    candidate cells whose value is positive (any selection is valid).  Returns (value, count, positive mask)."""
    na, nb, ns = Plo.shape
    tot = 0.0
    n = 0
    pos = np.zeros((na, nb, ns), np.bool_)
    for i in range(na):
        for j in range(nb):
            for k in range(ns):
                if not cand[i, j, k]:
                    continue
                Ehi = up(Efin[i, j, k] + Tk[k])
                val = dn(Plo[i, j, k] - up(0.5 * Ehi))
                if val > 0.0:
                    tot = dnp(tot + val)
                    n += 1
                    pos[i, j, k] = True
    return tot, n, pos


@njit(cache=True)
def add_level(total, dt, bj):
    """total + dt * max(0, bj), rounded down (dt > 0 exact)"""
    if bj <= 0.0:
        return total
    return dnp(total + dnp(dt * bj))
