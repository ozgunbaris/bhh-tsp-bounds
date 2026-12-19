"""boxcells.py (task design, 7 December 2026): floating-point emulation, for the box claims of mft/e3_alternatives
(Mfc.lam and relatives), of
  (1) the exact integrand q = P(C(o) > kappa D eta | A_D, xi1, xi2, D) by the box decomposition of e3 Proposition 4, and
  (2) a first-order cell bound of the phase-1 kind (paper prop:Mcells), box by box, with one disc per centre in every
      signed term.
Not a certificate: no directed rounding, the D integral of a bin by Gauss-Legendre.

Claim C(o) = min_j theta_j (w_j - tau_j) with tau_j over the partners of x_j (e3 Section 1).  Classes of x_j on A_D
(e3 Proposition 4; d_j = d3(x_j)/D, rho_j = |xi_j|, mu_j = min_i max(rho_j, lambda_ij)):
  A  d_j < rho_j          (o not in N3(x_j); pair one-sided)       share shareA (1 for Mfc)
  B  d_j = rho_j          (o third nearest of x_j)                 share clip(1/2 - lam) (j = 1, 2) or 1/2 (j = 3)
  O  rho_j < d_j <= mu_j  (o in N2(x_j), x_j not closed)           share 1/2 (j = 1, 2) or clip(1/2 + lam) (j = 3)
  Cl d_j > mu_j           (x_j closed in {o, x_j, x_k(j)})         same share as O
  M  O and Cl merged where the closedness of x_j decides no F+ status.
Partners: F+ triples ({o,x1,x2} in F+ iff x1 or x2 closed in it; {o,x_i,x3} iff x_i and x3 both closed in it); option
t12always treats {o,x1,x2} as F+ always (allowed: a larger partner set lowers the claim, e3 Theorem 1).
Level conditions (lem:Mlevels with share theta): d_j > sigma_j = eta/theta_j + rho_j/kappa - 1 - c/(kappa D), and for
each partner i of j: d_i < 1 + (lambda_ij - rho_j)/kappa - eta/theta_j.

Cell mode (exact = 0): centres a_j of squares of side h, delta_j = h/sqrt2 (delta_3 = 0), level eta_l (upper end of
the level cell), tau = tau-bar_b of the size bin.  For each box the lower end of d_j gives an outer disc
B(a_j, lo + delta_j) with the cap 2 - #(known points whose lower distance bound is <= the radius), the upper end an
inner disc B(a_j, hi - delta_j) with the cap 2 - #(known points whose upper distance bound is below the radius); the
upper end mu_j of class O uses the cap 0 ("at least one outside point") when the partner bound is surely above mu_j.
A box is usable if the inner disc contains the outer one and its cap is not larger (prop:Mcells (v)).  Class B is kept
only at x3 (exact disc B(xi3, 1), delta_3 = 0, K_3 constant on the cell); at x1 and x2 it is dropped in cell mode.
In cell mode every possibly-F+ triple is treated as F+ (k(j) ambiguous on the cell -> both triples), which lowers the
claim.  Cell value: sum over boxes of max(0, Psi_box).
"""
import math

import numpy as np
from numba import njit

from capprob import cap_prob

CA, CB, CO, CCL, CM, CANY, CNCL = 0, 1, 2, 3, 4, 5, 6


@njit(cache=True)
def geom(a, dl):
    """bounds of rho_j and lambda_ij on the cell, and lower bounds th[i, j] of lambda_ij - rho_i (lem:Mgrad);
    copied from mft/e2_scheme/p1cells.py _geom."""
    rhob = np.empty(3); rhol = np.empty(3); lamb = np.zeros((3, 3)); laml = np.zeros((3, 3)); th = np.zeros((3, 3))
    na = np.empty(3)
    for j in range(3):
        na[j] = math.sqrt(a[j, 0] ** 2 + a[j, 1] ** 2)
        rhob[j] = na[j] + dl[j]
        rhol[j] = max(na[j] - dl[j], 0.0)
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            d = math.sqrt((a[i, 0] - a[j, 0]) ** 2 + (a[i, 1] - a[j, 1]) ** 2)
            lamb[i, j] = d + dl[i] + dl[j]
            laml[i, j] = max(d - dl[i] - dl[j], 0.0)
            base = laml[i, j] - rhob[i]
            if i != 2 and dl[i] > 0.0 and dl[i] < na[i] and dl[i] + dl[j] < d:
                eix = (a[i, 0] - a[j, 0]) / d; eiy = (a[i, 1] - a[j, 1]) / d
                ex = a[i, 0] / na[i]; ey = a[i, 1] / na[i]
                chi = math.sqrt((eix - ex) ** 2 + (eiy - ey) ** 2) + math.sqrt(2.0) * ((dl[i] + dl[j]) / d + dl[i] / na[i])
                mg = d - na[i] - dl[j] - dl[i] * min(chi, 2.0)
                if mg > base:
                    base = mg
            th[i, j] = base
    return rhob, rhol, lamb, laml, th


@njit(cache=True)
def clipv(v):
    if v < 0.0:
        return 0.0
    if v > 1.0:
        return 1.0
    return v


@njit(cache=True)
def share(c, j, lam, shareA):
    if c == CA:
        return shareA
    if c == CANY or c == CNCL:
        return 0.5
    if c == CB:
        return clipv(0.5 - lam) if j < 2 else 0.5
    return 0.5 if j < 2 else clipv(0.5 + lam)


@njit(cache=True)
def _lowcount(j, r, rhol, laml):
    n = 0
    if rhol[j] <= r:
        n += 1
    for i in range(3):
        if i != j and laml[i, j] <= r:
            n += 1
    return n


@njit(cache=True)
def _upcount(j, r, rhob, lamb):
    n = 0
    if rhob[j] < r:
        n += 1
    for i in range(3):
        if i != j and lamb[i, j] <= r:
            n += 1
    return n


@njit(cache=True)
def box_sum(a, dl, eta, tau, Dlo, Dhi, kappa, lam, shareA, t12always, allpart, keepB12, exact, gx, gw, out_nbox):
    """exact = 1 (dl = 0, Dlo = D): returns q = P(C(o) > kappa D eta | A_D, positions).
    exact = 0: returns sum over boxes of max(0, int_Dlo^Dhi 2 D^6 exp(-pi D^2) P(E'_box) dD).
    out_nbox[0] counts usable boxes, out_nbox[1] signed terms evaluated."""
    rhob, rhol, lamb, laml, th = geom(a, dl)
    pn = np.zeros((3, 3), np.bool_)
    for j in range(3):
        for i in range(3):
            if i == j:
                continue
            l = 3 - i - j
            pn[j, i] = laml[i, j] < lamb[l, j]
    rel = np.zeros(3, np.bool_)
    if allpart == 0:
        if t12always == 0:
            if pn[0, 1]:
                rel[0] = True
            if pn[1, 0]:
                rel[1] = True
        if pn[0, 2] and pn[2, 0]:
            rel[0] = True; rel[2] = True
        if pn[1, 2] and pn[2, 1]:
            rel[1] = True; rel[2] = True
    ncls = np.zeros(3, np.int64)
    cls = np.zeros((3, 4), np.int64)
    for j in range(3):
        n = 0
        if allpart == 1 and shareA == 0.5 and lam == 0.0:
            cls[j, 0] = CANY
            ncls[j] = 1
            continue
        if shareA == 0.5 and lam == 0.0:
            # half mode (Mf, Mft): every share 1/2, so only the closedness of x_j can matter
            if rel[j]:
                cls[j, 0] = CNCL; cls[j, 1] = CCL; ncls[j] = 2
            else:
                cls[j, 0] = CANY; ncls[j] = 1
            continue
        cls[j, n] = CA; n += 1
        if exact == 1:
            if j == 2 or keepB12 == 1:
                cls[j, n] = CB; n += 1
        elif j == 2 and dl[2] == 0.0:
            cls[j, n] = CB; n += 1
        if rel[j]:
            cls[j, n] = CO; n += 1
            cls[j, n] = CCL; n += 1
        else:
            cls[j, n] = CM; n += 1
        ncls[j] = n
    mub = np.empty(3); mul = np.empty(3)
    for j in range(3):
        mb = 1e300; ml = 1e300
        for i in range(3):
            if i == j:
                continue
            vb = max(rhob[j], lamb[i, j]); vl = max(rhol[j], laml[i, j])
            if vb < mb:
                mb = vb
            if vl < ml:
                ml = vl
        mub[j] = mb; mul[j] = ml
    cx = np.array([a[0, 0], a[1, 0], a[2, 0]]); cy = np.array([a[0, 1], a[1, 1], a[2, 1]])
    thj = np.empty(3)
    part = np.zeros((3, 3), np.bool_)
    sb = np.empty(3)
    ts = np.zeros((3, 2), np.int64); tn = np.zeros((3, 2), np.int64); tr = np.zeros((3, 2)); tk = np.zeros((3, 2), np.int64)
    ntm = np.zeros(3, np.int64)
    nr = np.zeros(3, np.int64); R = np.zeros((3, 2)); K = np.zeros((3, 2), np.int64)
    gh = np.zeros(2, np.int64)
    total = 0.0
    for i0 in range(ncls[0]):
        for i1 in range(ncls[1]):
            for i2 in range(ncls[2]):
                cc0 = cls[0, i0]; cc1 = cls[1, i1]; cc2 = cls[2, i2]
                ok = True
                for j in range(3):
                    cj = cc0 if j == 0 else (cc1 if j == 1 else cc2)
                    thj[j] = share(cj, j, lam, shareA)
                    if thj[j] <= 0.0:
                        ok = False
                if not ok:
                    continue
                for p in range(3):
                    for q in range(3):
                        part[p, q] = False
                if allpart == 1:
                    for p in range(3):
                        for q in range(3):
                            if p != q:
                                part[p, q] = True
                else:
                    f12 = t12always == 1 or (cc0 == CCL and pn[0, 1]) or (cc1 == CCL and pn[1, 0])
                    f13 = cc0 == CCL and pn[0, 2] and cc2 == CCL and pn[2, 0]
                    f23 = cc1 == CCL and pn[1, 2] and cc2 == CCL and pn[2, 1]
                    if f12:
                        part[0, 1] = True; part[1, 0] = True
                    if f13:
                        part[0, 2] = True; part[2, 0] = True
                    if f23:
                        part[1, 2] = True; part[2, 1] = True
                for i in range(3):
                    v = 1e300
                    for j in range(3):
                        if j != i and part[j, i]:
                            u = 1.0 + th[j, i] / kappa - eta / thj[j]
                            if u < v:
                                v = u
                    sb[i] = v
                for j in range(3):
                    cj = cc0 if j == 0 else (cc1 if j == 1 else cc2)
                    dj = dl[j]
                    s = eta / thj[j] + rhob[j] / kappa - 1.0 + tau
                    n = 0
                    if cj == CB:
                        Klo = 0; Khi = 0
                        for i in range(3):
                            if i == j:
                                continue
                            if lamb[i, j] < rhol[j]:
                                Klo += 1
                            if laml[i, j] < rhob[j]:
                                Khi += 1
                        if Klo != Khi or dj > 0.0 or 2 - Klo < 0:
                            ok = False
                            break
                        if not (s < rhol[j]) or not (sb[j] > rhob[j]):
                            ok = False
                            break
                        ts[j, n] = 1; tn[j, n] = 1; tr[j, n] = rhob[j]; tk[j, n] = 2 - Klo; n += 1
                        if 1 - Klo >= 0:
                            ts[j, n] = -1; tn[j, n] = 1; tr[j, n] = rhob[j]; tk[j, n] = 1 - Klo; n += 1
                        ntm[j] = n
                        continue
                    if cj == CA or cj == CANY or cj == CNCL:
                        lo = s
                    elif cj == CO or cj == CM:
                        lo = max(s, rhob[j])
                    else:
                        lo = max(s, mub[j])
                    haslo = lo > 0.0
                    Rlo = 0.0; klo = 2
                    if haslo:
                        Rlo = lo + dj
                        klo = 2 - _lowcount(j, Rlo, rhol, laml)
                        if klo < 0:
                            ok = False
                            break
                    hashi = False
                    Rhi = 0.0; khi = 0
                    if cj == CA:
                        Rhi = min(rhol[j], sb[j]) - dj
                        khi = 2 - _upcount(j, Rhi, rhob, lamb)
                        hashi = True
                    elif cj == CNCL:
                        # not closed: d_j <= mu_j; the known point at distance mu_j counts, as do the known points
                        # whose upper distance bound is below mu-lower
                        if sb[j] >= mub[j]:
                            nk = 1
                            if rhob[j] < mul[j]:
                                nk += 1
                            for i in range(3):
                                if i != j and lamb[i, j] < mul[j]:
                                    nk += 1
                            Rhi = mul[j] - dj
                            khi = 2 - nk
                        else:
                            Rhi = min(mul[j], sb[j]) - dj
                            khi = 2 - _upcount(j, Rhi, rhob, lamb)
                        hashi = True
                    elif cj == CO:
                        if sb[j] >= mub[j]:
                            Rhi = mul[j] - dj
                            khi = 0
                        else:
                            Rhi = min(mul[j], sb[j]) - dj
                            khi = 2 - _upcount(j, Rhi, rhob, lamb)
                        hashi = True
                    elif sb[j] < 1e299:
                        Rhi = sb[j] - dj
                        khi = 2 - _upcount(j, Rhi, rhob, lamb)
                        hashi = True
                    if hashi:
                        if Rhi <= 0.0:
                            ok = False
                            break
                        if haslo and (Rhi < Rlo or khi > klo):
                            ok = False
                            break
                    ts[j, n] = 1
                    if haslo:
                        tn[j, n] = 1; tr[j, n] = Rlo; tk[j, n] = klo
                    else:
                        tn[j, n] = 0; tr[j, n] = 0.0; tk[j, n] = 2
                    n += 1
                    if hashi and khi >= 0:
                        ts[j, n] = -1; tn[j, n] = 1; tr[j, n] = Rhi; tk[j, n] = khi; n += 1
                    ntm[j] = n
                if not ok:
                    continue
                out_nbox[0] += 1
                val = 0.0
                for t0 in range(ntm[0]):
                    for t1 in range(ntm[1]):
                        for t2 in range(ntm[2]):
                            sg = 1
                            for j in range(3):
                                t = t0 if j == 0 else (t1 if j == 1 else t2)
                                sg *= ts[j, t]
                                nr[j] = tn[j, t]
                                R[j, 0] = tr[j, t]; K[j, 0] = tk[j, t]
                                R[j, 1] = 0.0; K[j, 1] = 99
                            out_nbox[1] += 1
                            if exact == 1:
                                val += sg * cap_prob(cx, cy, nr, R, K, Dlo * Dlo, gh)
                            else:
                                acc = 0.0
                                for g in range(gx.shape[0]):
                                    D = Dlo + (Dhi - Dlo) * gx[g]
                                    acc += gw[g] * 2.0 * D ** 6 * math.exp(-math.pi * D * D) * cap_prob(cx, cy, nr, R, K, D * D, gh)
                                val += sg * acc * (Dhi - Dlo)
                if exact == 1:
                    total += val
                elif val > 0.0:
                    total += val
    return total
