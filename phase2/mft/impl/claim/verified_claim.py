"""
Lower bound, with directed rounding, for the claim term E°[C(o)] of the claims Mfc.5t (DESIGN_MFT.md Option 1) and
Mft (Option 3, half-share mode), and for the phase-1 degree term M (mode 0, the phase-1 rule).

Written 7 December 2026 (task C1, mft/impl/claim).  Mathematics: mft/design/DESIGN_MFT.md Lemmas 3 to 5 and
Proposition 6 with the corrections C1 to C4 of mft/verify_math/README.md (complete proof in its Section 3.2) and item 6
of Section 7 of mft/verify_numbers/README.md.

Primitives.  Every primitive of the phase-1 cell sum is imported unchanged from verified_deg.py of this folder (a copy of
cert/verified_deg.py with the same SHA-256 value, 59bc8a7f...): the squares and their mu_Z weights (disk_cells), the
geometry of the four sites with directed rounding (shape_geometry), the bounds (i) to (iii) of prop:Mcells including
lem:Mgrad (cell_bounds, beta_gradient_bound), the union areas of at most four disks by lem:power and the cell event
with its I_p enclosures (cell_event), the argument check (args_ok).  This file adds the class loop, the pessimistic
F+ rule, the shares, the cap rules of Proposition 6 and the class-B disk at x3.  Every floating-point operation that
enters a bound is followed by a step to the neighbouring double in the safe direction (up, dn), as in phase 1.

Claim (u = o, N3(o) = (p1, p2, p3), x_j = D xi_j, xi_3 = (1, 0), rho_j = |xi_j|, lambda_ij = |xi_i - xi_j|):
    C(o) = min_j s_j (w(o, x_j) - tau_j),   tau_j = max over partners i of j of min(w(o, x_j), w(x_j, x_i)).
Classes of x_j (d_j = d3(x_j) / D, mu_j = min_i max(rho_j, lambda_ij)):
    A  d_j < rho_j  (o not in N3(x_j))            B  d_j = rho_j (o third nearest of x_j)
    O  rho_j < d_j <= mu_j (x_j not closed)        Cl d_j > mu_j (x_j closed with its nearest star point)
    M  d_j > rho_j (O and Cl merged where the closedness of x_j decides no F+ status)
Shares of Mfc.5t (coarse rule at lambda = 1/2): A 1;  B 0 at x1, x2 (box dropped) and 1/2 at x3;  O, Cl, M 1/2 at x1,
x2 and 1 at x3.  Mft: every share 1/2, classes NCL (not closed, d_j <= mu_j) and Cl where the closedness can decide an
F+ status, ANY elsewhere.  Partners (both claims): {p1, p2} always; {o, x_i, x3} when x_i and x3 are both in class Cl
and each may be the nearest star point of the other (pessimistic F+ rule: an undecided triple counts as F+).
Mode 0 (phase-1 rule for M): every share 1/2, every pair a partner, no classes, and the point o is counted in an upper
disk when its upper distance bound is at most the radius (phase-1 level_radii); the value equals M_lower bit for bit.

Box event (Proposition 6).  For a cell (squares Z1, Z2, level cell (eta_{l-1}, eta_l], size bin [D_b, D_{b-1}]) and a
joint class, at eta_l and with the shift t_b >= -c/(kappa D) of the bin:
  sigma_j = eta_l / s_j + rhobar_j / kappa - 1 + t_b  (upper bound),
  U_j     = min over partners i of j of (1 + theta_ij / kappa - eta_l / s_i)  (lower bound; theta_ij <= lambda_ij - rho_i
            by prop:Mcells (ii) and lem:Mgrad),
  lower end L_j = sigma_j (A, ANY, NCL), max(sigma_j, rhobar_j) (O, M), max(sigma_j, mubar_j) (Cl);
            radius r_j = L_j + delta_j, cap k_j = 2 - #(known points whose lower distance bound is <= r_j);
  upper end H_j = min(rholow_j, U_j) (A), U_j (M, Cl, ANY; none without partners); for O and NCL the end mu_j:
            if U_j >= mubar_j (or no partner): radius mulow_j - delta_j with cap 0 (O; C3), and for NCL cap -1 when both
            star points have upper distance bound <= mulow_j, else 0; otherwise H_j = min(mulow_j, U_j);
            radius rbar_j = H_j - delta_j, cap kbar_j = 2 - #(known points whose upper distance bound is below rbar_j;
            the point o strictly below (item 6 of verify_numbers), the star points at most rbar_j);
  class B at x3 only: K_3 = #{i : lambda_i3 < 1} constant on the cell, sigma_3 < 1 < U_3 on the cell; lower and upper
            disk both B(xi_3, 1) with caps 2 - K_3 and 1 - K_3 (the event N(B(xi_3, 1) - B(o, 1)) = 2 - K_3).
  An upper cap below 0 means that three known points lie strictly within H_j, so the upper condition holds and no upper
  disk is needed.  A box is usable when every lower cap is >= 0 and every upper disk has rbar_j > 0, rbar_j >= r_j and
  kbar_j <= k_j.  The value of a usable box is max(0, lower bound of the signed sum) from cell_event (the sign of each
  product term is (-1)^(number of upper disks), also for class B, whose subtracted term is an upper disk; C4).
Cell value = sum over usable boxes; the sum over cells with the weights mu_Z1 mu_Z2 (level width) and the symmetry
factors of M_lower, times pi kappa / 2 (correction C1), is a lower bound of E°[C(o)].

Routines.
  claim_lower(mode, kappa, c, k, zeta_edges, tstep, b0, ia0, ia1, stats)   cell sum (b0 = first size bin, 1 in phase 1)
  claim_cell(mode, kappa, a1x, a1y, a2x, a2y, h, z1, tshift, gmode, D0, D1, boxes)   one cell (test interface)
  claim_geometry, box_radii                                                     the new rules (used by both)
"""
import math
import os
import sys
import numpy as np
from numba import njit, prange

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verified import up, dn, PI_LO, SQRT2_HALF_HI
from verified_deg import (shape_geometry, cell_bounds, beta_gradient_bound, cell_event, make_work, disk_cells,
                          args_ok, BIG)

MODE_M = 0          # phase-1 degree term M (phase-1 rule)
MODE_MFC5T = 1      # Mfc.5t, DESIGN_MFT.md Option 1
MODE_MFT = 2        # Mft, half shares, DESIGN_MFT.md Option 3

# classes
CA, CB, CO, CCL, CM, CANY, CNCL = 0, 1, 2, 3, 4, 5, 6
NBOXMAX = 36        # at most 3 x 3 x 4 joint classes
NSTATS = 6          # stats: cell events, positive cells, first squares, completed, usable boxes, positive boxes


@njit(cache=True)
def claim_geometry(mode, sx, sy, sg, delta, cb, th, pn, rel, mub, mul, k3):
    """
    Bounds of the cell that the box rules need, from the phase-1 bounds cb (cell_bounds, unchanged):
      th[i, j]  lower bound of lambda_ij - rho_i (i != j): the larger of dn(lambda_low - rho_up) and, for i < 2, the
                bound of lem:Mgrad (beta_gradient_bound); min_i th[i, j] equals cb[2, j] of phase 1;
      pn[j, i]  True when x_i may be the nearest star point of x_j on the cell (lambda_low_ij < lambda_up_lj);
      rel[j]    True when the closedness of x_j can decide the F+ status of a triple {o, x_j, x3} (or {o, x3, x_i});
      mub[j], mul[j]  upper and lower bounds of mu_j = min_i max(rho_j, lambda_ij);
      k3[0], k3[1]    the numbers of star points surely and possibly nearer to xi_3 than o.
    Returns False when the geometry is not valid (the cell is then dropped).
    """
    if not cell_bounds(sx, sy, sg, delta, cb):
        return False
    dl = np.zeros(3)
    dl[0] = delta
    dl[1] = delta
    for j in range(3):
        for i in range(3):
            if i == j:
                th[i, j] = 0.0
                continue
            v = dn(cb[3 + i, j] - cb[0, i])
            if i < 2:
                v2 = beta_gradient_bound(i, j, sg, dl)
                if v2 > v:
                    v = v2
            th[i, j] = v
    for j in range(3):
        for i in range(3):
            pn[j, i] = False
            if i != j:
                l = 3 - i - j
                pn[j, i] = cb[3 + i, j] < cb[6 + l, j]
    for j in range(3):
        rel[j] = False
    if mode != MODE_M:
        if pn[0, 2] and pn[2, 0]:
            rel[0] = True
            rel[2] = True
        if pn[1, 2] and pn[2, 1]:
            rel[1] = True
            rel[2] = True
    for j in range(3):
        mb = 1e300
        ml = 1e300
        for i in range(3):
            if i == j:
                continue
            vb = cb[0, j] if cb[0, j] > cb[6 + i, j] else cb[6 + i, j]
            vl = cb[1, j] if cb[1, j] > cb[3 + i, j] else cb[3 + i, j]
            if vb < mb:
                mb = vb
            if vl < ml:
                ml = vl
        mub[j] = mb
        mul[j] = ml
    klo = 0
    khi = 0
    for i in range(2):
        if cb[6 + i, 2] < cb[1, 2]:
            klo += 1
        if cb[3 + i, 2] < cb[0, 2]:
            khi += 1
    k3[0] = klo
    k3[1] = khi
    return True


@njit(cache=True)
def class_list(mode, rel, cls, ncls):
    """Classes of each centre for the mode."""
    for j in range(3):
        n = 0
        if mode == MODE_M:
            cls[j, n] = CANY
            n += 1
        elif mode == MODE_MFT:
            if rel[j]:
                cls[j, n] = CNCL
                n += 1
                cls[j, n] = CCL
                n += 1
            else:
                cls[j, n] = CANY
                n += 1
        else:
            cls[j, n] = CA
            n += 1
            if j == 2:
                cls[j, n] = CB
                n += 1
            if rel[j]:
                cls[j, n] = CO
                n += 1
                cls[j, n] = CCL
                n += 1
            else:
                cls[j, n] = CM
                n += 1
        ncls[j] = n


@njit(cache=True)
def share_of(mode, c, j):
    """Share s_j of the class c at centre j (exact doubles 0, 1/2, 1)."""
    if mode != MODE_MFC5T:
        return 0.5
    if c == CA:
        return 1.0
    if c == CB:
        return 0.0 if j < 2 else 0.5
    return 0.5 if j < 2 else 1.0


@njit(cache=True)
def box_radii(mode, bc, kappa, z1, tshift, delta, cb, th, pn, mub, mul, k3, rl, ru, kl, ku):
    """
    Radii and count limits of the box with the joint class bc[0..2] at the level end z1 and the shift tshift; the
    format of rl, ru, kl, ku is that of cert/verified_deg.cell_event (ku < 0: no upper disk).
    Returns 0 when the box is empty at this level and shift (and, by monotonicity, at every larger level and shift),
            1 when it is dropped at this level and shift only (an upper cap above the lower cap),
            2 when it is usable.
    In mode 0 the arithmetic is that of the phase-1 routine level_radii operation by operation.
    """
    s = np.empty(3)
    q = np.empty(3)
    for j in range(3):
        s[j] = share_of(mode, bc[j], j)
        if not (s[j] > 0.0):
            return 0
        q[j] = z1 / s[j]                    # exact: s is 1/2 or 1
    # partners
    part = np.zeros((3, 3), np.bool_)
    if mode == MODE_M:
        for i in range(3):
            for j in range(3):
                if i != j:
                    part[i, j] = True
    else:
        part[0, 1] = True
        part[1, 0] = True
        if bc[0] == CCL and bc[2] == CCL and pn[0, 2] and pn[2, 0]:
            part[0, 2] = True
            part[2, 0] = True
        if bc[1] == CCL and bc[2] == CCL and pn[1, 2] and pn[2, 1]:
            part[1, 2] = True
            part[2, 1] = True
    status = 2
    for j in range(3):
        dj = delta if j < 2 else 0.0
        cj = bc[j]
        # upper bound of sigma_j
        ss = up(up(up(q[j] + up(cb[0, j] / kappa)) - 1.0) + tshift)
        # lower bound of the partner bound U_j
        hasU = False
        U = 0.0
        for i in range(3):
            if i != j and part[i, j]:
                v = dn(dn(1.0 + dn(th[i, j] / kappa)) - q[i])
                if (not hasU) or v < U:
                    U = v
                hasU = True
        if cj == CB:
            # class B at x3: xi_3 = (1, 0) exactly, rho_3 = 1, delta_3 = 0
            if j != 2 or dj != 0.0 or k3[0] != k3[1]:
                return 0
            if not (ss < cb[1, j]):
                return 0
            if hasU and not (U > cb[0, j]):
                return 0
            rl[j] = 1.0
            ru[j] = 1.0
            kl[j] = 2 - k3[0]
            ku[j] = 1 - k3[0]
            if kl[j] < 0:
                return 0
            if ku[j] < 0:
                ku[j] = -1
            continue
        # ---- lower end
        lo = ss
        if cj == CO or cj == CM:
            if cb[0, j] > lo:
                lo = cb[0, j]
        elif cj == CCL:
            if mub[j] > lo:
                lo = mub[j]
        if lo > 0.0:
            rl[j] = up(lo + dj)
        else:
            rl[j] = 0.0
        # ---- upper end
        hashi = False
        rbar = 0.0
        kbar = 0
        mu_rule = False
        if mode == MODE_M:
            if not hasU:
                return 0
            rbar = dn(U - dj)
            hashi = True
        elif cj == CA:
            H = cb[1, j]
            if hasU and U < H:
                H = U
            rbar = dn(H - dj)
            hashi = True
        elif cj == CO or cj == CNCL:
            if (not hasU) or U >= mub[j]:
                rbar = dn(mul[j] - dj)
                mu_rule = True
            else:
                H = mul[j] if mul[j] < U else U
                rbar = dn(H - dj)
            hashi = True
        elif hasU:
            rbar = dn(U - dj)
            hashi = True
        # ---- phase-1 order of the checks (mode 0) and the checks of Proposition 6 (modes 1, 2)
        if mode == MODE_M:
            ru[j] = rbar
            if not (ru[j] > 0.0 and ru[j] >= rl[j]):
                return 0
        nl = 0
        if rl[j] > 0.0:
            if cb[1, j] <= rl[j]:
                nl += 1
            for i in range(3):
                if i != j and cb[3 + i, j] <= rl[j]:
                    nl += 1
        kl[j] = 2 - nl
        if kl[j] < 0:
            return 0
        if not hashi:
            ku[j] = -1
            ru[j] = rl[j] if rl[j] > 0.0 else 1.0
            continue
        if mu_rule:
            if cj == CO:
                kbar = 0
            else:
                # NCL: o and the nearest star point always lie within mu_j; the third known point when both star
                # points have upper distance bound <= mulow_j
                both = True
                for i in range(3):
                    if i != j and not (cb[6 + i, j] <= mul[j]):
                        both = False
                kbar = -1 if both else 0
        else:
            nu = 0
            if mode == MODE_M:
                if cb[0, j] <= rbar:
                    nu += 1
            else:
                if cb[0, j] < rbar:
                    nu += 1
            for i in range(3):
                if i != j and cb[6 + i, j] <= rbar:
                    nu += 1
            kbar = 2 - nu
        if mode == MODE_M:
            ku[j] = kbar
            if ku[j] > kl[j]:
                status = 1
            continue
        if kbar < 0:
            # three known points lie strictly within H_j: the upper condition holds, no upper disk
            ku[j] = -1
            ru[j] = rl[j] if rl[j] > 0.0 else 1.0
            continue
        if not (rbar > 0.0):
            return 0
        if rl[j] > 0.0 and rbar < rl[j]:
            return 0
        ru[j] = rbar
        ku[j] = kbar
        if ku[j] > kl[j]:
            status = 1
    return status


@njit(cache=True)
def make_claim_work():
    cb = np.zeros((9, 3))
    th = np.zeros((3, 3))
    pn = np.zeros((3, 3), np.bool_)
    rel = np.zeros(3, np.bool_)
    mub = np.zeros(3)
    mul = np.zeros(3)
    k3 = np.zeros(2, np.int64)
    cls = np.zeros((3, 4), np.int64)
    ncls = np.zeros(3, np.int64)
    bc = np.zeros(3, np.int64)
    rl = np.zeros(3)
    ru = np.zeros(3)
    kl = np.zeros(3, np.int64)
    ku = np.zeros(3, np.int64)
    return (cb, th, pn, rel, mub, mul, k3, cls, ncls, bc, rl, ru, kl, ku)


@njit(cache=True)
def boxes_value(mode, kappa, z1, tshift, delta, gmode, D0, D1, sx, sy, sg, cw, work, stats):
    """
    Sum over the usable boxes of the cell of max(0, lower bound of the signed sum) (cell_event), and the cell status
    (0: every box empty at this and every larger level and shift, 1: no usable box here, 2: at least one usable box).
    stats[4] counts usable boxes, stats[5] boxes with a positive value.
    """
    (cb, th, pn, rel, mub, mul, k3, cls, ncls, bc, rl, ru, kl, ku) = cw
    best = 0
    tot = 0.0
    for i0 in range(ncls[0]):
        for i1 in range(ncls[1]):
            for i2 in range(ncls[2]):
                bc[0] = cls[0, i0]
                bc[1] = cls[1, i1]
                bc[2] = cls[2, i2]
                st = box_radii(mode, bc, kappa, z1, tshift, delta, cb, th, pn, mub, mul, k3, rl, ru, kl, ku)
                if st > best:
                    best = st
                if st != 2:
                    continue
                stats[4] += 1.0
                v = cell_event(sx, sy, sg, rl, ru, kl, ku, gmode, D0, D1, work)
                if v > 0.0:
                    stats[5] += 1.0
                    # the first positive box is taken exactly (so that mode 0 equals phase 1 bit for bit)
                    tot = v if tot == 0.0 else dn(tot + v)
    stats[6] = best
    return tot


@njit(cache=True)
def pair_claim_value(mode, sx, sy, delta, kappa, c, zeta_edges, tstep, b0, sg, cw, work, stats):
    """
    Lower bound of int deta int 2 D^6 P_D(C(o) >= kappa D eta, B(o, D) empty) dD over the level cells, valid for every
    (xi1, xi2) with |xi1 - s1|, |xi2 - s2| <= delta (the loop of the phase-1 routine pair_cell_value with the boxes).
    For c < 0 the bins are [D_b, D_(b-1)], b >= b0, D_b = -c / (2 kappa b tstep) rounded downward, D_(b0-1) = infinity
    when b0 = 1 (bins with b < b0 are left out, which lowers the sum).
    stats[0]: cells with a usable box, stats[1]: cells with a positive value.
    """
    (cb, th, pn, rel, mub, mul, k3, cls, ncls, bc, rl, ru, kl, ku) = cw
    shape_geometry(sx, sy, sg)
    if not claim_geometry(mode, sx, sy, sg, delta, cb, th, pn, rel, mub, mul, k3):
        return 0.0
    class_list(mode, rel, cls, ncls)
    nz = zeta_edges.shape[0] - 1
    acc = 0.0
    for l in range(nz):
        z0 = zeta_edges[l]
        z1 = zeta_edges[l + 1]
        wz = dn(z1 - z0)
        if not (wz > 0.0):
            continue
        if c == 0.0:
            v = boxes_value(mode, kappa, z1, 0.0, delta, 0, 0.0, BIG, sx, sy, sg, cw, work, stats)
            st = int(stats[6])
            if st == 0:
                break
            if st == 1:
                continue
            stats[0] += 1.0
            if v > 0.0:
                stats[1] += 1.0
                acc = dn(acc + dn(wz * v))
        else:
            b = b0
            if b0 <= 1:
                b = 1
                Dup = BIG
            else:
                Dup = dn(-c / up(up((2.0 * kappa) * (b0 - 1)) * tstep))
            dead = False
            first = b
            while b <= 100000:
                Dlo = dn(-c / up(up((2.0 * kappa) * b) * tstep))
                if not (Dlo > 0.0 and Dlo < Dup):
                    break
                tsh = up(-c / dn(kappa * Dlo))
                v = boxes_value(mode, kappa, z1, tsh, delta, 1, Dlo, Dup, sx, sy, sg, cw, work, stats)
                st = int(stats[6])
                if st == 0:
                    if b == first:
                        dead = True
                    break
                if st == 2:
                    stats[0] += 1.0
                    if v > 0.0:
                        stats[1] += 1.0
                        acc = dn(acc + dn(wz * v))
                Dup = Dlo
                b += 1
            if dead:
                break
    return acc


@njit(parallel=True, cache=True)
def claim_lower(mode, kappa, c, k, zeta_edges, tstep, b0, ia0, ia1, stats_out):
    """
    Cell sum for E°[C(o)] (mode 1: Mfc.5t, 2: Mft, 0: M with the phase-1 rule).  The loop of the phase-1 routine
    M_lower: first squares ia0 <= ia < ia1 of the upper half disk (ia1 = -1: all), second squares ib >= ia and their
    mirror images, weights mu_Z1 mu_Z2 times 4 (ib > ia) or 2 (ib = ia), factor pi kappa / 2 (C1).  Sums over disjoint
    ranges of ia may be added.  Invalid arguments give 0, a valid lower bound.
    stats_out (at least 6 entries): [0] cells with a usable box, [1] cells with a positive value, [2] first squares
    of the list, [3] completed iterations of the parallel loop (each sets its flag as its last statement), [4] usable
    boxes, [5] boxes with a positive value.
    """
    if stats_out.shape[0] < NSTATS:
        return 0.0
    stats_out[3] = 0.0
    if not (mode == MODE_M or mode == MODE_MFC5T or mode == MODE_MFT):
        return 0.0
    if not args_ok(kappa, c, k, zeta_edges, tstep):
        return 0.0
    if b0 < 1:
        return 0.0
    cxs, cys, was = disk_cells(k)
    nc = cxs.shape[0]
    stats_out[2] = nc
    h = 1.0 / (1 << k)
    delta = up(h * SQRT2_HALF_HI)
    a0 = ia0 if ia0 > 0 else 0
    a1 = nc if (ia1 < 0 or ia1 > nc) else ia1
    if a1 <= a0:
        return 0.0
    part = np.zeros(a1 - a0)
    stt = np.zeros((a1 - a0, 4))
    fin = np.zeros(a1 - a0, np.int64)
    for t in prange(a1 - a0):
        ia = a0 + t
        work = make_work()
        cw = make_claim_work()
        sx = np.zeros(4)
        sy = np.zeros(4)
        sg = np.zeros((4, 4, 10))
        stats = np.zeros(7)
        sx[0] = 0.0
        sy[0] = 0.0
        sx[3] = 1.0
        sy[3] = 0.0
        sx[1] = cxs[ia]
        sy[1] = cys[ia]
        acc = 0.0
        for ib in range(ia, nc):
            wprod = dn(was[ia] * was[ib])
            sym = 4.0 if ib > ia else 2.0
            for sgn in range(2):
                sx[2] = cxs[ib]
                sy[2] = cys[ib] if sgn == 0 else -cys[ib]
                v = pair_claim_value(mode, sx, sy, delta, kappa, c, zeta_edges, tstep, b0, sg, cw, work, stats)
                if v > 0.0:
                    acc = dn(acc + dn(dn(wprod * sym) * v))
        part[t] = acc
        stt[t, 0] = stats[0]
        stt[t, 1] = stats[1]
        stt[t, 2] = stats[4]
        stt[t, 3] = stats[5]
        fin[t] = 1                           # last statement of the iteration
    s = 0.0
    e = np.zeros(4)
    nfin = 0
    for t in range(a1 - a0):
        s = dn(s + part[t])
        for r in range(4):
            e[r] += stt[t, r]
        nfin += fin[t]
    stats_out[0] = e[0]
    stats_out[1] = e[1]
    stats_out[4] = e[2]
    stats_out[5] = e[3]
    stats_out[3] = nfin
    # factor pi kappa / 2 (correction C1 of mft/verify_math)
    return dn(dn(0.5 * dn(PI_LO * kappa)) * s)


@njit(cache=True)
def claim_cell(mode, kappa, a1x, a1y, a2x, a2y, h, z1, tshift, gmode, D0, D1, boxes):
    """
    Test interface.  Cell value (sum of the usable box values) for the squares of side h around (a1x, a1y), (a2x, a2y)
    at the level end z1 with the shift tshift: a lower bound of 2 int_D0^D1 D^6 P_D(C(o) >= kappa D z1, B(o,D) empty) dD
    for every point of the cell (gmode 0: all sizes, D0 = 0, D1 = infinity).
    boxes[n, :] for every joint class n < NBOXMAX: classes (3), status, rl (3), ru (3), kl (3), ku (3), value;
    boxes[NBOXMAX, 0] = number of joint classes, boxes[NBOXMAX, 1] = cell status.
    """
    work = make_work()
    cw = make_claim_work()
    (cb, th, pn, rel, mub, mul, k3, cls, ncls, bc, rl, ru, kl, ku) = cw
    sx = np.zeros(4)
    sy = np.zeros(4)
    sg = np.zeros((4, 4, 10))
    sx[1] = a1x
    sy[1] = a1y
    sx[2] = a2x
    sy[2] = a2y
    sx[3] = 1.0
    sy[3] = 0.0
    delta = up(h * SQRT2_HALF_HI) if h > 0.0 else 0.0
    shape_geometry(sx, sy, sg)
    for n in range(boxes.shape[0]):
        for m in range(boxes.shape[1]):
            boxes[n, m] = 0.0
    if not claim_geometry(mode, sx, sy, sg, delta, cb, th, pn, rel, mub, mul, k3):
        boxes[NBOXMAX, 1] = -1.0
        return 0.0
    class_list(mode, rel, cls, ncls)
    n = 0
    best = 0
    tot = 0.0
    for i0 in range(ncls[0]):
        for i1 in range(ncls[1]):
            for i2 in range(ncls[2]):
                bc[0] = cls[0, i0]
                bc[1] = cls[1, i1]
                bc[2] = cls[2, i2]
                for j in range(3):
                    rl[j] = 0.0
                    ru[j] = 0.0
                    kl[j] = 0
                    ku[j] = 0
                st = box_radii(mode, bc, kappa, z1, tshift, delta, cb, th, pn, mub, mul, k3, rl, ru, kl, ku)
                if st > best:
                    best = st
                v = 0.0
                if st == 2:
                    v = cell_event(sx, sy, sg, rl, ru, kl, ku, gmode, D0, D1, work)
                    if v > 0.0:
                        tot = v if tot == 0.0 else dn(tot + v)
                for j in range(3):
                    boxes[n, j] = bc[j]
                    boxes[n, 4 + j] = rl[j]
                    boxes[n, 7 + j] = ru[j]
                    boxes[n, 10 + j] = kl[j]
                    boxes[n, 13 + j] = ku[j]
                boxes[n, 3] = st
                boxes[n, 16] = v
                n += 1
    boxes[NBOXMAX, 0] = n
    boxes[NBOXMAX, 1] = best
    return tot
