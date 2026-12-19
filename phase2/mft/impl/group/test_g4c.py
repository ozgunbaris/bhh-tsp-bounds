"""
Tests of the new primitives of verified_g4c.py (task C2, 7 December 2026).  Floating-point values here are test
references, not bounds.

  T1 tables     : the tables CH, CNP, CPP (shares and partners for given farthest points) against the definitions of
                  Mfc.5t, Mft and M written from ranks and closed vertices (general_claims below, which does not use
                  farthest points), on random shapes of Dom; counts of shapes per combination (f(v), f(z)).
  T2 points     : at a point (wlo = whi = the excesses of one shape) cdeg_hi equals the sum of the claims of
                  general_claims and of claims_group, a verbatim copy of the routine of mft/design/group_part.py
                  (an independent implementation in the coordinates of the Mecke formula), within 1e-13.
  T3 domination : for random shapes (v, z) of Dom, sizes r and the fine cell and size interval that contain them,
                  the cell bound of delta_c_lo is at most the exact reduced term Delta*_C of general_claims
                  (gate G1 style); grids of the regression, n = 24 and the production grid n = 200, q = 2.
  T4 mutations  : five deliberately wrong versions of the upper bound of the claims must fail T3.
  T5 40 digits  : cdeg_hi and delta_c_lo against mpmath with 40 digits on the same double inputs (cdeg_hi above the
                  exact value of its formula, delta_c_lo below, both within 1e-15); half_up on subnormal inputs.
usage: python3 test_g4c.py [nsamples]      (default 200000 for T3)
"""
import sys
import time
import math
import itertools
import g4c_env  # noqa: F401
import numpy as np
from numba import njit
import mpmath as mp

import verified_g4c as G
from verified_g4c import (CH, CXP, CNP, CPP, cdeg_hi, delta_c_lo, half_up, square_dist, box_norm, shape_bounds,
                          w_bounds, delta_combo_lo, r_grid_geom, _PID)
from verified import up, dn

PATHS = np.array([p for p in itertools.permutations(range(4)) if p[0] < p[-1]], dtype=np.int64)   # 12 paths
PIDA = np.array(_PID, dtype=np.int64)


# ---------------------------------------------------------------- general definitions (no farthest-point shortcut)
@njit(cache=True)
def general_claims(P, kappa, c, rule, lam, out):
    """
    For the closed group of the four points P (rows), with d3(x) = largest distance from x inside the group and the
    excess w = (kappa (d3(x) + d3(y)) + c - |x - y|)_+, fills out[x] with the claim C(x) and returns Delta' - sum C.
    rule 1 Mfc.5t: share clip(1/2 + 1/2([rk_x(p) = 3] - [rk_p(x) = 3])), partners F+ or {p, p'} = N2(x)
    rule 2 Mft   : share 1/2, same partners;  rule 3 M: share 1/2, every p' is a partner;
    rule 4 MfT   : share clip(1/2 + lam (rk_x(p) - rk_p(x))), F+ partners only (d1 Definition 2).
    F+: triples with at least two closed vertices; y closed in S iff its two nearest points are S minus {y}.
    """
    d = np.zeros((4, 4)); w = np.zeros((4, 4)); d3 = np.zeros(4); rk = np.zeros((4, 4), np.int64)
    for x in range(4):
        for y in range(4):
            if x != y:
                d[x, y] = math.sqrt((P[x, 0] - P[y, 0]) ** 2 + (P[x, 1] - P[y, 1]) ** 2)
                if d[x, y] > d3[x]:
                    d3[x] = d[x, y]
    for x in range(4):
        for y in range(4):
            if x != y:
                t = kappa * (d3[x] + d3[y]) + c - d[x, y]
                w[x, y] = t if t > 0.0 else 0.0
                r = 1
                for yy in range(4):
                    if yy != x and d[x, yy] < d[x, y]:
                        r += 1
                rk[x, y] = r
    # F+ of the triple without q
    fplus = np.zeros(4, np.bool_)
    for q in range(4):
        ncl = 0
        for y in range(4):
            if y == q:
                continue
            # y closed in S_q: its two nearest points are the two other points of S_q, i.e. rk_y(q) = 3
            if rk[y, q] == 3:
                ncl += 1
        fplus[q] = ncl >= 2
    tot = 0.0
    for x in range(4):
        best = np.inf
        for p in range(4):
            if p == x:
                continue
            if rule == 1:
                th = 0.5 + 0.5 * ((1.0 if rk[x, p] == 3 else 0.0) - (1.0 if rk[p, x] == 3 else 0.0))
            elif rule == 4:
                th = 0.5 + lam * (rk[x, p] - rk[p, x])
            else:
                th = 0.5
            th = min(1.0, max(0.0, th))
            tau = 0.0
            for pp in range(4):
                if pp == x or pp == p:
                    continue
                q = 6 - x - p - pp
                if rule == 3:
                    part = True
                elif rule == 4:
                    part = fplus[q]
                else:
                    part = fplus[q] or (rk[x, p] <= 2 and rk[x, pp] <= 2)
                if part:
                    t = min(w[x, p], w[p, pp])
                    if t > tau:
                        tau = t
            v = th * (w[x, p] - tau)
            if v < best:
                best = v
        out[x] = best
        tot += best
    g = np.inf
    for k in range(PATHS.shape[0]):
        s = w[PATHS[k, 0], PATHS[k, 1]] + w[PATHS[k, 1], PATHS[k, 2]] + w[PATHS[k, 2], PATHS[k, 3]]
        if s < g:
            g = s
    sub = 0.0
    for q in range(4):
        if fplus[q]:
            a = -1; b = -1; e = -1
            for y in range(4):
                if y != q:
                    if a < 0:
                        a = y
                    elif b < 0:
                        b = y
                    else:
                        e = y
            sub += min(w[a, b], min(w[a, e], w[b, e]))
    return g - sub - tot


# ---------------------------------------------------------------- verbatim copy of mft/design/group_part.py claims_group
@njit(cache=True)
def claims_group(P, D, kappa, c, lam, out):
    """P[4, 2] scaled positions (o, x1, x2, x3); fills out[0..4] with M, Mfc.4, Mfc.4t, Mfc.4tb, Mft (unscaled lengths)"""
    dist = np.zeros((4, 4))
    for u in range(4):
        for v in range(4):
            dist[u, v] = D * math.sqrt((P[u, 0] - P[v, 0]) ** 2 + (P[u, 1] - P[v, 1]) ** 2)
    d3 = np.zeros(4)
    for u in range(4):
        m = 0.0
        for v in range(4):
            if v != u and dist[u, v] > m:
                m = dist[u, v]
        d3[u] = m
    w = np.zeros((4, 4))
    for u in range(4):
        for v in range(4):
            if u != v:
                w[u, v] = max(0.0, kappa * (d3[u] + d3[v]) + c - dist[u, v])
    r = np.zeros(4, np.int64)
    near = np.zeros(4, np.int64)
    for j in range(1, 4):
        cnt = 1
        for v in range(1, 4):
            if v != j and dist[j, v] < dist[j, 0]:
                cnt += 1
        r[j] = cnt
        best = 1e300; bi = -1
        for v in range(4):
            if v != j and dist[j, v] < best:
                best = dist[j, v]; bi = v
        near[j] = bi
    def_cl = np.zeros((4, 4), np.bool_)
    for j in range(1, 4):
        for i in range(1, 4):
            if i == j:
                continue
            l = 6 - i - j
            def_cl[j, i] = dist[j, l] > dist[j, 0] and dist[j, l] > dist[j, i]
    f12 = def_cl[1, 2] or def_cl[2, 1]
    f13 = def_cl[1, 3] and def_cl[3, 1]
    f23 = def_cl[2, 3] and def_cl[3, 2]
    mm = 1e300
    for i in range(1, 4):
        for j in range(1, 4):
            if i != j:
                v = w[0, i] - w[i, j]
                if v < mm:
                    mm = v
    out[0] = 0.5 * max(mm, 0.0)
    for var in range(4):
        part = np.zeros((4, 4), np.bool_)
        if f12 or var >= 1:
            part[1, 2] = True; part[2, 1] = True
        if f13:
            part[1, 3] = True; part[3, 1] = True
        if f23:
            part[2, 3] = True; part[3, 2] = True
        best = 1e300
        for j in range(1, 4):
            kk = 1 if j == 3 else 0
            rr = 1 if r[j] == 3 else 0
            th = 0.5 + lam * (kk - rr)
            th = min(1.0, max(0.0, th))
            if var == 2 and j < 3 and r[j] == 3:
                th = 0.0
            if var == 3:
                th = 0.5
            tf = 0.0
            for i in range(1, 4):
                if i != j and part[j, i]:
                    v = min(w[0, j], w[j, i])
                    if v > tf:
                        tf = v
            v = th * (w[0, j] - tf)
            if v < best:
                best = v
        out[1 + var] = best


# ---------------------------------------------------------------- helpers
@njit(cache=True)
def shape_w(vx, vy, zx, zy, kappa, sig, w, far):
    """excesses w[e] = (a_e - sig)_+ of the shape (eq:aij4) and farthest points (far[2] of v, far[3] of z)"""
    l0v = math.sqrt(vx * vx + vy * vy); l1v = math.sqrt((vx - 1) ** 2 + vy * vy)
    l0z = math.sqrt(zx * zx + zy * zy); l1z = math.sqrt((zx - 1) ** 2 + zy * zy)
    lvz = math.sqrt((vx - zx) ** 2 + (vy - zy) ** 2)
    muv = l0v; far[2] = 0
    if l1v > muv:
        muv = l1v; far[2] = 1
    if lvz > muv:
        muv = lvz; far[2] = 3
    muz = l0z; far[3] = 0
    if l1z > muz:
        muz = l1z; far[3] = 1
    if lvz > muz:
        muz = lvz; far[3] = 2
    far[0] = 1; far[1] = 0
    a = np.empty(6)
    a[0] = 2 * kappa - 1.0
    a[1] = kappa * (1.0 + muv) - l0v
    a[2] = kappa * (1.0 + muz) - l0z
    a[3] = kappa * (1.0 + muv) - l1v
    a[4] = kappa * (1.0 + muz) - l1z
    a[5] = kappa * (muv + muz) - lvz
    for e in range(6):
        t = a[e] - sig
        w[e] = t if t > 0.0 else 0.0


@njit(cache=True)
def in_dom(vx, vy, zx, zy):
    return (vx * vx + vy * vy <= 1.0 and (vx - 1) ** 2 + vy * vy <= 1.0 and zx * zx + zy * zy <= 1.0
            and (zx - 1) ** 2 + zy * zy <= 1.0 and (vx - zx) ** 2 + (vy - zy) ** 2 <= 1.0)


@njit(cache=True)
def cell_w(kappa, c, nf, iv, jv, iz, jz, r0, r1, wlo, whi, F):
    """the bounds wlo, whi and flags F that delta_cell forms for the fine cell and the size interval [r0, r1];
    returns False when no shape of the cell lies in Dom"""
    fv = np.zeros(8); fz = np.zeros(8); alo = np.zeros(6); ahi = np.zeros(6)
    square_dist(nf, iv, jv, fv); square_dist(nf, iz, jz, fz)
    vzl, vzh = box_norm(dn(fv[0] - fz[1]), up(fv[1] - fz[0]), dn(fv[2] - fz[3]), up(fv[3] - fz[2]))
    if vzh > 1.0:
        vzh = 1.0
    if vzl > 1.0 or fv[4] > 1.0 or fv[6] > 1.0 or fz[4] > 1.0 or fz[6] > 1.0:
        return False
    shape_bounds(kappa, fv[4], fv[5], fv[6], fv[7], fz[4], fz[5], fz[6], fz[7], vzl, vzh, alo, ahi, F)
    if c == 0.0:
        w_bounds(0.0, 0.0, alo, ahi, wlo, whi)
    else:
        mc = -c
        w_bounds(up(mc / r0), dn(mc / r1), alo, ahi, wlo, whi)
    return True


@njit(cache=True)
def cdeg_mut(wlo, whi, rule, cb, mut):
    """mutated versions of cdeg_hi (for T4): 1 wlo in place of whi for w_xp; 2 the shares of Mft with the claim of
    Mfc.5t halved (all shares divided by 2); 3 every p' a partner with the shares of Mfc.5t; 4 the shares with the
    sign of [f(p) = x] reversed; 5 no partner gives U = 0 instead of whi"""
    tot = 0.0
    for x in range(4):
        cx = np.inf
        for k in range(3):
            h = CH[rule, cb, x, k]
            if mut == 4:
                h = 2 - h if h != 1 else 1
            if h == 0:
                cx = 0.0
                break
            e = CXP[x, k]
            pr = 3 if mut == 3 else rule
            npart = CNP[pr, cb, x, k]
            hi = wlo[e] if mut == 1 else whi[e]
            if npart == 0:
                u = 0.0 if mut == 5 else hi
            else:
                u = np.inf
                for t in range(npart):
                    d = up(hi - wlo[CPP[pr, cb, x, k, t]])
                    if d < u:
                        u = d
                if u < 0.0:
                    u = 0.0
            if h == 1:
                u = half_up(u)
            if mut == 2:
                u = 0.5 * u
            if u < cx:
                cx = u
        if cx > 0.0:
            tot = up(tot + cx)
    return tot


@njit(cache=True)
def bound_mut(wlo, whi, F, rule, mut):
    best = np.inf
    for fv in range(3):
        if not F[fv]:
            continue
        for fz in range(3):
            if not F[3 + fz]:
                continue
            dt = delta_combo_lo(wlo, whi, (fv == 0) or (fz == 0), (fv == 1) or (fz == 1))
            d = dn(dt - cdeg_mut(wlo, whi, rule, 3 * fv + fz, mut))
            if d < best:
                best = d
    return best


@njit(cache=True)
def domination(kappa, c, nf, re, nsamp, seed, rule, mut, lam, stats):
    """stats: [samples, cells with a positive bound, failures, largest excess of the bound, sum of bounds,
    sum of exact values]"""
    np.random.seed(seed)
    h = math.sqrt(3.0) / 2.0
    wlo = np.zeros(6); whi = np.zeros(6); F = np.zeros(6, np.bool_)
    P = np.zeros((4, 2)); out = np.zeros(4)
    P[1, 0] = 1.0
    nr = re.shape[0] - 1
    k = 0
    while k < nsamp:
        vx = np.random.random(); vy = (2 * np.random.random() - 1) * h
        zx = np.random.random(); zy = (2 * np.random.random() - 1) * h
        if not in_dom(vx, vy, zx, zy):
            continue
        k += 1
        iv = int(math.floor(vx * nf)); jv = int(math.floor(vy * nf))
        iz = int(math.floor(zx * nf)); jz = int(math.floor(zy * nf))
        if c == 0.0:
            t = 1; r0 = 0.0; r1 = 1.0; r = 1.0
        else:
            t = 1 + np.random.randint(nr)
            r0 = re[t - 1]; r1 = re[t]; r = r0 + (r1 - r0) * np.random.random()
        if not cell_w(kappa, c, nf, iv, jv, iz, jz, r0, r1, wlo, whi, F):
            continue
        if mut == 0:
            b = delta_c_lo(wlo, whi, F, rule)
        else:
            b = bound_mut(wlo, whi, F, rule, mut)
        P[2, 0] = vx; P[2, 1] = vy; P[3, 0] = zx; P[3, 1] = zy
        sig = -c / r
        ex = general_claims(P, kappa, -sig, rule, lam, out)
        stats[0] += 1
        if b > 0.0:
            stats[1] += 1
            stats[4] += b
        stats[5] += ex
        if b > ex + 1e-12:
            stats[2] += 1
            if b - ex > stats[3]:
                stats[3] = b - ex
    return stats


def t1_t2(nsamp=200000, seed=11):
    """tables against the general definitions, and exact-point values"""
    rng = np.random.default_rng(seed)
    h = math.sqrt(3.0) / 2.0
    kappa = 0.54
    per_cb = np.zeros(9, np.int64)
    bad_tab = 0; bad_pt = 0; bad_cg = 0; worst = 0.0; worst_cg = 0.0
    w = np.zeros(6); far = np.zeros(4, np.int64); out = np.zeros(4); P = np.zeros((4, 2)); P[1, 0] = 1.0
    cg = np.zeros(5); Q = np.zeros((4, 2))
    k = 0
    while k < nsamp:
        vx, vy, zx, zy = rng.random(), (2 * rng.random() - 1) * h, rng.random(), (2 * rng.random() - 1) * h
        if not in_dom(vx, vy, zx, zy):
            continue
        k += 1
        sig = 0.08 / (0.08 + 2.5 * rng.random())          # levels of the size grid 0.08 ... 2.53 at c = -0.08
        shape_w(vx, vy, zx, zy, kappa, sig, w, far)
        fv = {0: 0, 1: 1, 3: 2}[int(far[2])]; fz = {0: 0, 1: 1, 2: 2}[int(far[3])]
        cb = 3 * fv + fz
        per_cb[cb] += 1
        P[2] = (vx, vy); P[3] = (zx, zy)
        # ranks for the table check
        pts = [P[i].copy() for i in range(4)]
        dist = [[math.dist(pts[a], pts[b]) for b in range(4)] for a in range(4)]
        rk = [[1 + sum(1 for yy in range(4) if yy != a and dist[a][yy] < dist[a][b]) if a != b else 0 for b in range(4)]
              for a in range(4)]
        fpl = [sum(1 for y in range(4) if y != q and rk[y][q] == 3) >= 2 for q in range(4)]
        for rule in (1, 2, 3):
            for x in range(4):
                others = [p for p in range(4) if p != x]
                for kk, p in enumerate(others):
                    th2 = (1 + (rk[x][p] == 3) - (rk[p][x] == 3)) if rule == 1 else 1
                    if CH[rule, cb, x, kk] != th2:
                        bad_tab += 1
                    parts = set()
                    for pp in others:
                        if pp == p:
                            continue
                        q = 6 - x - p - pp
                        ok = True if rule == 3 else (fpl[q] or (rk[x][p] <= 2 and rk[x][pp] <= 2))
                        if ok:
                            parts.add(_PID[p][pp])
                    tab = set(int(CPP[rule, cb, x, kk, t]) for t in range(int(CNP[rule, cb, x, kk])))
                    if parts != tab or CXP[x, kk] != _PID[x][p]:
                        bad_tab += 1
            # exact point: cdeg_hi(w, w) against the general claims and against claims_group
            cs = cdeg_hi(w, w, rule, cb)
            general_claims(P, kappa, -sig, rule, 0.0, out)
            gsum = float(out.sum())
            if abs(cs - gsum) > 1e-13:
                bad_pt += 1
            worst = max(worst, abs(cs - gsum))
            idx = {1: 2, 2: 4, 3: 0}[rule]
            csum = 0.0
            for x in range(4):
                order = sorted([p for p in range(4) if p != x], key=lambda p: dist[x][p])
                Q[0] = P[x]
                for j in range(3):
                    Q[1 + j] = P[order[j]]
                claims_group(Q, 1.0, kappa, -sig, 0.5, cg)
                csum += cg[idx]
            if abs(cs - csum) > 1e-13:
                bad_cg += 1
            worst_cg = max(worst_cg, abs(cs - csum))
    return per_cb, bad_tab, bad_pt, worst, bad_cg, worst_cg


def mp_cdeg(wlo, whi, rule, cb):
    """40-digit value of the formula of cdeg_hi for the farthest points of cb, written from the definitions"""
    fv, fz = divmod(cb, 3)
    far = (1, 0, (0, 1, 3)[fv], (0, 1, 2)[fz])
    inF = [sum(1 for y in range(4) if y != q and far[y] == q) >= 2 for q in range(4)]
    tot = mp.mpf(0)
    for x in range(4):
        cx = mp.inf
        for p in range(4):
            if p == x:
                continue
            sh = (mp.mpf(1) / 2 + (mp.mpf(1) / 2) * ((far[x] == p) - (far[p] == x))) if rule == 1 else mp.mpf(1) / 2
            us = []
            for pp in range(4):
                if pp in (x, p):
                    continue
                q = 6 - x - p - pp
                if rule == 3 or far[x] == q or inF[q]:
                    us.append(max(mp.mpf(0), mp.mpf(whi[_PID[x][p]]) - mp.mpf(wlo[_PID[p][pp]])))
            u = min(us) if us else mp.mpf(whi[_PID[x][p]])
            cx = min(cx, sh * u)
        tot += cx
    return tot


def t5(nsamp=4000, seed=5):
    mp.mp.dps = 40
    rng = np.random.default_rng(seed)
    re = r_grid_geom(0.08, 2.5, 1.015)
    h = math.sqrt(3.0) / 2.0
    wlo = np.zeros(6); whi = np.zeros(6); F = np.zeros(6, np.bool_)
    n_c = 0; bad_c = 0; gap_c = mp.mpf(0); n_d = 0; bad_d = 0; gap_d = mp.mpf(0)
    for nf in (48, 400):
        k = 0
        while k < nsamp:
            vx, vy, zx, zy = rng.random(), (2 * rng.random() - 1) * h, rng.random(), (2 * rng.random() - 1) * h
            if not in_dom(vx, vy, zx, zy):
                continue
            k += 1
            t = 1 + int(rng.integers(len(re) - 1))
            if not cell_w(0.54, -0.08, nf, int(math.floor(vx * nf)), int(math.floor(vy * nf)), int(math.floor(zx * nf)),
                          int(math.floor(zy * nf)), re[t - 1], re[t], wlo, whi, F):
                continue
            for rule in (1, 2, 3):
                best = mp.inf
                for fv in range(3):
                    if not F[fv]:
                        continue
                    for fz in range(3):
                        if not F[3 + fz]:
                            continue
                        cb = 3 * fv + fz
                        dbl = cdeg_hi(wlo, whi, rule, cb)
                        ex = mp_cdeg(wlo, whi, rule, cb)
                        n_c += 1
                        if mp.mpf(dbl) < ex:
                            bad_c += 1
                        gap_c = max(gap_c, mp.mpf(dbl) - ex)
                        dt = delta_combo_lo(wlo, whi, (fv == 0) or (fz == 0), (fv == 1) or (fz == 1))
                        best = min(best, mp.mpf(dt) - ex)
                dd = delta_c_lo(wlo, whi, F, rule)
                n_d += 1
                if best <= 0:
                    if dd > 0.0:
                        bad_d += 1
                else:
                    if mp.mpf(dd) > best:
                        bad_d += 1
                    gap_d = max(gap_d, best - mp.mpf(dd))
    # half_up on subnormal and normal inputs
    bad_h = 0
    for t in [5e-324, 1.5e-323, 2.2250738585072014e-308, 3e-310, 1.0, 0.1, 7.0, 2.0 ** -1021, 2.0 ** -1022 * 1.5]:
        hu = half_up(t)
        if mp.mpf(hu) < mp.mpf(t) / 2:
            bad_h += 1
        if hu - t / 2 > 5e-324 * 2:
            bad_h += 1
    return n_c, bad_c, float(gap_c), n_d, bad_d, float(gap_d), bad_h


def main():
    nsamp = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    t0 = time.time()
    allok = True
    per_cb, bad_tab, bad_pt, worst, bad_cg, worst_cg = t1_t2(min(nsamp, 100000))
    print(f"T1 tables: shapes per combination (f(v), f(z)) in the order (o,o),(o,e1),(o,v),(e1,o),...,(z,v): "
          f"{per_cb.tolist()}; table mismatches {bad_tab}", flush=True)
    print(f"T2 points: cdeg_hi(w, w) against general_claims: {bad_pt} differences above 1e-13 (largest {worst:.2e}); "
          f"against claims_group of mft/design/group_part.py: {bad_cg} (largest {worst_cg:.2e})  [{time.time()-t0:.0f}s]",
          flush=True)
    allok &= bad_tab == 0 and bad_pt == 0 and bad_cg == 0
    re_reg = r_grid_geom(0.12, 2.0, 1.03)
    re_prod = r_grid_geom(0.08, 2.5, 1.015)
    for (kappa, c, nf, re, tag) in [(0.5, 0.0, 20, np.array([0.0, 1.0]), "kappa 0.5, c 0, n q = 20"),
                                    (0.54, -0.08, 20, re_reg, "regression size grid, n q = 20"),
                                    (0.54, -0.08, 48, re_prod, "n = 24, q = 2, production size grid"),
                                    (0.54, -0.08, 400, re_prod, "production grid n = 200, q = 2")]:
        for rule in (1, 2, 3):
            st = domination(kappa, c, nf, re, nsamp, 1000 + nf + rule, rule, 0, 0.0, np.zeros(6))
            print(f"T3 domination rule {rule} ({G.RULE_NAMES[rule]}), {tag}: samples {int(st[0])}, positive cell bounds "
                  f"{int(st[1])}, failures {int(st[2])}, largest excess {st[3]:.2e}, mean bound {st[4]/st[0]:.4e}, "
                  f"mean exact {st[5]/st[0]:.4e}  [{time.time()-t0:.0f}s]", flush=True)
            allok &= st[2] == 0
    for mut in (1, 2, 3, 4, 5):
        st = domination(0.54, -0.08, 48, re_prod, nsamp // 4, 77 + mut, 1, mut, 0.0, np.zeros(6))
        print(f"T4 mutation {mut} of the Mfc.5t bound (n = 24, q = 2): samples {int(st[0])}, failures {int(st[2])}, "
              f"largest excess {st[3]:.2e}  [{time.time()-t0:.0f}s]", flush=True)
        allok &= st[2] > 0
    n_c, bad_c, gap_c, n_d, bad_d, gap_d, bad_h = t5()
    print(f"T5 40 digits: cdeg_hi on {n_c} (cell, interval, combination) inputs: {bad_c} below the exact value, largest "
          f"excess {gap_c:.2e}; delta_c_lo on {n_d} inputs: {bad_d} above the exact value, largest gap {gap_d:.2e}; "
          f"half_up: {bad_h} failures  [{time.time()-t0:.0f}s]", flush=True)
    allok &= bad_c == 0 and bad_d == 0 and bad_h == 0 and gap_c < 1e-15 and gap_d < 1e-15
    print("all tests passed" if allok else "SOME TEST FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
