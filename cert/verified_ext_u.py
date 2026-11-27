"""
Versions of the routines of verified_ext.py with a choice of the union-area routine.

  umode = 0 : strip bound verified.union3_upper_fast and the general incomplete-gamma routines.
              T3_lower_u, psi2_cell_u and T2p_lower_u then return the same doubles as
              verified_ext.T3_lower, psi2_cell and T2p_lower.
  umode = 1 : exact union areas with outward rounding (verified_union.union3_upper_exact, which falls back to the
              strip bound when no case can be certified) and, for c = 0, the closed forms
              Gamma(5/2) U^(-5/2) and Gamma(7/2) U^(-7/2) of the scale integrals.

The bodies of the three routines are copies of those in verified_ext.py; only the calls of the union-area routine
and of the functions H and I7 are replaced by the dispatchers below.
"""
import math
import numpy as np
from numba import njit, prange
from verified import up, dn, PI_LO, PI_HI, SQRT2_HALF_HI, union3_upper_fast, cov_angle_hi, arcs_union_hi
from verified_ext import (cell_geometry, free_area_lo, ring_in_lo, Hlo_any, Hhi_any, I7lo_any, I7hi_any)
from verified_union import union3_upper_exact, union_geometry

@njit(cache=True)
def U3_any(umode, r1, r2, r3, cx, cy, geo, nstrip, stats):
    if umode == 1:
        return union3_upper_exact(r1, r2, r3, cx, cy, geo, nstrip, stats)
    return union3_upper_fast(r1, r2, r3, cx, cy, nstrip)

# ---------------------------------------------------------------- closed triples (c = 0 allowed)
@njit(parallel=True, cache=True)
def T3_lower_u(kappa, c, kxy, zeta_edges, dleg, nstrip, umode):
    """
    Lower bound for the triangle term of closed triples; same algorithm as verified_ext.T3_lower.
    umode = 0 reproduces verified_ext.T3_lower; umode = 1 uses exact union areas and closed forms for rmin = 0.
    """
    n_xy = 1 << kxy
    h = 0.5 / n_xy
    delta = up(h * SQRT2_HALF_HI)
    n_eta = int(0.8660254037844387 / h) + 1
    nz = zeta_edges.shape[0] - 1
    mc = -c
    two_k = 2.0 * kappa
    acc = np.zeros(n_eta)
    two_pi_lo = 2.0 * PI_LO
    for ie in prange(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        tot = 0.0
        rad = np.zeros(3); geo = np.zeros(16); stats = np.zeros(6)
        tplus = np.zeros(3); tminus = np.zeros(3); mm = np.zeros(3); mlo = np.zeros(3)
        om = np.zeros(3); om_lo = np.zeros(3)
        Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); al = np.zeros((3, 3))
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            xc = 0.5 * (x0 + x1)
            yc = 0.5 * (e0 + e1)
            cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om, om_lo)
            if umode == 1:
                union_geometry(xc, yc, geo)
            wcell = dn(h * h)
            for iz in range(nz):
                z0 = zeta_edges[iz]
                z1 = zeta_edges[iz + 1]
                if mc > 0.0:
                    if z0 <= 0.0:
                        continue
                    rmin = up(mc / dn(two_k * z0))
                else:
                    rmin = 0.0
                for a in range(3):
                    for b in range(a + 1, 3):
                        al[a, b] = up(2.0 * z1 + up(Lhi[a, b] / kappa))
                        al[b, a] = al[a, b]
                tplus[0] = up(0.5 * up(up(al[0, 1] + al[0, 2]) - al[1, 2]))
                tplus[1] = up(0.5 * up(up(al[0, 1] + al[1, 2]) - al[0, 2]))
                tplus[2] = up(0.5 * up(up(al[0, 2] + al[1, 2]) - al[0, 1]))
                tminus[0] = dn(0.5 * dn(dn(al[0, 1] + al[0, 2]) - al[1, 2]))
                tminus[1] = dn(0.5 * dn(dn(al[0, 1] + al[1, 2]) - al[0, 2]))
                tminus[2] = dn(0.5 * dn(dn(al[0, 2] + al[1, 2]) - al[0, 1]))
                wz = dn(wcell * dn(z1 - z0))
                r0 = max(tplus[0], mm[0]); r1 = max(tplus[1], mm[1]); r2 = max(tplus[2], mm[2])
                U = U3_any(umode, r0, r1, up(r2 + delta), xc, yc, geo, nstrip, stats)
                val = Hlo_any(umode, U, rmin)
                for v in range(3):
                    if tminus[v] <= mm[v]:
                        continue
                    p = (v + 1) % 3
                    q = (v + 2) % 3
                    s_prev = tminus[v]
                    while s_prev > mm[v]:
                        s = dn(s_prev - dleg)
                        if s < mm[v]:
                            s = mm[v]
                        Bp = max(up(al[v, p] - s), mm[p])
                        Bq = max(up(al[v, q] - s), mm[q])
                        fp = cov_angle_hi(Llo[v, p], Lhi[v, p], s, Bp)
                        fq = cov_angle_hi(Llo[v, q], Lhi[v, q], s, Bq)
                        th = dn(two_pi_lo - arcs_union_hi(fp, fq, om[v]))
                        if th <= 0.0:
                            break
                        dA = dn(dn(0.5 * dn(dn(s_prev * s_prev) - up(s * s))) * th)
                        if dA > 0.0:
                            rad[v] = s; rad[p] = Bp; rad[q] = Bq
                            Uj = U3_any(umode, rad[0], rad[1], up(rad[2] + delta), xc, yc, geo, nstrip, stats)
                            d = dn(Hlo_any(umode, Uj, rmin) - Hhi_any(umode, dn(Uj + dA), rmin))
                            if d > 0.0:
                                val = dn(val + d)
                        s_prev = s
                tot = dn(tot + dn(wz * val))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)

# ---------------------------------------------------------------- triples with two closed vertices
@njit(cache=True)
def psi2_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad, umode, geo, stats):
    """
    Value of one cell for T2': a lower bound, valid for every z within delta of (xc, yc) and every zeta in [z0, z1],
    of  sum over the open vertex k of  int_{rmin(zeta)}^inf 2 r^4 P_k(r, zeta) dr,
    where P_k is the probability that the triple of size r is of the kind described in the module docstring
    with open vertex v_k and has a term above x = 2 kappa r zeta + c.   (The factor kappa is applied by the caller.)
    The arrays Llo, Lhi, mm, mlo, om_hi, om_lo come from cell_geometry; rad is work space.
    """
    mc = -c
    if mc > 0.0:
        if z0 <= 0.0:
            return 0.0
        rmin = up(mc / dn((2.0 * kappa) * z0))
    else:
        rmin = 0.0
    ratio_hi = up(up(1.0 - kappa) / kappa)               # upper bound of (1 - kappa)/kappa
    two_pi_lo = 2.0 * PI_LO
    val = 0.0
    for k in range(3):
        # In the domain D the side v1 v2 is the longest and |z| <= |z - (1,0)|.
        # open vertex v1: far vertex v2, near vertex v3;  open v2: far v1, near v3;  open v3: far v2, near v1
        if k == 0:
            f = 1; e = 2
        elif k == 1:
            f = 0; e = 2
        else:
            f = 1; e = 0
        nu_hi = Lhi[k, e]                                # upper bound of the shorter side at v_k
        abar = up(2.0 * z1 + up(Lhi[e, f] / kappa))
        Af = max(mm[f], up(2.0 * z1 + up(ratio_hi * mm[k])))
        Ae = max(mm[e], up(up(4.0 * z1 + up(nu_hi / kappa)) - mlo[k]))
        s0 = up(abar - Af)
        if s0 < Ae:
            s0 = Ae
        # quadrant {tau_e > s0, tau_f > Af}
        lam0 = free_area_lo(Llo[k, e], Lhi[k, e], s0, Llo[k, f], Lhi[k, f], Af, om_hi[k], mlo[k], nring)
        if lam0 > 0.0:
            rad[e] = s0; rad[f] = Af; rad[k] = mm[k]
            U0 = U3_any(umode, rad[0], rad[1], up(rad[2] + delta), xc, yc, geo, nstrip, stats)
            val = dn(val + dn(lam0 * I7lo_any(umode, U0, rmin)))
        # strips {s < tau_e <= s_prev, tau_f > b}
        s_prev = s0
        while s_prev > Ae:
            s = dn(s_prev - dstep)
            if s < Ae:
                s = Ae
            b = up(abar - s)
            if b < Af:
                b = Af
            pf = cov_angle_hi(Llo[e, f], Lhi[e, f], s, b)
            lr = ring_in_lo(s, s_prev, Llo[e, k], Lhi[e, k], mlo[k], pf, om_lo[e], om_hi[e])
            pk = cov_angle_hi(Llo[e, k], Lhi[e, k], s, mm[k])
            th = dn(two_pi_lo - arcs_union_hi(pf, pk, om_hi[e]))
            dA = 0.0
            if th > 0.0:
                dA = dn(dn(0.5 * dn(dn(s_prev * s_prev) - up(s * s))) * th)
            if lr > 0.0 or dA > 0.0:
                rad[e] = s; rad[f] = b; rad[k] = mm[k]
                Un = U3_any(umode, rad[0], rad[1], up(rad[2] + delta), xc, yc, geo, nstrip, stats)
                ilo = I7lo_any(umode, Un, rmin)
                if lr > 0.0:
                    val = dn(val + dn(lr * ilo))
                if dA > 0.0:
                    lamm = free_area_lo(Llo[k, e], Lhi[k, e], s_prev, Llo[k, f], Lhi[k, f], b, om_hi[k], mlo[k], nring)
                    if lamm > 0.0:
                        d = dn(ilo - I7hi_any(umode, dn(Un + dA), rmin))
                        if d > 0.0:
                            val = dn(val + dn(lamm * d))
            s_prev = s
    return val

@njit(parallel=True, cache=True)
def T2p_lower_u(kappa, c, kxy, zeta_edges, dstep, nstrip, nring, umode):
    """
    Lower bound for T2' (see the module docstring).  Cells of side h = 2^-(kxy+1) in z = (xi, eta) inside D,
    zeta cells from zeta_edges, strips of width dstep in tau_e, nstrip strips per union area, nring rings per
    free area.  Requires c <= 0 and 0 < kappa < 1.  All radii must stay below 8 (see run_ext.py).
    """
    n_xy = 1 << kxy
    h = 0.5 / n_xy
    delta = up(h * SQRT2_HALF_HI)
    n_eta = int(0.8660254037844387 / h) + 1
    nz = zeta_edges.shape[0] - 1
    acc = np.zeros(n_eta)
    for ie in prange(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        tot = 0.0
        rad = np.zeros(3); geo = np.zeros(16); stats = np.zeros(6)
        mm = np.zeros(3); mlo = np.zeros(3); om_hi = np.zeros(3); om_lo = np.zeros(3)
        Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3))
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            xc = 0.5 * (x0 + x1)
            yc = 0.5 * (e0 + e1)
            cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om_hi, om_lo)
            if umode == 1:
                union_geometry(xc, yc, geo)
            wcell = dn(h * h)
            for iz in range(nz):
                z0 = zeta_edges[iz]
                z1 = zeta_edges[iz + 1]
                wz = dn(wcell * dn(z1 - z0))
                v = psi2_cell_u(kappa, c, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad, umode, geo, stats)
                tot = dn(tot + dn(wz * v))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)

