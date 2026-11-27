"""
The routine for triples with one open vertex, with a choice of the third entry of the term.

    ce = 4.0 :  term min{ w(e,f), w(f,q), (w(e,q)/2 + c/2)_+ }.  The routines below then execute the same operations
                as verified_ext_u.psi2_cell_u and verified_ext_u.T2p_lower_u and return the same doubles.
    ce = 2.0 :  term min{ w(e,f), w(f,q), w(e,q) }, the smallest of the three excesses.

On the event that v_k is the open vertex, y(v_e) = kappa t_e + c/2 and y(v_k) = kappa m_k + c/2, so
    w(e,k) > x   <=>   t_e > (x - c)/kappa + n_k/kappa - m_k .
With x = 2 kappa r zeta + c and lengths in units of the longest side r this is  tau_e > 2 zeta + nu_k/kappa - mu_k.
The halved entry of the paper gives  tau_e > 4 zeta + nu_k/kappa - mu_k.  The two cases therefore differ only in the
coefficient ce of zeta in the threshold A_e.  The products 2.0 * z1 and 4.0 * z1 are exact in binary floating point.

The bodies are copies of psi2_cell_u and T2p_lower_u in verified_ext_u.py with the constant 4.0 replaced by ce.
"""
import numpy as np
from numba import njit, prange
from verified import up, dn, PI_LO, SQRT2_HALF_HI, cov_angle_hi, arcs_union_hi
from verified_ext import cell_geometry, free_area_lo, ring_in_lo, I7lo_any, I7hi_any
from verified_union import union_geometry
from verified_ext_u import U3_any

@njit(cache=True)
def psi2_cell_u2(kappa, c, ce, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad, umode, geo, stats):
    """
    Value of one cell: a lower bound, valid for every z within delta of (xc, yc) and every zeta in [z0, z1], of
    sum over the open vertex k of  int_{rmin(zeta)}^inf 2 r^4 P_k(r, zeta) dr,  where P_k is the probability that the
    triple of size r has open vertex v_k and a term above x = 2 kappa r zeta + c.  The caller applies the factor kappa.
    For a value of ce other than 2.0 and 4.0 the routine returns 0, which is a valid lower bound.
    """
    if ce != 2.0 and ce != 4.0:
        return 0.0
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
        Ae = max(mm[e], up(up(ce * z1 + up(nu_hi / kappa)) - mlo[k]))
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
def T2p_lower_u2(kappa, c, ce, kxy, zeta_edges, dstep, nstrip, nring, umode):
    """
    Lower bound for the integral of the term of the triples with one open vertex.  Cells of side h = 2^-(kxy+1) in
    z = (xi, eta) inside D, zeta cells from zeta_edges, strips of width dstep in tau_e, nstrip strips per union area
    in the fallback, nring rings per free area.  Requires c <= 0, 0 < kappa < 1 and ce = 2.0 or 4.0; for another
    value of ce the routine returns 0, which is a valid lower bound.  The union-area routine of the exact-union mode
    tests the radius limit 8 of the strip bound itself and returns the sum of the disk areas above it.
    """
    if ce != 2.0 and ce != 4.0:
        return 0.0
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
                v = psi2_cell_u2(kappa, c, ce, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad, umode, geo, stats)
                tot = dn(tot + dn(wz * v))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)
