"""
Verified evaluation (outward rounding, same conventions as verified.py) of the extended bound

    beta >= 2*kappa*(15/16) + c - J/2 + T3 + T2'            (rule y = kappa*d3 + c/2, c <= 0)

  T3_lower  : closed triples.  Same algorithm as verified.T_lower; the only change is that c = 0 is allowed
              (then rmin = 0 and the first zeta cell is used).
  T2p_lower : triples {v_e, v_f, v_k} in which v_e and v_f are closed and the open vertex v_k has exactly one
              outside point within distance m_k (its longer side).  Then d3(v_k) = m_k.  The term of such a
              triple is  min( w_ef, w_fk, (w_ek/2 + c/2)_+ ), where v_f is the vertex at distance m_k from v_k
              and v_e the nearer one.  The pair {v_e, v_k} can belong to one other triple of this kind, which
              is why at most half of its excess is used.

Mathematics of T2' (unit scale, longest side of the triangle = 1, physical scale r integrated analytically):
    {term > x}, x = 2 kappa r zeta + c, is the set
        tau_e + tau_f > a = 2 zeta + lam_ef / kappa,
        tau_f > A_f = max(mu_f, 2 zeta + (1 - kappa) mu_k / kappa),
        tau_e > A_e = max(mu_e, 4 zeta + nu_k / kappa - mu_k)            (nu_k = shorter side at v_k)
    P(t_e > r x_e, t_f > r x_f, exactly one point in B(v_k, r mu_k)) = r^2 Lam exp(-r^2 U3),
        U3 = area of B(v_e,x_e) u B(v_f,x_f) u B(v_k,mu_k),  Lam = area of B(v_k,mu_k) outside the other two disks.
    Pieces: the quadrant {tau_e > s0, tau_f > A_f}, s0 = max(A_e, a - A_f), and strips
        {s_n < tau_e <= s_{n-1}, tau_f > b_n}, b_n >= a - s_n, whose probability is
        exp(-r^2 U_n) [ r^2 Lam_n^- (1 - exp(-r^2 D_n)) + r^2 Lam_n^ring ],
        U_n      = union area for the radii (s_n, b_n, mu_k),
        D_n      = area of the ring s_n < |q - v_e| <= s_{n-1} outside B(v_f,b_n) u B(v_k,mu_k),
        Lam_n^-  = area of B(v_k,mu_k) outside B(v_e,s_{n-1}) u B(v_f,b_n),
        Lam_n^ring = area of the ring inside B(v_k,mu_k) and outside B(v_f,b_n).
    With I7(U) = U^(-7/2) Gamma(7/2, U rmin^2):
        T2' >= 4 pi kappa sum over cells of h^2 dzeta sum_k { Lam0 I7(U0)
                 + sum_n [ Lam_n^- (I7(U_n) - I7(U_n + D_n)) + Lam_n^ring I7(U_n) ] } ,
    with upper bounds for the union areas and lower bounds for all other areas.
"""
import math, sys, time
import numpy as np
from numba import njit, prange
from verified import (up, dn, PI_LO, PI_HI, SQRT2_HALF_HI, expneg, acos_lo, acos_hi, erfc_lo, erfc_hi,
                      union3_upper_fast, H_lo, pow_m52_lo, pow_m52_hi, gamma52_hi, cov_angle_hi, angle_hi, arcs_union_hi,
                      zeta_grid)

# ---------------------------------------------------------------- incomplete gamma function Gamma(7/2, z)
@njit(cache=True)
def gamma72_lo(z):
    """lower bound for Gamma(7/2, z') for all z' <= z (z >= 0 exact double):
       (15/8) sqrt(pi) erfc(sqrt z) + e^{-z} sqrt(z) (z^2 + (5/2) z + 15/4)"""
    sz_hi = up(math.sqrt(z))
    sz_lo = dn(math.sqrt(z))
    if sz_lo < 0.0:
        sz_lo = 0.0
    e_lo, _ = expneg(z)
    a = dn(dn(1.875 * dn(math.sqrt(PI_LO))) * erfc_lo(sz_hi))
    poly = dn(dn(dn(z * z) + dn(2.5 * z)) + 3.75)
    b = dn(dn(e_lo * sz_lo) * poly)
    return dn(a + b)

@njit(cache=True)
def gamma72_hi(z):
    """upper bound for Gamma(7/2, z') for all z' >= z (z >= 0 exact double)"""
    sz_lo = dn(math.sqrt(z))
    if sz_lo < 0.0:
        sz_lo = 0.0
    sz_hi = up(math.sqrt(z))
    _, e_hi = expneg(z)
    a = up(up(1.875 * up(math.sqrt(PI_HI))) * erfc_hi(sz_lo))
    poly = up(up(up(z * z) + up(2.5 * z)) + 3.75)
    b = up(up(e_hi * sz_hi) * poly)
    return up(a + b)

@njit(cache=True)
def pow_m72_lo(U):
    """lower bound for U^(-7/2), U > 0"""
    return dn(1.0 / up(up(up(U * U) * U) * up(math.sqrt(U))))

@njit(cache=True)
def pow_m72_hi(U):
    """upper bound for U^(-7/2), U > 0"""
    return up(1.0 / dn(dn(dn(U * U) * U) * dn(math.sqrt(U))))

@njit(cache=True)
def I7_lo(U, r):
    """lower bound for U'^(-7/2) Gamma(7/2, U' r'^2) for all U' <= U, r' <= r"""
    return dn(pow_m72_lo(U) * gamma72_lo(up(up(U * r) * r)))

# The upper bounds below divide by a rounded-down power of U.  For U below about 4e-93 that power underflows and
# the rounded-down value is not positive, so the quotient would be wrong.  Every upper-bound routine therefore
# returns infinity for U < U_TINY (a valid upper bound).  The runs have U >= pi, so this branch is never taken there.
U_TINY = 1e-80

@njit(cache=True)
def I7_hi(U, r):
    """upper bound for U'^(-7/2) Gamma(7/2, U' r'^2) for all U' >= U, r' >= r"""
    if not (U >= U_TINY):
        return np.inf
    z = dn(dn(U * r) * r)
    if z < 0.0:                 # happens only for r = 0, where rounding down gives a negative denormal
        z = 0.0
    return up(pow_m72_hi(U) * gamma72_hi(z))

@njit(cache=True)
def H_hi0(U, r):
    """
    upper bound for U'^(-5/2) Gamma(5/2, U' r'^2) for all U' >= U, r' >= r.
    Equal to verified.H_hi for r > 0; for r = 0 the argument of the gamma function is set to 0
    (verified.H_hi would pass a negative denormal to a square root).
    """
    if not (U >= U_TINY):
        return np.inf
    z = dn(dn(U * r) * r)
    if z < 0.0:
        z = 0.0
    return up(pow_m52_hi(U) * gamma52_hi(z))

# ---------------------------------------------------------------- closed forms for rmin = 0 and dispatchers
# Gamma(5/2) = (3/4) sqrt(pi),  Gamma(7/2) = (15/8) sqrt(pi)
@njit(cache=True)
def H5c_lo(U):
    """lower bound for Gamma(5/2) U'^(-5/2) for all U' <= U"""
    return dn(dn(0.75 * dn(math.sqrt(PI_LO))) * pow_m52_lo(U))

@njit(cache=True)
def H5c_hi(U):
    """upper bound for Gamma(5/2) U'^(-5/2) for all U' >= U"""
    if not (U >= U_TINY):
        return np.inf
    return up(up(0.75 * up(math.sqrt(PI_HI))) * pow_m52_hi(U))

@njit(cache=True)
def I7c_lo(U):
    """lower bound for Gamma(7/2) U'^(-7/2) for all U' <= U"""
    return dn(dn(1.875 * dn(math.sqrt(PI_LO))) * pow_m72_lo(U))

@njit(cache=True)
def I7c_hi(U):
    """upper bound for Gamma(7/2) U'^(-7/2) for all U' >= U"""
    if not (U >= U_TINY):
        return np.inf
    return up(up(1.875 * up(math.sqrt(PI_HI))) * pow_m72_hi(U))

# umode = 0: strip bound for union areas and the general incomplete-gamma routines (the code of the first runs)
# umode = 1: exact union areas (verified_union.py) and, for rmin = 0, the closed forms above
@njit(cache=True)
def Hlo_any(umode, U, rmin):
    if umode == 1 and rmin == 0.0:
        return H5c_lo(U)
    return H_lo(U, rmin)

@njit(cache=True)
def Hhi_any(umode, U, rmin):
    if umode == 1 and rmin == 0.0:
        return H5c_hi(U)
    return H_hi0(U, rmin)

@njit(cache=True)
def I7lo_any(umode, U, rmin):
    if umode == 1 and rmin == 0.0:
        return I7c_lo(U)
    return I7_lo(U, rmin)

@njit(cache=True)
def I7hi_any(umode, U, rmin):
    if umode == 1 and rmin == 0.0:
        return I7c_hi(U)
    return I7_hi(U, rmin)

# ---------------------------------------------------------------- angles
@njit(cache=True)
def cov_angle_lo(l_lo, l_hi, rho, B):
    """
    lower bound for the half-angle of the arc of the circle {|q - v| = rho} that lies in a disk of radius B
    whose centre is at distance l in [l_lo, l_hi] from v.   cos(half-angle) = l/(2 rho) + (rho^2 - B^2)/(2 l rho).
    """
    if l_lo <= 0.0 or rho <= 0.0:
        return 0.0
    t1 = up(l_hi / (2.0 * rho))
    num_hi = up(up(rho * rho) - dn(B * B))
    if num_hi >= 0.0:
        den = dn((2.0 * l_lo) * rho)
        if den <= 0.0:          # underflow of the product (lengths below 1e-150); 0 is always a valid lower bound
            return 0.0
        t2 = up(num_hi / den)
    else:
        t2 = up(num_hi / up((2.0 * l_hi) * rho))
    arg = up(t1 + t2)
    if arg >= 1.0:
        return 0.0
    if arg <= -1.0:
        return PI_LO
    return acos_lo(arg)

@njit(cache=True)
def angle_lo(a_lo, a_hi, b_lo, b_hi, o_lo, o_hi):
    """lower bound for the angle between two sides of lengths a, b when the opposite side has length o"""
    num = up(up(up(a_hi * a_hi) + up(b_hi * b_hi)) - dn(o_lo * o_lo))
    if num >= 0.0:
        den = dn((2.0 * a_lo) * b_lo)
    else:
        den = up((2.0 * a_hi) * b_hi)
    if den <= 0.0:
        return 0.0
    cs = up(num / den)
    if cs >= 1.0:
        return 0.0
    if cs <= -1.0:
        return PI_LO
    return acos_lo(cs)

# ---------------------------------------------------------------- areas for the open vertex
@njit(cache=True)
def free_area_lo(l1_lo, l1_hi, x1, l2_lo, l2_hi, x2, om_hi, rho_max, nring):
    """
    Lower bound for the area of the disk B(v_k, rho_max) outside B(v_1, x1) u B(v_2, x2).
    The distances from v_k to v_1 and v_2 lie in [l1_lo, l1_hi] and [l2_lo, l2_hi], and the angle at v_k between
    the directions of v_1 and v_2 is at most om_hi.  Requires x1 >= l1_hi and x2 >= l2_hi: then the arcs of a
    circle around v_k that the two disks cover shrink when the radius of the circle grows.
    The disk is cut into nring rings; on each ring the uncovered angle is bounded below by its value at the
    inner radius.
    """
    start = max(dn(x1 - l1_hi), dn(x2 - l2_hi))
    if start < 0.0:
        start = 0.0
    if start >= rho_max:
        return 0.0
    step = dn(dn(rho_max - start) / nring)
    two_pi_lo = 2.0 * PI_LO
    tot = 0.0
    prev = start
    for m in range(nring):
        nxt = dn(start + dn((m + 1) * step))
        if nxt > rho_max:
            nxt = rho_max
        if nxt <= prev:
            continue
        f1 = cov_angle_hi(l1_lo, l1_hi, prev, x1)
        f2 = cov_angle_hi(l2_lo, l2_hi, prev, x2)
        th = dn(two_pi_lo - arcs_union_hi(f1, f2, om_hi))
        if th > 0.0:
            tot = dn(tot + dn(dn(0.5 * dn(dn(nxt * nxt) - up(prev * prev))) * th))
        prev = nxt
    return tot

@njit(cache=True)
def ring_in_lo(s_in, s_out, lk_lo, lk_hi, muk_lo, pf_hi, om_lo, om_hi):
    """
    Lower bound for the area of the ring {s_in < |q - v_e| <= s_out} inside B(v_k, mu_k) and outside B(v_f, b).
      lk_lo, lk_hi : bounds for |v_e - v_k|;   muk_lo : lower bound for mu_k (and mu_k >= |v_e - v_k|)
      pf_hi        : upper bound for the half-angle covered by B(v_f, b) on the circle of radius s_in around v_e
                     (b >= |v_e - v_f|, so this half-angle does not grow on the ring)
      om_lo, om_hi : bounds for the angle at v_e between the directions of v_f and v_k
    On the ring the arc inside B(v_k, mu_k) has half-angle at least pk = its value at s_out for the radius muk_lo.
    The arc of B(v_f, b) removes at most (pk + pf - om)_+ on the near side and (pk + pf + om - 2 pi)_+ on the far side.
    """
    pk = cov_angle_lo(lk_lo, lk_hi, s_out, muk_lo)
    if pk <= 0.0:
        return 0.0
    t1 = up(up(pk + pf_hi) - om_lo)
    if t1 < 0.0:
        t1 = 0.0
    t2 = up(up(up(pk + pf_hi) + om_hi) - 2.0 * PI_LO)
    if t2 < 0.0:
        t2 = 0.0
    ang = dn(dn(2.0 * pk - t1) - t2)
    if ang <= 0.0:
        return 0.0
    return dn(dn(0.5 * dn(dn(s_out * s_out) - up(s_in * s_in))) * ang)

# ---------------------------------------------------------------- cell geometry shared by both routines
@njit(cache=True)
def cell_geometry(xc, yc, delta, Llo, Lhi, mm, mlo, om_hi, om_lo):
    """side bounds, bounds for the longer side at each vertex, and angle bounds for all z within delta of (xc, yc)"""
    c02_lo = dn(math.sqrt(dn(dn(xc * xc) + dn(yc * yc))))
    c02_hi = up(math.sqrt(up(up(xc * xc) + up(yc * yc))))
    xb = 1.0 - xc                                        # exact (dyadic)
    c12_lo = dn(math.sqrt(dn(dn(xb * xb) + dn(yc * yc))))
    c12_hi = up(math.sqrt(up(up(xb * xb) + up(yc * yc))))
    Llo[0, 1] = 1.0; Lhi[0, 1] = 1.0
    Llo[0, 2] = dn(c02_lo - delta); Lhi[0, 2] = up(c02_hi + delta)
    Llo[1, 2] = dn(c12_lo - delta); Lhi[1, 2] = up(c12_hi + delta)
    for a in range(3):
        for b in range(a + 1, 3):
            Llo[b, a] = Llo[a, b]; Lhi[b, a] = Lhi[a, b]
    mm[0] = max(Lhi[0, 1], Lhi[0, 2]); mm[1] = max(Lhi[0, 1], Lhi[1, 2]); mm[2] = max(Lhi[0, 2], Lhi[1, 2])
    mlo[0] = max(Llo[0, 1], Llo[0, 2]); mlo[1] = max(Llo[0, 1], Llo[1, 2]); mlo[2] = max(Llo[0, 2], Llo[1, 2])
    m02 = PI_HI
    if c02_lo > 0.0 and up(delta / c02_lo) <= 0.5:
        m02 = up(1.05 * up(delta / c02_lo))
    m12 = PI_HI
    if c12_lo > 0.0 and up(delta / c12_lo) <= 0.5:
        m12 = up(1.05 * up(delta / c12_lo))
    om_hi[0] = up(angle_hi(1.0, 1.0, c02_lo, c02_hi, c12_lo, c12_hi) + m02)
    om_hi[1] = up(angle_hi(1.0, 1.0, c12_lo, c12_hi, c02_lo, c02_hi) + m12)
    om_hi[2] = up(up(angle_hi(c02_lo, c02_hi, c12_lo, c12_hi, 1.0, 1.0) + m02) + m12)
    om_lo[0] = dn(angle_lo(1.0, 1.0, c02_lo, c02_hi, c12_lo, c12_hi) - m02)
    om_lo[1] = dn(angle_lo(1.0, 1.0, c12_lo, c12_hi, c02_lo, c02_hi) - m12)
    om_lo[2] = dn(dn(angle_lo(c02_lo, c02_hi, c12_lo, c12_hi, 1.0, 1.0) - m02) - m12)
    for v in range(3):
        if om_hi[v] > PI_HI:
            om_hi[v] = PI_HI
        if om_lo[v] < 0.0:
            om_lo[v] = 0.0

# ---------------------------------------------------------------- closed triples (c = 0 allowed)
@njit(parallel=True, cache=True)
def T3_lower(kappa, c, kxy, zeta_edges, dleg, nstrip):
    """
    Lower bound for the triangle term of closed triples.  Identical to verified.T_lower for c < 0.
    For c = 0 the lower limit of the scale integral is rmin = 0 and the first zeta cell is used.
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
        rad = np.zeros(3)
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
                U = union3_upper_fast(r0, r1, up(r2 + delta), xc, yc, nstrip)
                val = H_lo(U, rmin)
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
                            Uj = union3_upper_fast(rad[0], rad[1], up(rad[2] + delta), xc, yc, nstrip)
                            d = dn(H_lo(Uj, rmin) - H_hi0(dn(Uj + dA), rmin))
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
def psi2_cell(kappa, c, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad):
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
            U0 = union3_upper_fast(rad[0], rad[1], up(rad[2] + delta), xc, yc, nstrip)
            val = dn(val + dn(lam0 * I7_lo(U0, rmin)))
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
                Un = union3_upper_fast(rad[0], rad[1], up(rad[2] + delta), xc, yc, nstrip)
                ilo = I7_lo(Un, rmin)
                if lr > 0.0:
                    val = dn(val + dn(lr * ilo))
                if dA > 0.0:
                    lamm = free_area_lo(Llo[k, e], Lhi[k, e], s_prev, Llo[k, f], Lhi[k, f], b, om_hi[k], mlo[k], nring)
                    if lamm > 0.0:
                        d = dn(ilo - I7_hi(dn(Un + dA), rmin))
                        if d > 0.0:
                            val = dn(val + dn(lamm * d))
            s_prev = s
    return val

@njit(parallel=True, cache=True)
def T2p_lower(kappa, c, kxy, zeta_edges, dstep, nstrip, nring):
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
        rad = np.zeros(3)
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
            wcell = dn(h * h)
            for iz in range(nz):
                z0 = zeta_edges[iz]
                z1 = zeta_edges[iz + 1]
                wz = dn(wcell * dn(z1 - z0))
                v = psi2_cell(kappa, c, xc, yc, delta, z0, z1, dstep, nstrip, nring, Llo, Lhi, mm, mlo, om_hi, om_lo, rad)
                tot = dn(tot + dn(wz * v))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)

def uniform_grid(step, zmax):
    """zeta edges 0, step, 2 step, ...; the last edge is at least zmax and can exceed it by one step"""
    n = int(math.ceil(zmax / step))
    return np.array([i * step for i in range(n + 1)])
