"""
Numerical evaluation (double-precision Gauss-Legendre quadrature) of the lower bound

    beta >= B(kappa, c) = 2*kappa*E[d3] + c - (1/2)*J(kappa, c) + Ref(kappa, c),      E[d3] = 15/16,

for the potential rule  y_v = kappa*d3(v) + c/2  (d3 = distance to the third nearest neighbour).

  J(kappa,c)   = int_{R^2} E^{o,u}[ (y_o + y_u - |u|)_+ ] du            (pair penalties)
  Ref(kappa,c) = density of sum over isolated triples S (R_S > s3(S)) of (2*kappa*R_S + c - s3(S))_+
                 (triangle refunds; R_S = distance from S to the nearest outside point,
                  s3 = longest side of S)

This file gives accurate values; rigorous.py gives guaranteed bounds.
"""
import math
import numpy as np
from numba import njit

SQRTPI = math.sqrt(math.pi)

@njit(cache=True)
def lens(s, t, rho):
    """area of the intersection of two disks with radii s, t and centre distance rho"""
    if s <= 0.0 or t <= 0.0 or rho >= s + t:
        return 0.0
    if rho <= abs(s - t):
        m = min(s, t)
        return math.pi * m * m
    c1 = (rho * rho + s * s - t * t) / (2 * rho * s)
    c2 = (rho * rho + t * t - s * s) / (2 * rho * t)
    c1 = min(1.0, max(-1.0, c1)); c2 = min(1.0, max(-1.0, c2))
    k = (-rho + s + t) * (rho + s - t) * (rho - s + t) * (rho + s + t)
    return s * s * math.acos(c1) + t * t * math.acos(c2) - 0.5 * math.sqrt(max(k, 0.0))

@njit(cache=True)
def Qp(m, x):
    """P(Poisson(x) <= m)"""
    if m < 0:
        return 0.0
    term = 1.0; tot = 1.0
    for j in range(1, m + 1):
        term *= x / j
        tot += term
    return math.exp(-x) * tot

@njit(cache=True)
def Gsurv(s, t, rho, k):
    """P(d_k(o) > s, d_k(u) > t) for the process Poisson + {o, u}, |o-u| = rho"""
    A = k - 1 - (1 if s > rho else 0)
    B = k - 1 - (1 if t > rho else 0)
    if A < 0 or B < 0:
        return 0.0
    a12 = lens(s, t, rho)
    a1 = math.pi * s * s - a12
    a2 = math.pi * t * t - a12
    tot = 0.0
    pm = math.exp(-a12)
    for m in range(0, min(A, B) + 1):
        if m > 0:
            pm *= a12 / m
        tot += pm * Qp(A - m, a1) * Qp(B - m, a2)
    return tot

@njit(cache=True)
def Eplus(rho, kappa, c, k, gx, gw, nsub):
    """E[(kappa*(S+T) + c - rho)_+],  S = d_k(o), T = d_k(u); requires a = (rho-c)/kappa > 0"""
    a = (rho - c) / kappa
    tail = 0.0
    lo = a; hi = a + 8.0
    npt = 40
    for isub in range(npt):
        x0 = lo + (hi - lo) * isub / npt; x1 = lo + (hi - lo) * (isub + 1) / npt
        for q in range(gx.shape[0]):
            s = 0.5 * (x0 + x1) + 0.5 * (x1 - x0) * gx[q]
            m = k - 1 - (1 if s > rho else 0)
            tail += 0.5 * (x1 - x0) * gw[q] * Qp(m, math.pi * s * s)
    b1 = min(max(rho, 0.0), a); b2 = min(max(a - rho, 0.0), a)
    if b1 > b2:
        b1, b2 = b2, b1
    mid = 0.0
    for seg in range(3):
        if seg == 0:
            x_lo = 0.0; x_hi = b1
        elif seg == 1:
            x_lo = b1; x_hi = b2
        else:
            x_lo = b2; x_hi = a
        if x_hi - x_lo <= 1e-14:
            continue
        for isub in range(nsub):
            x0 = x_lo + (x_hi - x_lo) * isub / nsub; x1 = x_lo + (x_hi - x_lo) * (isub + 1) / nsub
            for q in range(gx.shape[0]):
                s = 0.5 * (x0 + x1) + 0.5 * (x1 - x0) * gx[q]
                mid += 0.5 * (x1 - x0) * gw[q] * Gsurv(s, a - s, rho, k)
    return kappa * (2.0 * tail + mid)

@njit(cache=True)
def Jint(kappa, c, k, gx, gw, rho_max, nrho, nsub):
    tot = 0.0
    for ir in range(nrho):
        r0 = rho_max * ir / nrho; r1 = rho_max * (ir + 1) / nrho
        for q in range(gx.shape[0]):
            rho = 0.5 * (r0 + r1) + 0.5 * (r1 - r0) * gx[q]
            tot += 0.5 * (r1 - r0) * gw[q] * 2 * math.pi * rho * Eplus(rho, kappa, c, k, gx, gw, nsub)
    return tot

@njit(cache=True)
def union3(ra, rb, rc, cx, cy):
    """area of B((0,0),ra) U B((1,0),rb) U B((cx,cy),rc)  (boundary-arc formula)"""
    X = np.array([0.0, 1.0, cx]); Y = np.array([0.0, 0.0, cy]); Rr = np.array([ra, rb, rc])
    area = 0.0
    twopi = 2 * math.pi
    for i in range(3):
        st = np.empty(4); en = np.empty(4); nint = 0
        full = False
        for j in range(3):
            if j == i:
                continue
            dx = X[j] - X[i]; dy = Y[j] - Y[i]
            d = math.sqrt(dx * dx + dy * dy)
            if d >= Rr[i] + Rr[j]:
                continue
            if d + Rr[i] <= Rr[j]:
                full = True
                continue
            if d + Rr[j] <= Rr[i]:
                continue
            cosphi = (d * d + Rr[i] * Rr[i] - Rr[j] * Rr[j]) / (2 * d * Rr[i])
            cosphi = min(1.0, max(-1.0, cosphi))
            phi = math.acos(cosphi)
            ang = math.atan2(dy, dx)
            a0 = (ang - phi) % twopi; a1 = a0 + 2 * phi
            if a1 <= twopi:
                st[nint] = a0; en[nint] = a1; nint += 1
            else:
                st[nint] = a0; en[nint] = twopi; nint += 1
                st[nint] = 0.0; en[nint] = a1 - twopi; nint += 1
        if full:
            continue
        for p in range(nint):
            for q in range(p + 1, nint):
                if st[q] < st[p]:
                    tmp = st[p]; st[p] = st[q]; st[q] = tmp
                    tmp = en[p]; en[p] = en[q]; en[q] = tmp
        cur = 0.0
        r = Rr[i]
        for p in range(nint + 1):
            gap_lo = cur
            gap_hi = st[p] if p < nint else twopi
            if gap_hi > gap_lo:
                al = gap_lo; be = gap_hi
                area += 0.5 * (r * r * (be - al) + X[i] * r * (math.sin(be) - math.sin(al)) - Y[i] * r * (math.cos(be) - math.cos(al)))
            if p < nint and en[p] > cur:
                cur = en[p]
    return area

@njit(cache=True)
def gamma52(z):
    """upper incomplete gamma function Gamma(5/2, z)"""
    sz = math.sqrt(z)
    return 0.75 * SQRTPI * math.erfc(sz) + math.exp(-z) * sz * (z + 1.5)

@njit(cache=True)
def gamma2(z):
    return math.exp(-z) * (1.0 + z)

@njit(cache=True)
def refund(kappa, c, gx, gw, n_eta, n_xi, n_tau):
    """
    Ref = 4*pi * int dc' { int_{rm(1)}^inf r^3 ((2k-1) r + c) e^{-r^2 U(1)} dr
                           + kappa * int_1^inf U(tau)^(-5/2) Gamma(5/2, U(tau) rm(tau)^2) dtau },
    c' = (xi, eta) over  eta >= 0, xi <= 1/2, |c' - (1,0)| <= 1  (longest side = unit segment o-b),
    U(tau) = union area of three disks of radius tau at (0,0), (1,0), c',   rm(tau) = (-c)_+ / (2 kappa tau - 1).
    Requires 2*kappa > 1.
    """
    tot = 0.0
    eta_max = math.sqrt(3.0) / 2
    ng = gx.shape[0]
    cm = -c if c < 0 else 0.0
    for ie in range(n_eta):
        e0 = eta_max * ie / n_eta; e1 = eta_max * (ie + 1) / n_eta
        for qe in range(ng):
            eta = 0.5 * (e0 + e1) + 0.5 * (e1 - e0) * gx[qe]; we = 0.5 * (e1 - e0) * gw[qe]
            xi_lo = 1 - math.sqrt(1 - eta * eta); xi_hi = 0.5
            for ix in range(n_xi):
                x0 = xi_lo + (xi_hi - xi_lo) * ix / n_xi; x1 = xi_lo + (xi_hi - xi_lo) * (ix + 1) / n_xi
                for qx in range(ng):
                    xi = 0.5 * (x0 + x1) + 0.5 * (x1 - x0) * gx[qx]; wx = 0.5 * (x1 - x0) * gw[qx]
                    U1 = union3(1.0, 1.0, 1.0, xi, eta)
                    rm1 = cm / (2 * kappa - 1)
                    z = U1 * rm1 * rm1
                    bt = (2 * kappa - 1) * 0.5 * U1 ** -2.5 * gamma52(z) + c * 0.5 * U1 ** -2 * gamma2(z)
                    it = 0.0
                    vmax = 6.0
                    for itau in range(n_tau):
                        v0 = vmax * (itau / n_tau) ** 2; v1 = vmax * ((itau + 1) / n_tau) ** 2
                        for qt in range(ng):
                            v = 0.5 * (v0 + v1) + 0.5 * (v1 - v0) * gx[qt]; wt = 0.5 * (v1 - v0) * gw[qt]
                            tau = 1 + v
                            U = union3(tau, tau, tau, xi, eta)
                            rm = cm / (2 * kappa * tau - 1)
                            it += wt * U ** -2.5 * gamma52(U * rm * rm)
                    tot += we * wx * (bt + kappa * it)
    return 4 * math.pi * tot

GX24, GW24 = np.polynomial.legendre.leggauss(24)
GX8, GW8 = np.polynomial.legendre.leggauss(8)
EDK = {1: 0.5, 2: 0.75, 3: 0.9375}

def bound(kappa, c, k=3, with_ref=True, detail=False, fine=False):
    Jv = Jint(kappa, c, k, GX24, GW24, 7.0, 120 if fine else 60, 12 if fine else 6)
    main = 2 * kappa * EDK[k] + c
    ref = refund(kappa, c, GX8, GW8, 40 if fine else 20, 40 if fine else 20, 60 if fine else 30) if (with_ref and k == 3) else 0.0
    if detail:
        return main, 0.5 * Jv, ref
    return main - 0.5 * Jv + ref

if __name__ == "__main__":
    from scipy.optimize import minimize
    print("k=2, no refund (kappa=0.6048, c=-0.0772):", bound(0.6048, -0.0772, k=2))
    r2 = minimize(lambda p: -bound(p[0], p[1], k=2), [0.6048, -0.0772], method="Nelder-Mead", options={"xatol": 1e-5, "fatol": 1e-9})
    print("k=2 optimum:", r2.x, -r2.fun)
    r = minimize(lambda p: -bound(p[0], p[1]), [0.5534, -0.1172], method="Nelder-Mead", options={"xatol": 1e-5, "fatol": 1e-9})
    print("k=3 with refund optimum:", r.x, -r.fun)
    for (kk, cc) in [(r.x[0], r.x[1]), (0.555, -0.12), (5 / 9, -0.12), (0.55, -0.11)]:
        m, p, rf = bound(kk, cc, detail=True, fine=True)
        print(f"  kappa={kk:.5f} c={cc:.5f}: 2E[y]={m:.6f} penalty={p:.6f} refund={rf:.6f}  B={m-p+rf:.6f}")
