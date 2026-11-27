"""
Float quadrature (no directed rounding) of the term for triples with one open vertex, with a choice of the third
entry of the term:

    ce = 4 :  gamma = min( w_ef, w_fq, (w_eq / 2 + c/2)_+ )     the term of Definition 8.7 of the paper
    ce = 2 :  gamma = min( w_ef, w_fq, w_eq )                    the smallest of the three excesses

The condition  w_eq > x  with  x = 2 kappa r zeta + c  reads  tau_e > 2 zeta + nu_k / kappa - mu_k, so the two
choices differ only in the coefficient of zeta in the threshold A_e (4 or 2).  Everything else is a copy of
f2_proto.py.

usage: python3 f2_full_quad.py <kappa> <c> <n_xy> <n_zeta_panels> <n_s_nodes> <ce> [<zeta_max>]
"""
import sys, math, time
import numpy as np
from numba import njit, prange
from certificate import lens, union3
from f2_proto import Ip, half_angle, arc_inter, zeta_rule

@njit(cache=True)
def term_k_ce(k, zeta, X, Y, lam, kappa, c, gx, gw, ns, ce):
    i = (k + 1) % 3; j = (k + 2) % 3
    if lam[i, k] >= lam[j, k]:
        f = i; e = j
    else:
        f = j; e = i
    mu = np.zeros(3)
    for a_ in range(3):
        mu[a_] = max(lam[a_, (a_ + 1) % 3], lam[a_, (a_ + 2) % 3])
    muk = lam[f, k]; nuk = lam[e, k]
    rmin = 0.0 if c == 0.0 else (-c) / (2 * kappa * zeta)
    a = 2 * zeta + lam[e, f] / kappa
    Af = max(mu[f], 2 * zeta + (1 - kappa) * muk / kappa)
    Ae = max(mu[e], ce * zeta + nuk / kappa - muk)
    rad = np.zeros(3)
    def_s0 = max(Ae, a - Af)
    rad[e] = def_s0; rad[f] = Af; rad[k] = muk
    U3 = union3(rad[0], rad[1], rad[2], X[2], Y[2])
    U2 = math.pi * def_s0 ** 2 + math.pi * Af ** 2 - lens(def_s0, Af, lam[e, f])
    Lam0 = max(U3 - U2, 0.0)
    val = Lam0 * Ip(7, U3, rmin)
    if a - Af > Ae:
        cosw = (lam[e, f] ** 2 + lam[e, k] ** 2 - lam[f, k] ** 2) / (2 * lam[e, f] * lam[e, k])
        om = math.acos(min(1.0, max(-1.0, cosw)))
        lo = Ae; hi = a - Af
        npan = max(1, int((hi - lo) / 0.25) + 1)
        hpan = (hi - lo) / npan
        for q in range(npan):
            s_lo = lo + q * hpan
            for g in range(ns):
                s = s_lo + 0.5 * hpan * (gx[g] + 1.0)
                b = a - s
                rad[e] = s; rad[f] = b; rad[k] = muk
                U = union3(rad[0], rad[1], rad[2], X[2], Y[2])
                U2s = math.pi * s * s + math.pi * b * b - lens(s, b, lam[e, f])
                Lam = max(U - U2s, 0.0)
                pf = half_angle(lam[e, f], s, b)
                pk = half_angle(lam[e, k], s, muk)
                inter = arc_inter(pf, pk, om)
                th_in = 2 * pk - inter
                th_out = 2 * math.pi - (2 * pf + 2 * pk - inter)
                if th_out < 0.0:
                    th_out = 0.0
                val += 0.5 * hpan * gw[g] * (Lam * s * th_out * Ip(9, U, rmin) + s * th_in * Ip(7, U, rmin))
    return val

@njit(parallel=True, cache=True)
def T2p_ce(kappa, c, n_xy, zeta_nodes, zeta_w, gx, gw, ns, ce):
    h = 0.5 / n_xy
    n_eta = int(math.sqrt(3.0) / 2.0 / h) + 1
    acc = np.zeros((n_eta, 3))
    for ie in prange(n_eta):
        yc = (ie + 0.5) * h
        X = np.zeros(3); Y = np.zeros(3); lam = np.zeros((3, 3))
        for ix in range(n_xy):
            xc = (ix + 0.5) * h
            if (1.0 - xc) ** 2 + yc * yc > 1.0:
                continue
            X[0] = 0.0; X[1] = 1.0; X[2] = xc; Y[0] = 0.0; Y[1] = 0.0; Y[2] = yc
            for a_ in range(3):
                for b_ in range(3):
                    lam[a_, b_] = math.hypot(X[a_] - X[b_], Y[a_] - Y[b_])
            for iz in range(zeta_nodes.shape[0]):
                z = zeta_nodes[iz]
                for k in range(3):
                    acc[ie, k] += h * h * zeta_w[iz] * term_k_ce(k, z, X, Y, lam, kappa, c, gx, gw, ns, ce)
    out = np.zeros(3)
    for ie in range(n_eta):
        for k in range(3):
            out[k] += acc[ie, k]
    return 4 * math.pi * kappa * out

if __name__ == "__main__":
    kappa = float(sys.argv[1]); c = float(sys.argv[2]); n_xy = int(sys.argv[3]); npan = int(sys.argv[4]); ns = int(sys.argv[5])
    ce = float(sys.argv[6]); zmax = float(sys.argv[7]) if len(sys.argv) > 7 else 9.0
    assert ce in (2.0, 4.0)
    zn, zw = zeta_rule(npan, zmax)
    gx, gw = np.polynomial.legendre.leggauss(ns)
    t0 = time.time()
    r = T2p_ce(kappa, c, n_xy, zn, zw, gx, gw, ns, ce)
    print(f"kappa={kappa} c={c} ce={ce} n_xy={n_xy} zeta panels={npan} (zeta <= {zmax}) s nodes={ns}: T2 = {r.sum():.6f}  "
          f"(open vertex 1,2,3: {r[0]:.6f} {r[1]:.6f} {r[2]:.6f})  [{time.time()-t0:.0f}s]", flush=True)
