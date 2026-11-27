"""
Float prototype (no directed rounding) of the term T2' for triples with two closed vertices.

Triple {v_i, v_j, v_k}: v_i, v_j closed (t_i > m_i, t_j > m_j, t = distance to the nearest outside point),
v_k open with exactly one outside point within m_k of v_k.  Then d3(v_k) = m_k and the term is
    mu = min( w_ij, w_far, (w_near/2 + c/2)_+ ),
    w_ij  = kappa (t_i + t_j) + c - l_ij,
    w_far = kappa t_f + kappa m_k + c - m_k                (f = vertex of {i,j} at distance m_k from v_k)
    w_near= kappa t_e + kappa m_k + c - n_k                (e = the other one, at distance n_k)
{mu > x} with x = 2 kappa r zeta + c, in units of the longest side r:
    tau_i + tau_j > a = 2 zeta + lam_ij / kappa
    tau_f > A_f = max(mu_f, 2 zeta + (1 - kappa) mu_k / kappa)
    tau_e > A_e = max(mu_e, 4 zeta + nu_k / kappa - mu_k)
Joint law:  P(t_i > x_i, t_j > x_j, exactly one point in B(v_k, m_k)) = Lam * exp(-U3),
    U3 = area of B(v_i,x_i) u B(v_j,x_j) u B(v_k,m_k),   Lam = U3 - area of B(v_i,x_i) u B(v_j,x_j).
After the analytic integration over r (I_p(U) = U^(-p/2) Gamma(p/2, U rmin^2)):
    T2' = 4 pi kappa int_D dz int_0^inf dzeta sum_k { Lam0 I_7(U0)
              + int_{A_e}^{s0} [ Lam(s) s th_out(s) I_9(U(s)) + s th_in(s) I_7(U(s)) ] ds },   s0 = a - A_f,
where the sweep is over tau_e = s with tau_f > a - s, th_out = angle of the circle of radius s around v_e outside
B(v_f, a - s) u B(v_k, mu_k), th_in = angle inside B(v_k, mu_k) and outside B(v_f, a - s).

usage: python3 f2_proto.py <kappa> <c> <n_xy> <n_zeta_panels> <n_s_nodes>
"""
import sys, math, time
import numpy as np
from numba import njit, prange
from certificate import lens, union3, gamma52

@njit(cache=True)
def gam(p2, z):
    """Gamma(p2/2, z) for p2 = 5, 7, 9"""
    g = gamma52(z)
    if p2 == 5:
        return g
    g = 2.5 * g + z ** 2.5 * math.exp(-z)
    if p2 == 7:
        return g
    return 3.5 * g + z ** 3.5 * math.exp(-z)

@njit(cache=True)
def Ip(p2, U, rmin):
    return U ** (-0.5 * p2) * gam(p2, U * rmin * rmin)

@njit(cache=True)
def half_angle(l, rho, B):
    arg = (l * l + rho * rho - B * B) / (2 * l * rho)
    if arg >= 1.0:
        return 0.0
    if arg <= -1.0:
        return math.pi
    return math.acos(arg)

@njit(cache=True)
def arc_inter(pf, pk, om):
    """measure of the intersection of the arcs [-pf, pf] and [om - pk, om + pk] on the circle"""
    o1 = min(pf, om + pk) - max(-pf, om - pk)
    o2 = min(pf, om + pk - 2 * math.pi) - max(-pf, om - pk - 2 * math.pi)
    t = max(o1, 0.0) + max(o2, 0.0)
    return min(t, 2 * pf, 2 * pk)

@njit(cache=True)
def term_k(k, zeta, X, Y, lam, kappa, c, gx, gw, ns):
    """sum over the pieces for the open vertex k (unit scale), already integrated over r"""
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
    Ae = max(mu[e], 4 * zeta + nuk / kappa - muk)
    rad = np.zeros(3)
    def_s0 = max(Ae, a - Af)
    # quadrant piece: tau_e > s0, tau_f > Af
    rad[e] = def_s0; rad[f] = Af; rad[k] = muk
    U3 = union3(rad[0], rad[1], rad[2], X[2], Y[2])
    r2 = np.zeros(3); r2[e] = def_s0; r2[f] = Af; r2[k] = 0.0
    U2 = math.pi * def_s0 ** 2 + math.pi * Af ** 2 - lens(def_s0, Af, lam[e, f])
    Lam0 = max(U3 - U2, 0.0)
    val = Lam0 * Ip(7, U3, rmin)
    if a - Af > Ae:
        # interior angle at v_e between the directions of v_f and v_k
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
def T2p(kappa, c, n_xy, zeta_nodes, zeta_w, gx, gw, ns):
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
                    acc[ie, k] += h * h * zeta_w[iz] * term_k(k, z, X, Y, lam, kappa, c, gx, gw, ns)
    out = np.zeros(3)
    for ie in range(n_eta):
        for k in range(3):
            out[k] += acc[ie, k]
    return 4 * math.pi * kappa * out

def zeta_rule(npan, zmax=9.0, nodes=6):
    gx, gw = np.polynomial.legendre.leggauss(nodes)
    edges = zmax * (np.linspace(0, 1, npan + 1) ** 2.2)
    zn = []; zw = []
    for q in range(npan):
        a, b = edges[q], edges[q + 1]
        zn.extend(0.5 * (b - a) * (gx + 1) + a); zw.extend(0.5 * (b - a) * gw)
    return np.array(zn), np.array(zw)

if __name__ == "__main__":
    kappa = float(sys.argv[1]); c = float(sys.argv[2]); n_xy = int(sys.argv[3]); npan = int(sys.argv[4]); ns = int(sys.argv[5])
    zn, zw = zeta_rule(npan)
    gx, gw = np.polynomial.legendre.leggauss(ns)
    t0 = time.time()
    r = T2p(kappa, c, n_xy, zn, zw, gx, gw, ns)
    print(f"kappa={kappa} c={c} n_xy={n_xy} zeta panels={npan} s nodes={ns}: T2' = {r.sum():.6f}  (open vertex 1,2,3: {r[0]:.6f} {r[1]:.6f} {r[2]:.6f})  [{time.time()-t0:.0f}s]", flush=True)
