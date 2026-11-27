"""
Simulation test of the formula for g(r, z) = E^{v1,v2,v3}[phi 1{closed}] (eq. (g) of Section 6) that the upper cell
bound psi_upper uses:
    P(t in E_x) = e^{-U(tau+)} + sum_i int_{m_i}^{tau_i} e^{-U(s, b_j(s), b_k(s))} s theta_i(s) ds,
    tau_i = (alpha_ij + alpha_ik - alpha_jk)/2, b_j(s) = max(alpha_ij - s, m_j), theta_i = uncovered angle,
    g = int_0^inf P(t in E_x) dx,  alpha_ij(x) = (x - c + l_ij)/kappa.
The formula is evaluated in ordinary double precision (midpoints of the union3 enclosures, fine Riemann sums);
the simulation draws a Poisson process of intensity 1 in a disk of radius 9 around the triangle.

usage: python3 test_formula_mc.py <samples per triangle> <seed>
"""
import sys, math, time
import numpy as np
import tind_core as C

KAPPA, CC = 0.54, -0.08


def union_mid(r1, r2, r3, g):
    lo, hi = C.union3(r1, r2, r3, g)
    return 0.5 * (lo + hi)


def uncovered(s, vi, vj, vk, bj, bk, nang=4096):
    """uncovered angle of the circle of radius s around vi by B(vj, bj) u B(vk, bk) (midpoint rule in angle)"""
    th = (np.arange(nang) + 0.5) * (2 * np.pi / nang)
    px = vi[0] + s * np.cos(th)
    py = vi[1] + s * np.sin(th)
    cov = ((px - vj[0]) ** 2 + (py - vj[1]) ** 2 <= bj * bj) | ((px - vk[0]) ** 2 + (py - vk[1]) ** 2 <= bk * bk)
    return 2 * np.pi * (1.0 - cov.mean())


def g_formula(r, z, nx=200, ns=300):
    V = [np.array([0.0, 0.0]), np.array([r, 0.0]), np.array([r * z[0], r * z[1]])]
    L = {(0, 1): r, (0, 2): r * math.hypot(z[0], z[1]), (1, 2): r * math.hypot(z[0] - 1, z[1])}
    l = lambda a, b: L[(min(a, b), max(a, b))]
    m = [max(l(0, 1), l(0, 2)), max(l(0, 1), l(1, 2)), max(l(0, 2), l(1, 2))]
    # the union routine works with the triangle scaled to (0,0), (1,0), z: areas scale with r^2
    g = C.make_geo(z[0], z[1])
    U = lambda a, b, c3: r * r * union_mid(a / r, b / r, c3 / r, g)
    # x range: E_x is empty once alpha_ij - m_i exceeds every possible t... take x up to where P < 1e-12
    def P(x):
        al = {p: (x - CC + L[p]) / KAPPA for p in L}
        tau = [0.5 * (al[(0, 1)] + al[(0, 2)] - al[(1, 2)]), 0.5 * (al[(0, 1)] + al[(1, 2)] - al[(0, 2)]),
               0.5 * (al[(0, 2)] + al[(1, 2)] - al[(0, 1)])]
        tp = [max(tau[i], m[i]) for i in range(3)]
        val = math.exp(-U(*tp))
        for i, (j, k) in enumerate(((1, 2), (0, 2), (0, 1))):
            if tau[i] <= m[i]:
                continue
            h = (tau[i] - m[i]) / ns
            for n in range(ns):
                s = m[i] + (n + 0.5) * h
                bj = max(al[(min(i, j), max(i, j))] - s, m[j])
                bk = max(al[(min(i, k), max(i, k))] - s, m[k])
                th = uncovered(s, V[i], V[j], V[k], bj, bk)
                if th <= 0.0:
                    continue
                rad = [0.0, 0.0, 0.0]
                rad[i], rad[j], rad[k] = s, bj, bk
                val += math.exp(-U(*rad)) * s * th * h
        return val
    # integrate over x >= 0 with the midpoint rule; the integrand decays like exp(-pi t^2)
    xmax = 4.0
    while P(xmax) > 1e-9 * max(P(0.0), 1e-300) and xmax < 40:
        xmax *= 1.5
    hx = xmax / nx
    return sum(P((q + 0.5) * hx) for q in range(nx)) * hx


def g_sim(r, z, nsamp, rng, R=9.0):
    V = np.array([[0.0, 0.0], [r, 0.0], [r * z[0], r * z[1]]])
    cen = V.mean(axis=0)
    L = np.array([r, r * math.hypot(z[0], z[1]), r * math.hypot(z[0] - 1, z[1])])     # pairs 01, 02, 12
    m = np.array([max(L[0], L[1]), max(L[0], L[2]), max(L[1], L[2])])
    tot = 0.0
    tot2 = 0.0
    done = 0
    while done < nsamp:
        b = min(20000, nsamp - done)
        n = rng.poisson(np.pi * R * R, size=b)
        nmax = n.max()
        rr = R * np.sqrt(rng.random((b, nmax)))
        an = 2 * np.pi * rng.random((b, nmax))
        px = cen[0] + rr * np.cos(an)
        py = cen[1] + rr * np.sin(an)
        valid = np.arange(nmax)[None, :] < n[:, None]
        t = np.empty((b, 3))
        for i in range(3):
            d2 = (px - V[i, 0]) ** 2 + (py - V[i, 1]) ** 2
            d2 = np.where(valid, d2, np.inf)
            t[:, i] = np.sqrt(d2.min(axis=1))
        closed = np.all(t > m[None, :], axis=1)
        w = np.minimum(np.minimum(KAPPA * (t[:, 0] + t[:, 1]) - L[0], KAPPA * (t[:, 0] + t[:, 2]) - L[1]),
                       KAPPA * (t[:, 1] + t[:, 2]) - L[2])
        phi = np.where(closed, np.maximum(CC + w, 0.0), 0.0)
        tot += phi.sum()
        tot2 += (phi * phi).sum()
        done += b
    mean = tot / nsamp
    se = math.sqrt(max(tot2 / nsamp - mean * mean, 0.0) / nsamp)
    return mean, se


def main():
    nsamp = int(sys.argv[1]) if len(sys.argv) > 1 else 400000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    rng = np.random.default_rng(seed)
    cases = [(0.4, (0.5, 0.8)), (0.6, (0.3, 0.6)), (0.8, (0.45, 0.4)), (0.5, (0.1, 0.35)), (1.0, (0.25, 0.85)), (0.7, (0.4, 0.15))]
    worst = 0.0
    for r, z in cases:
        t0 = time.time()
        gf = g_formula(r, z)
        t1 = time.time()
        gs, se = g_sim(r, z, nsamp, rng)
        dev = (gs - gf) / se if se > 0 else 0.0
        worst = max(worst, abs(dev))
        print(f"r={r} z={z}: formula {gf:.6e} ({t1 - t0:.0f} s), simulation {gs:.6e} +- {se:.2e} "
              f"({nsamp} samples), deviation {dev:+.2f} standard errors")
    print(f"largest deviation {worst:.2f} standard errors")


if __name__ == "__main__":
    main()
