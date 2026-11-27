# CONTROL variant of cell_check.py (ctrl_beta): one margin of Proposition Mcells removed; violations expected.
# Proposition "Mcells" of the draft: test of the inequality  P(E') <= p  at random points of random cells.
# The cell numbers (i) to (vi) are coded from the statement of the proposition; the probabilities use the
# three-set formula with union areas from boundary arcs.  Ordinary floating-point arithmetic, no rounding control.
import sys, time
import numpy as np
from numba import njit
from unionlib import green_area
from quad_formula import OFF, ML, GAM


@njit(cache=True)
def signed_sum(px, py, rlo, rhi, klo, khi, D2, OFF, ML):
    """sum_eps (-1)^|eps| exp(-D^2 (U_eps - pi)) sum_m prod (D^2 alpha_T)^m_T / m_T!
    for disks at (px[j], py[j]) with radius rlo[j] (absent if <= 0) and limit klo[j] when eps_j = 0,
    radius rhi[j] and limit khi[j] when eps_j = 1."""
    cx = np.empty(4)
    cy = np.empty(4)
    rr = np.empty(4)
    u = np.empty(8)
    al = np.empty(8)
    rad = np.empty(3)
    kk = np.empty(3, np.int64)
    total = 0.0
    for eps in range(8):
        neg = False
        for j in range(3):
            if (eps >> j) & 1:
                rad[j] = rhi[j]
                kk[j] = khi[j]
            else:
                rad[j] = rlo[j] if rlo[j] > 0.0 else 0.0
                kk[j] = klo[j]
            if kk[j] < 0:
                neg = True
        if neg:
            continue
        for S in range(8):
            n = 1
            cx[0] = 0.0
            cy[0] = 0.0
            rr[0] = 1.0
            for j in range(3):
                if (S >> j) & 1 and rad[j] > 0.0:
                    cx[n] = px[j]
                    cy[n] = py[j]
                    rr[n] = rad[j]
                    n += 1
            u[S] = green_area(cx, cy, rr, n)
        for T in range(1, 8):
            comp = 7 & ~T
            s = 0.0
            Q = T
            while True:
                bits = 0
                q = Q
                while q:
                    bits += q & 1
                    q >>= 1
                sgn = 1.0 if bits % 2 == 1 else -1.0
                s += sgn * (u[Q | comp] - u[comp])
                Q = (Q - 1) & T
                if Q == 0:
                    break
            al[T] = s if s > 0.0 else 0.0
        code = kk[0] + 3 * kk[1] + 9 * kk[2]
        acc = 0.0
        for q in range(OFF[code], OFF[code + 1]):
            prod = 1.0
            nm = 0
            for T in range(1, 8):
                mT = ML[q, T - 1]
                if mT == 1:
                    prod *= al[T]
                elif mT == 2:
                    prod *= 0.5 * al[T] * al[T]
                nm += mT
            acc += prod * D2 ** nm
        acc *= np.exp(-D2 * (u[7] - np.pi))
        bits = (eps & 1) + ((eps >> 1) & 1) + ((eps >> 2) & 1)
        total += -acc if bits % 2 == 1 else acc
    return total


@njit(cache=True)
def point_p(eta, px, py, kap, t, D2, OFF, ML):
    """p exp(pi D^2) of formula (pformula) at a point; t = -c/(kappa D)."""
    rho = np.empty(3)
    lam = np.zeros((3, 3))
    for j in range(3):
        rho[j] = np.hypot(px[j], py[j])
        for i in range(3):
            lam[i, j] = np.hypot(px[i] - px[j], py[i] - py[j])
    rlo = np.empty(3)
    rhi = np.empty(3)
    klo = np.empty(3, np.int64)
    khi = np.empty(3, np.int64)
    for j in range(3):
        beta = 1e300
        for i in range(3):
            if i != j:
                beta = min(beta, lam[i, j] - rho[i])
        rlo[j] = 2 * eta + rho[j] / kap - 1 + t
        rhi[j] = 1 + beta / kap - 2 * eta
        if rhi[j] <= max(rlo[j], 0.0):
            return 0.0
        for e in range(2):
            r = rhi[j] if e else rlo[j]
            nj = 0
            if r > 0.0:
                if rho[j] <= r:
                    nj += 1
                for i in range(3):
                    if i != j and lam[i, j] <= r:
                        nj += 1
            if e:
                khi[j] = 2 - nj
            else:
                klo[j] = 2 - nj
    return signed_sum(px, py, rlo, rhi, klo, khi, D2, OFF, ML)


@njit(cache=True)
def cell_numbers(ax, ay, delta, kap, eta_l, tbar, rlo, rhi, klo, khi):
    """Numbers (i) to (v) of Proposition "Mcells".  ax, ay: a_1, a_2, a_3 = (1,0).  Returns True if usable."""
    dl = np.array([delta, delta, 0.0])
    na = np.empty(3)
    dist = np.zeros((3, 3))
    for j in range(3):
        na[j] = np.hypot(ax[j], ay[j])
        for i in range(3):
            dist[i, j] = np.hypot(ax[i] - ax[j], ay[i] - ay[j])
    usable = True
    for j in range(3):
        rho_hi = na[j] + dl[j]
        rho_lo = max(na[j] - dl[j], 0.0)
        if j == 2:
            rho_hi = 1.0
            rho_lo = 1.0
        beta = 1e300
        for i in range(3):
            if i == j:
                continue
            lam_lo = max(dist[i, j] - dl[i] - dl[j], 0.0)
            rho_i_hi = 1.0 if i == 2 else na[i] + dl[i]
            b = dist[i, j] - (1.0 if i == 2 else na[i])
            if i != 2 and dl[i] < na[i] and dl[i] + dl[j] < dist[i, j]:
                e1x = (ax[i] - ax[j]) / dist[i, j]
                e1y = (ay[i] - ay[j]) / dist[i, j]
                e2x = ax[i] / na[i]
                e2y = ay[i] / na[i]
                G = np.hypot(e1x - e2x, e1y - e2y) + np.sqrt(2.0) * ((dl[i] + dl[j]) / dist[i, j] + dl[i] / na[i])
                b2 = dist[i, j] - na[i] - dl[j] - dl[i] * min(G, 2.0)
                if b2 > b:
                    b = b2
            if b < beta:
                beta = b
        s = 2 * eta_l + rho_hi / kap - 1 + tbar
        if s > 0.0:
            rlo[j] = s + dl[j]
        else:
            rlo[j] = 0.0
        rhi[j] = 1 + beta / kap - 2 * eta_l - dl[j]
        cl = 0
        ch = 0
        if rlo[j] > 0.0 and rho_lo <= rlo[j]:
            cl += 1
        if rho_hi <= rhi[j]:
            ch += 1
        for i in range(3):
            if i == j:
                continue
            lam_lo = max(dist[i, j] - dl[i] - dl[j], 0.0)
            lam_hi = dist[i, j] + dl[i] + dl[j]
            if rlo[j] > 0.0 and lam_lo <= rlo[j]:
                cl += 1
            if lam_hi <= rhi[j]:
                ch += 1
        klo[j] = 2 - cl
        khi[j] = 2 - ch
        if not (rhi[j] > 0.0 and rhi[j] >= rlo[j] and klo[j] >= 0 and khi[j] <= klo[j]):
            usable = False
    return usable


@njit(cache=True)
def run(seed, ncell, npt, kap, c, OFF, ML):
    np.random.seed(seed)
    ax = np.zeros(3)
    ay = np.zeros(3)
    ax[2] = 1.0
    px = np.zeros(3)
    py = np.zeros(3)
    px[2] = 1.0
    rlo = np.empty(3)
    rhi = np.empty(3)
    klo = np.empty(3, np.int64)
    khi = np.empty(3, np.int64)
    nus = 0
    npos = 0
    ncmp = 0
    nviol = 0
    worst = 0.0
    sumcell = 0.0
    sumpt = 0.0
    tries = 0
    while nus < ncell and tries < 400 * ncell:
        tries += 1
        k = np.random.randint(3, 7)
        h = 2.0 ** (-k)
        delta = h * np.sqrt(2.0) / 2
        g = 2 ** k
        i1 = np.random.randint(-g, g)
        j1 = np.random.randint(-g, g)
        if np.random.random() < 0.5:
            i2 = np.random.randint(-g, g)
            j2 = np.random.randint(-g, g)
        else:  # second square near the first
            i2 = i1 + np.random.randint(-3, 4)
            j2 = j1 + np.random.randint(-3, 4)
        ax[0] = (i1 + 0.5) * h
        ay[0] = (j1 + 0.5) * h
        ax[1] = (i2 + 0.5) * h
        ay[1] = (j2 + 0.5) * h
        deta = 0.005 * 2 ** np.random.randint(0, 3)
        l = np.random.randint(1, int(0.3 / deta) + 1)
        eta_l = l * deta
        if c < 0:
            theta = 0.005 * 2 ** np.random.randint(0, 4)
            b = np.random.randint(1, 40)
            D_b = -c / (2 * kap * b * theta)
            D_prev = 1e300 if b == 1 else -c / (2 * kap * (b - 1) * theta)
            tbar = 2 * b * theta
        else:
            D_b = 0.0
            D_prev = 1e300
            tbar = 0.0
        if not cell_numbers(ax, ay, delta, kap, eta_l, tbar, rlo, rhi, klo, khi):
            continue
        nus += 1
        for q in range(npt):
            px[0] = ax[0] + h * (np.random.random() - 0.5)
            py[0] = ay[0] + h * (np.random.random() - 0.5)
            px[1] = ax[1] + h * (np.random.random() - 0.5)
            py[1] = ay[1] + h * (np.random.random() - 0.5)
            if q % 4 == 0:  # corners of the cell
                px[0] = ax[0] + h * (np.random.randint(0, 2) - 0.5)
                py[0] = ay[0] + h * (np.random.randint(0, 2) - 0.5)
                px[1] = ax[1] + h * (np.random.randint(0, 2) - 0.5)
                py[1] = ay[1] + h * (np.random.randint(0, 2) - 0.5)
            if px[0] ** 2 + py[0] ** 2 > 1.0 or px[1] ** 2 + py[1] ** 2 > 1.0:
                continue
            eta = eta_l - deta * np.random.random()
            if q % 3 == 0:
                eta = eta_l
            # size: pi D^2 ~ Gamma(7/2) restricted to the bin
            D = np.sqrt(np.random.gamma(3.5, 1.0) / np.pi)
            if c < 0:
                lo = D_b
                hi = min(D_prev, 3.0)
                if lo >= hi:
                    continue
                D = lo + (hi - lo) * np.random.random()
                if q % 5 == 0:
                    D = lo
                t = -c / (kap * D)
            else:
                t = 0.0
            D2 = D * D
            vc = signed_sum(ax, ay, rlo, rhi, klo, khi, D2, OFF, ML)
            vp = point_p(eta, px, py, kap, t, D2, OFF, ML)
            ncmp += 1
            if vc > 1e-12:
                npos += 1
            sumcell += max(vc, 0.0)
            sumpt += vp
            if vc - vp > 1e-10:
                nviol += 1
                if vc - vp > worst:
                    worst = vc - vp
    return nus, ncmp, npos, nviol, worst, sumcell, sumpt


if __name__ == "__main__":
    ncell = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    npt = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    t0 = time.time()
    for kap, c in ((0.5, 0.0), (0.54, -0.08)):
        nus, ncmp, npos, nviol, worst, sc, sp = run(11, ncell, npt, kap, c, OFF, ML)
        print("kappa %g c %g: %d usable cells, %d comparisons (%d with positive cell value), P(E') > p in %d (largest excess %.2e); mean cell value / mean point value = %.3f; %.0fs" % (
            kap, c, nus, ncmp, npos, nviol, worst, sc / max(sp, 1e-300), time.time() - t0), flush=True)
