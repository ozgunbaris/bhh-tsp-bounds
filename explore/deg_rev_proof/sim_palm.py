# Mean of M(o) and of Lambda(o) under the Palm measure, from Definition "deg" of the draft.
# Sampler (no torus, no boundary): pi*D^2 ~ Gamma(3) for D = d_3(o); the third nearest point is uniform on the
# circle of radius D, the two nearer points are uniform in the disk; the other points are a Poisson process of
# intensity 1 on the ring D < |x| <= 3D.  Since d_3(x_j) <= 2D for the three nearest points x_j of o, the points
# within 3D of o determine M(o) and Lambda(o) exactly.
# Also checks Lemma "levels" on every sample at a random level eta.
import sys, time
import numpy as np
from numba import njit, prange


@njit(cache=True)
def ins(dist, idx, j, d, who):
    """Insert distance d (point label who) in the sorted list of the three smallest distances of x_j."""
    if d < dist[j, 2]:
        if d < dist[j, 1]:
            dist[j, 2] = dist[j, 1]
            idx[j, 2] = idx[j, 1]
            if d < dist[j, 0]:
                dist[j, 1] = dist[j, 0]
                idx[j, 1] = idx[j, 0]
                dist[j, 0] = d
                idx[j, 0] = who
            else:
                dist[j, 1] = d
                idx[j, 1] = who
        else:
            dist[j, 2] = d
            idx[j, 2] = who


@njit(cache=True)
def one_batch(seed, nper, kap, cc, sM, sM2, sL, sL2, lev):
    np.random.seed(seed)
    npar = kap.shape[0]
    px = np.zeros(4)
    py = np.zeros(4)
    dist = np.empty((4, 3))
    idx = np.empty((4, 3), np.int64)
    w = np.zeros((4, 4))
    y = np.zeros(4)
    d3 = np.zeros(4)
    for it in range(nper):
        s = np.random.gamma(3.0, 1.0)
        D = np.sqrt(s / np.pi)
        th = 2 * np.pi * np.random.random()
        px[0] = 0.0
        py[0] = 0.0
        px[3] = D * np.cos(th)
        py[3] = D * np.sin(th)
        for j in (1, 2):
            r = D * np.sqrt(np.random.random())
            th = 2 * np.pi * np.random.random()
            px[j] = r * np.cos(th)
            py[j] = r * np.sin(th)
        for j in range(4):
            for k in range(3):
                dist[j, k] = 1e300
                idx[j, k] = -9
        for j in range(4):
            for i in range(4):
                if i != j:
                    ins(dist, idx, j, np.hypot(px[i] - px[j], py[i] - py[j]), i)
        npts = np.random.poisson(8.0 * s)
        for q in range(npts):
            r = D * np.sqrt(1.0 + 8.0 * np.random.random())
            th = 2 * np.pi * np.random.random()
            x = r * np.cos(th)
            yy = r * np.sin(th)
            for j in (1, 2, 3):
                ins(dist, idx, j, np.hypot(x - px[j], yy - py[j]), -1)
        for j in range(4):
            d3[j] = dist[j, 2]
        # d3[0] must equal D
        if abs(d3[0] - D) > 1e-12 * D:
            lev[2] += 1
        for ip in range(npar):
            for j in range(4):
                y[j] = kap[ip] * d3[j] + 0.5 * cc[ip]
            for i in range(4):
                for j in range(i + 1, 4):
                    v = y[i] + y[j] - np.hypot(px[i] - px[j], py[i] - py[j])
                    if v < 0:
                        v = 0.0
                    w[i, j] = v
                    w[j, i] = v
            mn = 1e300
            for i in (1, 2, 3):
                for j in (1, 2, 3):
                    if i != j:
                        v = w[0, i] - w[i, j]
                        if v < mn:
                            mn = v
            twoM = mn if mn > 0 else 0.0
            sM[ip] += 0.5 * twoM
            sM2[ip] += 0.25 * twoM * twoM
            # Lambda: triples {o, a, b} with at least two closed vertices
            lam = 1e300
            for p in (1, 2, 3):
                tau = 0.0
                for b in (1, 2, 3):
                    if b == p:
                        continue
                    ncl = 0
                    # o closed in {o,p,b}: the two nearest points of o are p and b
                    if (idx[0, 0] == p and idx[0, 1] == b) or (idx[0, 0] == b and idx[0, 1] == p):
                        ncl += 1
                    if (idx[p, 0] == 0 and idx[p, 1] == b) or (idx[p, 0] == b and idx[p, 1] == 0):
                        ncl += 1
                    if (idx[b, 0] == 0 and idx[b, 1] == p) or (idx[b, 0] == p and idx[b, 1] == 0):
                        ncl += 1
                    if ncl >= 2:
                        g = min(w[0, p], w[0, b], w[p, b])
                        if g > tau:
                            tau = g
                v = w[0, p] - tau
                if v < lam:
                    lam = v
            lam *= 0.5
            sL[ip] += lam
            sL2[ip] += lam * lam
            if lam < 0.5 * twoM - 1e-15:
                lev[3] += 1  # would contradict M <= Lambda
            # Lemma "levels" at a random level
            if ip < 2:
                eta = 0.6 * np.random.random()
                xlev = 2 * kap[ip] * D * eta
                t = -cc[ip] / (kap[ip] * D)
                ok = True
                for j in (1, 2, 3):
                    rho = np.hypot(px[j], py[j]) / D
                    beta = 1e300
                    for i in (1, 2, 3):
                        if i != j:
                            v = (np.hypot(px[i] - px[j], py[i] - py[j]) - np.hypot(px[i], py[i])) / D
                            if v < beta:
                                beta = v
                    sig = 2 * eta + rho / kap[ip] - 1 + t
                    sigbar = 1 + beta / kap[ip] - 2 * eta
                    if not (sig * D < d3[j] and d3[j] < sigbar * D):
                        ok = False
                lev[0] += 1
                if ok != (twoM > xlev):
                    # ignore ties at rounding level
                    lev[1] += 1


@njit(parallel=True, cache=True)
def run(nbatch, nper, seed0, kap, cc):
    npar = kap.shape[0]
    M = np.zeros((nbatch, npar))
    M2 = np.zeros((nbatch, npar))
    L = np.zeros((nbatch, npar))
    L2 = np.zeros((nbatch, npar))
    lev = np.zeros((nbatch, 4), np.int64)
    for b in prange(nbatch):
        one_batch(seed0 + b, nper, kap, cc, M[b], M2[b], L[b], L2[b], lev[b])
    return M, M2, L, L2, lev


if __name__ == "__main__":
    nbatch = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    nper = int(sys.argv[2]) if len(sys.argv) > 2 else 1000000
    seed0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
    kap = np.array([0.5, 0.54, 0.555])
    cc = np.array([0.0, -0.08, -0.12])
    t0 = time.time()
    M, M2, L, L2, lev = run(nbatch, nper, seed0, kap, cc)
    N = nbatch * nper
    print("samples %d (batches %d of %d), seed0 %d, seconds %.1f" % (N, nbatch, nper, seed0, time.time() - t0))
    for ip in range(kap.shape[0]):
        m = M[:, ip].sum() / N
        sd = np.sqrt(M2[:, ip].sum() / N - m * m)
        bm = M[:, ip] / nper
        l = L[:, ip].sum() / N
        sdl = np.sqrt(L2[:, ip].sum() / N - l * l)
        print("kappa %.3f c %+.2f : mean M = %.7f  se %.7f (from variance)  se %.7f (from batch means) | mean Lambda = %.7f se %.7f" % (
            kap[ip], cc[ip], m, sd / np.sqrt(N), bm.std(ddof=1) / np.sqrt(nbatch), l, sdl / np.sqrt(N)))
    s = lev.sum(0)
    print("Lemma levels: %d comparisons, %d mismatches; d3(o) != D: %d; Lambda < M: %d" % (s[0], s[1], s[2], s[3]))
