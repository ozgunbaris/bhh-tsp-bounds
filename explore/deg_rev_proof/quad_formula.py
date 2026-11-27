# Quadrature of formula (Mformula)/(pformula) of the draft, written by the referee from the statement of
# Proposition "Mformula".  Union areas come from boundary arcs (unionlib.green_area), not from Lemma "power".
#   mode "closed": c = 0, closed form in D (five variables).
#   mode "D":      any c <= 0, D sampled with pi D^2 ~ Gamma(7/2) (six variables).
# Scrambled Sobol points; the standard error comes from independent scramblings.
import sys, time, math, itertools
import numpy as np
from numba import njit, prange
from scipy.stats import qmc
from scipy.special import gammaincinv
from unionlib import green_area

# tables of the families m = (m_T), T = nonempty subset of {1,2,3} coded by bits, with sum_{T contains j} m_T <= k_j
OFF = np.zeros(28, np.int64)
ML = []
for code in range(27):
    k = (code % 3, (code // 3) % 3, code // 9)
    for m in itertools.product(range(3), repeat=7):
        ok = True
        for j in range(3):
            if sum(m[T - 1] for T in range(1, 8) if (T >> j) & 1) > k[j]:
                ok = False
        if ok:
            ML.append(m)
    OFF[code + 1] = len(ML)
ML = np.array(ML, np.int64)
FACT = np.array([1.0, 1.0, 2.0])
GAM = np.array([math.gamma(n + 3.5) for n in range(8)])


@njit(cache=True)
def inner(eta, x1, y1, x2, y2, kap, c, D, closed, OFF, ML, GAM):
    px = np.array([x1, x2, 1.0])
    py = np.array([y1, y2, 0.0])
    rho = np.empty(3)
    lam = np.zeros((3, 3))
    for j in range(3):
        rho[j] = np.hypot(px[j], py[j])
        for i in range(3):
            lam[i, j] = np.hypot(px[i] - px[j], py[i] - py[j])
    t = 0.0
    if not closed:
        t = -c / (kap * D)
    sig = np.empty(3)
    sigb = np.empty(3)
    for j in range(3):
        beta = 1e300
        for i in range(3):
            if i != j:
                v = lam[i, j] - rho[i]
                if v < beta:
                    beta = v
        sig[j] = 2 * eta + rho[j] / kap - 1 + t
        sigb[j] = 1 + beta / kap - 2 * eta
        if sigb[j] <= max(sig[j], 0.0):
            return 0.0
    cx = np.empty(4)
    cy = np.empty(4)
    rr = np.empty(4)
    u = np.empty(8)
    al = np.empty(8)
    rad = np.empty(3)
    kk = np.empty(3, np.int64)
    total = 0.0
    D2 = D * D
    for eps in range(8):
        neg = False
        for j in range(3):
            r = sigb[j] if (eps >> j) & 1 else sig[j]
            if r <= 0.0:
                rad[j] = 0.0
                kk[j] = 2
            else:
                rad[j] = r
                nj = 0
                if rho[j] <= r:
                    nj += 1
                for i in range(3):
                    if i != j and lam[i, j] <= r:
                        nj += 1
                kk[j] = 2 - nj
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
        # area of the points outside B(o,1) that lie in A_j exactly for j in T:
        # sum over R containing T of (-1)^{|R|-|T|} |intersection of A_j, j in R|, and
        # |intersection over R| = sum over nonempty Q subset R of (-1)^{|Q|+1} (u[Q] - pi)
        for T in range(1, 8):
            comp = 7 & ~T
            # alpha_T = |union of all| - |union over the complement of T| - (points in a proper nonempty subset of T only ...)
            # direct formula: alpha_T = sum over Q subset T of (-1)^{|Q|+1} [u(Q u comp) ] ... computed below
            s = 0.0
            Q = T
            while True:
                # Q runs over the nonempty subsets of T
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
        U = u[7]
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
            if closed:
                acc += prod * GAM[nm] * U ** (-nm - 3.5)
            else:
                acc += prod * D2 ** nm
        if not closed:
            acc *= np.exp(-D2 * (U - np.pi))
        bits = (eps & 1) + ((eps >> 1) & 1) + ((eps >> 2) & 1)
        if bits % 2 == 1:
            total -= acc
        else:
            total += acc
    return total


@njit(parallel=True, cache=True)
def batch(pts, Dv, kap, c, closed, OFF, ML, GAM):
    n = pts.shape[0]
    s = 0.0
    for q in prange(n):
        eta = 0.5 * pts[q, 0]
        r1 = np.sqrt(pts[q, 1])
        a1 = 2 * np.pi * pts[q, 2]
        r2 = np.sqrt(pts[q, 3])
        a2 = 2 * np.pi * pts[q, 4]
        s += inner(eta, r1 * np.cos(a1), r1 * np.sin(a1), r2 * np.cos(a2), r2 * np.sin(a2), kap, c, Dv[q], closed, OFF, ML, GAM)
    return s / n


if __name__ == "__main__":
    kap = float(sys.argv[1])
    c = float(sys.argv[2])
    mode = sys.argv[3]
    logn = int(sys.argv[4]) if len(sys.argv) > 4 else 17
    nrep = int(sys.argv[5]) if len(sys.argv) > 5 else 8
    closed = mode == "closed"
    assert not (closed and c != 0.0)
    t0 = time.time()
    vals = []
    for rep in range(nrep):
        sob = qmc.Sobol(5 if closed else 6, scramble=True, seed=4242 + rep)
        pts = sob.random_base2(logn)
        if closed:
            Dv = np.ones(pts.shape[0])
            pref = np.pi * kap / 2 * 0.5 * np.pi ** 2
        else:
            Dv = np.sqrt(gammaincinv(3.5, np.clip(pts[:, 5], 1e-16, 1 - 1e-16)) / np.pi)
            pref = np.pi * kap / 2 * 0.5 * np.pi ** 2 * math.gamma(3.5) * np.pi ** (-3.5)
        vals.append(pref * batch(pts, Dv, kap, c, closed, OFF, ML, GAM))
        print("  replicate %d: %.7f  [%.0fs]" % (rep, vals[-1], time.time() - t0), flush=True)
    vals = np.array(vals)
    print("kappa %g c %g mode %s: %d x 2^%d points, mean M = %.7f, standard error %.7f, seconds %.1f" % (
        kap, c, mode, nrep, logn, vals.mean(), vals.std(ddof=1) / np.sqrt(nrep), time.time() - t0))
