"""
Monte Carlo test of the probability formulas of exact_mp.py, directly from the definitions of the paper.

For the triangle (0,0), (r,0), r z and a Poisson process of intensity 1 in a disk around it, each sample computes
  - the closedness of v_e and v_f (their two nearest points among P u {other vertices} are the other vertices),
  - j_S = number of Poisson points within m_k of v_k,
  - d_3 of each vertex among P u {other two vertices}, the potentials y = kappa d_3 + c/2,
  - the term gamma = min of the three excesses w = (y(u) + y(v) - |u - v|)_+,
and counts the events
  O_k and gamma > x                        (T2,  Definition 8.6 and (8.11)),
  Q_k and gamma > x and d_3(v_k) >= n_k    (T3 high part),
  Q_k and gamma > x and d_3(v_k) <  n_k    (T3 low part),
with x = 2 kappa r zeta + c.  The window contains the disk of radius r*Dmax around every vertex, where Dmax exceeds
every threshold on t_e, t_f and m_k; all conditions are monotone in t_e and t_f, so a vertex without a point in that
disk behaves as if its nearest point were at infinity.  The exact_mp functions in mode ('R', r) give the same
probabilities in closed form; the script prints both with the binomial standard error.

    python3 test_mc.py [samples per configuration] [comma-separated configuration indices]
"""
import sys, time, math
import numpy as np
from mpmath import mp, mpf
import exact_mp as E

KAP = 0.54
CC = -0.08
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 4_000_000
CHUNK = 200_000
rng = np.random.default_rng(int(__import__("os").environ.get("MC_SEED", "20261125")))

CONFIGS = [  # (xi, eta, zeta, r)
    (0.30, 0.50, 0.10, 0.80),
    (0.10, 0.25, 0.08, 1.00),
    (0.45, 0.80, 0.15, 0.60),
    (0.20, 0.60, 0.05, 1.60),
    (0.40, 0.30, 0.25, 0.40),
]


def simulate(xi, eta, zeta, r, nsamp):
    V = np.array([[0.0, 0.0], [r, 0.0], [r * xi, r * eta]])
    L = np.array([[np.hypot(*(V[i] - V[j])) for j in range(3)] for i in range(3)])
    m = np.array([max(L[i][j] for j in range(3) if j != i) for i in range(3)])
    roles = []
    for k in range(3):
        o = [j for j in range(3) if j != k]
        e, f = (o[0], o[1]) if L[k][o[0]] < L[k][o[1]] else (o[1], o[0])
        roles.append((e, f))
    x = 2 * KAP * r * zeta + CC
    a_max = 2 * zeta + 1.0 / KAP + 0.2
    Dmax = r * (a_max + 0.2)
    cen = V.mean(axis=0)
    Rw = max(np.hypot(*(V[i] - cen)) for i in range(3)) + Dmax
    counts = {"O": np.zeros(3, np.int64), "Qh": np.zeros(3, np.int64), "Ql": np.zeros(3, np.int64)}
    done = 0
    while done < nsamp:
        ns = min(CHUNK, nsamp - done)
        cnt = rng.poisson(math.pi * Rw * Rw, ns)
        tot = int(cnt.sum())
        rad = Rw * np.sqrt(rng.random(tot))
        ang = 2 * math.pi * rng.random(tot)
        px = cen[0] + rad * np.cos(ang)
        py = cen[1] + rad * np.sin(ang)
        sid = np.repeat(np.arange(ns), cnt)
        # three smallest Poisson distances from each vertex, per sample (inf when missing)
        small = np.full((3, ns, 3), np.inf)
        for i in range(3):
            d = np.hypot(px - V[i, 0], py - V[i, 1])
            order = np.lexsort((d, sid))
            ds, ss = d[order], sid[order]
            start = np.searchsorted(ss, np.arange(ns))
            for q in range(3):
                idx = start + q
                ok = idx < tot
                ok[ok] &= ss[idx[ok]] == np.arange(ns)[ok]
                small[i, ok, q] = ds[idx[ok]]
        # d_3 of each vertex among P u {other two vertices}
        d3 = np.empty((3, ns))
        for i in range(3):
            others = np.array([L[i][j] for j in range(3) if j != i])
            allv = np.concatenate([small[i], np.broadcast_to(others, (ns, 2))], axis=1)
            d3[i] = np.sort(allv, axis=1)[:, 2]
        y = KAP * d3 + CC / 2
        for k in range(3):
            e, f = roles[k]
            closed_e = small[e, :, 0] > m[e]
            closed_f = small[f, :, 0] > m[f]
            # j_S: Poisson points within m_k of v_k (at most three are tracked; enough for =1 and >=2)
            jS = (small[k] < m[k]).sum(axis=1)
            w_ef = np.maximum(y[e] + y[f] - L[e][f], 0.0)
            w_fk = np.maximum(y[f] + y[k] - L[f][k], 0.0)
            w_ek = np.maximum(y[e] + y[k] - L[e][k], 0.0)
            gam = np.minimum(np.minimum(w_ef, w_fk), w_ek)
            base = closed_e & closed_f & (gam > x)
            counts["O"][k] += int((base & (jS == 1)).sum())
            counts["Qh"][k] += int((base & (jS >= 2) & (d3[k] >= L[k][e])).sum())
            counts["Ql"][k] += int((base & (jS >= 2) & (d3[k] < L[k][e])).sum())
        done += ns
    return counts


mp.dps = 30
E.RTOL = mpf(10) ** -10
print("samples per configuration:", N)
worst = 0.0
SEL = [int(t) for t in sys.argv[2].split(",")] if len(sys.argv) > 2 else list(range(len(CONFIGS)))
for (xi, eta, zeta, r) in [CONFIGS[i] for i in SEL]:
    t0 = time.time()
    cts = simulate(xi, eta, zeta, r, N)
    tri = E.Tri(xi, eta)
    size = E.Size('R', r)
    for name, fk in (("O", E.F2_k), ("Qh", E.F3hi_k), ("Ql", E.F3lo_k)):
        for k in range(3):
            p = float(fk(tri, k, zeta, size, 10)[0])
            phat = cts[name][k] / N
            se = math.sqrt(max(p * (1 - p), 1e-300) / N)
            z = (phat - p) / se if se > 0 else 0.0
            worst = max(worst, abs(z))
            print(f"z=({xi},{eta}) zeta={zeta} r={r} {name:2s} k={k+1}: formula {p:.6e}  MC {phat:.6e}  "
                  f"(count {cts[name][k]})  deviation {z:+.2f} standard errors")
    print(f"   [{time.time()-t0:.0f} s]", flush=True)
print("largest deviation in standard errors:", round(worst, 2))
