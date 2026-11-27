"""
fwd.py -- forward ("expected minimum") certificates on classes, one step and m steps.

Notation: F_n(u) = minimum, over all partial structures on the first n points that end in
frontier state u, of the sum of the class costs of their edges.  The class cost of an edge is
(an upper bound on) its mean length given the classes, so E[min_u F_n(u)] / n bounds beta
for the path that takes the minimising structure for every class sequence.

One-step operator (the operator of the Lean repository, re-implemented from its definition):
    (T V)(u', z') = sum over the label `old` of the point that left the window, of
                    p(old) * min over transitions p -> u' of [ V(p, prev(old, z')) + cost ]
If T V <= V + g everywhere, then E[F_n(u') | window classes z'] <= V(u', z') + n g + const.
The step uses E[min] <= min[E] once per point.

m-step operator:
    (T_m V)(u', z') = sum over the m forgotten labels of
                      p(labels) * min over m-step walks ending in u' of [ V(start) + costs ]
If T_m V <= V + m g everywhere, the same conclusion holds with the same g.  The minimum over
m-step walks stands inside the mean, so T_m V <= T^m V, and the best g of T_m is at most the
best g of T.  Cost of one evaluation: (number of windows) * (labels)^m * transitions.
"""
import sys
import time
import numpy as np
import numba as nb
import fsm
import chain


def pred_lists(mach):
    """Transitions grouped by destination."""
    nf = mach['states'].shape[0]
    rowptr = mach['rowptr']
    ntr = len(mach['dst'])
    src = np.empty(ntr, dtype=np.int32)
    for s in range(nf):
        src[rowptr[s]:rowptr[s + 1]] = s
    order = np.argsort(mach['dst'], kind='stable')
    pptr = np.zeros(nf + 1, dtype=np.int64)
    np.add.at(pptr, mach['dst'] + 1, 1)
    pptr = np.cumsum(pptr)
    return pptr, src[order].astype(np.int32), mach['q1'][order], mach['q2'][order]


@nb.njit(parallel=True, cache=True)
def fwd_multi(V, TV, m, w, Ng, Ny, pg, py, pptr, psrc, pq1, pq2, Ccat, off, nthread_blocks):
    """TV[u', z_m] = sum over forgotten labels of p * min over m-step walks (V(start) + cost).
    Enumeration: start window z_0 (outer, parallel over its leading gap/height digits) and
    m new labels (odometer with shared prefixes)."""
    nf = pptr.shape[0] - 1
    NG = Ng ** (w - 1)
    NY = Ny ** w
    NGt = Ng ** (w - 2)
    NYt = Ny ** (w - 1)
    Ny2 = Ny * Ny
    nlab = Ng * Ny
    nz = NG * NY
    # results are accumulated per thread block to avoid races
    acc = np.zeros((nthread_blocks, nf * nz))
    for blk in nb.prange(nthread_blocks):
        val = np.zeros((m + 1, nf))
        gcur = np.zeros(m + 1, dtype=np.int64)
        ycur = np.zeros(m + 1, dtype=np.int64)
        wgt = np.zeros(m + 1)
        lab = np.zeros(m + 1, dtype=np.int64)
        d = np.zeros(w)
        bq = np.zeros(w, dtype=np.int64)
        for z0 in range(blk, nz, nthread_blocks):
            g0 = z0 // NY
            y0 = z0 % NY
            for u in range(nf):
                val[0, u] = V[u * nz + z0]
            gcur[0] = g0
            ycur[0] = y0
            wgt[0] = 1.0
            # labels of the points of z_0: forgotten ones contribute their probability
            depth = 1
            lab[1] = 0
            while depth >= 1:
                if lab[depth] >= nlab:
                    depth -= 1
                    if depth >= 1:
                        lab[depth] += 1
                    continue
                a = lab[depth] // Ny
                b = lab[depth] % Ny
                gi = gcur[depth - 1]
                yi = ycur[depth - 1]
                # heights of the current window
                yy = yi
                for q in range(w - 1, -1, -1):
                    bq[q] = yy % Ny
                    yy //= Ny
                for q in range(w):
                    j = w - q
                    gt = (gi % (Ng ** (w - 1 - q))) * Ng + a
                    d[q] = Ccat[off[j] + gt * Ny2 + bq[q] * Ny + b]
                for u in range(nf):
                    best = 1e300
                    for t in range(pptr[u], pptr[u + 1]):
                        c = val[depth - 1, psrc[t]]
                        if pq1[t] >= 0:
                            c += d[pq1[t]]
                        if pq2[t] >= 0:
                            c += d[pq2[t]]
                        if c < best:
                            best = c
                    val[depth, u] = best
                # the point that leaves: oldest point of the current window; its label is
                # (gap after it, its height).  For w >= 2 the gap after it is the first gap
                # digit of gi; for the weight we need p(gap) * p(height).
                if w >= 2:
                    a_old = gi // NGt
                else:
                    a_old = a
                b_old = yi // NYt
                wgt[depth] = wgt[depth - 1] * pg[a_old] * py[b_old]
                gcur[depth] = (gi % NGt) * Ng + a if w >= 2 else 0
                ycur[depth] = (yi % NYt) * Ny + b
                if depth == m:
                    zend = gcur[depth] * NY + ycur[depth]
                    wd = wgt[depth]
                    for u in range(nf):
                        acc[blk, u * nz + zend] += wd * val[depth, u]
                    lab[depth] += 1
                else:
                    depth += 1
                    lab[depth] = 0
    for i in nb.prange(nf * nz):
        s = 0.0
        for blk in range(nthread_blocks):
            s += acc[blk, i]
        TV[i] = s


def solve_fwd(grid, w, mode='jensen', kmax=None, m=1, tol=1e-9, maxit=3000, V0=None,
              verbose=True, Ccat_off=None, every=25, blocks=2):
    mach = fsm.build(w, 1, kmax=kmax)
    nf = mach['states'].shape[0]
    Ng, Ny = grid.Ng, grid.Ny
    nz = Ng ** (w - 1) * Ny ** w
    if Ccat_off is None:
        Ccat, off = chain.cost_tables(grid, w, mode)
    else:
        Ccat, off = Ccat_off
    pptr, psrc, pq1, pq2 = pred_lists(mach)
    V = np.zeros(nf * nz) if V0 is None else V0.copy()
    TV = np.empty(nf * nz)
    t0 = time.time()
    lo = hi = np.nan
    it = 0
    for it in range(1, maxit + 1):
        fwd_multi(V, TV, m, w, Ng, Ny, grid.p, grid.pi, pptr, psrc, pq1, pq2, Ccat, off, blocks)
        diff = (TV - V) / m
        lo = diff.min()
        hi = diff.max()
        V = TV - TV.min()
        TV = np.empty(nf * nz)
        if verbose and (it <= 2 or it % every == 0 or hi - lo < tol):
            print(f"   m={m} it {it:4d}: value in [{lo:.10f}, {hi:.10f}] width {hi-lo:.2e} "
                  f"[{time.time()-t0:.1f}s]")
            sys.stdout.flush()
        if hi - lo < tol:
            break
    return dict(lo=lo, hi=hi, V=V, mach=mach, it=it, nstates=nf * nz)


if __name__ == '__main__':
    # check against the calibration values of the late-decision rule reported by another
    # agent (ub_lab_spur/cal.log): late-w2 0.910500042308, late-w3 0.891003737535
    h = np.sqrt(3.0)
    g = chain.std_grid(h, 8, 8)
    for w in (2, 3):
        r = solve_fwd(g, w, 'jensen', m=1, tol=1e-10, every=10)
        print(f"forward one-step operator, w={w}, h=sqrt(3), 8x8, Jensen: [{r['lo']:.12f}, {r['hi']:.12f}] "
              f"({r['it']} sweeps, {r['nstates']} states)")
