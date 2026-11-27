"""
chain.py -- float solver for the finite chain of the class-measurable early-decision rule.

State = (frontier state f, gap classes a_1..a_{w-1} between consecutive window points,
         height classes b_0..b_{w-1} of the window points; slot 0 = oldest).
Step  = new gap class a and new height class b (probability p_a * pi_b), then a choice T of
        at most two window points that are joined to the new point.
Cost of an edge between the new point and slot q (w - q gaps apart): a table
        C_j[gap classes of the j gaps, height class of slot q, height class of new point].
Cost modes
    'jensen'  : sqrt((sum of class means)^2 + sum of class variances + (difference of class
                midpoints)^2 + sum of the two height class variances)        (CAL cases)
    'subK'    : every class is cut into K subclasses (gaps: equal conditional probability,
                heights: equal width); the table entry is the mean over the subclasses of
                the Jensen bound of the subclass.  Upper bound on the exact conditional mean.
    'lowK'    : the same subclasses with sqrt((mean gap sum)^2 + (difference of mean
                heights)^2), a lower bound on the exact conditional mean (norm is convex).
    'quad'    : Gauss quadrature of the exact conditional mean (float, not rigorous).

Solver: relative value iteration; the chain value lies in [min(TV - V), max(TV - V)].
"""
import sys
import time
import numpy as np
import numba as nb
import fsm


# --------------------------------------------------------------------------------------
# classes
# --------------------------------------------------------------------------------------
def gap_classes_equal_prob(Ng, h):
    q = np.empty(Ng + 1)
    for a in range(Ng):
        q[a] = -np.log(1.0 - a / Ng) / h
    q[Ng] = np.inf
    return q


def trunc_exp_moments(l, u, h):
    """Probability, mean and variance of an exponential(rate h) variable given l <= G < u."""
    el = np.exp(-h * l)
    eu = 0.0 if np.isinf(u) else np.exp(-h * u)
    p = el - eu
    t1 = (l + 1.0 / h) * el - (0.0 if np.isinf(u) else (u + 1.0 / h) * eu)
    t2 = (l * l + 2 * l / h + 2 / h ** 2) * el - (0.0 if np.isinf(u) else (u * u + 2 * u / h + 2 / h ** 2) * eu)
    m = t1 / p
    v = t2 / p - m * m
    return p, m, v


def split_gap_class(l, u, h, K):
    """Cut [l,u) into K subclasses of equal conditional probability.  Returns boundaries."""
    el = np.exp(-h * l)
    eu = 0.0 if np.isinf(u) else np.exp(-h * u)
    b = np.empty(K + 1)
    for k in range(K + 1):
        b[k] = -np.log(el - (el - eu) * k / K) / h if k < K else u
    b[0] = l
    return b


class Grid:
    def __init__(self, h, qgap, ty):
        self.h = h
        self.q = np.asarray(qgap, dtype=float)
        self.t = np.asarray(ty, dtype=float)
        self.Ng = len(self.q) - 1
        self.Ny = len(self.t) - 1
        pm = [trunc_exp_moments(self.q[a], self.q[a + 1], h) for a in range(self.Ng)]
        self.p = np.array([x[0] for x in pm])
        self.gm = np.array([x[1] for x in pm])
        self.gv = np.array([x[2] for x in pm])
        self.pi = np.diff(self.t) / h
        self.ym = 0.5 * (self.t[1:] + self.t[:-1])
        self.yv = np.diff(self.t) ** 2 / 12.0


def std_grid(h, Ng, Ny):
    return Grid(h, gap_classes_equal_prob(Ng, h), np.linspace(0.0, h, Ny + 1))


# --------------------------------------------------------------------------------------
# cost tables
# --------------------------------------------------------------------------------------
def _sub_stats(grid, K):
    """Sub-class probabilities (conditional), means, variances for gaps and heights."""
    Ng, Ny, h = grid.Ng, grid.Ny, grid.h
    gp = np.empty((Ng, K)); gm = np.empty((Ng, K)); gv = np.empty((Ng, K))
    for a in range(Ng):
        b = split_gap_class(grid.q[a], grid.q[a + 1], h, K)
        for k in range(K):
            p, m, v = trunc_exp_moments(b[k], b[k + 1], h)
            gp[a, k] = p / grid.p[a]; gm[a, k] = m; gv[a, k] = v
    yp = np.full((Ny, K), 1.0 / K); ym = np.empty((Ny, K)); yv = np.empty((Ny, K))
    for b_ in range(Ny):
        e = np.linspace(grid.t[b_], grid.t[b_ + 1], K + 1)
        ym[b_] = 0.5 * (e[1:] + e[:-1]); yv[b_] = (e[1] - e[0]) ** 2 / 12.0
    return gp, gm, gv, yp, ym, yv


@nb.njit(cache=True)
def _table_sub(j, Ng, Ny, K, gp, gm, gv, yp, ym, yv, lower):
    """C_j by subclasses.  Index: (gap tuple in base Ng, oldest gap first) * Ny*Ny + b1*Ny + b2."""
    nt = Ng ** j
    out = np.zeros(nt * Ny * Ny)
    ks = K ** j
    for gt in range(nt):
        # distribution of (sum of means, sum of variances) over the K^j sub-tuples
        sm = np.empty(ks); sv = np.empty(ks); sp = np.empty(ks)
        for c in range(ks):
            m = 0.0; v = 0.0; p = 1.0
            g = gt; cc = c
            for _ in range(j):
                a = g % Ng; g //= Ng
                k = cc % K; cc //= K
                m += gm[a, k]; v += gv[a, k]; p *= gp[a, k]
            sm[c] = m; sv[c] = v; sp[c] = p
        for b1 in range(Ny):
            for b2 in range(Ny):
                acc = 0.0
                for k1 in range(K):
                    for k2 in range(K):
                        dy = ym[b1, k1] - ym[b2, k2]
                        if lower:
                            base = dy * dy
                        else:
                            base = dy * dy + yv[b1, k1] + yv[b2, k2]
                        w12 = yp[b1, k1] * yp[b2, k2]
                        for c in range(ks):
                            if lower:
                                acc += w12 * sp[c] * np.sqrt(sm[c] * sm[c] + base)
                            else:
                                acc += w12 * sp[c] * np.sqrt(sm[c] * sm[c] + sv[c] + base)
                out[gt * Ny * Ny + b1 * Ny + b2] = acc
    return out


def _gap_nodes(grid, n):
    """Quadrature nodes and conditional weights for every gap class."""
    from numpy.polynomial.legendre import leggauss
    from numpy.polynomial.laguerre import laggauss
    h = grid.h
    xs = np.empty((grid.Ng, n)); ws = np.empty((grid.Ng, n))
    xl, wl = leggauss(n)
    xg, wg = laggauss(n)
    for a in range(grid.Ng):
        l, u = grid.q[a], grid.q[a + 1]
        if np.isinf(u):
            xs[a] = l + xg / h
            ws[a] = wg / wg.sum()
        else:
            x = 0.5 * (u - l) * xl + 0.5 * (u + l)
            w = 0.5 * (u - l) * wl * h * np.exp(-h * x)
            xs[a] = x
            ws[a] = w / w.sum()
    return xs, ws


@nb.njit(cache=True)
def _table_quad(j, Ng, Ny, n, xs, ws, ny, ys, wy):
    nt = Ng ** j
    out = np.zeros(nt * Ny * Ny)
    ks = n ** j
    # squared height differences and weights for each pair of classes
    for gt in range(nt):
        sm = np.empty(ks); sp = np.empty(ks)
        for c in range(ks):
            m = 0.0; p = 1.0
            g = gt; cc = c
            for _ in range(j):
                a = g % Ng; g //= Ng
                k = cc % n; cc //= n
                m += xs[a, k]; p *= ws[a, k]
            sm[c] = m * m; sp[c] = p
        for b1 in range(Ny):
            for b2 in range(Ny):
                acc = 0.0
                for k1 in range(ny):
                    for k2 in range(ny):
                        dy = ys[b1, k1] - ys[b2, k2]
                        d2 = dy * dy
                        w12 = wy[k1] * wy[k2]
                        s = 0.0
                        for c in range(ks):
                            s += sp[c] * np.sqrt(sm[c] + d2)
                        acc += w12 * s
                out[gt * Ny * Ny + b1 * Ny + b2] = acc
    return out


@nb.njit(cache=True)
def _table_quad_sym(j, Ng, Ny, n, xs, ws, width, tn, tw):
    """Exact conditional mean for a gap tuple and a difference db of height class indices."""
    nt = Ng ** j
    out = np.zeros(nt * Ny)
    ks = n ** j
    ntn = tn.shape[0]
    for gt in range(nt):
        sm = np.empty(ks); sp = np.empty(ks)
        for c in range(ks):
            m = 0.0; p = 1.0
            g = gt; cc = c
            for _ in range(j):
                a = g % Ng; g //= Ng
                k = cc % n; cc //= n
                m += xs[a, k]; p *= ws[a, k]
            sm[c] = m * m; sp[c] = p
        for db in range(Ny):
            acc = 0.0
            for k in range(ntn):
                dy = width * (db + tn[k])
                d2 = dy * dy
                s = 0.0
                for c in range(ks):
                    s += sp[c] * np.sqrt(sm[c] + d2)
                acc += tw[k] * s
            out[gt * Ny + db] = acc
    return out


def _table_okeefe(grid, j):
    """Table in the style described for the Lean repository (source notes of another agent):
    the gap of the largest class index is cut into 16 quantile subclasses, each of the two
    height classes into 4 subclasses, and the entry is the mean of the 256 Jensen bounds."""
    Ng, Ny, h = grid.Ng, grid.Ny, grid.h
    K = 16
    sub = []
    for a in range(Ng):
        b = split_gap_class(grid.q[a], grid.q[a + 1], h, K)
        mm = []
        for k in range(K):
            p, m, v = trunc_exp_moments(b[k], b[k + 1], h)
            mm.append((m, v))
        sub.append(mm)
    width = grid.t[1] - grid.t[0]
    sw = width / 4.0
    out = np.zeros((Ng ** j, Ny, Ny))
    for gt in range(Ng ** j):
        digs = []
        g = gt
        for _ in range(j):
            digs.append(g % Ng); g //= Ng
        big = int(np.argmax(digs))
        m0 = sum(grid.gm[a] for i, a in enumerate(digs) if i != big)
        v0 = sum(grid.gv[a] for i, a in enumerate(digs) if i != big)
        for db in range(Ny):
            acc = 0.0
            for k in range(K):
                m, v = sub[digs[big]][k]
                for k1 in range(4):
                    for k2 in range(4):
                        dy = db * width + (k1 - k2) * sw
                        acc += np.sqrt((m0 + m) ** 2 + v0 + v + dy * dy + 2 * sw * sw / 12.0)
            acc /= 256.0
            for b1 in range(Ny):
                for b2 in range(Ny):
                    if abs(b1 - b2) == db:
                        out[gt, b1, b2] = acc
    return out.ravel()


def cost_tables(grid, w, mode):
    """Returns (concatenated table, offsets) for j = 1..w gaps."""
    Ng, Ny = grid.Ng, grid.Ny
    tabs = []
    for j in range(1, w + 1):
        if mode == 'jensen':
            K = 1
            gp, gm, gv, yp, ym, yv = _sub_stats(grid, 1)
            tabs.append(_table_sub(j, Ng, Ny, 1, gp, gm, gv, yp, ym, yv, False))
        elif mode.startswith('sub'):
            K = int(mode[3:])
            gp, gm, gv, yp, ym, yv = _sub_stats(grid, K)
            tabs.append(_table_sub(j, Ng, Ny, K, gp, gm, gv, yp, ym, yv, False))
        elif mode.startswith('low'):
            K = int(mode[3:])
            gp, gm, gv, yp, ym, yv = _sub_stats(grid, K)
            tabs.append(_table_sub(j, Ng, Ny, K, gp, gm, gv, yp, ym, yv, True))
        elif mode == 'quad':
            # exact conditional mean by Gauss quadrature; heights of equal width only:
            # Y - Y' = width * (db + T), T triangular on (-1, 1)
            from numpy.polynomial.legendre import leggauss
            n = {1: 32, 2: 14, 3: 8, 4: 6, 5: 4, 6: 3}[j]
            nt = {1: 24, 2: 16, 3: 12, 4: 10, 5: 8, 6: 8}[j]
            xs, ws = _gap_nodes(grid, n)
            xl, wl = leggauss(nt)
            tpos = 0.5 * (xl + 1.0)                     # nodes on (0, 1)
            tn = np.concatenate([-tpos[::-1], tpos])
            tw = np.concatenate([(0.5 * wl * (1.0 - tpos))[::-1], 0.5 * wl * (1.0 - tpos)])
            tw = tw / tw.sum()
            width = grid.t[1] - grid.t[0]
            assert np.allclose(np.diff(grid.t), width), "mode quad needs height classes of equal width"
            sym = _table_quad_sym(j, Ng, Ny, n, xs, ws, width, tn, tw)
            full = np.empty(Ng ** j * Ny * Ny)
            bb = np.abs(np.arange(Ny)[:, None] - np.arange(Ny)[None, :]).ravel()
            full = sym.reshape(Ng ** j, Ny)[:, bb].ravel()
            tabs.append(full)
        elif mode == 'okeefe':
            tabs.append(_table_okeefe(grid, j))
        else:
            raise ValueError(mode)
    off = np.zeros(w + 2, dtype=np.int64)
    for j in range(1, w + 1):
        off[j + 1] = off[j] + len(tabs[j - 1])
    return np.concatenate(tabs), off


# --------------------------------------------------------------------------------------
# Bellman operator
# --------------------------------------------------------------------------------------
@nb.njit(parallel=True, cache=True)
def bellman(V, TV, w, Ng, Ny, pab, rowptr, q1, q2, dst, slot_open, Ccat, off):
    nf = rowptr.shape[0] - 1
    NG = Ng ** (w - 1)
    NY = Ny ** w
    NYt = Ny ** (w - 1)
    NGt = Ng ** (w - 2) if w >= 2 else 1
    Ny2 = Ny * Ny
    nab = Ng * Ny
    for f in nb.prange(nf):
        d = np.zeros(w)
        gpow = np.empty(w, dtype=np.int64)     # Ng^(number of state gaps between slot q and newest)
        for q in range(w):
            gpow[q] = Ng ** (w - 1 - q)
        bq = np.empty(w, dtype=np.int64)
        for gi in range(NG):
            gnext = (gi % NGt) * Ng
            for yi in range(NY):
                yy = yi
                for q in range(w - 1, -1, -1):
                    bq[q] = yy % Ny
                    yy //= Ny
                ynext = (yi % NYt) * Ny
                acc = 0.0
                for a in range(Ng):
                    for b in range(Ny):
                        for q in range(w):
                            if slot_open[f, q]:
                                j = w - q
                                gt = (gi % gpow[q]) * Ng + a
                                d[q] = Ccat[off[j] + gt * Ny2 + bq[q] * Ny + b]
                        best = 1e300
                        nxt = (gnext + a) * NY + ynext + b
                        for t in range(rowptr[f], rowptr[f + 1]):
                            c = V[dst[t] * NG * NY + nxt]
                            if q1[t] >= 0:
                                c += d[q1[t]]
                            if q2[t] >= 0:
                                c += d[q2[t]]
                            if c < best:
                                best = c
                        acc += pab[a * Ny + b] * best
                TV[(f * NG + gi) * NY + yi] = acc


def solve(grid, w, mode='jensen', kmax=None, tol=1e-9, maxit=5000, verbose=True, V0=None,
          log=None):
    mach = fsm.build(w, 1, kmax=kmax)
    nf = mach['states'].shape[0]
    Ng, Ny = grid.Ng, grid.Ny
    NG = Ng ** (w - 1)
    NY = Ny ** w
    Ccat, off = cost_tables(grid, w, mode)
    pab = np.outer(grid.p, grid.pi).ravel()
    slot_open = (mach['states'] != fsm.C_)
    n = nf * NG * NY
    V = np.zeros(n) if V0 is None else V0.copy()
    TV = np.empty(n)
    t0 = time.time()
    lo = hi = np.nan
    for it in range(1, maxit + 1):
        bellman(V, TV, w, Ng, Ny, pab, mach['rowptr'], mach['q1'], mach['q2'], mach['dst'],
                slot_open, Ccat, off)
        diff = TV - V
        lo = diff.min()
        hi = diff.max()
        V = TV - TV[0]
        TV = np.empty(n)
        if verbose and (it <= 3 or it % 25 == 0 or hi - lo < tol):
            msg = (f"   it {it:4d}: chain value in [{lo:.10f}, {hi:.10f}] width {hi-lo:.2e} "
                   f"[{time.time()-t0:.1f}s]")
            print(msg)
            if log:
                log.write(msg + "\n"); log.flush()
            sys.stdout.flush()
        if hi - lo < tol:
            break
    return dict(lo=lo, hi=hi, V=V, mach=mach, it=it, nstates=n)


if __name__ == '__main__':
    # quick self-test: w = 1 chain equals the mean of the cost table
    h = np.sqrt(3.0)
    g = std_grid(h, 8, 8)
    for mode in ('jensen', 'sub2', 'sub4', 'low4', 'quad'):
        C, off = cost_tables(g, 1, mode)
        pab = np.outer(g.p, np.outer(g.pi, g.pi).ravel()).ravel()
        print(f"w=1, h=sqrt(3), 8x8, mode {mode}: mean edge cost {np.dot(pab, C):.9f}")
    print("exact value of E sqrt(G^2 + (Y-Y')^2) at h = sqrt(3) is 0.92116027 (two-dimensional integral)")
