"""
my_chain.py

Own double-precision implementation of the chain with spurs for the late-decision family (window w, designated
index d, extension number E), written from Section 10 of the paper (classes, sub-classes, kappa-bar, transition
map) and from draft_spur.tex (directions, pieces, bound cost, R_J, S_J, certificate (1.1)).  No code of
upper/spur or upper/engine is used, except that the engine's saved table V is read for the comparison.

The frontier transitions come from explicit graphs (check_automaton_w5.py), not from ub_automaton.py.

Functions
  classes(h, Ng, Ny, m, T)        class and sub-class data
  kappa_tables(...)               kappa-bar for every span 1..w
  spur_tables(...)                R_J and S_J for every row
  Chain(...)                      the operator T and r(s) for a table V in my layout
  engine_to_mine(V, ...)          reorders the engine table (NC, F) into my layout
"""
import itertools
import math
import os
import sys
from collections import defaultdict, deque

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


# ----------------------------------------------------------------------------- classes (paper, Section 10.2)
def trunc_moments(h, q, qq):
    """mean and variance of an exponential(rate h) variable given q <= G < qq (qq may be inf)"""
    if math.isinf(qq):
        return q + 1.0 / h, 1.0 / h ** 2
    d = qq - q
    sq, sqq = math.exp(-h * q), math.exp(-h * qq)
    rho = sqq / (sq - sqq)
    mu = q + 1.0 / h - d * rho
    var = 1.0 / h ** 2 - d * d * sq * sqq / (sq - sqq) ** 2
    return mu, var


def classes(h, Ng, Ny, m, T):
    q = [-math.log1p(-a / Ng) / h for a in range(Ng)] + [math.inf]
    t = [b * h / Ny for b in range(Ny + 1)]
    cm, cv = [], []
    for a in range(Ng):
        mu, var = trunc_moments(h, q[a], q[a + 1])
        cm.append(mu)
        cv.append(var)
    sub = []          # list over a of lists (omega, mu, var)
    for a in range(Ng):
        sa = math.exp(-h * q[a])
        sb = 0.0 if a == Ng - 1 else math.exp(-h * q[a + 1])
        if a == Ng - 1 and T > 0:
            surv = [sa * (1 - j / T) ** 3 for j in range(T)] + [0.0]
            om = [(1 - j / T) ** 3 - (1 - (j + 1) / T) ** 3 for j in range(T)]
        else:
            surv = [sa - (sa - sb) * i / m for i in range(m)] + [sb]
            om = [1.0 / m] * m
        bnd = [q[a]] + [-math.log(s) / h for s in surv[1:-1]] + [q[a + 1]]
        lst = []
        for i in range(len(om)):
            mu, var = trunc_moments(h, bnd[i], bnd[i + 1])
            lst.append((om[i], mu, var))
        sub.append(lst)
    ymid = [[t[b] + (2 * u + 1) * (t[b + 1] - t[b]) / (2 * m) for u in range(m)] for b in range(Ny)]
    ytau2 = [(t[b + 1] - t[b]) ** 2 / (12 * m * m) for b in range(Ny)]
    return dict(h=h, Ng=Ng, Ny=Ny, m=m, T=T, q=q, t=t, cm=cm, cv=cv, sub=sub, ymid=ymid, ytau2=ytau2,
                pa=np.full(Ng, 1.0 / Ng), pb=np.full(Ny, 1.0 / Ny))


def kappa_tables(C, w):
    """kap[k] has shape (Ng,)*k + (Ny, Ny): kappa-bar(a_1..a_k; b, b')"""
    Ng, Ny, m = C['Ng'], C['Ny'], C['m']
    # height part: for (b, b') the m*m values (c_bu - c_b'v)^2 + tau_b^2 + tau_b'^2, weight 1/m^2
    Hv = np.zeros((Ny, Ny, m * m))
    for b in range(Ny):
        for bb in range(Ny):
            vals = []
            for u in range(m):
                for v in range(m):
                    vals.append((C['ymid'][b][u] - C['ymid'][bb][v]) ** 2 + C['ytau2'][b] + C['ytau2'][bb])
            Hv[b, bb] = vals
    kap = {}
    for k in range(1, w + 1):
        out = np.zeros((Ng,) * k + (Ny, Ny))
        for gaps in itertools.product(range(Ng), repeat=k):
            # all sub-class combinations: weights, sum of means, sum of variances
            Wt = np.array([1.0])
            Ms = np.array([0.0])
            Vs = np.array([0.0])
            for a in gaps:
                om = np.array([x[0] for x in C['sub'][a]])
                mu = np.array([x[1] for x in C['sub'][a]])
                va = np.array([x[2] for x in C['sub'][a]])
                Wt = (Wt[:, None] * om[None, :]).ravel()
                Ms = (Ms[:, None] + mu[None, :]).ravel()
                Vs = (Vs[:, None] + va[None, :]).ravel()
            X = Ms * Ms + Vs
            for b in range(Ny):
                for bb in range(Ny):
                    out[gaps + (b, bb)] = np.sum(Wt[:, None] * np.sqrt(X[:, None] + Hv[b, bb][None, :])) / (m * m)
        kap[k] = out
    return kap


# ----------------------------------------------------------------------------- spur tables (draft, Section 3)
def area_rect_disc(x1, x2, y1, y2, r2):
    """area of {(u, v) in [x1, x2] x [y1, y2]: u^2 + v^2 <= r2}, 0 <= x1 <= x2, 0 <= y1 <= y2; integration over v"""
    if r2 <= x1 * x1 + y1 * y1 or x2 <= x1 or y2 <= y1:
        return 0.0
    r = math.sqrt(r2)

    def G(v, s):
        """primitive of sqrt(r2 - v^2) at v, with s = sqrt(r2 - v^2) given (avoids cancellation at v = r)"""
        return 0.5 * (v * s + r2 * math.atan2(v, s))

    # va: where sqrt(r2 - v^2) = x2 ; vb: where it equals x1 ; both clamped to [y1, y2]
    def point(xc):
        t = r2 - xc * xc
        v = math.sqrt(t) if t > 0 else 0.0
        if v <= y1:
            return y1, math.sqrt(max(r2 - y1 * y1, 0.0))
        if v >= y2:
            return y2, math.sqrt(max(r2 - y2 * y2, 0.0))
        return v, xc                     # not clamped: sqrt(r2 - v^2) = xc exactly
    va, sa = point(x2)
    vb, sb = point(x1)
    # on [y1, va]: full width x2 - x1; on [va, vb]: sqrt(r2 - v^2) - x1; above vb: 0
    return (x2 - x1) * (va - y1) + (G(vb, sb) - G(va, sa)) - x1 * (vb - va)


def spur_dir(b, Ny, ke):
    if b < ke:
        return -1
    if b >= Ny - ke:
        return 1
    return 0


def spur_tables(C, ke, c0, step, K, E):
    """R[e][(a_1..a_{e+1}, b)] = array over J = 0..K of R_J, S likewise"""
    Ng, Ny, h = C['Ng'], C['Ny'], C['h']
    th = np.array([c0 + j * step for j in range(K + 1)])     # th[0] unused
    R, S = {}, {}
    for e in range(E + 1):
        for gaps in itertools.product(range(Ng), repeat=e + 1):
            for b in range(Ny):
                dr = spur_dir(b, Ny, ke)
                if dr == 0:
                    continue
                cb = 0.5 * (C['t'][b] + C['t'][b + 1])
                o = cb if dr < 0 else h - cb
                tau2 = (C['t'][b + 1] - C['t'][b]) ** 2 / 12
                RJ = np.zeros(K + 1)
                for J in range(1, K + 1):
                    tot = 0.0
                    mp = 0.0
                    vp = 0.0
                    for p in range(e + 1):
                        a = gaps[p]
                        r2 = th[J] ** 2 / 4 - vp - tau2
                        tot += area_rect_disc(mp, mp + C['q'][a], o, o + h, r2)
                        mp += C['cm'][a]
                        vp += C['cv'][a]
                    RJ[J] = 1.0 - math.exp(-tot)
                SJ = np.zeros(K + 1)
                for J in range(1, K + 1):
                    SJ[J] = SJ[J - 1] + (RJ[J] - RJ[J - 1]) * th[J]
                R[(e,) + gaps + (b,)] = RJ
                S[(e,) + gaps + (b,)] = SJ
    return th, R, S


# ----------------------------------------------------------------------------- own frontier automaton
def my_automaton(w, d, rep=20):
    import check_automaton_w5 as ca
    start = ca.Conf(w, {r: set() for r in range(1, w + 1)}, set())
    lab0 = ca.labels(start, w)
    trans = {}
    nrep = defaultdict(int)
    nrep[lab0] = 1
    qd = deque([start])
    while qd:
        c = qd.popleft()
        lab = ca.labels(c, w)
        tr = set()
        for flag, es, c2 in ca.expand(c, w, d):
            l2 = ca.labels(c2, w)
            tr.add((flag, es, l2))
            if nrep[l2] < rep:
                nrep[l2] += 1
                qd.append(c2)
        if lab in trans:
            assert trans[lab] == frozenset(tr)
        trans[lab] = frozenset(tr)
    reach = {lab0}
    st = [lab0]
    while st:
        s = st.pop()
        for (_, _, t) in trans[s]:
            if t not in reach:
                reach.add(t)
                st.append(t)
    live = set(reach)
    ch = True
    while ch:
        ch = False
        for s in list(live):
            if not any(fl == 0 and t in live for (fl, _, t) in trans[s]):
                live.discard(s)
                ch = True
    states = sorted(live)
    idx = {s: i for i, s in enumerate(states)}
    ch0 = [[(es, idx[t]) for (fl, es, t) in sorted(trans[s]) if fl == 0 and t in live] for s in states]
    ch1 = [[(es, idx[t]) for (fl, es, t) in sorted(trans[s]) if fl == 1 and t in live] for s in states]
    return states, idx[lab0], ch0, ch1


# ----------------------------------------------------------------------------- chain
class Chain:
    """layout of a table: V[f, g1..g_{w-1}, y1..y_w]"""

    def __init__(self, C, w, d, E, ke, c0, step, K, spur=True):
        self.C, self.w, self.d, self.E = C, w, d, E
        Ng, Ny = C['Ng'], C['Ny']
        self.Ng, self.Ny = Ng, Ny
        self.states, self.start, self.ch0, self.ch1 = my_automaton(w, d)
        if not spur:
            self.ch1 = [[] for _ in self.states]
        self.F = len(self.states)
        self.kap = kappa_tables(C, w)
        self.th, self.R, self.S = spur_tables(C, ke, c0, step, K, E)
        self.K = K
        self.ke = ke
        # axes of the extended arrays: (a, b, g1..g_{w-1}, y1..y_w)
        self.cshape = (Ng,) * (w - 1) + (Ny,) * w
        self.eshape = (Ng, Ny) + self.cshape
        nd = len(self.eshape)
        # gamma_k and eta_k as index grids
        grids = np.indices(self.eshape, sparse=True)
        gam = [grids[0]] + [grids[2 + i] for i in range(w - 1)]                  # gamma_0..gamma_{w-1}
        eta = [grids[1]] + [grids[2 + (w - 1) + i] for i in range(w)]          # eta_0..eta_w
        self.gam, self.eta = gam, eta
        # cost of every edge (i, j), i < j <= w
        self.ecost = {}
        for i in range(w + 1):
            for j in range(i + 1, w + 1):
                k = j - i
                idx = tuple(gam[l] for l in range(i, j)) + (eta[i], eta[j])
                self.ecost[(i, j)] = np.broadcast_to(self.kap[k][idx], self.eshape).copy()
        # spur rows of the designated present vertex d: row index over the extended axes (-1: no spur)
        keys = sorted(self.R.keys())
        kid = {k: i for i, k in enumerate(keys)}
        self.Rtab = np.array([self.R[k] for k in keys] + [np.zeros(K + 1)])
        self.Stab = np.array([self.S[k] for k in keys] + [np.zeros(K + 1)])
        rowidx = np.full(self.eshape, len(keys), dtype=np.int64)
        for ix in np.ndindex(*self.eshape):
            ev = [ix[1]] + [ix[2 + (w - 1) + i] for i in range(w)]
            gv = [ix[0]] + [ix[2 + i] for i in range(w - 1)]
            bd = ev[d]
            dr = spur_dir(bd, Ny, ke)
            if dr == 0:
                continue
            e = 0
            while e < E and spur_dir(ev[d - 1 - e], Ny, ke) != dr:
                e += 1
            key = (e,) + tuple(gv[d - 1 - p] for p in range(e + 1)) + (bd,)
            rowidx[ix] = kid[key]
        self.rowidx = rowidx
        self.has = rowidx < len(keys)
        self.w_ab = (C['pa'][:, None] * C['pb'][None, :])

    def next_view(self, Vf):
        """V of the next state for frontier table Vf (shape cshape), as an array over the extended axes:
        next config = (a, g1..g_{w-2}; b, y1..y_{w-1})"""
        w, Ng, Ny = self.w, self.Ng, self.Ny
        # Vf axes: g1..g_{w-1}, y1..y_w  -> we need Vf[a, g1..g_{w-2}, b, y1..y_{w-1}]
        # move: axis 0 (new g1) <- a ; axes 1..w-2 <- g1..g_{w-2}; axis w-1 (new y1) <- b ; rest <- y1..y_{w-1}
        perm_src = Vf   # shape (Ng,)*(w-1) + (Ny,)*w
        # put the new g1 and new y1 first
        X = np.moveaxis(perm_src, [0, w - 1], [0, 1])      # (a, b, g1..g_{w-2}, y1..y_{w-1})
        # broadcast over g_{w-1} and y_w
        X = np.expand_dims(X, axis=2 + (w - 2))            # insert g_{w-1}
        X = np.expand_dims(X, axis=X.ndim)                 # append y_w
        return np.broadcast_to(X, self.eshape)

    def T_op(self, V, exact_J=False, record=False):
        """returns TV (shape (F,)+cshape) and, with record, the decision arrays"""
        w = self.w
        F = self.F
        Amin = np.empty((F,) + self.eshape)
        Aarg = np.empty((F,) + self.eshape, dtype=np.int16) if record else None
        views = [self.next_view(V[f]) for f in range(F)]
        for f in range(F):
            best = None
            for q, (es, t) in enumerate(self.ch0[f]):
                c = views[t]
                for (i, j) in es:
                    c = c + self.ecost[(i, j)]
                if best is None:
                    best = np.array(c)
                    if record:
                        Aarg[f] = 0
                else:
                    if record:
                        Aarg[f][c < best] = q
                    np.minimum(best, c, out=best)
            Amin[f] = best
        TV = np.empty((F,) + self.cshape)
        Jrec = {} if record else None
        Brec = {} if record else None
        for f in range(F):
            term = Amin[f]
            if self.ch1[f]:
                best = None
                barg = None
                for q, (es, t) in enumerate(self.ch1[f]):
                    c = views[t]
                    for (i, j) in es:
                        c = c + self.ecost[(i, j)]
                    if best is None:
                        best = np.array(c)
                        barg = np.zeros(self.eshape, dtype=np.int16)
                    else:
                        barg[c < best] = q
                        np.minimum(best, c, out=best)
                B = best
                A = Amin[f]
                if exact_J:
                    J = np.zeros(self.eshape, dtype=np.int64)
                    bestv = np.array(A)
                    for jj in range(1, self.K + 1):
                        Rj = self.Rtab[self.rowidx, jj]
                        v = (1 - Rj) * A + Rj * B + self.Stab[self.rowidx, jj]
                        better = v < bestv
                        J[better] = jj
                        bestv = np.minimum(bestv, v)
                else:
                    diff = A - B
                    J = np.searchsorted(self.th[1:], diff, side='left')     # number of thresholds < diff
                J = np.where(self.has, J, 0)
                RJ = self.Rtab[self.rowidx, J]
                SJ = self.Stab[self.rowidx, J]
                term = (1 - RJ) * A + RJ * B + SJ
                if record:
                    Jrec[f] = J
                    Brec[f] = barg
            s = np.tensordot(self.w_ab, term, axes=([0, 1], [0, 1]))
            TV[f] = s
        if record:
            return TV, dict(Aarg=Aarg, J=Jrec, Barg=Brec)
        return TV

    def r(self, V, exact_J=False):
        return self.T_op(V, exact_J=exact_J) - V

    def value_iteration(self, tol=1e-11, maxsweeps=400, verbose=False):
        V = np.zeros((self.F,) + self.cshape)
        for it in range(1, maxsweeps + 1):
            TV = self.T_op(V)
            r = TV - V
            lo, hi = float(r.min()), float(r.max())
            V = TV - TV.min()
            if verbose:
                print('  my sweep %3d r in [%.13f, %.13f] span %.2e' % (it, lo, hi, hi - lo), flush=True)
            if hi - lo < tol:
                break
        return V, lo, hi, it


def engine_to_mine(Ve, w, Ng, Ny, F):
    """engine layout: V[c, f], c digits (most significant first) y_w, g_{w-1}, y_{w-1}, ..., g_1, y_1"""
    shp = []
    names = []
    for k in range(w, 0, -1):
        shp.append(Ny)
        names.append(('y', k))
        if k > 1:
            shp.append(Ng)
            names.append(('g', k - 1))
    X = np.asarray(Ve, dtype=np.float64).reshape(tuple(shp) + (F,))
    order = [len(shp)] + [names.index(('g', k)) for k in range(1, w)] + [names.index(('y', k)) for k in range(1, w + 1)]
    return np.transpose(X, order)
