"""
multistep.py -- causal Bellman operators on classes with m-step look-ahead, for the early
machine (fsm.build) and for the late-decision machine (build_late below).

Late-decision machine.  State = labels of the last w points after the oldest present point
has left; a label describes the edges to points that have left (closed / isolated / main end
/ end of a secondary path paired with another slot).  Step: a new point arrives (w+1 points
present, slots 0..w), slot 0 receives its missing edges to slots q in 1..w, then leaves.

m-step operator (block rule with look-ahead):
    (B_m V)(s, z) = sum over m new labels of p(labels) * min over m-step walks from s of
                    [ class costs of the walk + V(end state, end window) ]
If B_m V <= V + m g everywhere, the block rule "look at the next m labels, take the walk
that minimises cost + V(end)" has mean cost per point at most g.  m = 1 is the usual chain.
Work per evaluation: (windows) * (labels)^m * m * (transitions).
"""
import sys
import time
import numpy as np
import numba as nb
import fsm
import chain

C_, Z_, A_ = fsm.C_, fsm.Z_, fsm.A_


def _join(st, x, q):
    lq = st[q]
    lx = st[x]
    if lq == C_ or lx == C_:
        return False
    if lx == q:
        return False
    e1 = x if lx == Z_ else ('OUT' if lx == A_ else lx)
    e2 = q if lq == Z_ else ('OUT' if lq == A_ else lq)
    if lx != Z_:
        st[x] = C_
    if lq != Z_:
        st[q] = C_
    if e1 == 'OUT' and e2 == 'OUT':
        return False
    if e1 == 'OUT':
        st[e2] = A_
    elif e2 == 'OUT':
        st[e1] = A_
    else:
        st[e1] = e2
        st[e2] = e1
    return True


def late_step(state, T, W):
    st = list(state) + [Z_]
    for q in T:
        if not _join(st, 0, q):
            return None
    if st[0] != C_:
        return None
    return tuple(e - 1 if e >= 0 else e for e in st[1:])


def build_late(W, verbose=False):
    acts = [()] + [(j,) for j in range(1, W + 1)] + \
           [(j, k) for j in range(1, W + 1) for k in range(j + 1, W + 1)]
    start = tuple([A_] + [Z_] * (W - 1))
    index = {start: 0}
    states = [start]
    trans = []
    head = 0
    while head < len(states):
        s = states[head]
        for T in acts:
            t = late_step(s, T, W)
            if t is None:
                continue
            j = index.get(t)
            if j is None:
                j = len(states)
                index[t] = j
                states.append(t)
            trans.append((head, T[0] if len(T) > 0 else -1, T[1] if len(T) > 1 else -1, j))
        head += 1
    ns = len(states)
    src = np.array([t[0] for t in trans], dtype=np.int64)
    dst = np.array([t[3] for t in trans], dtype=np.int64)
    alive = np.ones(ns, dtype=bool)
    while True:
        has = np.zeros(ns, dtype=bool)
        has[src[alive[dst]]] = True
        new_alive = alive & has
        if (new_alive == alive).all():
            break
        alive = new_alive
    newid = -np.ones(ns, dtype=np.int64)
    newid[alive] = np.arange(alive.sum())
    tr2 = sorted((newid[s], a, b, newid[t]) for (s, a, b, t) in trans if alive[s] and alive[t])
    st2 = [s for i, s in enumerate(states) if alive[i]]
    n2 = len(st2)
    rowptr = np.zeros(n2 + 1, dtype=np.int64)
    for (s, a, b, t) in tr2:
        rowptr[s + 1] += 1
    rowptr = np.cumsum(rowptr)
    m = dict(W=W, late=True, states=np.array(st2, dtype=np.int8).reshape(n2, W), rowptr=rowptr,
             q1=np.array([t[1] for t in tr2], dtype=np.int32),
             q2=np.array([t[2] for t in tr2], dtype=np.int32),
             dst=np.array([t[3] for t in tr2], dtype=np.int32), s0=int(newid[0]), n_reach=ns)
    if verbose:
        print(f"late machine W={W}: reachable {ns}, alive {n2}, transitions {len(tr2)}")
    return m


@nb.njit(parallel=True, cache=True)
def backward_m(V, BV, m, w, late, Ng, Ny, pab, rowptr, q1, q2, dst, Ccat, off):
    nf = rowptr.shape[0] - 1
    NG = Ng ** (w - 1)
    NY = Ny ** w
    NGt = Ng ** (w - 2) if w >= 2 else 1
    NYt = Ny ** (w - 1)
    Ny2 = Ny * Ny
    nlab = Ng * Ny
    nz = NG * NY
    nseq = nlab ** m
    for z0 in nb.prange(nz):
        d = np.zeros((m, w + 1))
        zs = np.zeros(m + 1, dtype=np.int64)
        Wk = np.zeros(nf)
        Wn = np.zeros(nf)
        acc = np.zeros(nf)
        bq = np.zeros(w + 1, dtype=np.int64)
        for seq in range(nseq):
            gi = z0 // NY
            yi = z0 % NY
            zs[0] = z0
            wgt = 1.0
            ss = seq
            for k in range(m):
                lab = ss % nlab
                ss //= nlab
                a = lab // Ny
                b = lab % Ny
                wgt *= pab[lab]
                yy = yi
                for q in range(w - 1, -1, -1):
                    bq[q] = yy % Ny
                    yy //= Ny
                bq[w] = b
                G = gi * Ng + a                       # w gap digits, oldest first
                if late:
                    for q in range(1, w + 1):         # edge slot 0 - slot q: first q gaps
                        gt = G // (Ng ** (w - q))
                        d[k, q] = Ccat[off[q] + gt * Ny2 + bq[0] * Ny + bq[q]]
                else:
                    for q in range(w):                # edge slot q - new point: last w-q gaps
                        j = w - q
                        gt = G % (Ng ** j)
                        d[k, q] = Ccat[off[j] + gt * Ny2 + bq[q] * Ny + b]
                gi = (gi % NGt) * Ng + a if w >= 2 else 0
                yi = (yi % NYt) * Ny + b
                zs[k + 1] = gi * NY + yi
            zend = zs[m]
            for s in range(nf):
                Wk[s] = V[s * nz + zend]
            for k in range(m - 1, -1, -1):
                for s in range(nf):
                    best = 1e300
                    for t in range(rowptr[s], rowptr[s + 1]):
                        c = Wk[dst[t]]
                        if q1[t] >= 0:
                            c += d[k, q1[t]]
                        if q2[t] >= 0:
                            c += d[k, q2[t]]
                        if c < best:
                            best = c
                    Wn[s] = best
                for s in range(nf):
                    Wk[s] = Wn[s]
            for s in range(nf):
                acc[s] += wgt * Wk[s]
        for s in range(nf):
            BV[s * nz + z0] = acc[s]


def solve_backward(grid, w, late=True, mode='jensen', m=1, tol=1e-9, maxit=3000, V0=None,
                   verbose=True, Ccat_off=None, every=25, mach=None):
    if mach is None:
        mach = build_late(w) if late else fsm.build(w, 1)
    nf = mach['states'].shape[0]
    Ng, Ny = grid.Ng, grid.Ny
    nz = Ng ** (w - 1) * Ny ** w
    if Ccat_off is None:
        Ccat, off = chain.cost_tables(grid, w, mode)
    else:
        Ccat, off = Ccat_off
    pab = np.outer(grid.p, grid.pi).ravel()
    V = np.zeros(nf * nz) if V0 is None else V0.copy()
    BV = np.empty(nf * nz)
    t0 = time.time()
    lo = hi = np.nan
    it = 0
    for it in range(1, maxit + 1):
        backward_m(V, BV, m, w, late, Ng, Ny, pab, mach['rowptr'], mach['q1'], mach['q2'],
                   mach['dst'], Ccat, off)
        diff = (BV - V) / m
        lo = diff.min()
        hi = diff.max()
        V = BV - BV.min()
        BV = np.empty(nf * nz)
        if verbose and (it <= 2 or it % every == 0 or hi - lo < tol):
            print(f"   m={m} it {it:4d}: value in [{lo:.10f}, {hi:.10f}] width {hi-lo:.2e} "
                  f"[{time.time()-t0:.1f}s]")
            sys.stdout.flush()
        if hi - lo < tol:
            break
    return dict(lo=lo, hi=hi, V=V, mach=mach, it=it, nstates=nf * nz)


if __name__ == '__main__':
    for W in range(1, 6):
        mm = build_late(W, verbose=True)
    h = np.sqrt(3.0)
    g = chain.std_grid(h, 8, 8)
    for w in (2, 3):
        r = solve_backward(g, w, late=True, mode='jensen', m=1, tol=1e-10, every=10)
        print(f"late-decision chain, w={w}, h=sqrt(3), 8x8, Jensen: [{r['lo']:.12f}, {r['hi']:.12f}] "
              f"({r['it']} sweeps, {r['nstates']} states)")
    for w in (2, 3):
        r = solve_backward(g, w, late=False, mode='jensen', m=1, tol=1e-10, every=10)
        print(f"early-decision chain (CAL-{w}) by this second code path: [{r['lo']:.12f}, {r['hi']:.12f}] "
              f"({r['it']} sweeps, {r['nstates']} states)")


# --------------------------------------------------------------------------------------
# late-decision chain with a coarse look-ahead ("graded window")
# --------------------------------------------------------------------------------------
@nb.njit(parallel=True, cache=True)
def backward_look(V, BV, w, L, Ng, Ny, Gc, Bc, rowptr, q1, q2, dst, Ccat, off):
    """State = (frontier state s, fine classes z of the w window points, coarse classes of
    the next L points).  Step: the fine class of the first look-ahead point is revealed
    (uniform inside its coarse class), the coarse class of one further point is revealed,
    slot 0 receives its missing edges and leaves.  Coarse classes are unions of fine ones:
    gap class a -> a // (Ng/Gc), height class b -> b // (Ny/Bc); all fine classes have equal
    probability (gap classes of equal probability, height classes of equal width)."""
    nf = rowptr.shape[0] - 1
    NG = Ng ** (w - 1)
    NY = Ny ** w
    NGt = Ng ** (w - 2) if w >= 2 else 1
    NYt = Ny ** (w - 1)
    Ny2 = Ny * Ny
    nz = NG * NY
    NC = Gc * Bc
    NCr = NC ** (L - 1)
    NCL = NCr * NC
    rg = Ng // Gc
    rb = Ny // Bc
    norm = 1.0 / (rg * rb * NC)
    for z0 in nb.prange(nz):
        d = np.zeros(w + 1)
        acc = np.zeros(nf)
        bq = np.zeros(w + 1, dtype=np.int64)
        gi = z0 // NY
        yi = z0 % NY
        yy = yi
        for q in range(w - 1, -1, -1):
            bq[q] = yy % Ny
            yy //= Ny
        for c1 in range(NC):
            cg = c1 // Bc
            cb = c1 % Bc
            for crest in range(NCr):
                for s in range(nf):
                    acc[s] = 0.0
                for a in range(cg * rg, (cg + 1) * rg):
                    G = gi * Ng + a
                    gn = (gi % NGt) * Ng + a if w >= 2 else 0
                    for b in range(cb * rb, (cb + 1) * rb):
                        bq[w] = b
                        for q in range(1, w + 1):
                            gt = G // (Ng ** (w - q))
                            d[q] = Ccat[off[q] + gt * Ny2 + bq[0] * Ny + bq[q]]
                        zn = gn * NY + (yi % NYt) * Ny + b
                        for cnew in range(NC):
                            cnext = crest * NC + cnew
                            for s in range(nf):
                                best = 1e300
                                for t in range(rowptr[s], rowptr[s + 1]):
                                    c = V[(dst[t] * nz + zn) * NCL + cnext]
                                    if q1[t] >= 0:
                                        c += d[q1[t]]
                                    if q2[t] >= 0:
                                        c += d[q2[t]]
                                    if c < best:
                                        best = c
                                acc[s] += best
                for s in range(nf):
                    BV[(s * nz + z0) * NCL + c1 * NCr + crest] = acc[s] * norm


def solve_look(grid, w, L, Gc, Bc, mode='quad', tol=1e-9, maxit=3000, V0=None, verbose=True,
               every=25):
    mach = build_late(w)
    nf = mach['states'].shape[0]
    Ng, Ny = grid.Ng, grid.Ny
    assert Ng % Gc == 0 and Ny % Bc == 0
    nz = Ng ** (w - 1) * Ny ** w
    NCL = (Gc * Bc) ** L
    Ccat, off = chain.cost_tables(grid, w, mode)
    n = nf * nz * NCL
    V = np.zeros(n) if V0 is None else V0.copy()
    BV = np.empty(n)
    t0 = time.time()
    lo = hi = np.nan
    it = 0
    for it in range(1, maxit + 1):
        backward_look(V, BV, w, L, Ng, Ny, Gc, Bc, mach['rowptr'], mach['q1'], mach['q2'],
                      mach['dst'], Ccat, off)
        diff = BV - V
        lo = diff.min()
        hi = diff.max()
        V = BV - BV.min()
        BV = np.empty(n)
        if verbose and (it <= 2 or it % every == 0 or hi - lo < tol):
            print(f"   L={L} coarse {Gc}x{Bc} it {it:4d}: value in [{lo:.10f}, {hi:.10f}] width {hi-lo:.2e} "
                  f"[{time.time()-t0:.1f}s]")
            sys.stdout.flush()
        if hi - lo < tol:
            break
    return dict(lo=lo, hi=hi, V=V, mach=mach, it=it, nstates=n)
