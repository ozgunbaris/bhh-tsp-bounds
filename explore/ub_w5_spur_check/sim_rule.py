"""
sim_rule.py  Ng Ny ke table.npy  g  npoints  seed

Own simulation of the certified rule with spurs (late family, w = 5, d = 2, E = 1, h^2 = 5, sub 3, tail 12,
c0 = 0.1, step 0.01, K = 256) on a strip [0, L] x [0, h) with Poisson points of intensity 1, and Poisson points
in the two neighbouring strips [0, L] x [h, 2h) and [0, L] x [-h, 0).

The rule is the rule of the certificate for the given table V (engine layout, converted): at the arrival of
P_n the state is (f, classes); A = min over the choices of f of kappa-bar + V(next), B = the same minimum over the
choices after the spur of the designated point P_{n-2}; J = number of thresholds below A - B (0 if no spur is
possible); the designated point is spurred iff its spur class J_{n-2} <= J.  Then the minimising choice is taken.
All quantities are my own (my_chain.py); the spur class is computed from the actual points of the pieces.

Checks
  (S1) the edges form one path through the points that are not spurred (after the cheapest completion), with
       end P_1 and the other end among the last w points;
  (S2) every edge joins points whose ranks differ by at most w;
  (S3) every spurred point had no edge, its target lies in the neighbouring strip of its direction, inside one of
       its pieces, with first coordinate in (X_p, X_{p+e+1}] and at most X_n of the arrival;
  (S4) cost: realized mean length per arrival against the charged mean (kappa-bar + theta_J), overall and per
       edge class (span, gap classes, height classes); doubled edge against C_n and theta_J;
  (S5) the path length per point (path edges + doubled edges) against g.
"""
import math
import sys
import time
from collections import defaultdict

import numpy as np

import my_chain as mc

Ng, Ny, ke = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Vfile = sys.argv[4]
g = float(sys.argv[5])
NPTS = int(sys.argv[6])
seed = int(sys.argv[7]) if len(sys.argv) > 7 else 1
w, d, E = 5, 2, 1
h = math.sqrt(5.0)
K, c0, step = 256, 0.1, 0.01

C = mc.classes(h, Ng, Ny, 3, 12)
ch = mc.Chain(C, w, d, E, ke, c0, step, K)
V = mc.engine_to_mine(np.load(Vfile), w, Ng, Ny, ch.F)
V = np.ascontiguousarray(V)
kap = ch.kap
th = ch.th
start_f = ch.start
q = C['q']

rng = np.random.default_rng(seed)
L = NPTS / h
N = rng.poisson(h * L)
X = np.sort(rng.random(N) * L)
Y = rng.random(N) * h
NU = rng.poisson(h * L)
XU = np.sort(rng.random(NU) * L)
YU = h + rng.random(NU) * h
ND = rng.poisson(h * L)
XD = np.sort(rng.random(ND) * L)
YD = -rng.random(ND) * h
# classes (boundaries as doubles: the simulation is a test, not a proof)
G = np.diff(np.concatenate([[0.0], X]))
Acls = np.searchsorted(np.array(q[1:Ng]), G, side='right')        # q_a <= G < q_{a+1}
Bcls = np.minimum((Y / (h / Ny)).astype(np.int64), Ny - 1)
qarr = np.array(q[:Ng])

ranks = lambda n: n - 1   # rank n (1-based) -> array index


def spur_class(p, e):
    """spur class, bound cost and target of the designated point of rank p with e extension pieces"""
    b = Bcls[p - 1]
    dr = mc.spur_dir(b, Ny, ke)
    cb = 0.5 * (C['t'][b] + C['t'][b + 1])
    o = cb if dr < 0 else h - cb
    tau2 = (C['t'][b + 1] - C['t'][b]) ** 2 / 12
    XO, YO = (XU, YU) if dr > 0 else (XD, YD)
    best = math.inf
    tgt = None
    mp = 0.0
    vp = 0.0
    for pp in range(e + 1):
        r = p + pp                       # piece after P_r, width q_{A_{r+1}}
        x0 = X[r - 1]
        wd = qarr[Acls[r]]               # A_{r+1}: index r (0-based r+1-1)
        i0 = np.searchsorted(XO, x0, side='right')
        i1 = np.searchsorted(XO, x0 + wd, side='right')
        for i in range(i0, i1):
            xr = XO[i] - x0
            lam = (YO[i] - h) if dr > 0 else (-YO[i])
            c = 2.0 * math.sqrt((mp + xr) ** 2 + vp + (o + lam) ** 2 + tau2)
            if c < best:
                best = c
                tgt = (XO[i], YO[i], pp, r)
        mp += C['cm'][Acls[r]]
        vp += C['cv'][Acls[r]]
    if best <= th[K]:
        J = int(np.searchsorted(th[1:], best, side='left')) + 1      # smallest j with best <= th_j
    else:
        J = K + 1
    return J, best, tgt


def main():
    t0 = time.time()
    f = start_f
    # class configuration after the first w points: g_k = A of the gap between positions k and k+1
    n = w
    def config(n):
        gs = tuple(int(Acls[n - k]) for k in range(1, w))                # g_k = A_{n+1-k} (gap between ranks n-k and n+1-k)
        ys = tuple(int(Bcls[n - k]) for k in range(1, w + 1))            # y_k = B_{n+1-k}
        return gs, ys
    adj = defaultdict(list)
    spurred = {}
    tot_real = 0.0
    tot_charge = 0.0
    tot_double = 0.0
    sum_C = 0.0
    sum_thJ = 0.0
    nsp = 0
    nspur_possible = 0
    grp = defaultdict(lambda: [0, 0.0, 0.0, 0.0])          # key -> count, sum realized, sum sq, kappa
    per_arr_real = []
    per_arr_charge = []
    errors = defaultdict(int)
    for n in range(w + 1, N + 1):
        gs, ys = config(n - 1)
        a = int(Acls[n - 1])
        b = int(Bcls[n - 1])
        gam = (a,) + gs
        eta = (b,) + ys
        nxt_cfg = (a,) + gs[:-1] + (b,) + ys[:-1]

        def evaluate(lst):
            best = math.inf
            arg = None
            for (es, t) in lst:
                c = 0.0
                for (i, j) in es:
                    c += kap[j - i][gam[i:j] + (eta[i], eta[j])]
                v = c + V[(t,) + nxt_cfg]
                if v < best:
                    best = v
                    arg = (es, t, c)
            return best, arg
        Av, Aarg = evaluate(ch.ch0[f])
        spur_now = False
        Jrule = 0
        if ch.ch1[f] and mc.spur_dir(eta[d], Ny, ke) != 0:
            Bv, Barg = evaluate(ch.ch1[f])
            nspur_possible += 1
            Jrule = int(np.searchsorted(th[1:], Av - Bv, side='left'))   # thresholds below A - B
            if Jrule >= 1:
                p = n - d
                dr = mc.spur_dir(eta[d], Ny, ke)
                e = 0
                while e < E and mc.spur_dir(eta[d - 1 - e], Ny, ke) != dr:
                    e += 1
                Jp, Cp, tgt = spur_class(p, e)
                if Jp <= Jrule:
                    spur_now = True
        if spur_now:
            es, t, cst = Barg
            p = n - d
            if adj[p]:
                errors['spurred point had an edge'] += 1
            xt, yt, pp, r = tgt
            if not (X[p - 1] < xt <= X[n - 1]):
                errors['target first coordinate'] += 1
            if dr > 0 and not (h <= yt < 2 * h):
                errors['target strip'] += 1
            if dr < 0 and not (-h <= yt < 0):
                errors['target strip'] += 1
            if not (X[r - 1] < xt <= X[r - 1] + qarr[Acls[r]]):
                errors['target outside its piece'] += 1
            if not Cp <= th[Jp]:
                errors['C above theta_J'] += 1
            dl = 2.0 * math.hypot(X[p - 1] - xt, Y[p - 1] - yt)
            spurred[p] = (xt, yt)
            tot_double += dl
            sum_C += Cp
            sum_thJ += th[Jp]
            nsp += 1
            charge = cst + th[Jp]
            real = dl
        else:
            es, t, cst = Aarg
            charge = cst
            real = 0.0
        for (i, j) in es:
            u, v = n - i, n - j
            if abs(u - v) > w:
                errors['bandwidth'] += 1
            if u in spurred or v in spurred:
                errors['edge at a spurred point'] += 1
            adj[u].append(v)
            adj[v].append(u)
            ln = math.hypot(X[u - 1] - X[v - 1], Y[u - 1] - Y[v - 1])
            real += ln
            key = (j - i,) + gam[i:j] + (eta[i], eta[j])
            gr = grp[key]
            gr[0] += 1
            gr[1] += ln
            gr[2] += ln * ln
            gr[3] = kap[j - i][key[1:]]
        tot_real += real
        tot_charge += charge
        per_arr_real.append(real)
        per_arr_charge.append(charge)
        f = t
    # completion: cheapest set of edges between window points that gives one path (explicit graph)
    best, bestc = complete(adj, spurred, N, w)
    if bestc is None:
        errors['no completion gives one path'] += 1
    narr = N - w
    print('points %d (strip length %.1f), arrivals with a rule step %d, time %.0fs' % (N, L, narr, time.time() - t0))
    print('errors: %s' % (dict(errors) if errors else 'none'))
    print('spurs %d (%.4f per point); arrivals where a spur was possible %d' % (nsp, nsp / N, nspur_possible))
    mr = tot_real / narr
    mcg = tot_charge / narr
    def bse(xs, nb=1000):
        xs = np.asarray(xs)
        m = len(xs) // nb * nb
        bm = xs[:m].reshape(-1, nb).mean(axis=1)
        return bm.std(ddof=1) / math.sqrt(len(bm))
    dif = np.asarray(per_arr_charge) - np.asarray(per_arr_real)
    print('mean realized length per arrival %.6f (se %.6f) ; mean charged cost bound %.6f (se %.6f) ; g = %.10f'
          % (mr, bse(per_arr_real), mcg, bse(per_arr_charge), g))
    print('mean of charged minus realized %.6f (se %.6f); charged minus g %.6f' % (dif.mean(), bse(dif), mcg - g))
    if nsp:
        print('doubled edges: mean 2|p - z| %.6f ; mean C_n %.6f ; mean theta_J %.6f' %
              (tot_double / nsp, sum_C / nsp, sum_thJ / nsp))
    tot_len = tot_real + (best if bestc is not None else 0.0)
    print('path length + doubled edges per point %.6f (g = %.6f, difference g - value = %.6f)'
          % (tot_len / N, g, g - tot_len / N))
    # per edge class: z = (mean realized - kappa) / se
    zmax = -math.inf
    nbig = 0
    worst = None
    for key, (cnt, s1, s2, kv) in grp.items():
        if cnt < 30:
            continue
        mean = s1 / cnt
        var = max(s2 / cnt - mean * mean, 1e-30)
        z = (mean - kv) / math.sqrt(var / cnt)
        if z > zmax:
            zmax = z
            worst = (key, cnt, mean, kv)
        nbig += 1
    print('edge classes with >= 30 edges: %d ; largest z = (mean length - kappa-bar)/se = %.2f at %s'
          % (nbig, zmax, worst))
    return 0


def complete(adj, spurred, N, w):
    """components of the explicit graph, then all edge sets among the window points (not spurred)"""
    from itertools import combinations
    rest = [r for r in range(1, N + 1) if r not in spurred]
    comp = {}
    ncomp = 0
    for r in rest:
        if r in comp:
            continue
        st = [r]
        comp[r] = ncomp
        while st:
            x = st.pop()
            for y in adj.get(x, []):
                if y in spurred:
                    return math.inf, None
                if y not in comp:
                    comp[y] = ncomp
                    st.append(y)
        ncomp += 1
    deg = {r: len(adj.get(r, [])) for r in rest}
    if any(x > 2 for x in deg.values()) or deg[1] > 1:
        return math.inf, None
    nedge = sum(deg.values()) // 2
    if nedge != len(rest) - ncomp:
        return math.inf, None                      # a cycle
    win = [r for r in range(N - w + 1, N + 1) if r not in spurred]
    # every component must have its ends in the window, except the end rank 1
    ends_out = [r for r in rest if deg[r] <= 1 and r != 1 and r < N - w + 1]
    if ends_out:
        return math.inf, None
    allp = [(u, v) for u in win for v in win if u < v]
    best = math.inf
    bestc = None
    for k in range(0, w):
        for es in combinations(allp, k):
            dd = {r: deg[r] for r in win}
            ok = True
            par = list(range(ncomp))

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x
            for (u, v) in es:
                dd[u] += 1
                dd[v] += 1
                if dd[u] > 2 or dd[v] > 2 or (u == 1 and dd[u] > 1) or (v == 1 and dd[v] > 1):
                    ok = False
                    break
                cu, cv = find(comp[u]), find(comp[v])
                if cu == cv:
                    ok = False
                    break
                par[cu] = cv
            if not ok:
                continue
            roots = set(find(c) for c in range(ncomp))
            if len(roots) != 1:
                continue
            ends = [r for r in win if dd[r] <= 1 and r != 1]
            if len(ends) != 1:
                continue
            c = sum(math.hypot(X[u - 1] - X[v - 1], Y[u - 1] - Y[v - 1]) for (u, v) in es)
            if c < best:
                best = c
                bestc = es
    return best, bestc


if __name__ == '__main__':
    main()
