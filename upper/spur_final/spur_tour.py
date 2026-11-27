"""
spur_tour.py

The tour of draft_spur.tex on a random instance, built step by step, with checks of its structure.

Instance: Poisson points of intensity 1 in the box [0, t] x [0, K h].  Strip k (k = 0..K-1) is
[0, t] x [k h, (k+1) h).  All strips are read from left to right.
  * The lowest and the highest strip are visited in the order of the first coordinate (no spurs).
  * Every other strip runs the certified rule of the engine (ub_engine.run_strip) with its two real
    neighbouring strips, up to the arrival of its last point; the last frontier is completed by edges among
    the last w points (the completion with the smallest length).  A strip with fewer than n0 points is
    visited in the order of the first coordinate.
  * A spurred point is joined to its target in a neighbouring strip by a doubled edge.
  * The closed walk goes through the strip paths in the order k = 0, 1, ..., K-1, strips with even k from
    left to right and strips with odd k from right to left, and makes the detours of the doubled edges.
    The tour is the order of first visits.
Checks (all must hold): no point gets a third path edge; a spurred point has no path edge; the path edges of
a strip form one path through all its points that are not spurred, with the first point of the strip as one
end and one of its last w points as the other end; every target has a larger first coordinate than its
spurred point; every chain of doubled edges ends at a point that is not spurred; the tour visits every point
exactly once; its length is at most the length of the closed walk.
"""
import math

import numpy as np

import ub_engine as ue


def build_tour(pb, V, t, K, seed, use_rule=True):
    A, cls = pb.A, pb.cls
    h = cls['h']
    w = A['w']
    n0 = A['n0']
    rng = np.random.default_rng(seed)
    N = int(rng.poisson(t * K * h))
    PX = rng.uniform(0.0, t, size=N)
    PY = rng.uniform(0.0, K * h, size=N)
    ks = np.minimum((PY / h).astype(np.int64), K - 1)
    XS, YS, GID = [], [], []
    for k in range(K):
        idx = np.nonzero(ks == k)[0]
        idx = idx[np.argsort(PX[idx], kind='stable')]
        XS.append(PX[idx].copy())
        yr = PY[idx] - k * h
        yr = np.minimum(np.maximum(yr, 0.0), np.nextafter(h, 0.0))
        YS.append(yr)
        GID.append(idx)
    errors = []
    info = {'N': N, 'K': K, 't': t, 'h': h}
    orders = []                      # per strip: list of local indices along the path, starting at point 0
    spur_of = {}                     # global id of a spurred point -> global id of its target
    path_len = 0.0
    bound_sum = 0.0
    spur_len = 0.0
    nspur = 0
    n_rule_pts = 0
    rule_len = 0.0
    for k in range(K):
        X, Y = XS[k], YS[k]
        n = len(X)
        if n == 0:
            orders.append([])
            continue
        if (not use_rule) or k == 0 or k == K - 1 or n < n0:
            orders.append(list(range(n)))
            for i in range(n - 1):
                path_len += math.hypot(X[i + 1] - X[i], Y[i + 1] - Y[i])
            continue
        XU, YU = XS[k + 1], YS[k + 1]
        XD, YD = XS[k - 1], h - YS[k - 1]
        r = ue.run_strip(pb, V, X, Y, XU, YU, XD, YD)
        adj = r['adj']
        if int(adj[:, 2].sum()) != 0:
            errors.append('strip %d: a point received a third path edge' % k)
        # completion of the last frontier: window position j is the point n - j
        comps = A['completions'][r['f_last']]
        best = None
        for es in comps:
            if any(n - j < 0 for (i, j) in es):
                continue
            c = sum(math.hypot(X[n - i] - X[n - j], Y[n - i] - Y[n - j]) for (i, j) in es)
            if best is None or c < best[0]:
                best = (c, es)
        if best is None:
            errors.append('strip %d: no completion' % k)
            orders.append([])
            continue
        nbrs = [[int(v) for v in adj[i, :2] if v >= 0] for i in range(n)]
        for (i, j) in best[1]:
            nbrs[n - i].append(n - j)
            nbrs[n - j].append(n - i)
        spurred = r['sp_side'] != 0
        for i in np.nonzero(spurred)[0]:
            i = int(i)
            if nbrs[i]:
                errors.append('strip %d: a spurred point has a path edge' % k)
            kk = k + int(r['sp_side'][i])
            j = int(r['sp_idx'][i])
            if not (0 <= kk < K and 0 <= j < len(XS[kk])):
                errors.append('strip %d: target outside the box' % k)
                continue
            if not XS[kk][j] > X[i]:
                errors.append('strip %d: target without larger first coordinate' % k)
            spur_of[int(GID[k][i])] = int(GID[kk][j])
            spur_len += 2.0 * math.hypot(XS[kk][j] - X[i], (YS[kk][j] + kk * h) - (Y[i] + k * h))
            nspur += 1
        rest = [i for i in range(n) if not spurred[i]]
        if spurred[0]:
            errors.append('strip %d: the first point is spurred' % k)
        # walk along the path from the point 0
        order = [0]
        prev = -1
        cur = 0
        ok = True
        while True:
            nx = [v for v in nbrs[cur] if v != prev]
            if len(nbrs[cur]) > 2 or len(nx) > 1:
                ok = False
                break
            if not nx:
                break
            prev, cur = cur, nx[0]
            order.append(cur)
            if len(order) > n:
                ok = False
                break
        if not (ok and len(order) == len(rest) and len(set(order)) == len(order) and len(nbrs[0]) <= 1
                and order[-1] >= n - w):
            errors.append('strip %d: the path edges do not form one path with the required ends' % k)
        orders.append(order)
        pl = sum(math.hypot(X[order[i + 1]] - X[order[i]], Y[order[i + 1]] - Y[order[i]])
                 for i in range(len(order) - 1))
        path_len += pl
        bound_sum += float(r['bnd'].sum())
        rule_len += float(r['tru'].sum())
        n_rule_pts += max(n - n0, 0)
    # chains of doubled edges
    longest = 0
    for p in spur_of:
        q = p
        steps = 0
        while q in spur_of:
            q = spur_of[q]
            steps += 1
            if steps > N:
                errors.append('a chain of doubled edges does not end')
                break
        longest = max(longest, steps)
    children = {}
    for p, z in spur_of.items():
        children.setdefault(z, []).append(p)
    # closed walk and tour
    base = []
    for k in range(K):
        o = [int(GID[k][i]) for i in orders[k]]
        if k % 2 == 1:
            o = o[::-1]
        base.append(o)
    conn = 0.0
    seq = [v for o in base for v in o]
    flat_ends = [(o[0], o[-1]) for o in base if o]
    for i in range(len(flat_ends) - 1):
        a, b = flat_ends[i][1], flat_ends[i + 1][0]
        conn += math.hypot(PX[a] - PX[b], PY[a] - PY[b])
    if len(flat_ends) >= 1:
        a, b = flat_ends[-1][1], flat_ends[0][0]
        conn += math.hypot(PX[a] - PX[b], PY[a] - PY[b])
    tour = []
    for v in seq:
        stack = [v]
        while stack:
            x = stack.pop()
            tour.append(x)
            for c in children.get(x, []):
                stack.append(c)
    if not (len(tour) == N and len(set(tour)) == N):
        errors.append('the tour does not visit every point exactly once (%d of %d)' % (len(set(tour)), N))
    tl = 0.0
    for i in range(len(tour)):
        a, b = tour[i], tour[(i + 1) % len(tour)]
        tl += math.hypot(PX[a] - PX[b], PY[a] - PY[b])
    walk = path_len + conn + spur_len
    if not tl <= walk + 1e-7:
        errors.append('the tour is longer than the closed walk')
    info.update({'errors': errors, 'tour_len': tl, 'walk_len': walk, 'path_len': path_len, 'conn_len': conn,
                 'spur_len': spur_len, 'nspur': nspur, 'longest_chain': longest, 'bound_sum': bound_sum,
                 'rule_len': rule_len, 'n_rule_pts': n_rule_pts})
    return info
