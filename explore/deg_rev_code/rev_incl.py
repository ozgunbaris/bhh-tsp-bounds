"""
Reviewer's direct test of the inclusion  E' subset {2 M(o) >= 2 kappa D eta}  for the radii and count limits that
verified_deg.single_cell reports.  No formula of the draft is used for the right side: M(o) is computed from the
definition (third nearest distances in the actual finite point set, excesses w, minimum over ordered pairs).

For each stored cell: points xi1, xi2 of the two squares inside the unit disk, a level eta <= z1, a size D of the
bin, and a set of at most 10 further points outside B(o,1) (lengths divided by D), many of them next to the
circles of the cell event.  Whenever E' holds for the set, the script checks 2M/D >= 2 kappa eta.
Control: the same with the upper radii enlarged by 2*delta and the lower radii reduced by 2*delta (not E').

Usage: python3 rev_incl.py <module dir> <tag> <samples per cell> [seed]
"""
import sys, json, math
moddir = sys.argv[1]; tag = sys.argv[2]; S = int(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 99
sys.path.insert(0, moddir)
import numpy as np
import verified_deg as V
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
cells = [e for e in json.load(open(HERE + '/cells_%s.json' % tag)) if e['kind'] == 'pos']
rng = np.random.default_rng(seed)
info = np.zeros(13)
P = 10
tot = dict(cells=0, samples=0, ev=0, viol=0, worst=0.0, cev=0, cviol=0)
for e in cells:
    kap, a1, a2, h, z1, tsh, gm, D0, D1 = e['cell']
    v = V.single_cell(kap, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, info)
    if info[12] != 2.0:
        continue
    rl = info[0:3].copy(); ru = info[3:6].copy(); kl = info[6:9].astype(int); ku = info[9:12].astype(int)
    c = 0.0 if gm == 0 else -0.08
    A = np.array([[a1[0], a1[1]], [a2[0], a2[1]], [1.0, 0.0]])
    # points of the cell
    xi = np.zeros((S, 3, 2))
    xi[:, 2, 0] = 1.0
    for j in range(2):
        q = A[j] + h * (rng.random((S, 2)) - 0.5)
        # corners and edges of the square with probability 1/3
        m = rng.random(S) < 1 / 3
        q[m] = A[j] + h * (rng.integers(0, 2, (int(m.sum()), 2)) - 0.5)
        xi[:, j, :] = q
    inside = (np.hypot(xi[:, 0, 0], xi[:, 0, 1]) < 1.0) & (np.hypot(xi[:, 1, 0], xi[:, 1, 1]) < 1.0)
    eta = np.where(rng.random(S) < 0.5, z1, z1 * rng.random(S))
    if gm == 0:
        D = 10.0 ** rng.uniform(-1, 1, S)
    else:
        Dhi = D1 if D1 < 1e300 else 3.0 * D0
        D = np.where(rng.random(S) < 0.5, D0, D0 + (Dhi - D0) * rng.random(S))
    cs = c / D                                   # c in units of D
    # further points
    pts = rng.uniform(-3.2, 3.2, (S, P, 2))
    near = rng.random((S, P)) < 0.7
    jj = rng.integers(0, 3, (S, P))
    use_l = (rng.random((S, P)) < 0.5) & (rl[jj] > 0.0)
    rad = np.where(use_l, rl[jj], ru[jj]) + rng.uniform(-0.08, 0.08, (S, P)) * (rng.random((S, P)) ** 2)
    ang = rng.uniform(0, 2 * math.pi, (S, P))
    npx = A[jj, 0] + rad * np.cos(ang); npy = A[jj, 1] + rad * np.sin(ang)
    pts[..., 0] = np.where(near, npx, pts[..., 0]); pts[..., 1] = np.where(near, npy, pts[..., 1])
    npts = rng.integers(0, P + 1, S)
    valid = (np.arange(P)[None, :] < npts[:, None]) & (np.hypot(pts[..., 0], pts[..., 1]) > 1.0)

    def event(rl_, ru_):
        ok = np.ones(S, bool)
        for j in range(3):
            dj = np.hypot(pts[..., 0] - A[j, 0], pts[..., 1] - A[j, 1])
            nu = ((dj <= ru_[j]) & valid).sum(1)
            ok &= nu >= ku[j] + 1
            if rl_[j] > 0.0:
                nl = ((dj <= rl_[j]) & valid).sum(1)
                ok &= nl <= kl[j]
        return ok & inside

    # M(o) from the definition, lengths in units of D
    d3 = np.zeros((S, 3))
    for j in range(3):
        dq = [np.hypot(xi[:, j, 0], xi[:, j, 1])]
        for i in range(3):
            if i != j:
                dq.append(np.hypot(xi[:, j, 0] - xi[:, i, 0], xi[:, j, 1] - xi[:, i, 1]))
        dp = np.hypot(pts[..., 0] - xi[:, j, 0][:, None], pts[..., 1] - xi[:, j, 1][:, None])
        dp = np.where(valid, dp, np.inf)
        alld = np.concatenate([np.stack(dq, 1), dp], 1)
        d3[:, j] = np.sort(alld, 1)[:, 2]
    m = np.full(S, np.inf)
    for i in range(3):
        rho_i = np.hypot(xi[:, i, 0], xi[:, i, 1])
        w_oi = np.maximum(kap * (1.0 + d3[:, i]) + cs - rho_i, 0.0)
        for j in range(3):
            if j == i:
                continue
            lam = np.hypot(xi[:, i, 0] - xi[:, j, 0], xi[:, i, 1] - xi[:, j, 1])
            w_ij = np.maximum(kap * (d3[:, i] + d3[:, j]) + cs - lam, 0.0)
            m = np.minimum(m, w_oi - w_ij)
    twoM = np.maximum(m, 0.0)
    need = 2.0 * kap * eta
    ev = event(rl, ru)
    short = need - twoM
    tot['cells'] += 1; tot['samples'] += int(inside.sum()); tot['ev'] += int(ev.sum())
    vi = ev & (short > 1e-12)
    if vi.any():
        tot['viol'] += int(vi.sum()); tot['worst'] = max(tot['worst'], float(short[vi].max()))
        if tot['viol'] <= 5:
            s = int(np.argmax(vi))
            print('  VIOLATION cell', e['cell'], 'xi', xi[s].tolist(), 'eta', eta[s], 'D', D[s], 'short by', short[s])
    dl = h * math.sqrt(0.5)
    cev = event(np.where(rl > 0, np.maximum(rl - 2 * dl, 1e-9), 0.0), ru + 2 * dl)
    tot['cev'] += int(cev.sum()); tot['cviol'] += int((cev & (short > 1e-12)).sum())
print('%s: cells %d, samples %d, sets with E\': %d, of these with 2M below the level: %d (largest shortfall %.2e); '
      'control (radii without the margin 2 delta): %d sets, %d below the level'
      % (tag, tot['cells'], tot['samples'], tot['ev'], tot['viol'], tot['worst'], tot['cev'], tot['cviol']))
