"""
Reviewer's numerical test of Lemma "gradbeta" of the draft and of verified_deg.beta_gradient_bound / cell_bounds:
for points xi_i within delta_i of a_i and xi_j within delta_j of a_j,
    |xi_i - xi_j| - |xi_i|  >=  |a_i - a_j| - |a_i| - delta_j - delta_i min{G, 2}.
The script searches the minimum of the left side over a grid of points on the two circles and inside the disks
(the left side has no interior minimum in xi_j; in xi_i it is searched on rings), and compares it with
 (1) the bound of the lemma in ordinary arithmetic, (2) cb[2, j] of verified_deg.cell_bounds (lower bound of beta_j,
 which is the minimum over i of such bounds), (3) as a control, the bound with G replaced by |e_ij - e_i| alone.
Usage: python3 rev_grad.py <module dir> <nconfig> [seed]
"""
import sys, math
moddir = sys.argv[1]; ncfg = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 4711
sys.path.insert(0, moddir)
import numpy as np
import verified_deg as V
rng = np.random.default_rng(seed)
NA = 96
ang = np.linspace(0, 2 * math.pi, NA, endpoint=False)
rings = np.array([1.0, 1.0, 1.0, 0.75, 0.5, 0.25, 0.0])
ca = np.cos(ang); sa = np.sin(ang)


def true_min(ai, aj, di, dj):
    """minimum over the sample of |xi_i - xi_j| - |xi_i|"""
    best = np.inf
    for rr in rings:
        xi = ai[None, :] + rr * di * np.stack([ca, sa], 1)            # (NA, 2)
        # for fixed xi_i the minimum over xi_j in the disk is |xi_i - a_j| - delta_j when positive, else 0
        dij = np.hypot(xi[:, 0] - aj[0], xi[:, 1] - aj[1])
        g = np.maximum(dij - dj, 0.0) - np.hypot(xi[:, 0], xi[:, 1])
        best = min(best, float(g.min()))
    return best


st = dict(n=0, lemma_viol=0, lemma_worst=0.0, code_viol=0, code_worst=0.0, ctrl_viol=0, used=0)
sx = np.zeros(4); sy = np.zeros(4); sg = np.zeros((4, 4, 10)); cb = np.zeros((9, 3))
sx[3] = 1.0
for it in range(ncfg):
    k = int(rng.integers(2, 9)); h = 1.0 / (1 << k); n = 1 << k
    i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
    if rng.random() < 0.4:
        i2 = i1 + int(rng.integers(-4, 5)); j2 = j1 + int(rng.integers(-4, 5))
    a = [np.array([(i1 + 0.5) * h, (j1 + 0.5) * h]), np.array([(i2 + 0.5) * h, (j2 + 0.5) * h]), np.array([1.0, 0.0])]
    if np.hypot(*a[0]) > 1 + h or np.hypot(*a[1]) > 1 + h:
        continue
    delta = float(V.up(h * V.SQRT2_HALF_HI))
    dl = [delta, delta, 0.0]
    sx[1], sy[1] = a[0]; sx[2], sy[2] = a[1]
    V.shape_geometry(sx, sy, sg)
    okc = V.cell_bounds(sx, sy, sg, delta, cb)
    for j in range(3):
        mins = []
        for i in range(3):
            if i == j:
                continue
            tm = true_min(a[i], a[j], dl[i], dl[j])
            mins.append(tm)
            if i < 2:
                lam = float(np.hypot(*(a[i] - a[j]))); rho = float(np.hypot(*a[i]))
                if dl[i] + dl[j] < lam and dl[i] < rho:
                    eij = (a[i] - a[j]) / lam; ei = a[i] / rho
                    G0 = float(np.hypot(*(eij - ei)))
                    G = G0 + math.sqrt(2) * ((dl[i] + dl[j]) / lam + dl[i] / rho)
                    bound = lam - rho - dl[j] - dl[i] * min(G, 2.0)
                    st['used'] += 1
                    if bound > tm + 1e-12:
                        st['lemma_viol'] += 1; st['lemma_worst'] = max(st['lemma_worst'], bound - tm)
                    if lam - rho - dl[j] - dl[i] * min(G0, 2.0) > tm + 1e-12:
                        st['ctrl_viol'] += 1
        if okc:
            st['n'] += 1
            tb = min(mins)
            if cb[2, j] > tb + 1e-12:
                st['code_viol'] += 1; st['code_worst'] = max(st['code_worst'], cb[2, j] - tb)
                if st['code_viol'] <= 5:
                    print('  CODE VIOLATION', a, j, cb[2, j], tb)
print('gradient lemma: %d applications, bound above the sampled minimum: %d (largest %.2e); control without the sqrt(2) term: %d above'
      % (st['used'], st['lemma_viol'], st['lemma_worst'], st['ctrl_viol']))
print('cell_bounds: %d values of the lower bound of beta_j, above the sampled minimum: %d (largest %.2e)' % (st['n'], st['code_viol'], st['code_worst']))
print('TOTAL VIOLATIONS %d' % (st['lemma_viol'] + st['code_viol']))
