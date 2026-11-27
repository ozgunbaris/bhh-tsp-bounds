"""
Reviewer's test of verified_deg.union_enclosure against 40-digit areas (inclusion and exclusion over
intersections of disks, rev_geom.py).  Random and degenerate configurations.
Usage: python3 rev_union.py <module dir> <nrandom> [seed] [cross]
"""
import sys
moddir = sys.argv[1]
nrand = int(sys.argv[2])
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 5150
cross = len(sys.argv) > 4
sys.path.insert(0, moddir)
import numpy as np
import mpmath as mp
import verified_deg as V
from rev_geom import MP, union_area
mp.mp.dps = 40
rng = np.random.default_rng(seed)
TOL = mp.mpf(10) ** -30

cfgs = []       # (label, [(x, y, r), ...])
# ---- degenerate configurations with dyadic data
cfgs.append(('concentric different', [(0, 0, 1), (0, 0, 0.5)]))
cfgs.append(('concentric equal', [(0, 0, 1), (0, 0, 1)]))
cfgs.append(('concentric equal + third', [(0.25, 0.5, 0.75), (0.25, 0.5, 0.75), (0, 0, 1)]))
cfgs.append(('tangent outside', [(0, 0, 1), (2, 0, 1)]))
cfgs.append(('tangent inside', [(0, 0, 1), (0.5, 0, 0.5)]))
cfgs.append(('tangent inside 2', [(0, 0, 1), (0.25, 0, 0.75), (-0.5, 0, 0.5)]))
cfgs.append(('disjoint', [(0, 0, 1), (3, 0, 1), (0, 3, 0.5)]))
cfgs.append(('four circles through (0,+-1)', [(0, 0, 1), (0.75, 0, 1.25), (-0.75, 0, 1.25), (1.875, 0, 2.125)]))
cfgs.append(('three circles through (0,+-1)', [(0, 0, 1), (0.75, 0, 1.25), (-0.75, 0, 1.25)]))
cfgs.append(('three circles through (0,+-1) b', [(0, 0, 1), (0.75, 0, 1.25), (1.875, 0, 2.125)]))
cfgs.append(('three circles through one point', [(0, 0, 1), (2, 0, 1), (1, 1, 1)]))
cfgs.append(('three circles through one point b', [(0, 0, 1), (1, 1, 1), (1, -1, 1)]))
cfgs.append(('four circles through one point', [(0, 0, 1), (1, 1, 1), (1, -1, 1), (2, 0, 1)]))
cfgs.append(('square of unit circles', [(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)]))
cfgs.append(('collinear equal', [(0, 0, 1), (0.5, 0, 1), (1, 0, 1), (1.5, 0, 1)]))
cfgs.append(('collinear nested', [(0, 0, 1), (0.25, 0, 0.5), (0.5, 0, 1), (1, 0, 0.25)]))
cfgs.append(('mirror pair', [(0, 0, 1), (0.5, 0.5, 0.75), (0.5, -0.5, 0.75), (1, 0, 0.5)]))
cfgs.append(('mirror pair b', [(0, 0, 1), (0.25, 0.75, 1.0), (0.25, -0.75, 1.0), (1, 0, 1.25)]))
cfgs.append(('disk covered by two others', [(0, 0, 1), (-0.5, 0, 1), (0.5, 0, 1), (0, 0, 0.5)]))
cfgs.append(('small disk on a crossing', [(0, 0, 1), (1, 0, 1), (0.5, 0.875, 0.125)]))
cfgs.append(('huge and tiny', [(0, 0, 1), (0, 0.5, 1e-6), (1, 0, 1e3)]))
cfgs.append(('tiny on the circle', [(0, 0, 1), (1, 0, 1e-9)]))
cfgs.append(('tiny on a crossing of two', [(0, 0, 1), (1, 0, 1), (0.5, 0.8660254037844386, 1e-9)]))
# ---- configurations of the runs: B(o,1), a disk at (1,0), disks at centres of squares
for k in (3, 4, 5, 6):
    h = 1.0 / (1 << k); n = 1 << k
    for it in range(60):
        i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
        a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h)
        a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h) if it % 3 else (a1[0], -a1[1])
        r1 = float(rng.uniform(0.05, 2.2)); r2 = r1 if it % 3 == 0 else float(rng.uniform(0.05, 2.2))
        cfgs.append(('run-like', [(0, 0, 1), (a1[0], a1[1], r1), (a2[0], a2[1], r2), (1, 0, float(rng.uniform(0.05, 2.5)))]))
# ---- near-degenerate: perturb the dyadic degenerate cases by a few ulp
base = list(cfgs[:23])
for lab, ds in base:
    for rep in range(6):
        nd = []
        for (x, y, r) in ds:
            r2 = float(r)
            for _ in range(int(rng.integers(0, 4))):
                r2 = float(np.nextafter(r2, r2 + (1 if rng.random() < 0.5 else -1)))
            nd.append((x, y, r2))
        cfgs.append((lab + ' perturbed', nd))
# ---- random
for it in range(nrand):
    n = 2 + it % 3
    ds = [(0.0, 0.0, 1.0)] if it % 2 else []
    while len(ds) < n:
        sc = 10.0 ** rng.uniform(-2, 0.4)
        ds.append((float(rng.uniform(-1.3, 1.3)), float(rng.uniform(-1.3, 1.3)), float(sc * rng.uniform(0.05, 1))))
    cfgs.append(('random', ds))

out = np.zeros(2)
stat = {}
bad = 0
if cross:
    import test_cells_mp as T
for lab, ds in cfgs:
    n = len(ds)
    cx = np.array([float(d[0]) for d in ds]); cy = np.array([float(d[1]) for d in ds]); r = np.array([float(d[2]) for d in ds])
    ok = V.union_enclosure(cx, cy, r, n, out)
    key = lab.split(' perturbed')[0] if 'perturbed' not in lab else 'perturbed'
    key = lab if lab in ('random', 'run-like') else ('perturbed' if 'perturbed' in lab else 'degenerate')
    st = stat.setdefault(key, dict(n=0, fail=0, bad=0, wmax=0.0))
    st['n'] += 1
    if not ok:
        st['fail'] += 1
        print('  no enclosure for', lab, ds)
        continue
    mds = [(mp.mpf(float(d[0])), mp.mpf(float(d[1])), mp.mpf(float(d[2]))) for d in ds]
    A = union_area(mds, MP)
    if cross:
        A2 = T.union_mp(mds)
        if abs(A - A2) > TOL:
            print('  CROSS-CHECK DIFFERENCE between the two 40-digit methods', lab, ds, mp.nstr(A - A2, 5))
            st['bad'] += 1; bad += 1
    if not (mp.mpf(out[0]) <= A + TOL and A - TOL <= mp.mpf(out[1])) or np.isnan(out[0]) or np.isnan(out[1]):
        st['bad'] += 1; bad += 1
        if bad <= 12:
            print('  VIOLATION', lab, ds, repr(out[0]), repr(out[1]), mp.nstr(A, 25))
    st['wmax'] = max(st['wmax'], out[1] - out[0])
for key, st in stat.items():
    print('%-12s configurations %6d  no enclosure %d  violations %d  largest width %.3e' % (key, st['n'], st['fail'], st['bad'], st['wmax']))
print('TOTAL VIOLATIONS %d' % bad)
