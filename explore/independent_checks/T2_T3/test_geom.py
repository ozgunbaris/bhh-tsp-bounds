"""
Tests of geom_mp.py: union areas by Green's theorem against vertical slicing (mpmath.quad), and exposed angles
against a direct count of covered directions on a fine grid of each circle.  Configurations: random disks with
centres at the vertices of random triangles (0,0), (1,0), z and radii between 0 and 2.5, plus nested, disjoint and
tangent cases.

    python3 test_geom.py [n_random]
"""
import sys, random
from mpmath import mp, mpf
from geom_mp import union_info, union_area_slice

mp.dps = 30
n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(20261125)
worst = mpf(0)
worst_cfg = None
for it in range(n):
    xi = mpf(rng.uniform(0.0, 0.5)); eta = mpf(rng.uniform(0.0, 0.9))
    cs = [(mpf(0), mpf(0)), (mpf(1), mpf(0)), (xi, eta)]
    m = rng.choice([2, 3])
    disks = [(cs[i][0], cs[i][1], mpf(rng.uniform(0.0, 2.5))) for i in range(m)]
    a1, _ = union_info(disks)
    a2 = union_area_slice(disks)
    err = abs(a1 - a2) / max(a2, mpf(1e-30))
    if err > worst:
        worst = err; worst_cfg = disks
print("random configurations:", n, " largest relative difference Green vs slices:", mp.nstr(worst, 5))
special = [
    [(0, 0, 1), (1, 0, 1)],                    # two crossing disks: lens 2pi/3 - sqrt(3)/2
    [(0, 0, 2), (1, 0, 0.5)],                  # nested
    [(0, 0, 0.4), (1, 0, 0.4)],                # disjoint
    [(0, 0, 0.5), (1, 0, 0.5)],                # tangent from outside
    [(0, 0, 1.5), (1, 0, 0.5)],                # tangent from inside
    [(0, 0, 1), (1, 0, 1), (0.5, 0.8, 0.3)],
    [(0, 0, 0.7), (1, 0, 0.7), (0.5, 0.3, 0.05)],   # small disk inside the lens
    [(0, 0, 0.6), (1, 0, 0.6), (0.5, 0.9, 0.62)],   # ring of three disks with a hole
]
for d in special:
    dd = [(mpf(a), mpf(b), mpf(r)) for (a, b, r) in d]
    a1, ex = union_info(dd)
    a2 = union_area_slice(dd)
    print("special", d, " Green", mp.nstr(a1, 25), " slices", mp.nstr(a2, 25), " diff", mp.nstr(abs(a1 - a2), 3))
lens = 2 * (mp.pi / 3) - mp.sqrt(3) / 2
a1, _ = union_info([(mpf(0), mpf(0), mpf(1)), (mpf(1), mpf(0), mpf(1))])
print("two unit disks at distance 1: union", mp.nstr(a1, 25), " expected", mp.nstr(2 * mp.pi - lens, 25))

# exposed angles: count directions on a grid of 20000 points per circle (open interiors of the other disks)
import math
worst_ang = 0.0
for it in range(60):
    xi = rng.uniform(0.0, 0.5); eta = rng.uniform(0.0, 0.9)
    cs = [(0.0, 0.0), (1.0, 0.0), (xi, eta)]
    disks = [(cs[i][0], cs[i][1], rng.uniform(0.05, 2.0)) for i in range(3)]
    _, ex = union_info([(mpf(a), mpf(b), mpf(r)) for (a, b, r) in disks])
    for i, (cx, cy, r) in enumerate(disks):
        N = 20000; cnt = 0
        for t in range(N):
            th = 2 * math.pi * (t + 0.5) / N
            px, py = cx + r * math.cos(th), cy + r * math.sin(th)
            if all((px - a) ** 2 + (py - b) ** 2 >= rr * rr for j, (a, b, rr) in enumerate(disks) if j != i):
                cnt += 1
        worst_ang = max(worst_ang, abs(cnt * 2 * math.pi / N - float(ex[i])))
print("exposed angles vs direction count on 20000 points: largest difference", worst_ang, "(grid step", 2 * math.pi / 20000, ")")
