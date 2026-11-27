"""
Replays the random inputs of cert/regress_deg.py (archive bb121c29 of job bhh-deg-c08) and finds the union lines
whose radii depend on the rounding of numpy's Generator.uniform(0.2, 1.6): on this arm64 Mac the draw is
fused (one rounding of low + (high-low) U), on a platform without fused multiply-add it is rounded twice.
For each of the 12 union lines it prints whether a radius differs and the two enclosures of the union area.
Uses the decoded copy decoded/bhh_deg_c08_8c of the job archive.
"""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "decoded", "bhh_deg_c08_8c"))
import numpy as np
import verified_deg as V

rng = np.random.default_rng(20261124)
info = np.zeros(13)
count = 0
tries = 0
while count < 24 and tries < 100000:
    tries += 1
    cneg = (count % 2 == 1)
    kappa = 0.54 if cneg else 0.5
    k = 4 + (count % 4)
    h = 1.0 / (1 << k)
    n = 1 << k
    i1, j1, i2, j2 = (int(x) for x in rng.integers(-n, n, 4))
    a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h)
    a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h)
    z1 = float(int(rng.integers(1, 20))) * 0.01
    if cneg:
        b = int(rng.integers(4, 16))
        D0 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * b) * 0.01)))
        D1 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * (b - 1)) * 0.01)))
        tsh = float(V.up(0.08 / V.dn(kappa * D0)))
        gm = 1
    else:
        D0 = 0.0; D1 = 1e300; tsh = 0.0; gm = 0
    v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, info)
    if v <= 0.0:
        continue
    count += 1
print("single cells accepted:", count, "after", tries, "tries")
o2 = np.zeros(2); o3 = np.zeros(2)
nd = 0
for it in range(12):
    n = 2 + it % 3
    cx = np.zeros(n); cy = np.zeros(n); r = np.ones(n)
    st = rng.bit_generator.state
    cx[1:] = rng.uniform(-1, 1, n - 1); cy[1:] = rng.uniform(-1, 1, n - 1); r[1:] = rng.uniform(0.2, 1.6, n - 1)
    # replay the same three draws as plain uniforms U in [0, 1) and form the radii with two roundings
    rng2 = np.random.default_rng(); rng2.bit_generator.state = st
    u1 = rng2.random(n - 1); u2 = rng2.random(n - 1); u3 = rng2.random(n - 1)
    cx2 = np.zeros(n); cy2 = np.zeros(n); r2 = np.ones(n)
    cx2[1:] = [-1.0 + 2.0 * float(x) for x in u1]
    cy2[1:] = [-1.0 + 2.0 * float(x) for x in u2]
    rg = 1.6 - 0.2
    r2[1:] = [0.2 + rg * float(x) for x in u3]
    same_c = np.array_equal(cx, cx2) and np.array_equal(cy, cy2)
    same_r = np.array_equal(r, r2)
    ok = V.union_enclosure(cx, cy, r, n, o2)
    ok2 = V.union_enclosure(cx2, cy2, r2, n, o3)
    diff = not (o2[0] == o3[0] and o2[1] == o3[1])
    nd += diff
    print("union %2d n=%d centres equal: %s radii equal: %s | fused lo=%r hi=%r | two roundings lo=%r hi=%r | line differs: %s"
          % (it, n, same_c, same_r, float(o2[0]), float(o2[1]), float(o3[0]), float(o3[1]), diff))
print("union lines that differ between fused and two-rounding draws:", nd, "of 12")
