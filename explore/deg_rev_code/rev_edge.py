"""
Reviewer's edge cases for single cells: levels at which an upper radius is close to 0, at which an upper radius is
close to the lower radius, and at which a lower radius has just appeared.  The level z1 is found by bisection on
the radii that single_cell reports; the value is compared with the 40-digit summand Psi (rev_geom.psi) at the
same doubles.  Also point cells (h = 0), cells with both squares equal or mirrored, and squares that the unit
circle cuts.
Usage: python3 rev_edge.py <module dir> <npairs> [seed]
"""
import sys, math
moddir = sys.argv[1]; npairs = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 31337
sys.path.insert(0, moddir)
import numpy as np
import mpmath as mp
import verified_deg as V
import rev_geom as R
mp.mp.dps = 40
rng = np.random.default_rng(seed)
info = np.zeros(13)


def code(cell):
    kap, a1, a2, h, z1, tsh, gm, D0, D1 = cell
    v = V.single_cell(kap, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, info)
    return float(v), info.copy()


def bisect(cell, f, lo, hi):
    """largest z1 in [lo, hi] (to 60 halvings) with f(info) true, assuming f true at lo and false at hi"""
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        c2 = cell[:4] + (mid,) + cell[5:]
        v, inf = code(c2)
        if f(inf):
            lo = mid
        else:
            hi = mid
    return lo


stat = dict(n=0, pos=0, above=0, nan=0, tiny=0)
worst = 0.0
for it in range(npairs):
    cneg = it % 2 == 1
    kappa = 0.54 if cneg else 0.5
    k = int(rng.integers(3, 8)); h = 1.0 / (1 << k); n = 1 << k
    if it % 9 == 0:
        h = 0.0
    while True:
        i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
        u = rng.random()
        if u < 0.15:
            i2, j2 = i1, j1
        elif u < 0.3:
            i2, j2 = i1, -j1 - 1
        a1 = ((i1 + 0.5) / n, (j1 + 0.5) / n); a2 = ((i2 + 0.5) / n, (j2 + 0.5) / n)
        if math.hypot(*a1) < 1 + 1 / n and math.hypot(*a2) < 1 + 1 / n:
            break
    if cneg:
        ts = float(rng.choice([0.04, 0.01])); b = int(rng.integers(1, 12))
        D0 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * b) * ts)))
        D1 = float(V.dn(0.08 / V.up(V.up((2.0 * kappa) * (b - 1)) * ts))) if b > 1 else 1e300
        tsh = float(V.up(0.08 / V.dn(kappa * D0))); gm = 1
    else:
        D0 = 0.0; D1 = 1e300; tsh = 0.0; gm = 0
    base = (kappa, a1, a2, h, 0.0, tsh, gm, D0, D1)
    zs = []
    v0, inf0 = code(base)
    for j in range(3):
        if inf0[3 + j] > 0.0:
            # level at which ru_j reaches 0, then levels slightly below it
            zc = bisect(base, lambda inf, j=j: inf[12] != -1.0 and inf[3 + j] > 0.0, 0.0, 2.0)
            for d in (0.0, 1e-15, 1e-12, 1e-9, 1e-6, 1e-3):
                zs.append(max(zc - d, 0.0))
            # level at which ru_j - rl_j changes sign
            zc = bisect(base, lambda inf, j=j: inf[3 + j] >= inf[j] and inf[3 + j] > 0.0, 0.0, 2.0)
            for d in (0.0, 1e-14, 1e-10, 1e-6):
                zs.append(max(zc - d, 0.0))
        # level at which the lower disk j appears
        if inf0[j] == 0.0:
            zc = bisect(base, lambda inf, j=j: inf[j] == 0.0, 0.0, 2.0)
            for d in (0.0, 1e-15, 1e-12):
                zs.append(min(zc + d, 2.0)); zs.append(max(zc - d, 0.0))
    for z1 in zs:
        cell = base[:4] + (float(z1),) + base[5:]
        v, inf = code(cell)
        ps, P = R.psi(kappa, a1, a2, h, z1, tsh, D0, None if D1 >= 1e300 else D1, R.MP)
        stat['n'] += 1
        if v != v:
            stat['nan'] += 1
        if inf[12] == 2.0 and min(inf[3:6]) < 1e-6:
            stat['tiny'] += 1
        if v > 0:
            stat['pos'] += 1
        if mp.mpf(v) > ps * (1 + mp.mpf(10) ** -30) + mp.mpf(10) ** -40:
            stat['above'] += 1
            worst = max(worst, float(mp.mpf(v) - ps))
            if stat['above'] <= 8:
                print('  ABOVE', cell, repr(v), mp.nstr(ps, 20), inf.tolist())
print('edge cells: %d compared, %d with a positive code value, %d usable cells with an upper radius below 1e-6, code above Psi: %d (largest excess %.2e), NaN: %d'
      % (stat['n'], stat['pos'], stat['tiny'], stat['above'], worst, stat['nan']))
print('TOTAL VIOLATIONS %d' % (stat['above'] + stat['nan']))
