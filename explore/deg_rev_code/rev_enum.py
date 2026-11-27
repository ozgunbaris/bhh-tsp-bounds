"""
Reviewer's enumeration of the sum (Mcells) of the draft, without the symmetries and without early exits:
all ordered pairs of squares of the whole unit disk with weights w(A) in exact rational arithmetic, all level
cells, all size bins up to a shift of 2.6, each cell value from verified_deg.single_cell.  The sum is formed in
exact rational arithmetic and compared with verified_deg.M_lower (which uses the symmetries, early exits and
a parallel loop).  The script also checks, in exact arithmetic, that the bins are disjoint and that the shift
of a bin is at least -c/(kappa D) on the bin, and it compares the list of squares and weights with disk_cells.

Usage: python3 rev_enum.py <module dir> <kappa> <c> <k> <step> <zmax> <tstep>
"""
import sys, math, time
from fractions import Fraction as Fr
moddir = sys.argv[1]
kappa = float(sys.argv[2]); c = float(sys.argv[3]); k = int(sys.argv[4]); zs = float(sys.argv[5]); zm = float(sys.argv[6]); ts = float(sys.argv[7])
sys.path.insert(0, moddir)
import numpy as np
import verified_deg as V

n = 1 << k
h = Fr(1, n)
# ---- squares of the whole disk and weights, exact
sq = []
for j in range(-n, n):
    for i in range(-n, n):
        x0, x1, y0, y1 = i * h, (i + 1) * h, j * h, (j + 1) * h
        far = max(x0 * x0, x1 * x1) + max(y0 * y0, y1 * y1)
        if far <= 1:
            w = h * h
        else:
            hs = h / 8
            m = 0
            for a in range(8):
                for b in range(8):
                    u0, u1, v0, v1 = x0 + a * hs, x0 + (a + 1) * hs, y0 + b * hs, y0 + (b + 1) * hs
                    if max(u0 * u0, u1 * u1) + max(v0 * v0, v1 * v1) <= 1:
                        m += 1
            w = m * hs * hs
        if w > 0:
            sq.append((float((x0 + x1) / 2), float((y0 + y1) / 2), w))
area = sum(s[2] for s in sq)
print('squares of the whole disk with positive weight: %d, total weight %.12f (pi = %.12f)' % (len(sq), float(area), math.pi))
# ---- comparison with disk_cells (upper half)
cx, cy, wa = V.disk_cells(k)
mine = sorted((s[0], s[1], float(s[2])) for s in sq if s[1] > 0)
theirs = sorted(zip(cx.tolist(), cy.tolist(), wa.tolist()))
print('upper half: %d squares in disk_cells, %d in the exact list, identical lists and weights: %s; lower half is the mirror image: %s'
      % (len(theirs), len(mine), mine == theirs, sorted((s[0], -s[1], float(s[2])) for s in sq if s[1] < 0) == mine))
# ---- levels
q1 = zm / zs
i1 = int(round(q1))
ze = [i * zs for i in range(0, i1 + 1)]
assert all(ze[i + 1] > ze[i] for i in range(i1))
# ---- bins
bins = []
if c < 0.0:
    Dup = None
    b = 1
    while True:
        Dlo = float(V.dn(-c / V.up(V.up((2.0 * kappa) * b) * ts)))
        tsh = float(V.up(-c / V.dn(kappa * Dlo)))
        # exact checks
        assert Dlo > 0 and (Dup is None or Dlo < Dup), 'bins not decreasing'
        assert Fr(tsh) * Fr(kappa) * Fr(Dlo) >= Fr(-c), 'shift too small'
        bins.append((Dlo, 1e300 if Dup is None else Dup, tsh))
        if tsh > 2.6:
            break
        Dup = Dlo
        b += 1
    print('bins: %d, first lower edge %r, last lower edge %r, last shift %r; disjoint and shifts valid (exact check)' % (len(bins), bins[0][0], bins[-1][0], bins[-1][2]))
else:
    bins = [(0.0, 1e300, 0.0)]
gm = 1 if c < 0.0 else 0
info = np.zeros(13)
tot = Fr(0)
rep = Fr(0)                      # the same cell values in the order of M_lower: representatives times 4 or 2
order = {(x, y): i for i, (x, y) in enumerate(zip(cx.tolist(), cy.tolist()))}
ncall = 0; npos = 0
t0 = time.time()
hf = float(h)
for (x1, y1, w1) in sq:
    for (x2, y2, w2) in sq:
        ww = w1 * w2
        acc = Fr(0)
        for l in range(i1):
            dz = Fr(ze[l + 1]) - Fr(ze[l])
            for (D0, D1, tsh) in bins:
                v = V.single_cell(kappa, x1, y1, x2, y2, hf, ze[l + 1], tsh, gm, D0, D1, info)
                ncall += 1
                if v > 0.0:
                    npos += 1
                    acc += dz * Fr(v)
        tot += ww * acc
        if y1 > 0:
            ia = order[(x1, y1)]; ib = order[(x2, abs(y2))]
            if ib >= ia:
                rep += ww * acc * (4 if ib > ia else 2)
val = float(tot) * math.pi * kappa / 2
print('enumerated sum: %r  (calls %d, positive cells %d, %.0f s)' % (val, ncall, npos, time.time() - t0), flush=True)
st = np.zeros(3)
vm = V.M_lower(kappa, c, k, np.array(ze), ts if c < 0 else 0.0, 0, -1, st)
print('M_lower:        %r  (events %d, positive %d)' % (vm, int(st[0]), int(st[1])))
print('M_lower - enumerated sum, relative: %.3e   (size of the enclosure widths; the four images of a pair have different rounded values)' % ((vm - val) / val if val > 0 else 0.0))
valrep = float(rep) * math.pi * kappa / 2
print('sum over the representatives of M_lower with factors 4 and 2, exact arithmetic: %r; M_lower minus this sum, relative: %.3e (must be <= 0, size of rounding)'
      % (valrep, (vm - valrep) / valrep if valrep > 0 else 0.0))
# ---- ranges of first squares
nc = int(st[2])
rng = np.random.default_rng(k * 1000 + int(1000 * kappa))
ok = True
for rep in range(3):
    cuts = sorted(set([0, nc] + [int(x) for x in rng.integers(1, nc, 3)]))
    parts = [V.M_lower(kappa, c, k, np.array(ze), ts if c < 0 else 0.0, cuts[i], cuts[i + 1], st) for i in range(len(cuts) - 1)]
    s = math.fsum(parts)
    print('ranges %s: sum %r, relative difference to the whole run %.2e' % (cuts, s, (s - vm) / vm if vm > 0 else 0.0))
# clamps of the range arguments
print('range arguments: (5,5) -> %r, (7,3) -> %r, (-4,nc+9) equals whole: %s, (nc, -1) -> %r' % (
    V.M_lower(kappa, c, k, np.array(ze), ts if c < 0 else 0.0, 5, 5, st), V.M_lower(kappa, c, k, np.array(ze), ts if c < 0 else 0.0, 7, 3, st),
    V.M_lower(kappa, c, k, np.array(ze), ts if c < 0 else 0.0, -4, nc + 9, st) == vm, V.M_lower(kappa, c, k, np.array(ze), ts if c < 0 else 0.0, nc, -1, st)))
