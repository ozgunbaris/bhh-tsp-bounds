"""
Reviewer's comparison of single cells of verified_deg.py with the cell summand Psi of the draft at 40 digits.

  python3 rev_cells.py gen <module dir> <tag> <kappa> <c> <npos> <nany> <npoint> <seed>   writes cells_<tag>.json
  python3 rev_cells.py cmp <module dir> <tag>                                               compares

gen draws cells as the runs produce them (squares of side 2^-k in the unit disk, level edges i*step, for c < 0
the bins and shifts of pair_cell_value), keeps npos cells for which the module gives a positive value, nany cells
without any filter and npoint point cells (h = 0), and stores the 40-digit value of Psi from rev_geom.psi.
cmp evaluates single_cell of the given module on the stored cells and checks  value <= Psi.
"""
import sys, json, math, time
mode = sys.argv[1]
moddir = sys.argv[2]
tag = sys.argv[3]
sys.path.insert(0, moddir)
import numpy as np
import mpmath as mp
import verified_deg as V
import rev_geom as R
mp.mp.dps = 40
info = np.zeros(13)
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
fn = HERE + '/cells_%s.json' % tag


def code_value(cell):
    kappa, a1, a2, h, z1, tsh, gm, D0, D1 = cell
    v = V.single_cell(kappa, a1[0], a1[1], a2[0], a2[1], h, z1, tsh, gm, D0, D1, info)
    return float(v), [float(x) for x in info]


if mode == 'gen':
    kappa = float(sys.argv[4]); c = float(sys.argv[5]); npos = int(sys.argv[6]); nany = int(sys.argv[7]); npoint = int(sys.argv[8])
    rng = np.random.default_rng(int(sys.argv[9]))
    cells = []

    def draw(point):
        if point:
            h = 0.0
            while True:
                a1 = (float(rng.uniform(-1, 1)), float(rng.uniform(-1, 1))); a2 = (float(rng.uniform(-1, 1)), float(rng.uniform(-1, 1)))
                if math.hypot(*a1) < 1 and math.hypot(*a2) < 1:
                    break
            z1 = float(rng.uniform(0.0, 0.3))
        else:
            k = int(rng.integers(3, 8))
            h = 1.0 / (1 << k); n = 1 << k
            while True:
                i1, j1, i2, j2 = (int(v) for v in rng.integers(-n, n, 4))
                u = rng.random()
                if u < 0.04:
                    i2, j2 = i1, j1                    # the same square
                elif u < 0.08:
                    i2, j2 = i1, -j1 - 1               # the mirror image
                elif u < 0.3:
                    i2 = i1 + int(rng.integers(-3, 4)); j2 = j1 + int(rng.integers(-3, 4))     # near squares
                a1 = ((i1 + 0.5) * h, (j1 + 0.5) * h); a2 = ((i2 + 0.5) * h, (j2 + 0.5) * h)
                if math.hypot(*a1) < 1 + h and math.hypot(*a2) < 1 + h:
                    break
            step = float(rng.choice([0.02, 0.01, 0.005]))
            z1 = int(rng.integers(1, int(round(0.3 / step)) + 1)) * step
        if c < 0.0:
            ts = float(rng.choice([0.04, 0.02, 0.01, 0.005]))
            b = int(rng.integers(1, int(0.3 / ts) + 2))
            D0 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * b) * ts)))
            D1 = float(V.dn(-c / V.up(V.up((2.0 * kappa) * (b - 1)) * ts))) if b > 1 else 1e300
            tsh = float(V.up(-c / V.dn(kappa * D0)))
            gm = 1
        else:
            D0 = 0.0; D1 = 1e300; tsh = 0.0; gm = 0
        return (kappa, a1, a2, h, z1, tsh, gm, D0, D1)

    t0 = time.time()
    for kind, target in (('pos', npos), ('any', nany), ('point', npoint)):
        got = 0
        while got < target:
            cell = draw(kind == 'point')
            v, inf = code_value(cell)
            if kind in ('pos', 'point') and not (v > 0.0):
                continue
            kap, a1, a2, h, z1, tsh, gm, D0, D1 = cell
            val, P = R.psi(kap, a1, a2, h, z1, tsh, D0, None if D1 >= 1e300 else D1, R.MP)
            cells.append(dict(kind=kind, cell=cell, psi=mp.nstr(val, 36), usable=bool(P['usable']),
                              r=[None if x is None else mp.nstr(x, 20) for x in P['r']], rbar=[mp.nstr(x, 20) for x in P['rbar']],
                              k=P['k'], kbar=P['kbar']))
            got += 1
        print(kind, got, 'cells, %.0f s' % (time.time() - t0), flush=True)
    json.dump(cells, open(fn, 'w'))
    sys.exit(0)

cells = json.load(open(fn))
stat = {}
bad = 0
for e in cells:
    kap, a1, a2, h, z1, tsh, gm, D0, D1 = e['cell']
    cell = (kap, tuple(a1), tuple(a2), h, z1, tsh, gm, D0, D1)
    v, inf = code_value(cell)
    ps = mp.mpf(e['psi'])
    st = stat.setdefault(e['kind'], dict(n=0, pos=0, above=0, vs=0.0, ps=0.0, maxrel=0.0, minrel=9.0, kdiff=0, nan=0))
    st['n'] += 1
    if v != v:
        st['nan'] += 1; bad += 1
    if mp.mpf(v) > ps * (1 + mp.mpf(10) ** -30) + mp.mpf(10) ** -40:
        st['above'] += 1; bad += 1
        if bad <= 10:
            print('  ABOVE', e['kind'], cell, repr(v), e['psi'])
    if ps > 0:
        st['pos'] += 1
        st['vs'] += v; st['ps'] += float(ps)
        rel = float((ps - mp.mpf(v)) / ps)
        st['maxrel'] = max(st['maxrel'], rel); st['minrel'] = min(st['minrel'], rel)
    if e['usable'] and inf[12] == 2.0:
        if [int(x) for x in inf[6:9]] != e['k'] or [int(x) for x in inf[9:12]] != e['kbar']:
            st['kdiff'] += 1
for kind, st in stat.items():
    print('%-5s cells %5d  Psi > 0: %5d  code above Psi: %d  NaN: %d  count limits differ: %d  sum code / sum Psi = %.15f  relative gap min %.2e max %.2e'
          % (kind, st['n'], st['pos'], st['above'], st['nan'], st['kdiff'], st['vs'] / st['ps'] if st['ps'] else float('nan'), st['minrel'], st['maxrel']))
print('TOTAL VIOLATIONS %d' % bad)
