"""check_spur_tables_6x8.py : the spur tables of job bhh-ub-s5a (h^2 = 5, Ng = 6, Ny = 8, ke = 2, E = 1,
c0 = 0.1, step = 0.01, K = 256), made by upper/spur/ub_classes.make_spur, against
  (1) my double-precision tables (my_chain.spur_tables) for all rows and all J,
  (2) 40-digit values (mpmath quadrature of the area) for 60 random (row, J) pairs: the engine entry must be
      at least the exact number, and at most a few doubles above it."""
import sys, math, random, numpy as np, mpmath as mp
sys.path.insert(0, '.')
import my_chain as mc
sys.path.insert(1, '../../upper/spur')
import ub_classes
h = math.sqrt(5.0)
Ng, Ny, ke, E, K = 6, 8, 2, 1, 256
cls = ub_classes.make_classes(h, Ng, Ny, 'eq', 'eq', sub=3, tail=12)
sp = ub_classes.make_spur(cls, 5, 2, E, ke, '0.1', '0.01', K)
print('engine spur rows', sp['nrow'])
C = mc.classes(h, Ng, Ny, 3, 12)
th, R, S = mc.spur_tables(C, ke, 0.1, 0.01, K, E)
tab = sp['tab']
def rowof(key):
    e = key[0]; gaps = key[1:-1]; b = key[-1]
    code = 0
    for g in gaps:
        code = code * Ng + g
    bidx = b if b < ke else ke + (Ny - 1 - b)
    return (sp['soff'][e] + code) * sp['nb'] + bidx
worst = 0.0; below = 0; n = 0
for key in R:
    row = rowof(key)
    for k, own in ((0, 1 - R[key]), (1, R[key]), (2, S[key])):
        d = tab[row, :, k] - own
        worst = max(worst, float(np.abs(d).max()))
        below += int(np.sum(d < -1e-14))
        n += d.size
print('(1) %d rows (mine %d), %d entries: largest |engine - mine| %.2e ; engine below mine by > 1e-14: %d'
      % (sp['nrow'], len(R), n, worst, below))
mp.mp.dps = 40
hm = mp.mpf(h)
def exact_R(key, J):
    e = key[0]; gaps = key[1:-1]; b = key[-1]
    t = [mp.mpf(i) * hm / Ny for i in range(Ny + 1)]
    q = [mp.mpf(0)] + [-mp.log(1 - mp.mpf(a) / Ng) / hm for a in range(1, Ng)]
    dr = mc.spur_dir(b, Ny, ke)
    cb = (t[b] + t[b + 1]) / 2
    o = cb if dr < 0 else hm - cb
    tau2 = (t[b + 1] - t[b]) ** 2 / 12
    def mom(a):
        if a == Ng - 1:
            return q[a] + 1 / hm, 1 / hm ** 2
        dd = q[a + 1] - q[a]; sa = mp.exp(-hm * q[a]); sb = mp.exp(-hm * q[a + 1])
        return q[a] + 1 / hm - dd * sb / (sa - sb), 1 / hm ** 2 - dd * dd * sa * sb / (sa - sb) ** 2
    thJ = mp.mpf('0.1') + J * mp.mpf('0.01')
    tot = mp.mpf(0); m_ = mp.mpf(0); v_ = mp.mpf(0)
    for p in range(e + 1):
        a = gaps[p]
        r2 = thJ ** 2 / 4 - v_ - tau2
        x1, x2, y1, y2 = m_, m_ + q[a], o, o + hm
        if a > 0 and r2 > x1 ** 2 + y1 ** 2:
            f = lambda u: min(max(mp.sqrt(max(r2 - u * u, 0)) - y1, 0), y2 - y1)
            pts = sorted(set([x1, x2] + [z for z in (mp.sqrt(max(r2 - y2 ** 2, 0)), mp.sqrt(max(r2 - y1 ** 2, 0))) if x1 < z < x2]))
            tot += mp.quad(f, pts)
        mu, va = mom(a)
        m_ += mu; v_ += va
    return 1 - mp.exp(-tot)
random.seed(3)
keys = list(R.keys())
mn, mx = math.inf, -math.inf
bad = 0
nzero = 0
for _ in range(60):
    key = random.choice(keys); J = random.randint(1, K)
    ex = exact_R(key, J)
    eng = tab[rowof(key), J, 1]
    if ex == 0:
        nzero += 1
        if not 0 <= eng <= 1e-50:
            bad += 1
        continue
    ulp = math.ulp(float(ex))
    dd = (mp.mpf(eng) - ex) / ulp
    mn, mx = min(mn, float(dd)), max(mx, float(dd))
    if mp.mpf(eng) < ex:
        bad += 1
    eng0 = tab[rowof(key), J, 0]
    if mp.mpf(eng0) < 1 - ex:
        bad += 1
print('(2) 60 random (row, J): engine R_J upper end minus exact value in units of one double: [%.2f, %.2f]; '
      'entries below the exact value (R_J or 1 - R_J) or zero cases above 1e-50: %d; cases with exact R_J = 0: %d' % (mn, mx, bad, nzero))
