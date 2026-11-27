"""
classes_check.py  (independent check of the upper bound)

Class data and spur tables written from Sections 10.2 (classes, sub-classes, grids of the computations,
Lemma on the moments of a truncated exponential law), 10.4 (the cost bound Xi) and 10.8 (spur classes,
bound costs, R_J and Theta_J) of paper/bhh_bounds.tex.  All numbers are enclosed with ivfix.py (exact
dyadic intervals with 320 bits) and rounded outward to doubles only at the end.

Exact data.  h is a double, so h and h^2 are rational.  The survival values s = e^{-h q} of all class and
sub-class boundaries are rational by the grid formulas:
    bounded class a < Ng-1 :  s_{a,i} = (1 - a/Ng) - (1/Ng) i/m,        i = 0..m
    last class a = Ng-1    :  s_{a,j} = (1/Ng)(1 - j/T)^3, j = 0..T-1, and s_{a,T} = 0  (T >= 1)
                              (T = 0: divided like a bounded class, with s = 0 at the end)
so p_a, omega_{a,i}, the height midpoints c_{b,u} and the height variances are exact rationals.  Only the
boundaries q = -ln(s)/h and the moments need the logarithm, and the spur tables need exp, sqrt and asin.

Moments (Lemma 'Moments of a truncated exponential law'), with d = q' - q = ln(s/s')/h:
    mu = q + 1/h - d s'/(s - s'),  var = 1/h^2 - d^2 s s'/(s - s')^2,   and q + 1/h, 1/h^2 if s' = 0.

Area of {(x, y) in [x1, x2] x [y1, y2] : x^2 + y^2 <= r^2}.  This module does not use the formula of Lemma
'Area of a rectangle inside a disk'.  It uses inclusion and exclusion over four quadrant rectangles,
    area = G(x2, y2) - G(x1, y2) - G(x2, y1) + G(x1, y1),
    G(X, Y) = area{(x, y) in [0, X] x [0, Y] : x^2 + y^2 <= r^2}
            = Y xc + Fp(X') - Fp(xc),  X' = min(X, r),  xc = min(sqrt((r^2 - Y^2)_+), X'),
    Fp(t)   = int_0^t sqrt(r^2 - s^2) ds = (t sqrt(r^2 - t^2) + r^2 asin(t/r))/2,  0 <= t <= r,
because for 0 <= x <= X' the column of the quadrant rectangle inside the disk has the height
min(Y, sqrt(r^2 - x^2)), which equals Y exactly for x <= sqrt((r^2 - Y^2)_+).
"""
import math
from fractions import Fraction as Fr

import ivfix as F
from ivfix import Iv


def nearest_double_sqrt(H2):
    """the double nearest to sqrt(H2) for a positive rational H2 (ties cannot occur for these inputs)"""
    x = math.sqrt(float(H2))
    c = [math.nextafter(math.nextafter(x, 0), 0), math.nextafter(x, 0), x, math.nextafter(x, math.inf),
         math.nextafter(math.nextafter(x, math.inf), math.inf)]
    best = None
    for k in range(len(c)):
        lo = (Fr(c[k - 1]) + Fr(c[k])) / 2 if k > 0 else None
        hi = (Fr(c[k]) + Fr(c[k + 1])) / 2 if k + 1 < len(c) else None
        if (lo is None or lo * lo < H2) and (hi is None or H2 < hi * hi):
            best = c[k]
    if best is None or best in (c[0], c[-1]):
        raise AssertionError('nearest double of the square root not found')
    return best


def dirn(b, Ny, ke):
    """direction of a height class (Section 10.8): -1 for b < ke, +1 for b >= Ny - ke, 0 otherwise"""
    if b < ke:
        return -1
    if b >= Ny - ke:
        return 1
    return 0


class Classes:
    """all class data of one grid, as exact rationals and as enclosures"""

    def __init__(self, h2, Ng, Ny, m, T):
        self.H2in = Fr(float(h2))                 # the runner parses --h2 as a double
        self.h = nearest_double_sqrt(self.H2in)
        H = Fr(self.h)
        self.H = H
        self.Ng, self.Ny, self.m, self.T = Ng, Ny, m, T
        # survival values of the class boundaries
        S = [1 - Fr(a, Ng) for a in range(Ng)] + [Fr(0)]
        self.S = S
        self.p = [S[a] - S[a + 1] for a in range(Ng)]
        self.pi = [Fr(1, Ny)] * Ny               # t_b = b h/Ny: (t_{b+1} - t_b)/h = 1/Ny exactly
        # sub-class survival values
        self.ssub = []
        for a in range(Ng):
            if a < Ng - 1 or T == 0:
                s = [S[a] - (S[a] - S[a + 1]) * Fr(i, m) for i in range(m + 1)]
            else:
                s = [S[a] * (1 - Fr(j, T)) ** 3 for j in range(T)] + [Fr(0)]
            self.ssub.append(s)
        self.nsub = [len(s) - 1 for s in self.ssub]
        self.omega = [[(s[i] - s[i + 1]) / self.p[a] for i in range(len(s) - 1)] for a, s in enumerate(self.ssub)]
        for a in range(Ng):
            assert sum(self.omega[a]) == 1 and all(o > 0 for o in self.omega[a])
        # enclosures of the boundaries q = -ln(s)/h and of the moments
        self.Hi = Iv.exact(H)
        self.invH = Iv.exact(1 / H)
        self.invH2 = Iv.exact(1 / (H * H))
        self._qcache = {}
        self.mu_sub = [[self.moments(s[i], s[i + 1])[0] for i in range(len(s) - 1)] for s in self.ssub]
        self.var_sub = [[self.moments(s[i], s[i + 1])[1] for i in range(len(s) - 1)] for s in self.ssub]
        self.q_cls = [self.q_of(S[a]) for a in range(Ng)]              # lower boundaries q_a (q_0 = 0)
        self.mu_cls = [self.moments(S[a], S[a + 1])[0] for a in range(Ng)]
        self.var_cls = [self.moments(S[a], S[a + 1])[1] for a in range(Ng)]
        # heights (exact): class width h/Ny, sub-class width h/(Ny m)
        self.tb = [H * b / Ny for b in range(Ny + 1)]
        self.cmid = [[self.tb[b] + (u + Fr(1, 2)) * (self.tb[b + 1] - self.tb[b]) / m for u in range(m)]
                     for b in range(Ny)]
        self.tau2 = [(self.tb[b + 1] - self.tb[b]) ** 2 / (12 * m * m) for b in range(Ny)]
        self.tau2_cls = [(self.tb[b + 1] - self.tb[b]) ** 2 / 12 for b in range(Ny)]

    def q_of(self, s):
        """enclosure of q = -ln(s)/h for a rational survival value 0 < s <= 1"""
        if s not in self._qcache:
            self._qcache[s] = Iv(0, 0) if s == 1 else (-F.log_exact(s)) / self.Hi
        return self._qcache[s]

    def moments(self, s, s2):
        """enclosures of the mean and the variance of G given q <= G < q' (survival values s > s2 >= 0)"""
        q = self.q_of(s)
        if s2 == 0:
            return q + self.invH, self.invH2
        d = F.log_exact(s / s2) / self.Hi                      # d = q' - q = ln(s/s')/h
        rho = s2 / (s - s2)                                    # exact
        mu = q + self.invH - d * Iv.exact(rho)
        var = self.invH2 - d.sqr() * Iv.exact(s * s2 / (s - s2) ** 2)
        if var.hi < 0 or mu.hi < 0:
            raise AssertionError('negative moment')
        var = var.pos()                                       # the exact variance is positive
        return mu, var

    # ------------------------------------------------------------------ doubles for the cost tables
    def cost_inputs(self, lower=False):
        """upper doubles (lower=False) or lower doubles (lower=True) of mu, var, omega of the sub-classes,
        of H(b,u,b',v) = (c_{b,u} - c_{b',v})^2 + tau_b^2 + tau_{b'}^2, of 1/m^2 and of p_a pi_b"""
        Ng, Ny, m = self.Ng, self.Ny, self.m
        rnd = F.double_down if lower else F.double_up
        ivr = (lambda x: max(0.0, F.iv_down(x))) if lower else F.iv_up
        ms = max(self.nsub)
        mu = [[0.0] * ms for _ in range(Ng)]
        sg = [[0.0] * ms for _ in range(Ng)]
        om = [[0.0] * ms for _ in range(Ng)]
        for a in range(Ng):
            for i in range(self.nsub[a]):
                mu[a][i] = ivr(self.mu_sub[a][i])
                sg[a][i] = ivr(self.var_sub[a][i])
                om[a][i] = rnd(self.omega[a][i])
        Hq = [[[[0.0] * m for _ in range(Ny)] for _ in range(m)] for _ in range(Ny)]
        for b in range(Ny):
            for u in range(m):
                for b2 in range(Ny):
                    for v in range(m):
                        ex = (self.cmid[b][u] - self.cmid[b2][v]) ** 2 + self.tau2[b] + self.tau2[b2]
                        Hq[b][u][b2][v] = rnd(ex)
        wm2 = rnd(Fr(1, m * m))
        wab = [rnd(self.p[a] * self.pi[b]) for a in range(Ng) for b in range(Ny)]
        return dict(nsub=list(self.nsub), mu=mu, sg=sg, om=om, H=Hq, wm2=wm2, wab=wab)


# ====================================================================== areas
def _Fp(t, r2, r):
    """enclosure of int_0^t sqrt(r^2 - s^2) ds for 0 <= t <= r (exact t, r); intervals t, r2 = r^2, r"""
    root = (r2 - t.sqr()).pos().sqrt()            # the exact r^2 - t^2 is >= 0
    z = t / r                                     # the exact t/r lies in [0, 1]; asin_iv clips the ends
    return (t * root + r2 * F.asin_iv(z)).divint(2)


def quad_area(X, Y, r2, r):
    """G(X, Y) = area of {(x, y) in [0, X] x [0, Y] : x^2 + y^2 <= r^2} for X, Y >= 0 and r^2 > 0"""
    Xp = F.imin(X, r)
    xc = F.imin((r2 - Y.sqr()).pos().sqrt(), Xp)
    return Y * xc + _Fp(Xp, r2, r) - _Fp(xc, r2, r)


def rect_disk_area(x1, x2, y1, y2, r2, gcache=None, gkey=None):
    """enclosure of the area of {(x, y) in [x1, x2] x [y1, y2] : x^2 + y^2 <= r^2}, 0 <= x1 <= x2, 0 < y1 < y2.
    gcache/gkey: optional cache for the two terms G(x1, y2) and G(x1, y1), which depend on x1 only."""
    if (r2 - x1.sqr() - y1.sqr()).hi <= 0:        # every point of the rectangle has x^2 + y^2 >= x1^2 + y1^2 >= r^2
        return Iv(0, 0)
    full = (x2 - x1) * (y2 - y1)
    if (r2 - x2.sqr() - y2.sqr()).lo >= 0:        # the far corner lies in the disk, so the whole rectangle does
        return full
    if r2.lo <= 0:
        raise ValueError('r^2 not proven positive in the general case')
    r = r2.sqrt()
    if gcache is not None and gkey in gcache:
        g1 = gcache[gkey]
    else:
        g1 = quad_area(x1, y2, r2, r) - quad_area(x1, y1, r2, r)
        if gcache is not None:
            gcache[gkey] = g1
    A = quad_area(x2, y2, r2, r) - quad_area(x2, y1, r2, r) - g1
    return F.intersect(A, Iv(0, full.hi))


# ====================================================================== spur tables
def spur_rows(cl, d, E, ke):
    """the rows rho = (e; a_1, ..., a_{e+1}; b) in the order used by the checker:
    for every b with dir(b) != 0 (increasing b), e = 0..E, (a_1, ..., a_{e+1}) in lexicographic order.
    Returns the list of rows and rowbase[b][e] (-1 for dir(b) = 0)."""
    Ng, Ny = cl.Ng, cl.Ny
    rows = []
    rowbase = [[-1] * (E + 1) for _ in range(Ny)]
    for b in range(Ny):
        if dirn(b, Ny, ke) == 0:
            continue
        for e in range(E + 1):
            rowbase[b][e] = len(rows)
            n = Ng ** (e + 1)
            for t in range(n):
                digs = []
                x = t
                for _ in range(e + 1):
                    digs.append(x % Ng)
                    x //= Ng
                digs.reverse()                     # a_1 is the most significant digit
                rows.append((e, tuple(digs), b))
    return rows, rowbase


def spur_tables(cl, d, E, ke, c0, step, K, verbose=False):
    """upper doubles R0[row][J] >= 1 - R_J, R1[row][J] >= R_J and TH[row][J] >= Theta_J for J = 0..K, and the
    nearest doubles of the thresholds (used only to choose J).  Also returns the exact lower and upper ends."""
    import time
    t0 = time.time()
    Ng, Ny = cl.Ng, cl.Ny
    c0 = Fr(c0)
    step = Fr(step)
    theta = [c0 + j * step for j in range(K + 1)]          # theta[0] unused
    rows, rowbase = spur_rows(cl, d, E, ke)
    Hh = cl.H
    area_cache = {}
    gcache = {}
    R0 = []
    R1 = []
    TH = []
    LO = []
    stats = dict(zero=0, full=0, general=0)
    for (e, digs, b) in rows:
        if dirn(b, Ny, ke) == -1:
            ob = (cl.tb[b] + cl.tb[b + 1]) / 2
        else:
            ob = Hh - (cl.tb[b] + cl.tb[b + 1]) / 2
        y1 = Iv.exact(ob)
        y2 = Iv.exact(ob + Hh)
        tau2 = cl.tau2_cls[b]
        Rj = [Iv(0, 0)]
        for J in range(1, K + 1):
            tot = Iv(0, 0)
            mp = Iv(0, 0)
            vp = Iv(0, 0)
            for p in range(e + 1):
                ap = digs[p]                                   # class a_{p+1} of the gap of the piece
                key = (b, J, digs[:p], ap)
                if key not in area_cache:
                    if ap == 0:                                # D_0 is empty
                        A = Iv(0, 0)
                        stats['zero'] += 1
                    else:
                        r2 = Iv.exact(theta[J] ** 2 / 4 - tau2) - vp
                        x1 = mp
                        x2 = mp + cl.q_cls[ap]
                        A = rect_disk_area(x1, x2, y1, y2, r2, gcache, (b, J, digs[:p]))
                        full = (x2 - x1) * (y2 - y1)
                        if A.hi == 0:
                            stats['zero'] += 1
                        elif A.lo == full.lo and A.hi == full.hi:
                            stats['full'] += 1
                        else:
                            stats['general'] += 1
                    area_cache[key] = A
                tot = tot + area_cache[key]
                mp = mp + cl.mu_cls[ap]
                vp = vp + cl.var_cls[ap]
            if tot.hi == 0:
                Rj.append(Iv(0, 0))
            else:
                ex = F.exp_iv(-tot)
                Rj.append(F.ONE - ex)
        # doubles: upper ends (used by the certificate) and lower ends (used only by tests)
        r0 = [1.0]
        r1 = [0.0]
        th = [0.0]
        lo3 = [(1.0, 0.0, 0.0)]
        Th = Iv(0, 0)
        for J in range(1, K + 1):
            Th = Th + (Rj[J] - Rj[J - 1]) * Iv.exact(theta[J])
            r0.append(F.double_up(1 - Rj[J].frac_lo()))
            r1.append(F.double_up(Rj[J].frac_hi()) if Rj[J].hi > 0 else 0.0)
            th.append(F.double_up(Th.frac_hi()) if Th.hi > 0 else 0.0)
            lo3.append((F.double_down(1 - Rj[J].frac_hi()), max(0.0, F.double_down(Rj[J].frac_lo())),
                        max(0.0, F.double_down(Th.frac_lo()))))
        R0.append(r0)
        R1.append(r1)
        TH.append(th)
        LO.append(lo3)
    theta_d = [float('-inf')] + [float(theta[j]) for j in range(1, K + 1)]
    if verbose:
        print('spur tables: %d rows, %d thresholds, %d area enclosures (%s), %.1f s'
              % (len(rows), K, len(area_cache), stats, time.time() - t0), flush=True)
    return dict(rows=rows, rowbase=rowbase, R0=R0, R1=R1, TH=TH, LO=LO, theta_d=theta_d, nrow=len(rows))
