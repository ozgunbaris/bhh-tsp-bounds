"""
Check 2: the class data and the spur tables of the run of Theorem 9.1(b) (job bhh-ub-s5a) against MPFR.

1. The source archive of upper/cluster/bhh_ub_s5a.nomad is decoded in memory; its SHA-256 and the SHA-256 of every
   member are compared with upper/spur.  Nothing is extracted to disk.
2. The production doubles come from regen_upper.py (the production functions of upper/spur, run on this Mac with
   mpmath's Python backend, as in the job container, and with its gmpy2 backend; the two files must be equal).
3. Every quantity is recomputed from its defining formula with MPFR (gmpy2) at PREC = 320 bits with directed
   rounding: D rounds toward -infinity, U toward +infinity, so every reference is an interval [lo, hi] that contains
   the exact value.  The formulas are written independently of ub_classes.py:
     h       the double math.sqrt(5.0), exact;
     q_a     = ln(6/(6-a))/h;  sub-class boundaries ln(1/s)/h with the survival values s of Section 9.2;
     mean    = q + 1/h - d*rho,  variance = 1/h^2 - d^2*rho*(1+rho),  d = ln(s/s')/h,  rho = s'/(s-s') (rational);
     heights t_b = b*h/8, sub-intervals of width h/24;
     R_J     = 1 - exp(-sum of areas) = -expm1(-sum), the area of [x1,x2]x[y1,y2] inside the disk of radius^2 r2 by
               inclusion-exclusion of corner areas C(X,Y) = int_0^X min(Y, sqrt(r2-x^2)_+) dx, with
               int sqrt(r2-x^2) dx = (x sqrt(r2-x^2) + r2 atan2(x, sqrt(r2-x^2)))/2;
     Theta_J = theta_J R_J - Delta * sum_{j<J} R_j  (summation by parts of sum_j (R_j - R_{j-1}) theta_j).
   The area is monotone in each of x1, x2, y1, y2, r2, so the lower end uses (x1 hi, x2 lo, y1 hi, y2 lo, r2 lo)
   and the upper end the other ends.  An area is set to exactly 0 when r2 <= x1^2 + y1^2 is certified.
4. A double that the verified pass reads as an upper bound (pg_up, py_up, gsm_up, gsv_up, gsw_up, dms_up, yvs_up, the
   weights wab and the spur table tab) passes when it is >= the upper end of its reference, and fails when it is
   below the lower end.  The other doubles of the two functions (the arrays *_lo, tab_lo and the class-level data) are
   checked in the same way on their side.  Undecided comparisons are recomputed at 1024 bits.

Usage:  nice -n 15 python3 -B check2_upper.py TABLES.npz [TABLES2.npz]
"""
import base64
import gzip
import hashlib
import io
import json
import math
import os
import sys
import tarfile
import time
from fractions import Fraction

import gmpy2
import numpy as np
from gmpy2 import mpfr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
LOGDIR = os.path.join(HERE, "logs")
gmpy2.set_context(gmpy2.context(precision=1100))       # exact conversion and exact products of a few doubles

Ng, Ny, m, T = 6, 8, 3, 12
W, SPOS, EMAX, KE, K = 5, 2, 1, 2, 256
C0, STEP = Fraction(1, 10), Fraction(1, 100)


def log(msg, fh=None):
    line = time.strftime("%H:%M:%S ") + msg
    print(line, flush=True)
    if fh:
        fh.write(line + "\n"); fh.flush()


# ------------------------------------------------------------------------------------------- interval helpers
class IV:
    """intervals [lo, hi] of mpfr numbers with directed rounding at precision prec"""

    def __init__(self, prec):
        self.D = gmpy2.context(precision=prec, round=gmpy2.RoundDown)
        self.U = gmpy2.context(precision=prec, round=gmpy2.RoundUp)
        self.pi = (self.D.const_pi(), self.U.const_pi())

    def frac(self, f):
        f = Fraction(f)
        return (self.D.div(mpfr(f.numerator), mpfr(f.denominator)), self.U.div(mpfr(f.numerator), mpfr(f.denominator)))

    def exact(self, x):
        return (mpfr(x), mpfr(x))

    def add(self, a, b):
        return (self.D.add(a[0], b[0]), self.U.add(a[1], b[1]))

    def sub(self, a, b):
        return (self.D.sub(a[0], b[1]), self.U.sub(a[1], b[0]))

    def mulp(self, a, b):                 # a, b >= 0
        return (self.D.mul(a[0], b[0]), self.U.mul(a[1], b[1]))

    def divp(self, a, b):                 # a >= 0, b > 0
        return (self.D.div(a[0], b[1]), self.U.div(a[1], b[0]))

    def lnp(self, a):                     # ln of an interval of numbers >= 1 (nonnegative result)
        return (self.D.log(a[0]), self.U.log(a[1]))


# ------------------------------------------------------------------------------------------- class data
def class_data(I, h):
    """exact class data as intervals: dict name -> array of intervals (index structure as in the production)"""
    H = I.exact(h)
    invh = I.divp(I.exact(1), H)
    invh2 = I.divp(I.exact(1), I.mulp(H, H))

    def qof(sfrac):                       # q = ln(1/s)/h for a rational survival value 0 < s <= 1
        return I.divp(I.lnp(I.frac(1 / Fraction(sfrac))), H)

    def mean_var(s, s2, q):               # class [q, q') with survival values s > s2 > 0 at its ends
        d = I.divp(I.lnp(I.frac(Fraction(s) / Fraction(s2))), H)
        rho = Fraction(s2) / (Fraction(s) - Fraction(s2))
        mean = I.sub(I.add(q, invh), I.mulp(d, I.frac(rho)))
        var = I.sub(invh2, I.mulp(I.mulp(d, d), I.frac(rho * (1 + rho))))
        return mean, var
    out = {}
    s = [Fraction(Ng - a, Ng) for a in range(Ng)] + [Fraction(0)]
    q = [I.exact(0)] + [qof(s[a]) for a in range(1, Ng)]
    out['pg'] = [I.frac(Fraction(1, Ng)) for a in range(Ng)]             # s_a - s_{a+1} = 1/Ng, and s_{Ng-1} = 1/Ng
    gm, gv = [], []
    for a in range(Ng):
        if a == Ng - 1:
            gm.append(I.add(q[a], invh)); gv.append(invh2)
        else:
            mu, va = mean_var(s[a], s[a + 1], q[a])
            gm.append(mu); gv.append(va)
    out['gm'], out['gv'], out['q'] = gm, gv, q
    out['py'] = [I.frac(Fraction(1, Ny)) for b in range(Ny)]
    out['ym'] = [I.mulp(I.frac(Fraction(2 * b + 1, 2 * Ny)), H) for b in range(Ny)]
    out['yv'] = [I.mulp(I.frac(Fraction(1, 12 * Ny * Ny)), I.mulp(H, H)) for b in range(Ny)]
    out['dmid'] = [[I.mulp(I.frac(Fraction(abs(b - c), Ny)), H) for c in range(Ny)] for b in range(Ny)]
    # sub-classes
    gsm, gsv, gsw = [], [], []
    for a in range(Ng):
        if a == Ng - 1:
            ss = [s[a] * Fraction(T - j, T) ** 3 for j in range(T)] + [Fraction(0)]
            ww = [Fraction(T - j, T) ** 3 - Fraction(T - j - 1, T) ** 3 for j in range(T)]
            n = T
        else:
            ss = [s[a] - (s[a] - s[a + 1]) * Fraction(i, m) for i in range(m)] + [s[a + 1]]
            ww = [Fraction(1, m)] * m
            n = m
        rm, rv, rw = [], [], []
        for i in range(n):
            qi = qof(ss[i])
            if ss[i + 1] == 0:
                rm.append(I.add(qi, invh)); rv.append(invh2)
            else:
                mu, va = mean_var(ss[i], ss[i + 1], qi)
                rm.append(mu); rv.append(va)
            rw.append(I.frac(ww[i]))
        gsm.append(rm); gsv.append(rv); gsw.append(rw)
    out['gsm'], out['gsv'], out['gsw'] = gsm, gsv, gsw
    dl = I.mulp(I.frac(Fraction(1, Ny * m)), H)                          # width h/24 of a height sub-interval
    out['yvs'] = [[I.mulp(I.frac(Fraction(1, 12)), I.mulp(dl, dl)) for i in range(m)] for b in range(Ny)]
    out['dms_unit'] = dl
    return out


# ------------------------------------------------------------------------------------------- areas
class Area:
    def __init__(self, I):
        self.I = I

    def G(self, t, R2):
        """[lo, hi] of int_0^t sqrt(R2 - x^2) dx for t in [t lo, t hi], 0 <= t <= sqrt(R2), R2 > 0 exact"""
        D, U = self.I.D, self.I.U
        tlo, thi = t
        a = D.sub(R2, U.mul(thi, thi))
        slo = D.sqrt(a) if a > 0 else mpfr(0)
        b = U.sub(R2, D.mul(tlo, tlo))
        shi = U.sqrt(b) if b > 0 else mpfr(0)
        if tlo == 0:
            alo = mpfr(0)
        else:
            alo = D.atan2(tlo, shi)
        ahi = U.atan2(thi, slo) if thi > 0 else mpfr(0)
        lo = D.div(D.add(D.mul(tlo, slo), D.mul(R2, alo)), 2)
        hi = U.div(U.add(U.mul(thi, shi), U.mul(R2, ahi)), 2)
        return lo, hi

    def corner(self, X, Y, R2):
        """[lo, hi] of C(X, Y) = area of {0 <= x <= X, 0 <= y <= Y, x^2 + y^2 <= R2}, exact X, Y >= 0, R2 > 0"""
        D, U = self.I.D, self.I.U
        s_lo = D.add(D.mul(X, X), D.mul(Y, Y))
        s_hi = U.add(U.mul(X, X), U.mul(Y, Y))
        if s_hi <= R2:
            return D.mul(X, Y), U.mul(X, Y)
        if not s_lo > R2:
            raise ArithmeticError('corner: inside test undecided')
        y2lo, y2hi = D.mul(Y, Y), U.mul(Y, Y)
        if y2hi < R2:
            xa = (D.sqrt(D.sub(R2, y2hi)), U.sqrt(U.sub(R2, y2lo)))
        elif y2lo >= R2:
            xa = (mpfr(0), mpfr(0))
        else:
            raise ArithmeticError('corner: Y test undecided')
        x2lo, x2hi = D.mul(X, X), U.mul(X, X)
        if x2lo >= R2:
            gx = (D.div(D.mul(R2, self.I.pi[0]), 4), U.div(U.mul(R2, self.I.pi[1]), 4))
        elif x2hi < R2:
            gx = self.G((X, X), R2)
        else:
            raise ArithmeticError('corner: X test undecided')
        ga = self.G(xa, R2) if xa[1] > 0 else (mpfr(0), mpfr(0))
        lo = D.add(D.mul(Y, xa[0]), D.sub(gx[0], ga[1]))
        hi = U.add(U.mul(Y, xa[1]), U.sub(gx[1], ga[0]))
        return lo, hi

    def rect_one(self, X1, X2, Y1, Y2, R2, side):
        """bound on the side 'lo' or 'hi' of the area of [X1,X2]x[Y1,Y2] inside the disk, exact arguments"""
        D, U = self.I.D, self.I.U
        if not R2 > 0:
            return mpfr(0)
        if U.add(U.mul(X1, X1), U.mul(Y1, Y1)) <= R2:
            pass
        elif D.add(D.mul(X1, X1), D.mul(Y1, Y1)) >= R2:
            return mpfr(0)                                # the disk does not reach the rectangle (exact 0)
        else:
            raise ArithmeticError('rect: corner test undecided')
        c22 = self.corner(X2, Y2, R2); c12 = self.corner(X1, Y2, R2)
        c21 = self.corner(X2, Y1, R2); c11 = self.corner(X1, Y1, R2)
        if side == 'lo':
            v = D.add(D.sub(D.sub(c22[0], c12[1]), c21[1]), c11[0])
            return v if v > 0 else mpfr(0)
        v = U.add(U.sub(U.sub(c22[1], c12[0]), c21[0]), c11[1])
        full = U.mul(U.sub(X2, X1), U.sub(Y2, Y1))
        return v if v < full else full

    def rect(self, x1, x2, y1, y2, r2):
        """interval of the area for intervals x1, x2, y1, y2, r2 (monotonicity in every argument)"""
        lo = self.rect_one(x1[1], x2[0], y1[1], y2[0], r2[0], 'lo') if x2[0] > x1[1] else mpfr(0)
        hi = self.rect_one(x1[0], x2[1], y1[0], y2[1], r2[1], 'hi')
        return lo, hi


def spur_reference(I, h, cd):
    """exact (interval) values of 1 - R_J, R_J, Theta_J for all rows and J = 0..K"""
    H = I.exact(h)
    A = Area(I)
    D, U = I.D, I.U
    nb = 2 * KE
    soff = [0]
    for e in range(EMAX + 1):
        soff.append(soff[-1] + Ng ** (e + 1))
    nrow = soff[EMAX + 1] * nb
    tau2 = I.mulp(I.frac(Fraction(1, 12 * Ny * Ny)), I.mulp(H, H))      # class variance of a height, (h/8)^2/12
    theta = [I.frac(C0 + j * STEP) for j in range(K + 1)]
    ref = [None] * nrow
    for e in range(EMAX + 1):
        for code in range(Ng ** (e + 1)):
            digs = []
            v = code
            for _ in range(e + 1):
                digs.append(v % Ng); v //= Ng
            cs = digs[::-1]                                              # cs[p] = class of piece p
            for bidx in range(nb):
                row = (soff[e] + code) * nb + bidx
                if bidx < KE:
                    b = bidx
                    kap = Fraction(2 * b + 1, 2 * Ny)                    # (t_b + t_{b+1})/2 / h, direction down
                else:
                    b = Ny - 1 - (bidx - KE)
                    kap = 1 - Fraction(2 * b + 1, 2 * Ny)                # h - (t_b + t_{b+1})/2, direction up
                o = I.mulp(I.frac(kap), H)
                areas = [[(mpfr(0), mpfr(0))] * (K + 1) for _ in range(e + 1)]
                for p in range(e + 1):
                    cp = cs[p]
                    if cp == 0:
                        continue                                         # D_0 = (0, q_0] is empty
                    mp_ = (mpfr(0), mpfr(0)); vp = (mpfr(0), mpfr(0))
                    for c in cs[:p]:
                        mp_ = I.add(mp_, cd['gm'][c]); vp = I.add(vp, cd['gv'][c])
                    x1 = mp_
                    x2 = I.add(mp_, cd['q'][cp])
                    y1 = o
                    y2 = I.add(o, H)
                    for J in range(1, K + 1):
                        r2 = I.sub(I.sub(I.divp(I.mulp(theta[J], theta[J]), I.exact(4)), vp), tau2)
                        areas[p][J] = A.rect(x1, x2, y1, y2, r2)
                Rs = [(mpfr(0), mpfr(0))]
                cum = (mpfr(0), mpfr(0))                                 # sum_{j < J} R_j
                vals = [((mpfr(1), mpfr(1)), (mpfr(0), mpfr(0)), (mpfr(0), mpfr(0)))]
                for J in range(1, K + 1):
                    s = (mpfr(0), mpfr(0))
                    for p in range(e + 1):
                        s = I.add(s, areas[p][J])
                    if s[1] == 0:
                        R = (mpfr(0), mpfr(0)); Q = (mpfr(1), mpfr(1))
                    else:
                        R = (-U.expm1(-s[0]), -D.expm1(-s[1]))           # 1 - exp(-s) increases in s
                        Q = (D.exp(-s[1]), U.exp(-s[0]))
                    if J >= 2:
                        cum = I.add(cum, Rs[J - 1])
                    th = (D.sub(D.mul(theta[J][0], R[0]), U.mul(I.frac(STEP)[1], cum[1])),
                          U.sub(U.mul(theta[J][1], R[1]), D.mul(I.frac(STEP)[0], cum[0])))
                    if R[1] == 0:
                        th = (mpfr(0), mpfr(0))
                    th = (th[0] if th[0] > 0 else mpfr(0), th[1])         # Theta_J >= 0
                    Rs.append(R)
                    vals.append((Q, R, th))
                ref[row] = vals
    return ref, nrow


# ------------------------------------------------------------------------------------------- comparison
class Tally:
    def __init__(self, name, side):
        self.name, self.side = name, side
        self.n = 0; self.fail = []; self.und = []; self.min_steps = None; self.exact_next = 0; self.zero_exact = 0

    def add(self, key, x, ref):
        lo, hi = ref
        self.n += 1
        X = mpfr(float(x))
        if self.side == 'up':
            ok = X >= hi; bad = X < lo
        else:
            ok = X <= lo; bad = X > hi
        if bad or x != x:
            self.fail.append((key, float(x), str(lo), str(hi)))
            return
        if not ok:
            self.und.append((key, float(x)))
            return
        # distance of the double from the exact value in steps of doubles (from the smallest double on the safe side)
        if lo == hi == 0:
            self.zero_exact += 1
            return
        if self.side == 'up':
            f = float(hi)                                    # nearest; move to the smallest double >= hi
            while mpfr(f) < hi:
                f = math.nextafter(f, math.inf)
            steps = 0
            g = f
            while g < x:
                g = math.nextafter(g, math.inf); steps += 1
                if steps > 10:
                    break
            if lo != hi and mpfr(math.nextafter(f, -math.inf)) >= lo:
                steps = None                                 # the interval contains a double: not resolved
        else:
            f = float(lo)
            while mpfr(f) > lo:
                f = math.nextafter(f, -math.inf)
            steps = 0
            g = f
            while g > x:
                g = math.nextafter(g, -math.inf); steps += 1
                if steps > 10:
                    break
            if lo != hi and mpfr(math.nextafter(f, math.inf)) <= hi:
                steps = None                                 # the interval contains a double: not resolved
        if steps is not None:
            if self.min_steps is None or steps < self.min_steps:
                self.min_steps = steps
            if steps == 1:
                self.exact_next += 1

    def summary(self):
        return {'array': self.name, 'side': self.side, 'entries': self.n, 'failures': len(self.fail),
                'undecided': len(self.und), 'failure_samples': self.fail[:20], 'undecided_samples': self.und[:20],
                'min_steps_from_smallest_safe_double': self.min_steps, 'entries_one_step_beyond': self.exact_next,
                'entries_with_exact_value_0': self.zero_exact}


def archive_check(fh):
    nomad = os.path.join(ROOT, "upper", "cluster", "bhh_ub_s5a.nomad")
    lines = open(nomad).read().splitlines()
    k = next(i for i, l in enumerate(lines) if 'destination = "local/src.b64"' in l)
    assert '<<EOF' in lines[k + 1]
    j = next(i for i in range(k + 2, len(lines)) if lines[i].strip() == 'EOF')
    raw = base64.b64decode("".join(lines[k + 2:j]))
    sha = hashlib.sha256(raw).hexdigest()
    log("archive of bhh_ub_s5a.nomad: %d bytes, sha256 %s" % (len(raw), sha), fh)
    res = {'archive_sha256': sha, 'members': {}}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tf:
        for mem in tf.getmembers():
            if not mem.isfile():
                continue
            data = tf.extractfile(mem).read()
            d = hashlib.sha256(data).hexdigest()
            local = os.path.join(ROOT, "upper", "spur", os.path.basename(mem.name))
            ld = hashlib.sha256(open(local, 'rb').read()).hexdigest() if os.path.exists(local) else None
            res['members'][mem.name] = {'sha256': d, 'upper_spur_same': d == ld}
            log("  member %s sha256 %s, equal to upper/spur/%s: %s" % (mem.name, d, os.path.basename(mem.name), d == ld), fh)
    return res


def run_checks(tables, prec, fh):
    t0 = time.time()
    I = IV(prec)
    h = float(tables['h'][0])
    assert h == math.sqrt(5.0)
    cd = class_data(I, h)
    tl = {}

    def T_(name, side):
        if (name, side) not in tl:
            tl[(name, side)] = Tally(name, side)
        return tl[(name, side)]
    for nm in ('pg', 'gm', 'gv', 'py', 'ym', 'yv'):
        n = Ng if nm[0] == 'p' and nm == 'pg' or nm in ('gm', 'gv') else Ny
        for i in range(n):
            T_(nm + '_up', 'up').add(i, tables['cls_' + nm + '_up'][i], cd[nm][i])
            T_(nm + '_lo', 'lo').add(i, tables['cls_' + nm + '_lo'][i], cd[nm][i])
    for b in range(Ny):
        for c in range(Ny):
            if b == c:
                continue
            T_('dmid_up', 'up').add((b, c), tables['cls_dmid_up'][b, c], cd['dmid'][b][c])
            T_('dmid_lo', 'lo').add((b, c), tables['cls_dmid_lo'][b, c], cd['dmid'][b][c])
    nsg = tables['cls_nsg']
    for a in range(Ng):
        assert nsg[a] == (T if a == Ng - 1 else m)
        for i in range(int(nsg[a])):
            for nm in ('gsm', 'gsv', 'gsw'):
                T_(nm + '_up', 'up').add((a, i), tables['cls_' + nm + '_up'][a, i], cd[nm][a][i])
                T_(nm + '_lo', 'lo').add((a, i), tables['cls_' + nm + '_lo'][a, i], cd[nm][a][i])
    for b in range(Ny):
        for i in range(m):
            T_('yvs_up', 'up').add((b, i), tables['cls_yvs_up'][b, i], cd['yvs'][b][i])
            T_('yvs_lo', 'lo').add((b, i), tables['cls_yvs_lo'][b, i], cd['yvs'][b][i])
    for b in range(Ny):
        for i in range(m):
            for c in range(Ny):
                for j in range(m):
                    n = abs((b * m + i) - (c * m + j))
                    ref = I.mulp(I.frac(n), cd['dms_unit'])
                    T_('dms_up', 'up').add((b, i, c, j), tables['cls_dms_up'][b, i, c, j], ref)
                    T_('dms_lo', 'lo').add((b, i, c, j), tables['cls_dms_lo'][b, i, c, j], ref)
    wab_ref = I.mulp(cd['pg'][0], cd['py'][0])
    for a in range(Ng):
        for b in range(Ny):
            T_('wab (weights of the verified pass)', 'up').add((a, b), tables['wab'][a * Ny + b], wab_ref)
    t1 = time.time()
    ref, nrow = spur_reference(I, h, cd)
    t2 = time.time()
    tab, tab_lo = tables['sp_tab'], tables['sp_tab_lo']
    assert tab.shape == (nrow, K + 1, 3)
    assert int(tables['sp_nrow'][0]) == nrow and int(tables['sp_nb'][0]) == 2 * KE
    soff = [0]
    for e in range(EMAX + 1):
        soff.append(soff[-1] + Ng ** (e + 1))
    assert list(tables['sp_soff']) == soff
    names = ('tab[.,J,0] >= 1-R_J', 'tab[.,J,1] >= R_J', 'tab[.,J,2] >= Theta_J')
    lnames = ('tab_lo[.,J,0] <= 1-R_J', 'tab_lo[.,J,1] <= R_J', 'tab_lo[.,J,2] <= Theta_J')
    for row in range(nrow):
        for J in range(K + 1):
            for k in range(3):
                nm = names[k] + (' (J=0)' if J == 0 else '')
                T_(nm, 'up').add((row, J), tab[row, J, k], ref[row][J][k])
                T_(lnames[k] + (' (J=0)' if J == 0 else ''), 'lo').add((row, J), tab_lo[row, J, k], ref[row][J][k])
    t3 = time.time()
    # widths of the references
    wmax = 0.0
    for row in range(nrow):
        for J in range(1, K + 1):
            for k in range(3):
                lo, hi = ref[row][J][k]
                if hi > 0:
                    wmax = max(wmax, float((hi - lo) / hi))
    log("precision %d: class data %.1f s, spur references %.1f s, comparisons %.1f s; largest relative width of the "
        "spur references %.3g" % (prec, t1 - t0, t2 - t1, t3 - t2, wmax), fh)
    return tl, ref, wmax


def main():
    os.makedirs(LOGDIR, exist_ok=True)
    fh = open(os.path.join(LOGDIR, "check2_upper.log"), "a")
    log("check2 start; gmpy2 %s, %s, numpy %s" % (gmpy2.version(), gmpy2.mpfr_version(), np.__version__), fh)
    arch = archive_check(fh)
    files = sys.argv[1:]
    tabs = [np.load(f) for f in files]
    for f in files:
        log("tables %s sha256 %s" % (f, hashlib.sha256(open(f, 'rb').read()).hexdigest()), fh)
    if len(tabs) == 2:
        same = sorted(tabs[0].files) == sorted(tabs[1].files) and all(
            np.array_equal(tabs[0][k], tabs[1][k]) and tabs[0][k].dtype == tabs[1][k].dtype for k in tabs[0].files)
        log("the two regenerations (mpmath Python backend and gmpy2 backend) are equal array by array: %s" % same, fh)
    tables = tabs[0]
    tl, ref, wmax = run_checks(tables, 320, fh)
    und = [t for t in tl.values() if t.und]
    if und:
        log("%d arrays with undecided entries at 320 bits; recomputing everything at 1024 bits" % len(und), fh)
        tl2, _, _ = run_checks(tables, 1024, fh)
        for key, t in tl.items():
            t.recheck = tl2[key].summary()
    out = {'archive': arch, 'files': files, 'max_rel_width_spur_ref_320': wmax, 'arrays': []}
    nent = nfail = 0
    for key in sorted(tl):
        t = tl[key]
        s = t.summary()
        if hasattr(t, 'recheck'):
            s['recheck_1024'] = t.recheck
        out['arrays'].append(s)
        nent += s['entries']; nfail += s['failures']
        log("  %-40s %-3s entries %7d  failures %d  undecided %d  min steps beyond the smallest safe double %s  "
            "entries one step beyond %d  exact 0: %d" % (s['array'], s['side'], s['entries'], s['failures'],
                                                        s['undecided'], s['min_steps_from_smallest_safe_double'],
                                                        s['entries_one_step_beyond'], s['entries_with_exact_value_0']), fh)
        for fs in s['failure_samples'][:5]:
            log("     FAILURE %r" % (fs,), fh)
    log("check2 end: %d doubles compared, %d failures" % (nent, nfail), fh)
    out['entries'] = nent; out['failures'] = nfail
    json.dump(out, open(os.path.join(LOGDIR, "check2_results.json"), "w"), indent=1, default=str)


if __name__ == "__main__":
    main()
