"""
MPFR references (gmpy2) for Check 1 and the comparison of production doubles with them.

Every reference returns a pair (lo, hi) of mpfr numbers with lo <= f(x) <= hi, computed with directed rounding:
the context D rounds every operation toward -infinity and U toward +infinity, and MPFR returns correctly rounded
results in the requested direction for +, -, *, /, sqrt, exp, expm1, log, erf, erfc, atan, atan2, acos and
pow.  Monotone compositions use the lower ends where the composition is increasing in an argument and the upper
ends where it is decreasing.  Doubles are converted to mpfr exactly (global precision 256 >= 53 bits).

A production lower end lo passes when lo <= ref_lo (then lo <= f), and fails (violation) when lo > ref_hi
(then lo > f).  Between the two it is undecided at this precision; the driver recomputes undecided cases at
1024 bits.  Upper ends are treated symmetrically.  NaN outputs count as violations.
"""
import math

import gmpy2
from gmpy2 import mpfr

gmpy2.set_context(gmpy2.context(precision=256))   # exact conversion of doubles; products of three doubles exact


def contexts(prec):
    return (gmpy2.context(precision=prec, round=gmpy2.RoundDown),
            gmpy2.context(precision=prec, round=gmpy2.RoundUp))


class Ref:
    """references at one precision"""

    def __init__(self, prec=256, exact=None):
        self.prec = prec
        self.exact = (prec > 256) if exact is None else exact    # MPFR erfc for every argument at 1024 bits
        D, U = contexts(prec)
        self.D, self.U = D, U
        self.pi = (D.const_pi(), U.const_pi())
        self.spi = (D.sqrt(self.pi[0]), U.sqrt(self.pi[1]))
        self.e1 = (D.exp(mpfr(1)), U.exp(mpfr(1)))

    # ---------------------------------------------------------------- elementary functions
    def expneg(self, x):
        X = mpfr(x)
        return self.D.exp(-X), self.U.exp(-X)

    def atan(self, z):
        Z = mpfr(z)
        return self.D.atan(Z), self.U.atan(Z)

    def acos(self, v):
        V = mpfr(v)
        return self.D.acos(V), self.U.acos(V)

    def erf(self, x):
        X = mpfr(x)
        return self.D.erf(X), self.U.erf(X)

    def erfc(self, x):
        X = mpfr(x)
        return self.D.erfc(X), self.U.erfc(X)

    def sqrt(self, x):
        X = mpfr(x)
        return self.D.sqrt(X), self.U.sqrt(X)

    def erfc_bounds_large(self, xlo, xhi):
        """lower bound of erfc(xhi) and upper bound of erfc(xlo) for 0 < xlo <= xhi from
           e^{-x^2} (1 - 1/(2 x^2)) / (x sqrt(pi)) <= erfc(x) <= e^{-x^2} / (x sqrt(pi))   (x > 0),
        which follow from int_x^inf e^{-t^2} dt <= int_x^inf (t/x) e^{-t^2} dt = e^{-x^2}/(2x) and one more
        integration by parts.  Used where MPFR's erfc is slow (x > 6.5); erfc decreases."""
        D, U = self.D, self.U
        # upper bound at xlo
        e_hi = U.exp(-D.mul(xlo, xlo))
        hi = U.div(e_hi, D.mul(xlo, self.spi[0]))
        # lower bound at xhi
        x2 = U.mul(xhi, xhi)
        e_lo = D.exp(-x2)
        f = D.sub(1, U.div(1, D.mul(2, D.mul(xhi, xhi))))
        lo = D.mul(D.div(e_lo, U.mul(xhi, self.spi[1])), f)
        return lo, hi

    def erfc_iv(self, xlo, xhi, exact=False):
        """(lower bound of erfc(xhi), upper bound of erfc(xlo)), 0 <= xlo <= xhi"""
        if exact or xlo <= 6.5:
            return self.D.erfc(xhi), self.U.erfc(xlo)
        return self.erfc_bounds_large(xlo, xhi)

    # ---------------------------------------------------------------- upper incomplete gamma, half-integer orders
    def gamma_half(self, Z, nmax, exact=False):
        """[(lo, hi) of Gamma(n + 1/2, Z) for n = 0..nmax] for an exact mpfr Z >= 0, from
           Gamma(1/2, z) = sqrt(pi) erfc(sqrt z)  and  Gamma(s + 1, z) = s Gamma(s, z) + z^s exp(-z)."""
        D, U = self.D, self.U
        sz = (D.sqrt(Z), U.sqrt(Z))
        ec = self.erfc_iv(sz[0], sz[1], exact or self.exact)      # erfc decreases
        ez = (D.exp(-Z), U.exp(-Z))
        g = (D.mul(self.spi[0], ec[0]), U.mul(self.spi[1], ec[1]))
        out = [g]
        zs = sz                                         # z^s for s = 1/2
        s = mpfr(0.5)
        for n in range(1, nmax + 1):
            t = (D.mul(zs[0], ez[0]), U.mul(zs[1], ez[1]))
            g = (D.add(D.mul(s, g[0]), t[0]), U.add(U.mul(s, g[1]), t[1]))
            out.append(g)
            zs = (D.mul(zs[0], Z), U.mul(zs[1], Z))
            s = s + 1                                   # exact
        return out

    def gamma3(self, Z):
        """Gamma(3, z) = (z^2 + 2 z + 2) exp(-z), z >= 0 exact"""
        D, U = self.D, self.U
        p = (D.add(D.add(D.mul(Z, Z), 2 * Z), 2), U.add(U.add(U.mul(Z, Z), 2 * Z), 2))
        ez = (D.exp(-Z), U.exp(-Z))
        return D.mul(p[0], ez[0]), U.mul(p[1], ez[1])

    def pow_neg(self, Uv, n):
        """U^-(n + 1/2) for an exact mpfr U > 0: 1/(U^n sqrt U)"""
        D, U = self.D, self.U
        plo = D.sqrt(Uv)
        phi = U.sqrt(Uv)
        for _ in range(n):
            plo = D.mul(plo, Uv)
            phi = U.mul(phi, Uv)
        return D.div(1, phi), U.div(1, plo)

    def poisson_cdf(self, m, x):
        """P(Poisson(x) <= m) = exp(-x) sum_{j <= m} x^j / j!"""
        D, U = self.D, self.U
        X = mpfr(x)
        slo = mpfr(1); shi = mpfr(1)
        tlo = mpfr(1); thi = mpfr(1)
        for j in range(1, m + 1):
            tlo = D.div(D.mul(tlo, X), j)
            thi = U.div(U.mul(thi, X), j)
            slo = D.add(slo, tlo)
            shi = U.add(shi, thi)
        hi = U.mul(U.exp(-X), shi)
        return D.mul(D.exp(-X), slo), (hi if hi < 1 else mpfr(1))     # a probability is at most 1

    def tail3(self, a):
        """(3/4) erfc(sqrt(pi) a) + (a/2) exp(-pi a^2) = int_a^inf exp(-pi s^2) (1 + pi s^2) ds, a >= 0"""
        D, U = self.D, self.U
        A = mpfr(a)
        arg = (D.mul(self.spi[0], A), U.mul(self.spi[1], A))
        ec = self.erfc_iv(arg[0], arg[1], self.exact)
        a2 = A * A                                      # exact (106 bits)
        pa2 = (D.mul(self.pi[0], a2), U.mul(self.pi[1], a2))
        ex = (D.exp(-pa2[1]), U.exp(-pa2[0]))
        h = A / 2                                       # exact
        return (D.add(D.mul(0.75, ec[0]), D.mul(h, ex[0])), U.add(U.mul(0.75, ec[1]), U.mul(h, ex[1])))


# -------------------------------------------------------------------------------------------- comparison helpers
def _cls_lo(lo, rlo, rhi):
    """0 pass, 1 undecided, 2 violation for a claimed lower end lo (a double)"""
    if lo != lo:
        return 2
    L = mpfr(lo)
    if L <= rlo:
        return 0
    if L > rhi:
        return 2
    return 1


def _cls_hi(hi, rlo, rhi):
    if hi != hi:
        return 2
    H = mpfr(hi)
    if H >= rhi:
        return 0
    if H < rlo:
        return 2
    return 1


class Stats:
    """counts, the largest relative width and its input, violations and undecided cases of one quantity"""

    def __init__(self, name):
        self.name = name
        self.n = 0
        self.viol = []
        self.und = []
        self.nviol = 0
        self.nund = 0
        self.maxrw = -1.0
        self.maxrw_in = None
        self.maxrw_pos = -1.0          # over the inputs whose lower end is a positive normal double
        self.maxrw_pos_in = None
        self.n_lo_zero = 0             # inputs with lower end 0 (tail branches of the routines)
        self.n_ref_tiny = 0            # inputs with reference below the smallest normal double
        self.nviol_run = 0             # violations at inputs inside the argument range of the final runs
        self.n_run = 0                 # inputs in the argument range of the final runs (reference >= 2^-1022)
        self.maxrw_run = -1.0          # largest relative width there, lower end a positive normal double
        self.maxrw_run_in = None

    def add(self, inp, lo, hi, rlo, rhi):
        """lo or hi may be None for one-sided routines; inp = (global index, input)"""
        self.n += 1
        nv0 = self.nviol
        if lo is not None:
            c = _cls_lo(lo, rlo, rhi)
            if c == 2:
                self.nviol += 1
                if len(self.viol) < 200:
                    self.viol.append((inp, 'lower', lo, str(rlo), str(rhi)))
            elif c == 1:
                self.nund += 1
                if len(self.und) < 100000:
                    self.und.append((inp, 'lower', lo, hi))
        if hi is not None:
            c = _cls_hi(hi, rlo, rhi)
            if c == 2:
                self.nviol += 1
                if len(self.viol) < 200:
                    self.viol.append((inp, 'upper', hi, str(rlo), str(rhi)))
            elif c == 1:
                self.nund += 1
                if len(self.und) < 100000:
                    self.und.append((inp, 'upper', lo, hi))
        if self.nviol > nv0 and INRUN is not None and INRUN[inp[0] - OFFSET]:
            self.nviol_run += self.nviol - nv0
        # relative width (float arithmetic, for the report only)
        f = float(rlo)
        if not (f >= 2.2250738585072014e-308):
            self.n_ref_tiny += 1
            if lo is not None and lo == 0.0:
                self.n_lo_zero += 1
            return
        a = lo if lo is not None else f
        b = hi if hi is not None else float(rhi)
        if lo is not None and lo == 0.0:
            self.n_lo_zero += 1
        if math.isinf(b) or math.isinf(a):
            rw = math.inf
        else:
            rw = (b - a) / f
        if rw > self.maxrw:
            self.maxrw = rw
            self.maxrw_in = inp
        if (lo is None or lo >= 2.2250738585072014e-308) and rw > self.maxrw_pos:
            self.maxrw_pos = rw
            self.maxrw_pos_in = inp
        if INRUN is not None and INRUN[inp[0] - OFFSET]:
            self.n_run += 1
            if (lo is None or lo >= 2.2250738585072014e-308) and rw > self.maxrw_run:
                self.maxrw_run = rw
                self.maxrw_run_in = inp

    def merge(self, o):
        self.n += o.n
        self.nviol += o.nviol
        self.nund += o.nund
        self.viol += o.viol[:max(0, 200 - len(self.viol))]
        self.und += o.und[:max(0, 100000 - len(self.und))]
        self.n_lo_zero += o.n_lo_zero
        self.n_ref_tiny += o.n_ref_tiny
        if o.maxrw > self.maxrw:
            self.maxrw, self.maxrw_in = o.maxrw, o.maxrw_in
        if o.maxrw_pos > self.maxrw_pos:
            self.maxrw_pos, self.maxrw_pos_in = o.maxrw_pos, o.maxrw_pos_in
        self.n_run += o.n_run
        self.nviol_run += o.nviol_run
        if o.maxrw_run > self.maxrw_run:
            self.maxrw_run, self.maxrw_run_in = o.maxrw_run, o.maxrw_run_in

    def summary(self):
        return {'quantity': self.name, 'inputs': self.n, 'violations': self.nviol, 'undecided_at_256': self.nund,
                'max_rel_width': self.maxrw, 'max_rel_width_input': self.maxrw_in,
                'max_rel_width_lo_positive': self.maxrw_pos, 'max_rel_width_lo_positive_input': self.maxrw_pos_in,
                'violations_in_run_range': self.nviol_run, 'inputs_in_run_range_ref_normal': self.n_run, 'max_rel_width_run_range': self.maxrw_run,
                'max_rel_width_run_range_input': self.maxrw_run_in,
                'inputs_with_lower_end_0': self.n_lo_zero, 'inputs_with_reference_below_normal': self.n_ref_tiny,
                'violation_samples': self.viol[:50]}


# -------------------------------------------------------------------------------------------- chunk checkers
# Each checker receives python lists (inputs and production outputs) and returns a dict name -> Stats.
def chk_pair1(ref_name, names, prec, xs, outs):
    """one input x, pairs (lo, hi) of routines that enclose the same function ref_name(x)"""
    R = Ref(prec)
    fn = getattr(R, ref_name)
    st = {n: Stats(n) for n in names}
    for i, x in enumerate(xs):
        rlo, rhi = fn(x)
        for k, n in enumerate(names):
            st[n].add((OFFSET + i, x), outs[2 * k][i], outs[2 * k + 1][i], rlo, rhi)
    return st


def chk_erf(prec, xs, outs):
    """outs: erf_series lo, hi, erfc_lo, erfc_hi on x in [0, 6]"""
    R = Ref(prec)
    st = {'erf_series': Stats('erf_series'), 'erfc_lo/erfc_hi (x<=6)': Stats('erfc_lo/erfc_hi (x<=6)')}
    for i, x in enumerate(xs):
        a, b = R.erf(x)
        st['erf_series'].add((OFFSET + i, x), outs[0][i], outs[1][i], a, b)
        a, b = R.erfc(x)
        st['erfc_lo/erfc_hi (x<=6)'].add((OFFSET + i, x), outs[2][i], outs[3][i], a, b)
    return st


def chk_erfc_large(prec, xs, outs):
    R = Ref(prec)
    st = {'erfc_lo/erfc_hi (x>6)': Stats('erfc_lo/erfc_hi (x>6)')}
    for i, x in enumerate(xs):
        X = mpfr(x)
        a, b = R.erfc_iv(X, X, R.exact)
        st['erfc_lo/erfc_hi (x>6)'].add((OFFSET + i, x), outs[0][i], outs[1][i], a, b)
    return st


GZ_NAMES = ['gamma52_lo/hi', 'gamma72_lo/hi', 'gamma92_lo/hi', 'gamma112_lo/hi'] + \
           ['gamma_seq_both M=%d' % M for M in range(7)]


def chk_gamma_z(prec, zs, outs):
    """outs[0..7]: gamma52 lo, hi, gamma72 lo, hi, gamma92 lo, hi, gamma112 lo, hi; outs[8..14] seq lo M=0..6,
    outs[15..21] seq hi.  Orders: 5/2 (n=2), 7/2 (n=3), 9/2 (n=4), 11/2 (n=5); seq: 7/2 + M (n = 3 + M)."""
    R = Ref(prec)
    st = {n: Stats(n) for n in GZ_NAMES}
    for i, z in enumerate(zs):
        g = R.gamma_half(mpfr(z), 9)
        for k, n in enumerate((2, 3, 4, 5)):
            st[GZ_NAMES[k]].add((OFFSET + i, z), outs[2 * k][i], outs[2 * k + 1][i], g[n][0], g[n][1])
        for M in range(7):
            st[GZ_NAMES[4 + M]].add((OFFSET + i, z), outs[8 + M][i], outs[15 + M][i], g[3 + M][0], g[3 + M][1])
    return st


POW_NAMES = ['pow_m52_lo/hi', 'pow_m72_lo/hi', 'pow_m92_lo/hi', 'pow_m112_lo/hi']


def chk_pow(prec, us, outs):
    R = Ref(prec)
    st = {n: Stats(n) for n in POW_NAMES}
    for i, u in enumerate(us):
        Uv = mpfr(u)
        for k, n in enumerate((2, 3, 4, 5)):
            a, b = R.pow_neg(Uv, n)
            st[POW_NAMES[k]].add((OFFSET + i, u), outs[2 * k][i], outs[2 * k + 1][i], a, b)
    return st


HI_NAMES = ['H_lo/H_hi0', 'I7_lo/I7_hi', 'I9_lo/I9_hi', 'I11_lo']


def chk_HI(prec, us, rs, outs):
    """outs: H_lo, H_hi0, I7_lo, I7_hi, I9_lo, I9_hi, I11_lo at (U, r); reference U^-s Gamma(s, U r^2)"""
    R = Ref(prec)
    D, U = R.D, R.U
    st = {n: Stats(n) for n in HI_NAMES}
    for i in range(len(us)):
        u = us[i]; r = rs[i]
        Uv = mpfr(u); rv = mpfr(r)
        Z = Uv * rv * rv                                # exact: 159 bits
        g = R.gamma_half(Z, 5)
        inp = (OFFSET + i, u, r)
        for k, n in enumerate((2, 3, 4, 5)):
            plo, phi = R.pow_neg(Uv, n)
            rlo = D.mul(plo, g[n][0]); rhi = U.mul(phi, g[n][1])
            if k < 3:
                st[HI_NAMES[k]].add(inp, outs[2 * k][i], outs[2 * k + 1][i], rlo, rhi)
            else:
                st[HI_NAMES[k]].add(inp, outs[6][i], None, rlo, rhi)
    return st


def chk_Q(prec, ms, xs, outs):
    R = Ref(prec)
    st = {'Q_hi': Stats('Q_hi')}
    for i in range(len(xs)):
        a, b = R.poisson_cdf(ms[i], xs[i])
        st['Q_hi'].add((OFFSET + i, ms[i], xs[i]), None, outs[0][i], a, b)
    return st


def chk_tail3(prec, xs, outs):
    R = Ref(prec)
    st = {'tail_upper(3, a)': Stats('tail_upper(3, a)')}
    for i, a in enumerate(xs):
        lo, hi = R.tail3(a)
        st['tail_upper(3, a)'].add((OFFSET + i, a), None, outs[0][i], lo, hi)
    return st


def chk_edge(prec, As, rs, outs):
    """outs: glo, ghi, plo of edge_bounds(A, r): Gamma(3, A r^2) and r^5 exp(-A r^2)"""
    R = Ref(prec)
    D, U = R.D, R.U
    st = {'edge_bounds Gamma(3)': Stats('edge_bounds Gamma(3)'), 'edge_bounds phi': Stats('edge_bounds phi')}
    for i in range(len(As)):
        Av = mpfr(As[i]); rv = mpfr(rs[i])
        Z = Av * rv * rv
        g = R.gamma3(Z)
        inp = (OFFSET + i, As[i], rs[i])
        st['edge_bounds Gamma(3)'].add(inp, outs[0][i], outs[1][i], g[0], g[1])
        r2 = rv * rv
        r5 = (D.mul(D.mul(r2, r2), rv), U.mul(U.mul(r2, r2), rv))
        ez = (D.exp(-Z), U.exp(-Z))
        st['edge_bounds phi'].add(inp, outs[2][i], None, D.mul(r5[0], ez[0]), U.mul(r5[1], ez[1]))
    return st


def chk_pw(prec, As, ms, outs):
    st = {'_pw_lo/_pw_hi': Stats('_pw_lo/_pw_hi')}
    for i in range(len(As)):
        Av = mpfr(As[i])
        m = ms[i]
        v = mpfr(1) if m == 0 else (Av if m == 1 else Av * Av / 2)     # exact at 256 bits
        st['_pw_lo/_pw_hi'].add((OFFSET + i, As[i], m), outs[0][i], outs[1][i], v, v)
    return st


CHECKERS = {
    'pair1': chk_pair1, 'erf': chk_erf, 'erfc_large': chk_erfc_large, 'gamma_z': chk_gamma_z, 'pow': chk_pow,
    'HI': chk_HI, 'Q': chk_Q, 'tail3': chk_tail3, 'edge': chk_edge, 'pw': chk_pw,
}


def run_job(job):
    """job = (checker, offset, args): numpy arrays in args are converted to lists; returns {name: Stats}.
    The inputs recorded with violations and undecided cases carry the global index offset + i."""
    kind, off, args = job[:3]
    global INRUN
    INRUN = job[3].tolist() if len(job) > 3 and job[3] is not None else None
    conv = []
    for a in args:
        if hasattr(a, 'tolist'):
            a = a.tolist()
        conv.append(a)
    global OFFSET
    OFFSET = off
    return CHECKERS[kind](*conv)


OFFSET = 0
INRUN = None          # booleans: input inside the argument range of the final runs
