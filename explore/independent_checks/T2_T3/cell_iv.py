"""
Rigorous lower bounds of single cells of T2 (Proposition 8.13, prop:cells2) and of T3 (Proposition 8.24,
prop:cells3), in mpmath interval arithmetic (mpmath.iv), written from the statements of the paper
paper/bhh_bounds.tex (Sections 8.4, 8.5 and Appendix A) without production code.

Every number of the propositions is a specific mpf number: a quantity that the proposition requires to be an upper
bound is the upper end of an interval enclosure, and a lower bound is the lower end.  Functions not provided by
mpmath.iv are enclosed here:
    arctangent       own enclosure: atan z = 2 atan(z/(1 + sqrt(1 + z^2))) until z <= 1/4, atan z = pi/2 - atan(1/z)
                     for z > 1, alternating Taylor series with the bracketing partial sums S_N, S_{N+1}
                     (mpmath's iv.atan2 is not used: in a test it missed the 60-digit value in 174 of 3000 cases);
    arccosine        acos c = 2 atan(sqrt((1 - c)/(1 + c)));
    erfc(y)          series of erf with a geometric remainder bound for y <= 2.5, otherwise the Laplace continued
                     fraction erfc(y) = e^{-y^2}/sqrt(pi) * 1/(y + (1/2)/(y + (2/2)/(y + ...))), whose even and odd
                     convergents bracket the value (positive S-fraction); both convergents are evaluated in iv;
    Gamma(p/2, x)    from Gamma(1/2, x) = sqrt(pi) erfc(sqrt x) and Gamma(s + 1, x) = s Gamma(s, x) + x^s e^{-x};
    union area       Green's theorem over the exposed arcs (as geom_mp.py) in iv; every case decision (crossing,
                     containment, order of arc ends) must be proved by the interval data, otherwise the routine
                     returns the crude bounds  max over pairs |B_i u B_j| <= area <= sum pi r^2 - max lens.
Choices that follow the paper literally: side bounds |z^| +- delta; angle bounds from the law of cosines at z^ with
the margins arcsin(delta/|z^ - p|) <= 1.05 delta/|z^ - p| (bound pi when the quotient exceeds 1/2); the bounds of
psi over side intervals of Appendix A and of "Bounds for angles"; strips, rings and bins of the propositions; in T3
choice (B) of (vii) with choice (A) when a union is not proved; the stopping rule of Remark 8.25.
Parameters of the runs: kappa, c the doubles nearest 0.54, -0.08; T2: d = 0.02, n_rho = 192;
T3: d = 0.04, d_theta = 0.005, n_rho = 48.
"""
from fractions import Fraction
import math
from mpmath import iv, mp, mpf

iv.prec = 113
mp.prec = 113
KAPPA = mpf(0.54)
C = mpf(-0.08)
STATS = {"union_fallback": 0, "union_calls": 0, "choiceA": 0}

PI = iv.pi
TWO_PI = 2 * iv.pi


def I(x):
    return iv.mpf(x)


def lo(x):
    return mpf(x.a)


def hi(x):
    return mpf(x.b)


def up(x):
    """upper end of an interval expression"""
    return mpf(x.b)


def dn(x):
    return mpf(x.a)


def mx(*xs):
    return max(xs)


# ---------------------------------------------------------------------------------------------- elementary
QUARTER = mpf(1) / 4


def _atan_small(Z):
    """Enclosure of atan on an interval Z with 0 <= Z <= 1/4: the alternating Taylor series has decreasing terms,
    so atan(z) lies between the partial sums S_N(z) and S_{N+1}(z); both are evaluated on Z in interval arithmetic."""
    Z2 = Z * Z
    t = Z
    S = Z
    n = 0
    while True:
        t = t * Z2
        n += 1
        S_next = S + (t / (2 * n + 1) if n % 2 == 0 else -(t / (2 * n + 1)))
        if mpf(t.b) / (2 * n + 1) < mpf(10) ** -42:
            return iv.mpf([min(mpf(S.a), mpf(S_next.a)), max(mpf(S.b), mpf(S_next.b))])
        S = S_next


def atan_pt(z):
    """Enclosure of atan(z) for an mpf number z (argument reduction atan z = 2 atan(z / (1 + sqrt(1 + z^2))) and
    atan z = pi/2 - atan(1/z) for z > 1)."""
    if z < 0:
        return -atan_pt(-z)
    if z == 0:
        return I(0)
    if z > 1:
        w = 1 / I(z)                     # atan is increasing: enclose atan over the interval w
        lo_, hi_ = atan_pt(mpf(w.a)), atan_pt(mpf(w.b))
        return PI / 2 - iv.mpf([mpf(lo_.a), mpf(hi_.b)])
    Z = I(z)
    m = 0
    while Z.b > QUARTER:
        Z = Z / (1 + iv.sqrt(1 + Z * Z))
        m += 1
    return _atan_small(iv.mpf([max(mpf(0), mpf(Z.a)), mpf(Z.b)])) * (2 ** m)


def atan_iv(X):
    """Enclosure of atan over an interval X (atan is increasing)."""
    a, b = atan_pt(mpf(X.a)), atan_pt(mpf(X.b))
    return iv.mpf([mpf(a.a), mpf(b.b)])


def atan2_iv(Y, X):
    """Enclosure of atan2(y, x) for intervals with a proved sign of x (x > 0 or x < 0) or of y."""
    if Y.a > 0:
        return PI / 2 - atan_iv(X / Y)
    if Y.b < 0:
        return -PI / 2 - atan_iv(X / Y)
    if X.a > 0:
        return atan_iv(Y / X)
    if X.b < 0 and Y.a >= 0:
        return PI - atan_iv(Y / (-X))
    raise ValueError("atan2_iv: undecided quadrant")


def acos_pt(c):
    """Enclosure of acos(c) for an mpf number c in [-1, 1]: acos c = 2 atan(sqrt((1 - c)/(1 + c)))."""
    if c >= 1:
        return I(0)
    if c <= -1:
        return PI
    q = iv.sqrt((1 - I(c)) / (1 + I(c)))
    return 2 * atan_iv(q)


def acos_iv(x):
    """Enclosure of acos over an interval x clipped to [-1, 1] (acos is decreasing)."""
    a = max(mpf(-1), min(mpf(1), mpf(x.a)))
    b = max(mpf(-1), min(mpf(1), mpf(x.b)))
    ra = acos_pt(a)
    if a == b:
        return ra
    rb = acos_pt(b)
    return iv.mpf([mpf(rb.a), mpf(ra.b)])


def erfc_iv(y):
    """Enclosure of erfc(y) for an mpf number y >= 0."""
    Y = I(y)
    if y == 0:
        return I(1)
    if y <= mpf('2.5'):
        # erf(y) = 2/sqrt(pi) e^{-y^2} sum_n 2^n y^{2n+1}/(1*3*...*(2n+1))
        t = Y
        S = t
        n = 0
        while True:
            q = 2 * Y * Y / (2 * n + 3)
            t = t * q
            S = S + t
            n += 1
            qn = 2 * y * y / (2 * n + 3)
            if qn < mpf('0.5') and mpf(t.b) < mpf(10) ** -40 * mpf(S.a):
                # remainder: sum_{m > n} t_m <= t_n * qn / (1 - qn)  (ratios decrease)
                R = t * (2 * Y * Y / (2 * n + 3)) / (1 - 2 * Y * Y / (2 * n + 3))
                S = S + iv.mpf([0, mpf(R.b)])
                break
        erf = 2 / iv.sqrt(PI) * iv.exp(-Y * Y) * S
        return 1 - erf
    # Laplace continued fraction; convergents of orders N and N+1 bracket the value
    pref = iv.exp(-Y * Y) / iv.sqrt(PI)
    N = 40
    while True:
        vals = []
        for M in (N, N + 1):
            t = Y
            for m in range(M, 0, -1):
                t = Y + I(m) / 2 / t
            vals.append(1 / t)
        lo_ = min(mpf(vals[0].a), mpf(vals[1].a))
        hi_ = max(mpf(vals[0].b), mpf(vals[1].b))
        if hi_ - lo_ <= mpf(10) ** -32 * lo_ or N > 20000:
            return pref * iv.mpf([lo_, hi_])
        N *= 2


def gamma_half_iv(p, x):
    """Enclosure of Gamma(p/2, x) for odd p and an mpf number x > 0."""
    X = I(x)
    sx = iv.sqrt(X)
    ex = iv.exp(-X)
    g = iv.sqrt(PI) * erfc_iv(mpf(sx.a)) if sx.a == sx.b else None
    if g is None:
        # erfc is decreasing: enclose over the interval of sqrt(x)
        g1 = erfc_iv(mpf(sx.a)); g2 = erfc_iv(mpf(sx.b))
        g = iv.sqrt(PI) * iv.mpf([mpf(g2.a), mpf(g1.b)])
    s = Fraction(1, 2)
    xs = sx
    while 2 * s < p:
        g = I(mpf(s.numerator) / s.denominator) * g + xs * ex
        s += 1
        xs = xs * X
    return g


def I_lo(p, U, r):
    """Lower bound of I_p(U, r) = U^{-p/2} Gamma(p/2, U r^2) for mpf numbers U > 0, r > 0."""
    # Gamma(p/2, .) is decreasing: its value at the upper end of the enclosure of U r^2 is a lower bound
    v2 = gamma_half_iv(p, up(I(U) * I(r) * I(r))) / (I(U) ** (p // 2) * iv.sqrt(I(U)))
    return dn(v2)


def I_hi(p, U, r):
    v = gamma_half_iv(p, dn(I(U) * I(r) * I(r))) / (I(U) ** (p // 2) * iv.sqrt(I(U)))
    return up(v)


# ---------------------------------------------------------------------------------------------- union of disks
class TriIV:
    """Centres (0,0), (1,0), (xc, yc) (exact doubles) with interval pair data."""

    def __init__(self, xc, yc):
        self.c = [(I(0), I(0)), (I(1), I(0)), (I(xc), I(yc))]
        self.pair = {}
        for i in range(3):
            for j in range(3):
                if i != j:
                    dx = self.c[j][0] - self.c[i][0]
                    dy = self.c[j][1] - self.c[i][1]
                    d2 = dx * dx + dy * dy
                    d = iv.sqrt(d2)
                    self.pair[(i, j)] = (d, d2, atan2_iv(dy, dx), dx / d, dy / d)


class Ambiguous(Exception):
    pass


def _cover_iv(T, i, ri, j, rj):
    d, d2, al, ca, sa = T.pair[(i, j)]
    Ri, Rj = I(ri), I(rj)
    q1 = d + Ri - Rj          # <= 0: circle i inside disk j
    q2 = d - Ri - Rj          # >= 0: disjoint
    q3 = d + Rj - Ri          # <= 0: disk j inside disk i
    if q1.b <= 0:
        return 'full'
    if q2.a >= 0 or q3.b <= 0:
        return None
    if not (q1.a > 0 and q2.b < 0 and q3.a > 0):
        raise Ambiguous()
    cphi = (Ri * Ri + d2 - Rj * Rj) / (2 * Ri * d)
    if cphi.a <= -1 or cphi.b >= 1:
        raise Ambiguous()
    s2 = 1 - cphi * cphi
    sphi = iv.sqrt(iv.mpf([max(mpf(0), mpf(s2.a)), mpf(s2.b)]))
    phi = acos_iv(cphi)
    st = al - phi
    return (st, 2 * phi, ca * cphi + sa * sphi, sa * cphi - ca * sphi, ca * cphi - sa * sphi, sa * cphi + ca * sphi)


def _less(a, b):
    """a < b for intervals: True, False, or Ambiguous"""
    if a.b < b.a:
        return True
    if b.b <= a.a:
        return False
    raise Ambiguous()


def _circle_iv(cx, cy, r, covs):
    R = I(r)
    if not covs:
        return R * R * TWO_PI
    iv_ = []
    for (st, ln, cs, ss, ce, se) in covs:
        if not _less(ln, TWO_PI):
            return I(0)
        if _less(st, I(0)):
            st = st + TWO_PI
        iv_.append([st, st + ln, cs, ss, ce, se])
    # sort by start (decisions must be proved)
    for a in range(len(iv_)):
        for b in range(a + 1, len(iv_)):
            if _less(iv_[b][0], iv_[a][0]):
                iv_[a], iv_[b] = iv_[b], iv_[a]
    merged = []
    for it in iv_:
        if merged and not _less(merged[-1][1], it[0]):
            if _less(merged[-1][1], it[1]):
                merged[-1][1] = it[1]; merged[-1][4] = it[4]; merged[-1][5] = it[5]
        else:
            merged.append(list(it))
    while len(merged) > 1 and not _less(merged[-1][1] - TWO_PI, merged[0][0]):
        first = merged.pop(0)
        if _less(merged[-1][1], first[1] + TWO_PI):
            merged[-1][1] = first[1] + TWO_PI; merged[-1][4] = first[4]; merged[-1][5] = first[5]
    if not _less(merged[-1][1] - merged[0][0], TWO_PI):
        return I(0)
    g = I(0)
    nm = len(merged)
    for m in range(nm):
        a = merged[m]
        b = merged[(m + 1) % nm]
        t1 = a[1]
        t2 = b[0] + (TWO_PI if m == nm - 1 else 0)
        if not _less(t1, t2):
            continue
        g = g + R * R * (t2 - t1) + R * (cx * (b[3] - a[5]) - cy * (b[2] - a[4]))
    return g


def _lens_iv(T, i, j, ri, rj):
    """Enclosure of |B_i n B_j| (no case ambiguity allowed; otherwise [0, pi min r^2])."""
    d, d2, al, ca, sa = T.pair[(i, j)]
    Ri, Rj = I(ri), I(rj)
    m = min(ri, rj)
    try:
        if (d - Ri - Rj).a >= 0:
            return I(0)
        if (d - abs(Ri - Rj)).b <= 0:
            return PI * I(m) * I(m)
        if not ((d - Ri - Rj).b < 0 and (d - abs(Ri - Rj)).a > 0):
            raise Ambiguous()
        ci = (Ri * Ri + d2 - Rj * Rj) / (2 * Ri * d)
        cj = (Rj * Rj + d2 - Ri * Ri) / (2 * Rj * d)
        fi, fj = acos_iv(ci), acos_iv(cj)
        h2 = Ri * Ri - ((Ri * Ri - Rj * Rj + d2) / (2 * d)) ** 2
        h = iv.sqrt(iv.mpf([max(mpf(0), mpf(h2.a)), mpf(h2.b)]))
        v = Ri * Ri * fi + Rj * Rj * fj - d * h
        return iv.mpf([max(mpf(0), mpf(v.a)), min(mpf(v.b), mpf((PI * I(m) * I(m)).b))])
    except Ambiguous:
        return iv.mpf([0, mpf((PI * I(m) * I(m)).b)])


def union_iv(T, radii):
    """Enclosure of the area of the union of B(c_i, radii[i]) (mpf radii >= 0)."""
    STATS["union_calls"] += 1
    act = [i for i in range(3) if radii[i] > 0]
    try:
        area = I(0)
        for i in act:
            covs = []
            full = False
            for j in act:
                if j == i:
                    continue
                cv = _cover_iv(T, i, radii[i], j, radii[j])
                if cv == 'full':
                    full = True
                    break
                if cv is not None:
                    covs.append(cv)
            if full:
                continue
            area = area + _circle_iv(T.c[i][0], T.c[i][1], radii[i], covs)
        return area / 2
    except Ambiguous:
        STATS["union_fallback"] += 1
        disks = sum((PI * I(radii[i]) * I(radii[i]) for i in act), I(0))
        lens = [(_lens_iv(T, i, j, radii[i], radii[j]), i, j) for a, i in enumerate(act) for j in act[a + 1:]]
        upper = mpf(disks.b) - (max(mpf(l.a) for (l, _, _) in lens) if lens else 0)
        lower = max([mpf((PI * I(radii[i]) * I(radii[i])).a) for i in act] +
                    [mpf((PI * I(radii[i]) ** 2 + PI * I(radii[j]) ** 2 - l).a) for (l, i, j) in lens])
        return iv.mpf([lower, upper])


# ---------------------------------------------------------------------------------------------- cell geometry
class Cell:
    """Side bounds, angle bounds and pair data of a square with centre (xc, yc) and half-diagonal bound delta."""

    def __init__(self, xc, yc, h):
        self.xc, self.yc = mpf(xc), mpf(yc)
        self.T = TriIV(xc, yc)
        self.delta = up(I(h) * iv.sqrt(I(2)) / 2)
        D = I(self.delta)
        n13 = iv.sqrt(I(xc) ** 2 + I(yc) ** 2)
        n23 = iv.sqrt((1 - I(xc)) ** 2 + I(yc) ** 2)
        Lh = [[mpf(0)] * 3 for _ in range(3)]
        Ll = [[mpf(0)] * 3 for _ in range(3)]
        Lh[0][1] = Lh[1][0] = Ll[0][1] = Ll[1][0] = mpf(1)
        Lh[0][2] = Lh[2][0] = up(n13 + D)
        Ll[0][2] = Ll[2][0] = dn(n13 - D)
        Lh[1][2] = Lh[2][1] = up(n23 + D)
        Ll[1][2] = Ll[2][1] = dn(n23 - D)
        self.Lh, self.Ll = Lh, Ll
        self.muh = [max(Lh[i][j] for j in range(3) if j != i) for i in range(3)]
        self.mul = [max(Ll[i][j] for j in range(3) if j != i) for i in range(3)]
        # angles of the triangle (0,0), (1,0), z^ by the law of cosines
        w1 = acos_iv((1 + n13 * n13 - n23 * n23) / (2 * n13))
        w2 = acos_iv((1 + n23 * n23 - n13 * n13) / (2 * n23))
        w3 = acos_iv((n13 * n13 + n23 * n23 - 1) / (2 * n13 * n23))

        def eps(dist):
            q = D / dist
            if q.b > mpf('0.5'):
                return None
            return I(mpf('1.05')) * q
        e1, e2 = eps(n13), eps(n23)
        marg = [e1, e2, (e1 + e2) if (e1 is not None and e2 is not None) else None]
        self.omh, self.oml = [], []
        for w, m in zip((w1, w2, w3), marg):
            if m is None:
                self.omh.append(mpf(PI.b)); self.oml.append(mpf(0))
            else:
                self.omh.append(min(mpf(PI.b), up(w + m)))
                self.oml.append(max(mpf(0), dn(w - m)))
        # roles: k -> (e, f) on D (lambda13 <= lambda23 <= 1)
        self.roles = [(2, 1), (2, 0), (0, 1)]


def psi_hi(rho, l_lo, l_hi, b):
    """Upper bound of psi(rho; l, b) over l in [l_lo, l_hi] (Appendix A); psi(0; ., .) = pi."""
    if rho <= 0:
        return mpf(PI.b)
    R, B = I(rho), I(b)
    if rho >= b:
        c = I(l_lo) / (2 * R) + (R * R - B * B) / (2 * I(l_hi) * R)
    else:
        c = I(l_lo) / (2 * R) + (R * R - B * B) / (2 * I(l_lo) * R)
    cl = max(mpf(-1), min(mpf(1), mpf(c.a)))
    return up(acos_iv(I(cl)))


def psi_lo(rho, l_lo, l_hi, b):
    """Lower bound of psi(rho; l, b) over l in [l_lo, l_hi] (Section 8.4, Bounds for angles)."""
    R, B = I(rho), I(b)
    if rho >= b:
        c = I(l_hi) / (2 * R) + (R * R - B * B) / (2 * I(l_lo) * R)
    else:
        c = I(l_hi) / (2 * R) + (R * R - B * B) / (2 * I(l_hi) * R)
    cu = max(mpf(-1), min(mpf(1), mpf(c.b)))
    return dn(acos_iv(I(cu)))


def Omega_hi(p1, p2, w):
    """Upper bound of Omega(p1, p2, w) from upper bounds of its arguments (Omega is nondecreasing)."""
    P1, P2, W = I(p1), I(p2), I(w)
    t = P1 + P2 - W
    tp = iv.mpf([max(mpf(0), mpf(t.a)), max(mpf(0), mpf(t.b))])
    v = 2 * P1 + 2 * P2 - tp
    m = max(mpf(v.b), mpf((2 * P1).b), mpf((2 * P2).b))
    return min(mpf(TWO_PI.b), m)


def ring_sum_lo(cell, k, e, f, x, y, rho0, rho_end, nring):
    """Lemma 8.12 (lem:free) / 8.20(b) (lem:ringshift): lower bound of the area of the ring rho0 < |p - v_k| <= rho_end
    outside B(v_e, x) u B(v_f, y), with nring rings of equal width, psi upper bounds over the side intervals and the
    angle bound omega_hi[k].  The ring edges are rounded downward; the last edge is at most rho_end."""
    if not (rho_end > rho0):
        return mpf(0)
    w = dn((I(rho_end) - I(rho0)) / nring)
    if not (w > 0):
        return mpf(0)
    edges = [rho0] + [dn(I(rho0) + I(i) * I(w)) for i in range(1, nring + 1)]
    tot = I(0)
    for i in range(1, nring + 1):
        a, b = edges[i - 1], edges[i]
        if not (b > a):
            continue
        p1 = psi_hi(a, cell.Ll[k][e], cell.Lh[k][e], x)
        p2 = psi_hi(a, cell.Ll[k][f], cell.Lh[k][f], y)
        om = Omega_hi(p1, p2, cell.omh[k])
        free = TWO_PI - I(om)
        if free.a <= 0:
            continue
        tot = tot + (I(b) * I(b) - I(a) * I(a)) / 2 * iv.mpf([mpf(free.a), mpf(free.a)])
    return max(mpf(0), dn(tot))


def ring_lemma_lo(cell, v, v1, b1, v2, b2, s, s2):
    """Lemma 8.7 (lem:ring) at v for the radii s < s2 and the disks B(v1, b1), B(v2, b2): lower bound of the ring
    area outside the two disks, with psi upper bounds over the side intervals and omega_hi[v]."""
    p1 = psi_hi(s, cell.Ll[v][v1], cell.Lh[v][v1], b1)
    p2 = psi_hi(s, cell.Ll[v][v2], cell.Lh[v][v2], b2)
    om = Omega_hi(p1, p2, cell.omh[v])
    free = TWO_PI - I(om)
    if free.a <= 0:
        return mpf(0)
    return max(mpf(0), dn((I(s2) * I(s2) - I(s) * I(s)) / 2 * I(mpf(free.a))))


def ringin_lo(cell, e, f, k, s, s_prev, b, muk_lo):
    """Proposition 8.13(vii): Lemma 8.14 (lem:ringin) at v_e for the radii s < s_prev, with psi'' a lower bound of
    psi(s_prev; l, mu_lo[k]) over l in [lambda_lo_ek, lambda_hi_ek], psi' an upper bound of psi(s; l, b) over
    l in [lambda_lo_ef, lambda_hi_ef], omega_lo[e] in the first correction and omega_hi[e] in the second."""
    pin = psi_lo(s_prev, cell.Ll[k][e], cell.Lh[k][e], muk_lo)
    pout = psi_hi(s, cell.Ll[e][f], cell.Lh[e][f], b)
    P2, P1 = I(pin), I(pout)
    t1 = P2 + P1 - I(cell.oml[e])
    t2 = P2 + P1 + I(cell.omh[e]) - TWO_PI
    ang = 2 * P2 - iv.mpf([max(mpf(0), mpf(t1.a)), max(mpf(0), mpf(t1.b))]) \
        - iv.mpf([max(mpf(0), mpf(t2.a)), max(mpf(0), mpf(t2.b))])
    if not (ang.a > 0):
        return mpf(0)
    return max(mpf(0), dn((I(s_prev) ** 2 - I(s) ** 2) / 2 * I(mpf(ang.a))))


def union_hi_cell(cell, radii):
    """Upper bound of the union area for the triangle with third vertex z^, the radius at v_3 increased by delta."""
    r = list(radii)
    r[2] = up(I(r[2]) + I(cell.delta)) if r[2] > 0 else r[2]
    return up(union_iv(cell.T, r))


# ---------------------------------------------------------------------------------------------- T2 cell
def psi2_cell(cell, z0, z1, d=mpf(0.02), nring=192):
    """Sum over k of Psi_{Z,l,k} of Proposition 8.13 for the cell [z0, z1] (lower bound, mpf)."""
    z0, z1 = mpf(z0), mpf(z1)
    if not (z0 > 0):
        return mpf(0)
    rbar = up(-I(C) / (2 * I(KAPPA) * I(z0)))
    K = I(KAPPA)
    total = I(0)
    for k in range(3):
        e, f = cell.roles[k]
        abar = up(2 * I(z1) + I(cell.Lh[e][f]) / K)
        Af = max(cell.muh[f], up(2 * I(z1) + (1 - K) * I(cell.muh[k]) / K))
        Ae = max(cell.muh[e], up(2 * I(z1) + I(cell.Lh[k][e]) / K - I(cell.mul[k])))
        s0 = max(Ae, up(I(abar) - I(Af)))
        muk_hi, muk_lo = cell.muh[k], cell.mul[k]

        def free(x, yv):
            rho0 = max(mpf(0), dn(I(x) - I(cell.Lh[k][e])), dn(I(yv) - I(cell.Lh[k][f])))
            if rho0 >= muk_lo:
                return mpf(0)
            return ring_sum_lo(cell, k, e, f, x, yv, rho0, muk_lo, nring)

        def U(xe, xf):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = xe, xf, muk_hi
            return union_hi_cell(cell, r)
        # quadrant
        L0 = free(s0, Af)
        val = I(0)
        if L0 > 0:
            val = val + I(L0) * I(I_lo(7, U(s0, Af), rbar))
        # strips
        s_prev = s0
        while s_prev > Ae:
            s = max(Ae, dn(I(s_prev) - I(d)))
            b = max(up(I(abar) - I(s)), Af)
            Lj = free(s_prev, b)
            # ring at v_e outside B(v_f, b) u B(v_k, mu_hi): Lemma ring
            Dj = ring_lemma_lo(cell, e, f, b, k, muk_hi, s, s_prev)
            # ring inside B(v_k, mu_k) and outside B(v_f, b): Lemma ringin
            Lr = ringin_lo(cell, e, f, k, s, s_prev, b, muk_lo)
            if Lj > 0 or Lr > 0:
                Uj = U(s, b)
                i1 = I_lo(7, Uj, rbar)
                term = I(0)
                if Lj > 0 and Dj > 0:
                    i2 = I_hi(7, dn(I(Uj) + I(Dj)), rbar)
                    term = term + I(Lj) * (I(i1) - I(i2))
                if Lr > 0:
                    term = term + I(Lr) * I(i1)
                if term.a > 0:
                    val = val + iv.mpf([mpf(term.a), mpf(term.a)])
            s_prev = s
        total = total + iv.mpf([mpf(val.a), mpf(val.a)])
    return dn(total)


# ---------------------------------------------------------------------------------------------- T3 cells
def _free_LR(cell, k, e, f, x, y, rho_m, rho_p, ibin0, nring):
    """Numbers L, R of Proposition 8.24(vii) for the pair (x, y): choice (B) (exact union areas, Lemma 8.21), with
    choice (A) (ring sums) when a union is not proved."""
    xe = up(I(x) + I(cell.delta))
    xf = up(I(y) + I(cell.delta)) if k == 2 else y
    r = [mpf(0)] * 3
    r[e], r[f] = xe, xf
    nfb = STATS["union_fallback"]
    U2 = union_iv(cell.T, r)

    def U3(rho):
        rr = list(r)
        rr[k] = rho
        return union_iv(cell.T, rr)
    Up = U3(rho_p)
    if ibin0:
        L = mpf(0)
        R = max(mpf(0), dn(I(mpf(Up.a)) - I(mpf(U2.b))))
    else:
        Um = U3(rho_m)
        L = max(mpf(0), dn(I(mpf(Um.a)) - I(mpf(U2.b))))
        R = max(mpf(0), dn(I(mpf(Up.a)) - I(mpf(Um.b))))
    if STATS["union_fallback"] == nfb:
        return L, R
    # choice (A)
    STATS["choiceA"] += 1
    rho0 = max(mpf(0), dn(I(x) - I(cell.Lh[k][e])), dn(I(y) - I(cell.Lh[k][f])))
    if ibin0:
        return mpf(0), (ring_sum_lo(cell, k, e, f, x, y, rho0, rho_p, nring) if rho0 < rho_p else mpf(0))
    L = ring_sum_lo(cell, k, e, f, x, y, rho0, rho_m, nring) if rho0 < rho_m else mpf(0)
    R = ring_sum_lo(cell, k, e, f, x, y, rho_m, rho_p, 4)
    return L, R


def _fr2mpf(q):
    return mpf(q.numerator) / q.denominator


def _frac(x):
    m, ex = mp.mpf(x).man_exp
    return Fraction(int(m)) * (Fraction(2) ** ex if ex >= 0 else Fraction(1, 2 ** (-ex)))


def psi3_cell(cell, z0, z1, part, d=mpf(0.04), dth=0.005, nring=48):
    """Sum over k of Psi^hi (part 'high') or Psi^lo (part 'low') of Proposition 8.24 (lower bound, mpf)."""
    z0, z1 = mpf(z0), mpf(z1)
    if not (z0 > 0):
        return mpf(0)
    dth_m = mpf(dth)
    rbar = up(-I(C) / (2 * I(KAPPA) * I(z0)))
    K = I(KAPPA)
    total = I(0)
    for k in range(3):
        e, f = cell.roles[k]
        lek_h, lek_l = cell.Lh[k][e], cell.Ll[k][e]
        lfk_h = cell.Lh[k][f]
        muk_h, muk_l = cell.muh[k], cell.mul[k]
        abar = up(2 * I(z1) + I(cell.Lh[e][f]) / K)
        val = I(0)
        if part == "high":
            sig = up(I(muk_h) - I(muk_l))
            if muk_l > lek_h:
                q = (_frac(muk_l) - _frac(lek_h)) / _frac(dth_m)
                n = math.ceil(q)
                g = [lek_h] + [_fr2mpf(_frac(muk_l) - (n - i) * _frac(dth_m)) for i in range(1, n + 1)]
                g[n] = muk_l
                assert all(g[q] < g[q + 1] for q in range(n)), "bin edges not increasing"
                th_lo = list(g)
                th_hi = [up(I(gi) + I(sig)) for gi in g]
            else:
                n = 0
                g = [lek_h]
                th_lo, th_hi = [lek_l], [lek_h]
            for i in range(n, -1, -1):
                if i == 0:
                    Af = max(cell.muh[f], up(2 * I(z1) + I(muk_h) / K - I(lek_l)))
                    Ae = max(cell.muh[e], up(2 * I(z1) + (1 - K) * I(lek_h) / K))
                    rho_m = mpf(0)
                else:
                    Af = max(cell.muh[f], up(2 * I(z1) + I(muk_l) / K + (1 - K) * I(sig) / K - I(g[i - 1])))
                    Ae = max(cell.muh[e], up(2 * I(z1) + I(lek_h) / K - I(g[i - 1])))
                    rho_m = g[i - 1]
                rho_p = th_lo[i]
                if dn(I(Af) - I(lfk_h)) >= rho_p:
                    break                     # Remark 8.25: this bin and all lower bins have terms 0
                s0 = max(Ae, up(I(abar) - I(Af)))
                # quadrant j = 0
                L, R = _free_LR(cell, k, e, f, s0, Af, rho_m, rho_p, i == 0, nring)
                ups = dn(I(R) * (2 * I(L) + I(R)) / 2)
                if ups > 0:
                    rr = [mpf(0)] * 3
                    rr[e], rr[f], rr[k] = s0, Af, th_hi[i]
                    U0 = union_hi_cell(cell, rr)
                    t = I(ups) * I(I_lo(9, U0, rbar))
                    if t.a > 0:
                        val = val + iv.mpf([mpf(t.a), mpf(t.a)])
                s_prev = s0
                while s_prev > Ae:
                    s = max(Ae, dn(I(s_prev) - I(d)))
                    b = max(up(I(abar) - I(s)), Af)
                    L, R = _free_LR(cell, k, e, f, s_prev, b, rho_m, rho_p, i == 0, nring)
                    ups = dn(I(R) * (2 * I(L) + I(R)) / 2)
                    if ups > 0:
                        rr = [mpf(0)] * 3
                        rr[e], rr[f], rr[k] = s, b, th_hi[i]
                        Uj = union_hi_cell(cell, rr)
                        Dj = ring_lemma_lo(cell, e, f, b, k, th_hi[i], s, s_prev)
                        if Dj > 0:
                            t = I(ups) * (I(I_lo(9, Uj, rbar)) - I(I_hi(9, dn(I(Uj) + I(Dj)), rbar)))
                            if t.a > 0:
                                val = val + iv.mpf([mpf(t.a), mpf(t.a)])
                    s_prev = s
        else:
            if not (lek_l > 0):
                total = total + val
                continue
            sigp = up(I(lek_h) - I(lek_l))
            qq = _frac(lek_l) / _frac(dth_m)
            m = math.ceil(qq) - 1                    # largest m with lek_l - m dth > 0
            gp = [_fr2mpf(_frac(lek_l) - (m - i) * _frac(dth_m)) for i in range(0, m + 1)]
            gp[m] = lek_l
            assert gp[0] > 0 and all(gp[q] < gp[q + 1] for q in range(m)), "low bin edges"
            for i in range(m, 0, -1):
                Af = max(cell.muh[f], up(2 * I(z1) + I(muk_h) / K - I(gp[i - 1])))
                Ae = max(cell.muh[e], up(2 * I(z1) + I(lek_l) / K + (1 - K) * I(sigp) / K - I(gp[i - 1])))
                rho_m, rho_p = gp[i - 1], gp[i]
                if dn(I(Af) - I(lfk_h)) >= rho_p:
                    break
                sp = max(Ae, up(I(abar) - I(Af)))
                L, R = _free_LR(cell, k, e, f, sp, Af, rho_m, rho_p, False, nring)
                ups = dn(I(R) * (3 * I(L) ** 2 + 3 * I(L) * I(R) + I(R) ** 2) / 6)
                if ups > 0:
                    rr = [mpf(0)] * 3
                    rr[e], rr[f], rr[k] = sp, Af, up(I(rho_p) + I(sigp))
                    U0 = union_hi_cell(cell, rr)
                    t = I(ups) * I(I_lo(11, U0, rbar))
                    if t.a > 0:
                        val = val + iv.mpf([mpf(t.a), mpf(t.a)])
        total = total + iv.mpf([mpf(val.a), mpf(val.a)])
    return dn(total)
