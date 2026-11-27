"""
Exact integrands of T2 and T3 at a point (z, zeta), in mpmath, from the definitions of Sections 8.3 to 8.5 of
paper/bhh_bounds.tex.  Written without production code.

Notation (paper).  Unit triangle v1 = (0,0), v2 = (1,0), v3 = z in D; for the open vertex v_k the near vertex v_e
and the far vertex v_f; lambda_ij the sides, mu_i the longer side at v_i, nu_k = lambda_ek.  Level
x = 2 kappa r zeta + c, scaled distances tau = t / r, r_min = -c / (2 kappa zeta).  The paper shows
    T2 = 4 pi kappa int_D int_0^inf F2(z, zeta) dzeta dz,   F2 = sum_k F2_k,
    F2_k(z, zeta) = int_{r_min}^inf 2 r^4 P_r( O_k and gamma > x ) dr,
and the same for T3 with Q_k in place of O_k.  A cell value of the production code is a lower bound of
sum_k F_k at every point of its cell (factor kappa applied by the caller).  This module computes F2, the part F3hi
of F3 with tau_k >= nu_k (routine T3j_lower_u) and the part F3lo with tau_k < nu_k (routine T3j_low_lower_u).

Joint laws (Lemmas 8.10, 8.11, 8.19).  For radii x = (x_e, x_f) let V = B(v_e, x_e) u B(v_f, x_f), and for a disk
B(v_k, rho) let Lam(rho) = |B(v_k, rho) \\ V|, U(rho) = |V u B(v_k, rho)|.  All areas refer to the unit triangle and
scale with r^2.
  T2:  P(tau_e > x_e, tau_f > x_f, N_k = 1) = r^2 Lam(mu_k) e^{-r^2 U(mu_k)}.
  T3:  H(rho; x) = P(tau_e > x_e, tau_f > x_f, tau_k <= rho)
        = e^{-r^2|V|} - e^{-r^2 U}(1 + r^2 Lam)                    for nu_k <= rho < mu_k,
        = e^{-r^2|V|} - e^{-r^2 U}(1 + r^2 Lam + r^4 Lam^2 / 2)      for 0 < rho < nu_k,
       with an atom (r^4/2) Lam(nu_k)^2 e^{-r^2 U(nu_k)} at rho = nu_k and the density
       r^4 Lam Lam' e^{-r^2 U} (high) or (r^6/2) Lam^2 Lam' e^{-r^2 U} (low), Lam' = d Lam / d rho.
Event (8.20/8.22): tau_k < mu_k, tau_e > A_e(tau_k), tau_f > A_f(tau_k), tau_e + tau_f > a, with
  a = 2 zeta + lambda_ef / kappa, A_f(t) = max(mu_f, 2 zeta + mu_k/kappa - t), A_e(t) = max(mu_e, 2 zeta + nu_k/kappa - t);
  for T2 the thresholds are A_f(mu_k), A_e(mu_k) and the condition N_k = 1.
For fixed thresholds the (tau_e, tau_f) region is the quadrant {tau_e > s0, tau_f > A_f}, s0 = max(A_e, a - A_f),
plus the strip {A_e < tau_e <= s0, tau_f > a - tau_e}.  The strip is integrated over sigma = tau_e with the density
-d/dx_e of the survival function, which involves the arc lengths on the circle C_e = {|p - v_e| = sigma}:
  lV = length of C_e outside B(v_f, b),  lout(rho) = length outside B(v_f, b) u B(v_k, rho),  lin = lV - lout.
For T3 the strip is integrated over rho first: for fixed sigma (b = a - sigma) the admissible rho form the interval
(rho1(sigma), rho2) with rho1 = max(rho_lo, 2 zeta + nu_k/kappa - sigma, 2 zeta + mu_k/kappa - b), and
int -d/dx_e dH(rho) over that interval equals G(rho1) - G(rho2) with closed-form G, because the integral of the
rho-density at fixed x is H.  This removes the corner terms of the two-dimensional density.

Size integral: a term c(z) r^m e^{-r^2 U} integrates to c(z) I_{m+5}(U, r_min), I_p(U, r0) = U^{-p/2} Gamma(p/2, U r0^2)
(paper: int_{r0}^inf r^{p-1} e^{-r^2 U} dr = I_p / 2).  With mode ('R', r) the module returns the probability
at the fixed size r instead (I_p replaced by r^{p-5} e^{-r^2 U}); the Monte Carlo test uses this mode.

Resulting formulas per open vertex k (J_p = I_p or its fixed-r counterpart):
  F2_k  = Lam J7(U) |_{x=(s0, A_f), rho=mu_k} + int_{A_e}^{s0} [lin J7(U) + Lam lout J9(U)] dsigma |_{rho=mu_k}
  F3hi_k = (1/2) Lam^2 J9(U) |_{rho=nu_k, x=(s0(nu_k), A_f(nu_k))}
         + int_{nu_k}^{mu_k} Lam Lam' J9(U) drho |_{x=(s0(rho), A_f(rho))}
         + int_{A_e(nu_k)}^{a - A_f(nu_k)} [Lam lin J9(U) + (1/2) Lam^2 lout J11(U)] dsigma |_{rho=nu_k}
         + int_{A_e(mu_k)}^{a - A_f(mu_k)} [Ghi(rho1) - Ghi(mu_k)] dsigma,   Ghi = lV J7(U) + Lam lout J9(U)
  F3lo_k = int_0^{nu_k} (1/2) Lam^2 Lam' J11(U) drho |_{x=(s0(rho), A_f(rho))}
         + int_{A_e(nu_k)}^{a - A_f(nu_k)} [Glo(rho1) - Glo(nu_k)] dsigma,
           Glo = lV J7(U) + Lam lV J9(U) + (1/2) Lam^2 lout J11(U)
Quadrature: every one-dimensional integral is split at the kinks of the piecewise linear radii, at the tangencies
of each pair of circles and at the parameters where an intersection point of two circles lies on the third circle
(sign changes of a scan, refined by bisection), and each piece is integrated by Gauss-Legendre after the substitution
t -> 3t^2 - 2t^3, which removes square-root singularities at the ends of the pieces.
"""
import math
from mpmath import mp, mpf
from geom_mp import union_info, union3_fast, TriGeom

mp.dps = 30
KAPPA = mpf(0.54)          # exact value of the double nearest to 0.54
C = mpf(-0.08)             # exact value of the double nearest to -0.08

# ---------------------------------------------------------------------------------------------- Gauss-Legendre
_GL = {}


def gl_nodes(n):
    """Nodes and weights of the n-point Gauss-Legendre rule on [0, 1] at the working precision."""
    key = (n, mp.prec)
    if key in _GL:
        return _GL[key]
    xs, ws = [], []
    for i in range(1, n + 1):
        x = mp.cos(mp.pi * (i - mpf(1) / 4) / (n + mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mpf(1), x
            for m in range(2, n + 1):
                p0, p1 = p1, ((2 * m - 1) * x * p1 - (m - 1) * p0) / m
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mpf(10) ** (-mp.dps - 5):
                break
        p0, p1 = mpf(1), x
        for m in range(2, n + 1):
            p0, p1 = p1, ((2 * m - 1) * x * p1 - (m - 1) * p0) / m
        dp = n * (x * p1 - p0) / (x * x - 1)
        xs.append((1 - x) / 2)
        ws.append(1 / ((1 - x * x) * dp * dp))       # weight 2/((1-x^2) P'^2) on [-1,1], halved for [0,1]
    _GL[key] = (xs, ws)
    return xs, ws


# ---------------------------------------------------------------------------------------------- size integral
def gamma_half(n2, x):
    """Gamma(n2/2, x) for odd n2 >= 1 and x >= 0, by Gamma(s+1, x) = s Gamma(s, x) + x^s e^-x from
    Gamma(1/2, x) = sqrt(pi) erfc(sqrt(x)).  All terms are nonnegative."""
    if x == 0:
        return mp.gamma(mpf(n2) / 2)
    sx = mp.sqrt(x)
    ex = mp.exp(-x)
    g = mp.sqrt(mp.pi) * mp.erfc(sx)
    s = mpf(1) / 2
    xs = sx                      # x^s
    while 2 * s < n2:
        g = s * g + xs * ex
        s += 1
        xs *= x
    return g


class Size:
    """('I', r_min): J_p(U) = U^{-p/2} Gamma(p/2, U r_min^2);  ('R', r): J_p(U) = r^{p-5} e^{-r^2 U}."""

    def __init__(self, kind, val):
        self.kind = kind
        self.val = mpf(val)

    def J(self, p, U):
        if U <= 0:
            raise ValueError("union area must be positive")
        if self.kind == 'I':
            return gamma_half(p, U * self.val ** 2) / U ** (mpf(p) / 2)
        r = self.val
        return r ** (p - 5) * mp.exp(-r * r * U)


# ---------------------------------------------------------------------------------------------- triangle
class Tri:
    """Unit triangle (0,0), (1,0), z with the roles of Section 8.3: for the open vertex k (0-based) the near vertex e
    and the far vertex f are found from the side lengths."""

    def __init__(self, xi, eta):
        self.xi, self.eta = mpf(xi), mpf(eta)
        self.v = [(mpf(0), mpf(0)), (mpf(1), mpf(0)), (self.xi, self.eta)]
        self.vf = [(0.0, 0.0), (1.0, 0.0), (float(xi), float(eta))]
        L = [[mpf(0)] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                if i != j:
                    L[i][j] = mp.sqrt((self.v[i][0] - self.v[j][0]) ** 2 + (self.v[i][1] - self.v[j][1]) ** 2)
        self.L = L
        self.mu = [max(L[i][j] for j in range(3) if j != i) for i in range(3)]
        self.tg = TriGeom(self.v)
        self.roles = []
        for k in range(3):
            o = [j for j in range(3) if j != k]
            e, f = (o[0], o[1]) if L[k][o[0]] < L[k][o[1]] else (o[1], o[0])
            self.roles.append((e, f))


def _union(tri, radii):
    """Union of the disks B(v_i, radii[i]); returns (area, exposed angles).  union3_fast agrees with the general
    routine geom_mp.union_info to 3e-30 on 3000 random configurations (logs/test_geom.log)."""
    return union3_fast(tri.tg, radii)


# ---------------------------------------------------------------------------------------------- breakpoints
def _circle_points(c1, r1, c2, r2):
    dx, dy = c2[0] - c1[0], c2[1] - c1[1]
    d = math.hypot(dx, dy)
    if d == 0.0 or d >= r1 + r2 or d <= abs(r1 - r2):
        return None
    t = (r1 * r1 - r2 * r2 + d * d) / (2 * d)
    h2 = r1 * r1 - t * t
    if h2 <= 0:
        return None
    h = math.sqrt(h2)
    ux, uy = dx / d, dy / d
    return ((c1[0] + t * ux - h * uy, c1[1] + t * uy + h * ux), (c1[0] + t * ux + h * uy, c1[1] + t * uy - h * ux))


def _events(tri, radf, t):
    """Values of the functions whose zeros are structure changes of the three circles at the parameter t:
    d - (r_i + r_j), d - |r_i - r_j| for each pair, and the power of each intersection point with respect to the
    third circle (None when the pair does not cross)."""
    r = radf(t)
    c = tri.vf
    out = []
    for (i, j, l) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        if r[i] <= 0 or r[j] <= 0:
            out += [None, None, None, None]
            continue
        d = math.hypot(c[i][0] - c[j][0], c[i][1] - c[j][1])
        out.append(d - (r[i] + r[j]))
        out.append(d - abs(r[i] - r[j]))
        pts = _circle_points(c[i], r[i], c[j], r[j])
        if pts is None or r[l] <= 0:
            out += [None, None]
        else:
            for p in pts:
                out.append((p[0] - c[l][0]) ** 2 + (p[1] - c[l][1]) ** 2 - r[l] ** 2)
    return out


def breakpoints(tri, radf, t0, t1, kinks, nscan=48):
    """Sorted parameters in (t0, t1) where the structure of the three circles with radii radf(t) changes, plus the
    given kinks.  radf takes a float and returns three floats."""
    pts = sorted(set([t0, t1] + [k for k in kinks if t0 < k < t1]))
    out = set(pts)
    for a, b in zip(pts[:-1], pts[1:]):
        ts = [a + (b - a) * q / nscan for q in range(nscan + 1)]
        vals = [_events(tri, radf, t) for t in ts]
        for m in range(len(ts) - 1):
            for q in range(len(vals[m])):
                u, w = vals[m][q], vals[m + 1][q]
                if u is None or w is None or u == 0.0 or w == 0.0 or (u > 0) == (w > 0):
                    continue
                lo, hi, flo = ts[m], ts[m + 1], u
                for _ in range(60):
                    mid = 0.5 * (lo + hi)
                    fm = _events(tri, radf, mid)[q]
                    if fm is None:
                        break
                    if (fm > 0) == (flo > 0):
                        lo, flo = mid, fm
                    else:
                        hi = mid
                    if hi - lo <= 1e-15 * max(1.0, abs(lo)):
                        break
                out.add(0.5 * (lo + hi))
    return sorted(out)


RTOL = mpf(10) ** -13       # relative tolerance of the adaptive quadrature
MAXDEPTH = 40
LEAF_BUDGET = 1500          # largest number of accepted leaves of one integral; the differences of the leaves that
                            # are accepted because of the budget or the depth limit stay in the error estimate
GLOBAL_SCALE = mpf(0)       # set by F2, F3hi, F3lo to a first estimate of the whole integrand at the point, so that
                            # the tolerance of every integral is relative to the quantity that is compared
ADAPT = True                # False: first pass without refinement (used for GLOBAL_SCALE)
_CACHE = {}                 # pieces and first estimates of the first pass, reused by the second pass (same values)
_CACHE_ON = False
_KEY = [0]                  # running number of the integrals in one pass; both passes call them in the same order
STATS = {"leaves": 0, "maxdepth_hit": 0, "budget_hit": 0}


def _gl_piece(f, a, b, xs, ws):
    h = b - a
    tot = mpf(0)
    for s, w in zip(xs, ws):
        tt = a + h * s * s * (3 - 2 * s)
        tot += w * h * 6 * s * (1 - s) * f(tt)
    return tot


def _adapt(f, a, b, q, xs, ws, atol, depth, budget):
    """Adaptive bisection: accept the two halves when they agree with the whole piece within atol; budget is a
    one-element list with the number of leaves still allowed."""
    m = (a + b) / 2
    q1 = _gl_piece(f, a, m, xs, ws)
    q2 = _gl_piece(f, m, b, xs, ws)
    err = abs(q1 + q2 - q)
    if err <= atol or depth >= MAXDEPTH or budget[0] <= 0:
        STATS["leaves"] += 1
        budget[0] -= 1
        if err > atol:
            STATS["maxdepth_hit" if depth >= MAXDEPTH else "budget_hit"] += 1
        return q1 + q2, err
    r1, e1 = _adapt(f, a, m, q1, xs, ws, atol / 2, depth + 1, budget)
    r2, e2 = _adapt(f, m, b, q2, xs, ws, atol / 2, depth + 1, budget)
    return r1 + r2, e1 + e2


def integrate(f, tri, radf, t0, t1, kinks, n):
    """int_{t0}^{t1} f(t) dt, f evaluated with mpf arguments.  Pieces from breakpoints(); on each piece n-point
    Gauss-Legendre after the substitution t = a + (b - a)(3s^2 - 2s^3), refined by adaptive bisection until two
    successive estimates agree within RTOL times the first estimate of the whole integral.  Returns (value, error
    estimate), the estimate being the sum of the last differences."""
    if not (t1 > t0):
        return mpf(0), mpf(0)
    _KEY[0] += 1
    key = _KEY[0]
    xs, ws = gl_nodes(n)
    if _CACHE_ON and ADAPT and key in _CACHE:
        pieces, qs = _CACHE[key]
    else:
        br = breakpoints(tri, lambda t: [float(v) for v in radf(mpf(t))], float(t0), float(t1), [float(k) for k in kinks])
        br[0] = t0
        br[-1] = t1
        br = [mpf(b) for b in br]
        pieces = [(a, b) for a, b in zip(br[:-1], br[1:]) if b > a]
        qs = [_gl_piece(f, a, b, xs, ws) for (a, b) in pieces]
        if _CACHE_ON and not ADAPT:
            _CACHE[key] = (pieces, qs)
    scale = sum(abs(q) for q in qs)
    if not ADAPT:
        return sum(qs), mpf(0)
    if scale == 0 and GLOBAL_SCALE == 0:
        return mpf(0), mpf(0)
    atol = RTOL * max(scale, GLOBAL_SCALE) / len(pieces)
    tot, err = mpf(0), mpf(0)
    budget = [LEAF_BUDGET]
    for (a, b), q in zip(pieces, qs):
        v, e = _adapt(f, a, b, q, xs, ws, atol, 0, budget)
        tot += v
        err += e
    return tot, err


# ---------------------------------------------------------------------------------------------- integrands
def _geom(tri, k, e, f, xe, xf, rho):
    """For the radii xe, xf at v_e, v_f and rho at v_k: U, |V|, Lam, lV, lout, Lam' (= d Lam / d rho)."""
    rad = [mpf(0)] * 3
    rad[e], rad[f], rad[k] = xe, xf, rho
    U, ex3 = _union(tri, rad)
    rad2 = [mpf(0)] * 3
    rad2[e], rad2[f] = xe, xf
    V, ex2 = _union(tri, rad2)
    lam = U - V
    if lam < 0:
        lam = mpf(0)
    return U, V, lam, xe * ex2[e], xe * ex3[e], rho * ex3[k]


def _setup(tri, k, zeta):
    e, f = tri.roles[k]
    zeta = mpf(zeta)
    lam_ef, nu, muk = tri.L[e][f], tri.L[k][e], tri.mu[k]
    a = 2 * zeta + lam_ef / KAPPA
    def Af(t): return max(tri.mu[f], 2 * zeta + muk / KAPPA - t)
    def Ae(t): return max(tri.mu[e], 2 * zeta + nu / KAPPA - t)
    def s0(t): return max(Ae(t), a - Af(t))
    kAf = 2 * zeta + muk / KAPPA - tri.mu[f]       # kink of Af
    kAe = 2 * zeta + nu / KAPPA - tri.mu[e]        # kink of Ae
    return e, f, zeta, nu, muk, a, Af, Ae, s0, kAf, kAe


def F2_k(tri, k, zeta, size, n=12):
    e, f, zeta, nu, muk, a, Af, Ae, s0, _, _ = _setup(tri, k, zeta)
    A_f, A_e = Af(muk), Ae(muk)
    S0 = max(A_e, a - A_f)
    U, V, lam, lV, lout, _ = _geom(tri, k, e, f, S0, A_f, muk)
    val = lam * size.J(7, U) if lam > 0 else mpf(0)
    err = mpf(0)
    if S0 > A_e:
        def radf(s):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = s, a - s, muk
            return r
        def g(s):
            U, V, lam, lV, lout, _ = _geom(tri, k, e, f, s, a - s, muk)
            lin = lV - lout
            return lin * size.J(7, U) + lam * lout * size.J(9, U)
        v, er = integrate(g, tri, radf, A_e, S0, [], n)
        val += v; err += er
    return val, err


def F3hi_k(tri, k, zeta, size, n=12):
    e, f, zeta, nu, muk, a, Af, Ae, s0, kAf, kAe = _setup(tri, k, zeta)
    val = mpf(0)
    err = mpf(0)
    # (1) quadrant, atom at tau_k = nu_k
    U, V, lam, lV, lout, _ = _geom(tri, k, e, f, s0(nu), Af(nu), nu)
    if lam > 0:
        val += lam * lam / 2 * size.J(9, U)
    # (2) quadrant, density on nu_k < tau_k < mu_k
    kinks = [kAf, kAe]
    # s0 = max(Ae, a - Af): Ae - (a - Af) is piecewise linear with the kinks of Ae and Af; on each piece the zero
    # is added as a kink
    def d_s0(t): return Ae(t) - (a - Af(t))
    cand = sorted(set([nu, muk] + [q for q in kinks if nu < q < muk]))
    for p, q in zip(cand[:-1], cand[1:]):
        dp, dq = d_s0(p), d_s0(q)
        if (dp > 0) != (dq > 0) and dp != 0 and dq != 0:
            kinks.append(p + (q - p) * dp / (dp - dq))
    def radq(t):
        r = [mpf(0)] * 3
        r[e], r[f], r[k] = s0(t), Af(t), t
        return r
    def gq(t):
        U, V, lam, lV, lout, dlam = _geom(tri, k, e, f, s0(t), Af(t), t)
        return lam * dlam * size.J(9, U) if lam > 0 else mpf(0)
    v, er = integrate(gq, tri, radq, nu, muk, kinks, n)
    val += v; err += er
    # (3) strip, atom at tau_k = nu_k
    lo, hi = Ae(nu), a - Af(nu)
    if hi > lo:
        def rads(s):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = s, a - s, nu
            return r
        def gs(s):
            U, V, lam, lV, lout, _ = _geom(tri, k, e, f, s, a - s, nu)
            if lam <= 0:
                return mpf(0)
            return lam * (lV - lout) * size.J(9, U) + lam * lam / 2 * lout * size.J(11, U)
        v, er = integrate(gs, tri, rads, lo, hi, [], n)
        val += v; err += er
    # (4) strip, density on (rho1(sigma), mu_k)
    lo, hi = Ae(muk), a - Af(muk)
    if hi > lo:
        def rho1(s): return max(nu, 2 * zeta + nu / KAPPA - s, 2 * zeta + muk / KAPPA - (a - s))
        k1 = 2 * zeta + nu / KAPPA - nu                    # theta_e = nu
        k2 = a - (2 * zeta + muk / KAPPA) + nu             # theta_f = nu
        k3 = (a - muk / KAPPA + nu / KAPPA) / 2            # theta_e = theta_f
        kin = [k1, k2, k3]
        def Ghi(s, rho):
            U, V, lam, lV, lout, _ = _geom(tri, k, e, f, s, a - s, rho)
            return lV * size.J(7, U) + (lam * lout * size.J(9, U) if lam > 0 else 0)
        def gc(s):
            return Ghi(s, rho1(s)) - Ghi(s, muk)
        # structure changes of both configurations (rho1(sigma) and mu_k) are breakpoints
        def rad1(s):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = s, a - s, rho1(s)
            return r
        def rad2(s):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = s, a - s, muk
            return r
        b2 = breakpoints(tri, lambda t: [float(v) for v in rad2(mpf(t))], float(lo), float(hi), [float(q) for q in kin])
        v, er = integrate(gc, tri, rad1, lo, hi, kin + [mpf(q) for q in b2], n)
        val += v; err += er
    return val, err


def F3lo_k(tri, k, zeta, size, n=12):
    e, f, zeta, nu, muk, a, Af, Ae, s0, kAf, kAe = _setup(tri, k, zeta)
    val = mpf(0)
    err = mpf(0)
    # (5) quadrant, density on 0 < tau_k < nu_k
    kinks = [kAf, kAe]
    def d_s0(t): return Ae(t) - (a - Af(t))
    cand = sorted(set([mpf(0), nu] + [q for q in kinks if 0 < q < nu]))
    for p, q in zip(cand[:-1], cand[1:]):
        dp, dq = d_s0(p), d_s0(q)
        if (dp > 0) != (dq > 0) and dp != 0 and dq != 0:
            kinks.append(p + (q - p) * dp / (dp - dq))
    def radq(t):
        r = [mpf(0)] * 3
        r[e], r[f], r[k] = s0(t), Af(t), t
        return r
    def gq(t):
        if t <= 0:
            return mpf(0)
        U, V, lam, lV, lout, dlam = _geom(tri, k, e, f, s0(t), Af(t), t)
        return lam * lam / 2 * dlam * size.J(11, U) if lam > 0 else mpf(0)
    v, er = integrate(gq, tri, radq, mpf(0), nu, kinks, n)
    val += v; err += er
    # (6) strip, density on (rho1(sigma), nu_k)
    lo, hi = Ae(nu), a - Af(nu)
    if hi > lo:
        def rho1(s): return max(mpf(0), 2 * zeta + nu / KAPPA - s, 2 * zeta + muk / KAPPA - (a - s))
        k1 = 2 * zeta + nu / KAPPA
        k2 = a - (2 * zeta + muk / KAPPA)
        k3 = (a - muk / KAPPA + nu / KAPPA) / 2
        kin = [k1, k2, k3]
        def Glo(s, rho):
            U, V, lam, lV, lout, _ = _geom(tri, k, e, f, s, a - s, rho)
            return lV * size.J(7, U) + lam * lV * size.J(9, U) + lam * lam / 2 * lout * size.J(11, U)
        def gc(s):
            return Glo(s, rho1(s)) - Glo(s, nu)
        def rad1(s):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = s, a - s, rho1(s)
            return r
        def rad2(s):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = s, a - s, nu
            return r
        b2 = breakpoints(tri, lambda t: [float(v) for v in rad2(mpf(t))], float(lo), float(hi), [float(q) for q in kin])
        v, er = integrate(gc, tri, rad1, lo, hi, kin + [mpf(q) for q in b2], n)
        val += v; err += er
    return val, err


def _two_pass(fk, tri, zeta, size, n):
    """First pass without refinement gives an estimate of the whole integrand at the point; the second pass refines
    every integral to RTOL times that estimate (or times its own size when this is larger)."""
    global ADAPT, GLOBAL_SCALE, _CACHE_ON
    _CACHE.clear()
    _CACHE_ON = True
    _KEY[0] = 0
    ADAPT = False
    try:
        est = abs(sum(fk(tri, k, zeta, size, n)[0] for k in range(3)))
    finally:
        ADAPT = True
    GLOBAL_SCALE = est
    _KEY[0] = 0
    try:
        vals = [fk(tri, k, zeta, size, n) for k in range(3)]
    finally:
        GLOBAL_SCALE = mpf(0)
        _CACHE_ON = False
        _CACHE.clear()
    return sum(v for v, _ in vals), sum(e for _, e in vals), [v for v, _ in vals]


def F2(xi, eta, zeta, n=12, size=None):
    tri = Tri(xi, eta)
    if size is None:
        size = Size('I', -C / (2 * KAPPA * mpf(zeta)))
    return _two_pass(F2_k, tri, zeta, size, n)


def F3hi(xi, eta, zeta, n=12, size=None):
    tri = Tri(xi, eta)
    if size is None:
        size = Size('I', -C / (2 * KAPPA * mpf(zeta)))
    return _two_pass(F3hi_k, tri, zeta, size, n)


def F3lo(xi, eta, zeta, n=12, size=None):
    tri = Tri(xi, eta)
    if size is None:
        size = Size('I', -C / (2 * KAPPA * mpf(zeta)))
    return _two_pass(F3lo_k, tri, zeta, size, n)
