"""Verified far and bonus tables of Option 1 of gap2/design/DESIGN.md (task A3 of the verified prototype, gate G2).

Every floating-point operation whose result may be inexact is followed by a step to the neighbouring double in the
safe direction (up/dn of cert/verified.py, np.nextafter).  exp and acos come from cert/verified.py (expneg, acos_lo,
acos_hi, lens_bounds), which builds them from + - * / sqrt with explicit truncation bounds; math.sqrt is correctly
rounded (IEEE 754) and is always followed by up/dn.  No other library function enters a bound.

Constants: kappa = 0.54 and c = -0.08 are the binary64 values; every formula below uses these exact doubles.

API (all njit; inputs are exact doubles; a box is (r3lo, r3hi, slo, shi) with s = r3 - r2, r3lo > 0, slo >= 0 and
r3lo - shi > 0; phi bins are [edges[b], edges[b+1]] inside [0, PI_HI]):

  far_tables(t, r3lo, r3hi, slo, shi, edges, ubase, out, info)
      out[b, 0:8] = T00+, IQ10+, IQ01+, IQ11+, K00-, K10-, K01-, K11- for bin b, with the far integrals of Lemma 6
      restricted to r3 < |x| <= r3 + umax, umax = ubase[-1];
      info[0] = tau (tail, u > umax, independent of the bin), info[1] = u steps evaluated, info[2] = u steps of the
      aligned grid, info[3] = remainder added to the upper bounds by the early stop, info[4] = number of derivative
      signs not certified in the half-angle, fc enclosures (mean-value fallback used), info[5] = 1 if the box is invalid.
  bonus_tables(t, r3lo, r3hi, slo, shi, edges, h1, out, info)
      out[b, 0:4] = Psi_all-, Psi_B2-, Psi_B3-, Psi_B23- (X = B(o, r2), B2, B3, B2 n B3); info[0] = r1 steps,
      info[1] = 1 if the box is invalid.
  tail_tau(t, r3lo, r3hi, slo, shi, umax) -> tau
  Python helpers: default_ugrid(), phi_bin_edges(nbins), far_table_cell(...), bonus_table_cell(...).

Guarantee: for every configuration (r2, r3, phi) with (r3, r3 - r2) in the box and phi in bin b,
  T00 <= T00+, IQ_ab <= IQ_ab+, K_ab >= K_ab- >= 0 (far integrals over r3 < |x| <= r3 + umax),
  int_{|x| > r3 + umax} Q(k0_x, A_x) 1{x not in R2 u R3} dx <= tau, Psi_X >= Psi_X- >= 0.
The class-summed far integrand of Lemma 6 is at most Q(k0_x, A_x) 1{x not in R2 u R3} (Ebar J <= 1, fc dQ >= 0), so
tau is the tail of Proposition 9.

Rules (DESIGN.md Lemma 11 and its last paragraph) with the corrections of gap2/verify_math/REPORT.md:
- issue 2: a half-angle that may reach pi is the whole circle; all arcs are closed; membership of a piece of the
  circle is decided combinatorially from the sorted endpoints (no midpoint tests); sure sets are rounded inward and
  possible sets outward, so a computed sure set lies inside the true one and a computed possible set contains it;
  upper bounds integrate over [-PI_HI, PI_HI] (covers the circle), lower bounds over [-PI_LO, PI_LO].
- issue 3: B half-angles are nonincreasing along rays: possible B membership at u_a, sure B membership at u_b.
- issue 4: k_o by its corner rule (k_o- at (r3hi, u_a), k_o+ at (r3lo, u_b)); A by its corner rule, which holds
  because A is nondecreasing in r3 at fixed u (proof in README_A3.md, Lemma A); fc- by a derivative enclosure over the
  box (monotone corner where the signs of both partial derivatives are certified, mean-value bound otherwise),
  never below the decoupled interval bound.
- half-angle extremes over a box: gamma = (rho^2 + r^2 - R^2)/(2 rho r) is enclosed over the box by the same
  corner-or-mean-value rule; half-angle = arccos(gamma) is nonincreasing in gamma.
- issue 9: the u grid contains u*(r3lo) (rounded down) and u*(r3hi) (rounded up), u* = ((2 kappa - 1) r3 + c + t)/
  (1 - kappa), so k_o is uncertain only on the step between them.
- tail (Section 3.3 with issue 7): tau = sum over u steps beyond umax of 2 pi (u_b - u_a)(r3hi + (u_a + u_b)/2)
  Q(k-, A-(u_a)), k- = k_o- plus the sure full-circle memberships of p3 and p2 in X, A- = A(r3lo, u_a); the sum
  stops at the radius where R2 surely covers the whole circle (the integrand is 0 beyond, Lemma 4).
"""
import math
import os
import sys

sys.dont_write_bytecode = True
_HERE = os.path.dirname(os.path.abspath(__file__))
_CACHE = os.path.join(_HERE, 'numba_cache')
os.environ.setdefault('NUMBA_CACHE_DIR', _CACHE)

import numpy as np  # noqa: E402
import numba  # noqa: E402
from numba import njit  # noqa: E402

if not str(numba.config.CACHE_DIR).startswith(_HERE):
    numba.config.CACHE_DIR = _CACHE

_CERT = os.path.normpath(os.path.join(_HERE, '..', '..', 'cert'))
if _CERT not in sys.path:
    sys.path.insert(0, _CERT)
from verified import up, dn, expneg, acos_lo, acos_hi, lens_bounds, PI_LO, PI_HI  # noqa: E402

KAPPA = 0.54
C = -0.08
EMPTY = -1.0                  # half-width marker: no point of the circle
FULL = 10.0                   # half-width marker: the whole circle
BIG = 8.0                     # interval end beyond the angle domain [-PI_HI, PI_HI]
TWO_PI_LO = 2.0 * PI_LO       # exact
TWO_PI_HI = 2.0 * PI_HI       # exact
REM_TOL = 1e-12               # early stop of the u loop: remaining upper-bound mass below this is added explicitly
NSETS = 14                    # far sets: 0 sR3 1 sG3 2 pB3 3 pR3 4 pG3 5 sB3 6 sR2 7 sG2 8 pB2 9 pR2 10 pG2 11 sB2
D_HI = 12                     # domain of the upper bounds [-PI_HI, PI_HI]
D_LO = 13                     # domain of the lower bounds [-PI_LO, PI_LO]


# ------------------------------------------------------------------------------------------- interval helpers
@njit(inline='always')
def iadd(al, ah, bl, bh):
    return dn(al + bl), up(ah + bh)


@njit(inline='always')
def isub(al, ah, bl, bh):
    return dn(al - bh), up(ah - bl)


@njit(inline='always')
def imul(al, ah, bl, bh):
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = min(min(p1, p2), min(p3, p4))
    hi = max(max(p1, p2), max(p3, p4))
    return dn(lo), up(hi)


@njit(inline='always')
def idivp(al, ah, bl, bh):
    """a / b for b > 0 (bl > 0)"""
    lo = al / bh if al >= 0.0 else al / bl
    hi = ah / bl if ah >= 0.0 else ah / bh
    return dn(lo), up(hi)


@njit(inline='always')
def isqr(al, ah):
    if al >= 0.0:
        return max(dn(al * al), 0.0), up(ah * ah)
    if ah <= 0.0:
        return max(dn(ah * ah), 0.0), up(al * al)
    m = ah if ah > -al else -al
    return 0.0, up(m * m)


@njit(inline='always')
def lin3(p0, p1, p2, r3a, r3b, sa, sb):
    """p0 + p1 r3 + p2 s for r3 in [r3a, r3b], s in [sa, sb]; p0 exact, p1, p2 in {-1, 0, 1}"""
    lo = p0
    hi = p0
    if p1 > 0.0:
        lo = dn(lo + r3a)
        hi = up(hi + r3b)
    elif p1 < 0.0:
        lo = dn(lo - r3b)
        hi = up(hi - r3a)
    if p2 > 0.0:
        lo = dn(lo + sa)
        hi = up(hi + sb)
    elif p2 < 0.0:
        lo = dn(lo - sb)
        hi = up(hi - sa)
    return lo, hi


@njit(inline='always')
def aff3(c0l, c0h, c1l, c1h, c2l, c2h, r3a, r3b, sa, sb):
    """c0 + c1 r3 + c2 s with interval coefficients, r3 in [r3a, r3b] (> 0), s in [sa, sb] (>= 0)"""
    lo = c0l
    hi = c0h
    if c1l != 0.0 or c1h != 0.0:
        al, ah = imul(c1l, c1h, r3a, r3b)
        lo = dn(lo + al)
        hi = up(hi + ah)
    if c2l != 0.0 or c2h != 0.0:
        al, ah = imul(c2l, c2h, sa, sb)
        lo = dn(lo + al)
        hi = up(hi + ah)
    return lo, hi


@njit(inline='always')
def gam_iv(rhl, rhh, rl, rh, Rl, Rh):
    """(rho^2 + r^2 - R^2)/(2 rho r) for rho, r > 0 (naive interval evaluation)"""
    a2l, a2h = isqr(rhl, rhh)
    b2l, b2h = isqr(rl, rh)
    c2l, c2h = isqr(Rl, Rh)
    nl = dn(dn(a2l + b2l) - c2h)
    nh = up(up(a2h + b2h) - c2l)
    dl = dn(2.0 * dn(rhl * rl))
    dh = up(2.0 * up(rhh * rh))
    return idivp(nl, nh, dl, dh)


@njit(inline='always')
def dgam(rhl, rhh, rl, rh, Rl, Rh, gl, gh, px, qx, Rxl, Rxh):
    """enclosure of d gamma/dx = (rho rho_x + r r_x - R R_x)/(rho r) - gamma (rho_x/rho + r_x/r)
    with rho_x = px, r_x = qx in {-1, 0, 1} and R_x in [Rxl, Rxh]"""
    t1l = 0.0
    t1h = 0.0
    if px > 0.0:
        t1l = rhl
        t1h = rhh
    elif px < 0.0:
        t1l = -rhh
        t1h = -rhl
    if qx > 0.0:
        t1l = dn(t1l + rl)
        t1h = up(t1h + rh)
    elif qx < 0.0:
        t1l = dn(t1l - rh)
        t1h = up(t1h - rl)
    if Rxl != 0.0 or Rxh != 0.0:
        cl, ch = imul(Rl, Rh, Rxl, Rxh)
        t1l = dn(t1l - ch)
        t1h = up(t1h - cl)
    denl = dn(rhl * rl)
    denh = up(rhh * rh)
    t1l, t1h = idivp(t1l, t1h, denl, denh)
    t2l = 0.0
    t2h = 0.0
    if px > 0.0:
        t2l = dn(1.0 / rhh)
        t2h = up(1.0 / rhl)
    elif px < 0.0:
        t2l = dn(-1.0 / rhl)
        t2h = up(-1.0 / rhh)
    if qx > 0.0:
        t2l = dn(t2l + dn(1.0 / rh))
        t2h = up(t2h + up(1.0 / rl))
    elif qx < 0.0:
        t2l = dn(t2l - up(1.0 / rl))
        t2h = up(t2h - dn(1.0 / rh))
    ml, mh = imul(gl, gh, t2l, t2h)
    return dn(t1l - mh), up(t1h - ml)


@njit(inline='always')
def pick(lo, hi, m, hw, dl, dh, want_max):
    """coordinate at which a function with derivative in [dl, dh] along [lo, hi] attains its max (min), and the
    mean-value error term when the sign is not certified (then the midpoint m with half-width hw is used)"""
    if dl >= 0.0:
        return (hi if want_max else lo), 0.0, 0
    if dh <= 0.0:
        return (lo if want_max else hi), 0.0, 0
    dm = dh if dh > -dl else -dl
    return m, up(dm * hw), 1


@njit(cache=True)
def gbox(p0, p1, p2, q0, q1, q2, R0l, R0h, R1l, R1h, R2l, R2h, r3lo, r3hi, slo, shi):
    """Enclosure of gamma = (rho^2 + r^2 - R^2)/(2 rho r) over the box r3 in [r3lo, r3hi], s in [slo, shi], with
    rho = p0 + p1 r3 + p2 s, r = q0 + q1 r3 + q2 s (p0, q0 exact; p1, p2, q1, q2 in {-1, 0, 1}),
    R = R0 + R1 r3 + R2 s (interval coefficients).  Requires rho > 0 and r > 0 on the box.
    Returns (gmin_lo, gmax_hi, Rmin_lo, nfallback).
    Rule: partial derivatives enclosed over the box; a variable with a certified sign is fixed at the end where the
    maximum (minimum) lies; otherwise the midpoint is used and |derivative| x half-width is added (mean value
    theorem along the segment, which stays in the box).  The result is intersected with the naive enclosure."""
    rhl, rhh = lin3(p0, p1, p2, r3lo, r3hi, slo, shi)
    rl, rh = lin3(q0, q1, q2, r3lo, r3hi, slo, shi)
    Rl, Rh = aff3(R0l, R0h, R1l, R1h, R2l, R2h, r3lo, r3hi, slo, shi)
    gbl, gbh = gam_iv(rhl, rhh, rl, rh, Rl, Rh)
    d3l, d3h = dgam(rhl, rhh, rl, rh, Rl, Rh, gbl, gbh, p1, q1, R1l, R1h)
    sdep = (p2 != 0.0) or (q2 != 0.0) or (R2l != 0.0) or (R2h != 0.0)
    if sdep:
        dsl, dsh = dgam(rhl, rhh, rl, rh, Rl, Rh, gbl, gbh, p2, q2, R2l, R2h)
    else:
        dsl = 0.0
        dsh = 0.0
    r3m = 0.5 * (r3lo + r3hi)
    h3 = up(max(up(r3m - r3lo), up(r3hi - r3m)))
    sm = 0.5 * (slo + shi)
    hs = up(max(up(sm - slo), up(shi - sm)))
    nfb = 0
    # maximum
    x3, e3, f3 = pick(r3lo, r3hi, r3m, h3, d3l, d3h, True)
    if sdep:
        xs, es, fs = pick(slo, shi, sm, hs, dsl, dsh, True)
    else:
        xs = slo
        es = 0.0
        fs = 0
    nfb += f3 + fs
    al, ah = lin3(p0, p1, p2, x3, x3, xs, xs)
    bl, bh = lin3(q0, q1, q2, x3, x3, xs, xs)
    cl, ch = aff3(R0l, R0h, R1l, R1h, R2l, R2h, x3, x3, xs, xs)
    _, gph = gam_iv(al, ah, bl, bh, cl, ch)
    gmax = up(up(gph + e3) + es)
    if gmax > gbh:
        gmax = gbh
    # minimum
    x3, e3, f3 = pick(r3lo, r3hi, r3m, h3, d3l, d3h, False)
    if sdep:
        xs, es, fs = pick(slo, shi, sm, hs, dsl, dsh, False)
    else:
        xs = slo
        es = 0.0
        fs = 0
    nfb += f3 + fs
    al, ah = lin3(p0, p1, p2, x3, x3, xs, xs)
    bl, bh = lin3(q0, q1, q2, x3, x3, xs, xs)
    cl, ch = aff3(R0l, R0h, R1l, R1h, R2l, R2h, x3, x3, xs, xs)
    gpl, _ = gam_iv(al, ah, bl, bh, cl, ch)
    gmin = dn(dn(gpl - e3) - es)
    if gmin < gbl:
        gmin = gbl
    return gmin, gmax, Rl, nfb


@njit(inline='always')
def ha_minus(gmax_hi, Rmin_lo):
    """lower bound of the half-angle of a sure arc (EMPTY if some configuration may have an empty arc)"""
    if Rmin_lo < 0.0:
        return EMPTY
    if gmax_hi >= 1.0:
        return EMPTY
    if gmax_hi <= -1.0:
        return FULL
    return acos_lo(gmax_hi)


@njit(inline='always')
def ha_plus(gmin_lo):
    """upper bound of the half-angle of a possible arc (FULL when it may reach pi)"""
    if gmin_lo >= 1.0:
        return EMPTY
    if gmin_lo <= -1.0:
        return FULL
    a = acos_hi(gmin_lo)
    if a >= PI_LO:
        return FULL
    return a


# ------------------------------------------------------------------------------------------- constants per level
@njit(inline='always')
def level_consts(t):
    """(1/kappa), (1/kappa - 1), CT = -c - t, W0 = (-c - t)/kappa as intervals"""
    ikl = dn(1.0 / KAPPA)
    ikh = up(1.0 / KAPPA)
    k1l = dn(ikl - 1.0)
    k1h = up(ikh - 1.0)
    ctl = dn(-C - t)
    cth = up(-C - t)
    w0l = dn(ctl / KAPPA)
    w0h = up(cth / KAPPA)
    return ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h


@njit(inline='always')
def g_pt(u, r3, ctl, cth):
    """g = (r3 + u - c - t)/kappa - r3 at a point"""
    sl = dn(r3 + u)
    sh = up(r3 + u)
    nl = dn(sl + ctl)
    nh = up(sh + cth)
    return dn(dn(nl / KAPPA) - r3), up(up(nh / KAPPA) - r3)


@njit(cache=True)
def A_lo_pt(u, r3, ctl, cth):
    """lower bound of A = |B(x, g) minus B(o, r3)|, |x| = r3 + u (exact double inputs)"""
    gl, gh = g_pt(u, r3, ctl, cth)
    if gl <= 0.0:
        return 0.0
    rhol = dn(r3 + u)
    _, Lh = lens_bounds(gh, r3, rhol)
    a = dn(dn(PI_LO * dn(gl * gl)) - Lh)
    return a if a > 0.0 else 0.0


@njit(cache=True)
def A_hi_pt(u, r3, ctl, cth):
    """upper bound of A at a point"""
    gl, gh = g_pt(u, r3, ctl, cth)
    if gh <= 0.0:
        return 0.0
    rhoh = up(r3 + u)
    Ll = 0.0
    if gl > 0.0:
        Ll, _ = lens_bounds(gl, r3, rhoh)
    a = up(up(PI_HI * up(gh * gh)) - Ll)
    return a if a > 0.0 else 0.0


@njit(inline='always')
def ko_iv(u, r3, ctl, cth):
    """enclosure of g - rho at a point (o in X iff g - rho >= 0)"""
    gl, gh = g_pt(u, r3, ctl, cth)
    return dn(gl - up(r3 + u)), up(gh - dn(r3 + u))


@njit(cache=True)
def fc_pt_lo(u, r3, s, ctl, cth):
    """lower bound of fc = |B(o, r2) n X| / (pi r2^2) at a point"""
    gl, gh = g_pt(u, r3, ctl, cth)
    if gl <= 0.0:
        return 0.0
    rhoh = up(r3 + u)
    r2l = dn(r3 - s)
    r2h = up(r3 - s)
    if r2l <= 0.0:
        return 0.0
    Ll, _ = lens_bounds(r2l, gl, rhoh)
    v = dn(Ll / up(PI_HI * up(r2h * r2h)))
    return v if v > 0.0 else 0.0


@njit(cache=True)
def fc_min_box(u, r3lo, r3hi, slo, shi, ctl, cth, k1l, k1h):
    """lower bound of min fc over the box at fixed u; returns (value, nfallback).
    fc = L(rho, g, r2)/(pi r2^2) is C^1 with (theta_a, theta_b: half-angles at x and at o of the boundary arcs of the
    lens, h: half chord)
      dfc/dr3 = (2 g g' theta_a - 2 h + 2 r2 theta_b)/(pi r2^2) - 2 fc/r2,   g' = 1/kappa - 1,
      dfc/ds  = (2/r2)(fc - theta_b/pi);
    the formulas with clamped angles also hold where the discs are disjoint or nested."""
    rhl = dn(u + r3lo)
    rhh = up(u + r3hi)
    g1l, _ = g_pt(u, r3lo, ctl, cth)
    _, g2h = g_pt(u, r3hi, ctl, cth)
    gl = g1l
    gh = g2h
    if gl <= 0.0:
        return 0.0, 0
    r2l = dn(r3lo - shi)
    r2h = up(r3hi - slo)
    Ll, _ = lens_bounds(r2l, gl, rhh)
    _, Lh = lens_bounds(r2h, gh, rhl)
    fbl = dn(Ll / up(PI_HI * up(r2h * r2h)))
    fbh = up(Lh / dn(PI_LO * dn(r2l * r2l)))
    if fbl < 0.0:
        fbl = 0.0
    if fbh > 1.0:
        fbh = 1.0
    if fbh <= 0.0:
        return 0.0, 0
    # cos theta_a = (rho^2 + g^2 - r2^2)/(2 rho g), cos theta_b = (rho^2 + r2^2 - g^2)/(2 rho r2)
    a2l, a2h = isqr(rhl, rhh)
    g2l, g2h_ = isqr(gl, gh)
    q2l, q2h = isqr(r2l, r2h)
    cal, cah = idivp(dn(dn(a2l + g2l) - q2h), up(up(a2h + g2h_) - q2l), dn(2.0 * dn(rhl * gl)), up(2.0 * up(rhh * gh)))
    cbl, cbh = idivp(dn(dn(a2l + q2l) - g2h_), up(up(a2h + q2h) - g2l), dn(2.0 * dn(rhl * r2l)),
                     up(2.0 * up(rhh * r2h)))
    if cal < -1.0:
        cal = -1.0
    if cah > 1.0:
        cah = 1.0
    if cbl < -1.0:
        cbl = -1.0
    if cbh > 1.0:
        cbh = 1.0
    if cal > 1.0:
        cal = 1.0
    if cah < -1.0:
        cah = -1.0
    if cbl > 1.0:
        cbl = 1.0
    if cbh < -1.0:
        cbh = -1.0
    tal = acos_lo(cah)
    tah = acos_hi(cal)
    tbl = acos_lo(cbh)
    tbh = acos_hi(cbl)
    c2l, c2h = isqr(cbl, cbh)
    ol = dn(1.0 - c2h)
    oh = up(1.0 - c2l)
    if ol < 0.0:
        ol = 0.0
    if oh < 0.0:
        oh = 0.0
    snl = dn(math.sqrt(ol))
    snh = up(math.sqrt(oh))
    if snl < 0.0:
        snl = 0.0
    hl, hh = imul(r2l, r2h, snl, snh)
    # d/dr3
    n1l, n1h = imul(gl, gh, k1l, k1h)
    n1l, n1h = imul(n1l, n1h, tal, tah)
    n3l, n3h = imul(r2l, r2h, tbl, tbh)
    nl = dn(dn(2.0 * n1l) - up(2.0 * hh))
    nh = up(up(2.0 * n1h) - dn(2.0 * hl))
    nl = dn(nl + dn(2.0 * n3l))
    nh = up(nh + up(2.0 * n3h))
    dl_, dh_ = idivp(nl, nh, dn(PI_LO * q2l), up(PI_HI * q2h))
    fl2, fh2 = idivp(dn(2.0 * fbl), up(2.0 * fbh), r2l, r2h)
    d3l = dn(dl_ - fh2)
    d3h = up(dh_ - fl2)
    # d/ds
    tpl = dn(tbl / PI_HI)
    tph = up(tbh / PI_LO)
    xl = dn(fbl - tph)
    xh = up(fbh - tpl)
    dsl, dsh = idivp(dn(2.0 * xl), up(2.0 * xh), r2l, r2h)
    r3m = 0.5 * (r3lo + r3hi)
    h3 = up(max(up(r3m - r3lo), up(r3hi - r3m)))
    sm = 0.5 * (slo + shi)
    hs = up(max(up(sm - slo), up(shi - sm)))
    x3, e3, f3 = pick(r3lo, r3hi, r3m, h3, d3l, d3h, False)
    xs, es, fs = pick(slo, shi, sm, hs, dsl, dsh, False)
    v = fc_pt_lo(u, x3, xs, ctl, cth)
    v = dn(dn(v - e3) - es)
    if v < fbl:
        v = fbl
    if v < 0.0:
        v = 0.0
    return v, f3 + fs


# ------------------------------------------------------------------------------------------- Poisson enclosures
@njit(inline='always')
def pois_up(A, Qu):
    """Qu[k] >= Q(k, A') = P(Poisson(A') <= 2 - k) for all A' >= A (A >= 0 exact); Qu[k] = 0 for k >= 3"""
    _, eh = expneg(A)
    t1 = up(1.0 + A)
    Qu[2] = eh if eh < 1.0 else 1.0
    v = up(eh * t1)
    Qu[1] = v if v < 1.0 else 1.0
    v = up(eh * up(t1 + up(0.5 * up(A * A))))
    Qu[0] = v if v < 1.0 else 1.0
    Qu[3] = 0.0
    Qu[4] = 0.0
    Qu[5] = 0.0


@njit(inline='always')
def dpois_lo(A, d):
    """d[k] <= dQ_k(A) = P(Poisson(A) = 2 - k) at the exact double A >= 0; d[k] = 0 for k >= 3"""
    el, _ = expneg(A)
    d[2] = el
    v = dn(el * A)
    d[1] = v if v > 0.0 else 0.0
    v = dn(el * dn(0.5 * dn(A * A)))
    d[0] = v if v > 0.0 else 0.0
    d[3] = 0.0
    d[4] = 0.0
    d[5] = 0.0


@njit(cache=True)
def pge_lo(A, P):
    """P[k] <= P(Poisson(A') >= 3 - k) for all A' >= A (A >= 0 exact), k = 0..3"""
    P[3] = 1.0
    if A <= 0.0:
        P[0] = 0.0
        P[1] = 0.0
        P[2] = 0.0
        return
    el, eh = expneg(A)
    t1 = up(1.0 + A)
    c1 = eh
    c2 = up(eh * t1)
    c3 = up(eh * up(t1 + up(0.5 * up(A * A))))
    P[2] = max(dn(1.0 - c1), 0.0)
    P[1] = max(dn(1.0 - c2), 0.0)
    P[0] = max(dn(1.0 - c3), 0.0)
    if A < 1.0:
        # series: P(>= m) >= exp(-A) sum_{j=m}^{m+24} A^j/j! (dropped terms are positive)
        for k in range(3):
            m = 3 - k
            term = 1.0
            for j in range(1, m + 1):
                term = dn(dn(term * A) / j)
            s = 0.0
            for j in range(m, m + 25):
                s = dn(s + term)
                term = dn(dn(term * A) / (j + 1))
            v = dn(el * s)
            if v > P[k]:
                P[k] = v


# ------------------------------------------------------------------------------------------- sets on the circle
@njit(inline='always')
def _push(vv, ss, tt, n, lo, hi, sid):
    vv[n] = lo
    ss[n] = sid
    tt[n] = 1
    vv[n + 1] = hi
    ss[n + 1] = sid
    tt[n + 1] = -1
    return n + 2


@njit(inline='always')
def _push_c0(vv, ss, tt, n, w, sid):
    """arc centred at angle 0 with half-width w (sure: w a lower bound; possible: w an upper bound)"""
    if w < 0.0:
        return n
    if w >= FULL:
        return _push(vv, ss, tt, n, -BIG, BIG, sid)
    return _push(vv, ss, tt, n, -w, w, sid)


@njit(inline='always')
def _push_sure_phi(vv, ss, tt, n, w, phl, phh, sid):
    """inner approximation in (-pi, pi] of the set of angles within w of every centre in [phl, phh]"""
    if w < 0.0:
        return n
    if w >= FULL:
        return _push(vv, ss, tt, n, -BIG, BIG, sid)
    a = up(phh - w)
    b = dn(phl + w)
    if a > b:
        return n
    if b <= PI_LO:
        return _push(vv, ss, tt, n, a, b, sid)
    if a <= PI_LO:
        n = _push(vv, ss, tt, n, a, PI_LO, sid)
    c = dn(b - TWO_PI_HI)
    if c >= -PI_LO:
        n = _push(vv, ss, tt, n, -PI_LO, c, sid)
    return n


@njit(inline='always')
def _push_poss_phi(vv, ss, tt, n, w, phl, phh, sid):
    """outer approximation in [-PI_HI, PI_HI] of the set of angles within w of some centre in [phl, phh]"""
    if w < 0.0:
        return n
    if w >= FULL:
        return _push(vv, ss, tt, n, -BIG, BIG, sid)
    a = dn(phl - w)
    b = up(phh + w)
    if up(b - a) >= TWO_PI_LO:
        return _push(vv, ss, tt, n, -BIG, BIG, sid)
    if b <= PI_LO:
        return _push(vv, ss, tt, n, a, b, sid)
    n = _push(vv, ss, tt, n, a, PI_HI, sid)
    c = up(b - TWO_PI_LO)
    if c >= -PI_HI:
        n = _push(vv, ss, tt, n, -PI_HI, c, sid)
    return n


@njit(inline='always')
def _sort_ev(vv, ss, tt, n):
    for i in range(1, n):
        v = vv[i]
        s = ss[i]
        t = tt[i]
        j = i - 1
        while j >= 0 and vv[j] > v:
            vv[j + 1] = vv[j]
            ss[j + 1] = ss[j]
            tt[j + 1] = tt[j]
            j -= 1
        vv[j + 1] = v
        ss[j + 1] = s
        tt[j + 1] = t


@njit(cache=True)
def _far_sweep(v3, s3, t3, n3, v2, s2, t2, n2, kom, kop, Qu, dqm, res, cnt):
    """angular integrals of the 4 upper and 4 lower integrands of Lemma 11 for one bin (merge of the sorted
    bin-independent and bin-dependent event lists; a piece between consecutive distinct endpoints lies inside a
    closed interval iff the interval's start <= piece start and the piece end <= the interval's end, which the
    running counts encode exactly)"""
    for j in range(NSETS):
        cnt[j] = 0
    u00 = 0.0
    u10 = 0.0
    u01 = 0.0
    u11 = 0.0
    l00 = 0.0
    l10 = 0.0
    l01 = 0.0
    l11 = 0.0
    i = 0
    k = 0
    cur = -1e300
    while i < n3 or k < n2:
        if k >= n2 or (i < n3 and v3[i] <= v2[k]):
            v = v3[i]
            sid = s3[i]
            ty = t3[i]
            i += 1
        else:
            v = v2[k]
            sid = s2[k]
            ty = t2[k]
            k += 1
        if v > cur and cnt[D_HI] > 0:
            sG3 = 1 if cnt[1] > 0 else 0
            sG2 = 1 if cnt[7] > 0 else 0
            if cnt[0] == 0 and cnt[6] == 0:
                lu = up(v - cur)
                u00 = up(u00 + up(lu * Qu[kom + sG2 + sG3]))
                if cnt[8] > 0:
                    u10 = up(u10 + up(lu * Qu[kom + 1 + sG3]))
                if cnt[2] > 0:
                    u01 = up(u01 + up(lu * Qu[kom + 1 + sG2]))
                if cnt[8] > 0 and cnt[2] > 0:
                    u11 = up(u11 + up(lu * Qu[kom + 2]))
            if cnt[D_LO] > 0 and cnt[3] == 0 and cnt[9] == 0:
                ll = dn(v - cur)
                pG3 = 1 if cnt[4] > 0 else 0
                pG2 = 1 if cnt[10] > 0 else 0
                l00 = dn(l00 + dn(ll * dqm[kom + sG2 + sG3, kop + pG2 + pG3]))
                if cnt[11] > 0:
                    l10 = dn(l10 + dn(ll * dqm[kom + 1 + sG3, kop + 1 + pG3]))
                if cnt[5] > 0:
                    l01 = dn(l01 + dn(ll * dqm[kom + 1 + sG2, kop + 1 + pG2]))
                if cnt[11] > 0 and cnt[5] > 0:
                    l11 = dn(l11 + dn(ll * dqm[kom + 2, kop + 2]))
        cnt[sid] += ty
        cur = v
    res[0] = u00
    res[1] = u10
    res[2] = u01
    res[3] = u11
    res[4] = l00 if l00 > 0.0 else 0.0
    res[5] = l10 if l10 > 0.0 else 0.0
    res[6] = l01 if l01 > 0.0 else 0.0
    res[7] = l11 if l11 > 0.0 else 0.0


# ------------------------------------------------------------------------------------------- u grid
def default_ugrid():
    """base u edges of DESIGN.md Section 3.3: steps 0.001 to 0.2, 0.002 to 0.5, 0.005 to 1.2 (490 steps)"""
    e = [0.0]
    for step, end in ((0.001, 0.2), (0.002, 0.5), (0.005, 1.2)):
        while e[-1] < end - 1e-12:
            e.append(round(e[-1] + step, 10))
    return np.array(e)


def phi_bin_edges(nbins=64):
    """bin edges 0 = e_0 < ... < e_nbins = PI_HI (doubles; the bins cover [0, pi])"""
    e = np.array([math.pi * b / nbins for b in range(nbins + 1)])
    e[0] = 0.0
    e[-1] = PI_HI
    return e


@njit(cache=True)
def ustar_iv(t, r3):
    """enclosure of u*(r3) = ((2 kappa - 1) r3 + c + t)/(1 - kappa) (o in X iff u >= u*); 2 kappa - 1 and
    1 - kappa are exact doubles (Sterbenz)"""
    k2 = 2.0 * KAPPA - 1.0
    om = 1.0 - KAPPA
    nl = dn(dn(dn(k2 * r3) + C) + t)
    nh = up(up(up(k2 * r3) + C) + t)
    return dn(nl / om), up(nh / om)


@njit(cache=True)
def aligned_ugrid(ubase, t, r3lo, r3hi):
    """ubase plus u*(r3lo) rounded down and u*(r3hi) rounded up when inside (0, umax) (issue 9)"""
    n = ubase.shape[0]
    umax = ubase[n - 1]
    a, _ = ustar_iv(t, r3lo)
    _, b = ustar_iv(t, r3hi)
    tmp = np.empty(n + 2)
    m = 0
    for k in range(n):
        tmp[m] = ubase[k]
        m += 1
    if a > 0.0 and a < umax:
        tmp[m] = a
        m += 1
    if b > 0.0 and b < umax:
        tmp[m] = b
        m += 1
    out = np.sort(tmp[:m])
    # remove duplicates
    k = 1
    for j in range(1, m):
        if out[j] > out[k - 1]:
            out[k] = out[j]
            k += 1
    return out[:k].copy()


# ------------------------------------------------------------------------------------------- far tables
@njit(cache=True)
def _far_point(t, u, r3lo, r3hi, slo, shi, ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h, gmn, gmx, Rm):
    """box enclosures of gamma for the 6 arcs at radius r3 + u (0 R3, 1 G3, 2 B3, 3 R2, 4 G2, 5 B2), the corner values
    of A and k_o and the box minimum of fc; returns (Alo at r3lo, Ahi at r3hi, kom, kop, fcl, nfallback)"""
    nfb = 0
    ul = dn(u / KAPPA)
    uh = up(u / KAPPA)
    U0l = dn(dn(u + ctl) / KAPPA)
    U0h = up(up(u + cth) / KAPPA)
    # R3: rho = u + r3, r = r3, R = u/kappa
    a, b, c, f = gbox(u, 1.0, 0.0, 0.0, 1.0, 0.0, ul, uh, 0.0, 0.0, 0.0, 0.0, r3lo, r3hi, slo, shi)
    gmn[0] = a
    gmx[0] = b
    Rm[0] = c
    nfb += f
    # G3: R = g = U0 + (1/kappa - 1) r3
    a, b, c, f = gbox(u, 1.0, 0.0, 0.0, 1.0, 0.0, U0l, U0h, k1l, k1h, 0.0, 0.0, r3lo, r3hi, slo, shi)
    gmn[1] = a
    gmx[1] = b
    Rm[1] = c
    nfb += f
    # B3: R = w3 = W0 + (1/kappa - 1) r3
    a, b, c, f = gbox(u, 1.0, 0.0, 0.0, 1.0, 0.0, w0l, w0h, k1l, k1h, 0.0, 0.0, r3lo, r3hi, slo, shi)
    gmn[2] = a
    gmx[2] = b
    Rm[2] = c
    nfb += f
    # R2: r = r3 - s, R = (u + s)/kappa
    a, b, c, f = gbox(u, 1.0, 0.0, 0.0, 1.0, -1.0, ul, uh, 0.0, 0.0, ikl, ikh, r3lo, r3hi, slo, shi)
    gmn[3] = a
    gmx[3] = b
    Rm[3] = c
    nfb += f
    # G2: r = r3 - s, R = g
    a, b, c, f = gbox(u, 1.0, 0.0, 0.0, 1.0, -1.0, U0l, U0h, k1l, k1h, 0.0, 0.0, r3lo, r3hi, slo, shi)
    gmn[4] = a
    gmx[4] = b
    Rm[4] = c
    nfb += f
    # B2: r = r3 - s, R = w2 = W0 + (1/kappa - 1) r3 - s/kappa
    a, b, c, f = gbox(u, 1.0, 0.0, 0.0, 1.0, -1.0, w0l, w0h, k1l, k1h, -ikh, -ikl, r3lo, r3hi, slo, shi)
    gmn[5] = a
    gmx[5] = b
    Rm[5] = c
    nfb += f
    Alo = A_lo_pt(u, r3lo, ctl, cth)
    Ahi = A_hi_pt(u, r3hi, ctl, cth)
    dl, _ = ko_iv(u, r3hi, ctl, cth)
    kom = 1 if dl >= 0.0 else 0
    _, dh = ko_iv(u, r3lo, ctl, cth)
    kop = 1 if dh >= 0.0 else 0
    fcl, f = fc_min_box(u, r3lo, r3hi, slo, shi, ctl, cth, k1l, k1h)
    nfb += f
    return Alo, Ahi, kom, kop, fcl, nfb


@njit(cache=True)
def tail_tau(t, r3lo, r3hi, slo, shi, umax):
    """upper bound of int_{|x| > r3 + umax} Q(k0_x, A_x) 1{x not in R2 u R3} dx over the box (all phi)"""
    ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h = level_consts(t)
    # R2 covers the circle |x| = r3 + u iff (u + s)/kappa >= 2 r3 - s + u iff u >= (2 kappa r3 - (1 + kappa) s)/(1 - kappa)
    opk = dn(1.0 + KAPPA)
    num = up(up(2.0 * KAPPA * r3hi) - dn(opk * slo))
    uR = up(num / (1.0 - KAPPA))
    if uR <= umax:
        return 0.0
    Qu = np.empty(6)
    tau = 0.0
    u = umax
    while u < uR:
        step = 0.01 if u < 2.0 else 0.05
        ub = up(u + step)
        if ub > uR:
            ub = uR
        Alo = A_lo_pt(u, r3lo, ctl, cth)
        # sure counts at (r3hi, slo, u): o in X (g - rho >= 0), p3 in X everywhere (g - rho - r3 >= 0),
        # p2 in X everywhere (g - rho - r2 >= 0); each difference decreases in r3 and increases in s and u
        gl, _ = g_pt(u, r3hi, ctl, cth)
        rhh = up(r3hi + u)
        k = 0
        if dn(gl - rhh) >= 0.0:
            k += 1
        if dn(gl - up(rhh + r3hi)) >= 0.0:
            k += 1
        if dn(gl - up(rhh + up(r3hi - slo))) >= 0.0:
            k += 1
        pois_up(Alo, Qu)
        q = Qu[k] if k < 3 else 0.0
        fac = up(up(TWO_PI_HI * up(ub - u)) * up(r3hi + up(0.5 * up(u + ub))))
        tau = up(tau + up(fac * q))
        # close the sum when the rest up to uR is negligible: Q(k, A(u)) bounds the integrand on [u, uR]
        rest = up(up(TWO_PI_HI * up(uR - ub)) * up(r3hi + up(0.5 * up(ub + uR))))
        if up(rest * q) < 1e-18:
            tau = up(tau + up(rest * q))
            break
        u = ub
    return tau


@njit(cache=True)
def far_tables(t, r3lo, r3hi, slo, shi, edges, ubase, out, info):
    """far tables of Lemma 11 for all phi bins of the box; see the module docstring"""
    nb = edges.shape[0] - 1
    for b in range(nb):
        for j in range(8):
            out[b, j] = 0.0
    for j in range(info.shape[0]):
        info[j] = 0.0
    if not (r3lo > 0.0 and r3hi > r3lo and slo >= 0.0 and shi > slo and dn(r3lo - shi) > 0.0):
        info[5] = 1.0
        return
    ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h = level_consts(t)
    ug = aligned_ugrid(ubase, t, r3lo, r3hi)
    n = ug.shape[0]
    umax = ug[n - 1]
    gmn0 = np.empty(6)
    gmx0 = np.empty(6)
    Rm0 = np.empty(6)
    gmn1 = np.empty(6)
    gmx1 = np.empty(6)
    Rm1 = np.empty(6)
    wm = np.empty(6)
    wp = np.empty(6)
    Qu = np.empty(6)
    da = np.empty(6)
    db = np.empty(6)
    dqm = np.zeros((6, 6))
    v3 = np.empty(40)
    s3 = np.empty(40, np.int64)
    t3 = np.empty(40, np.int64)
    v2 = np.empty(40)
    s2 = np.empty(40, np.int64)
    t2 = np.empty(40, np.int64)
    res = np.empty(8)
    cnt = np.zeros(NSETS, np.int64)
    Alo0, Ahi0, kom0, kop0, fcl0, nfb = _far_point(t, ug[0], r3lo, r3hi, slo, shi, ikl, ikh, k1l, k1h, ctl, cth,
                                                   w0l, w0h, gmn0, gmx0, Rm0)
    nfall = nfb
    used = 0
    rem_added = 0.0
    for q in range(n - 1):
        ua = ug[q]
        ub = ug[q + 1]
        Alo1, Ahi1, kom1, kop1, fcl1, nfb = _far_point(t, ub, r3lo, r3hi, slo, shi, ikl, ikh, k1l, k1h, ctl, cth,
                                                       w0l, w0h, gmn1, gmx1, Rm1)
        nfall += nfb
        used += 1
        # half-width bounds over the step: R and G arcs grow along rays (sure at u_a, possible at u_b),
        # B arcs shrink (possible at u_a, sure at u_b)
        for j in (0, 1, 3, 4):
            wm[j] = ha_minus(gmx0[j], Rm0[j])
            wp[j] = ha_plus(gmn1[j])
        for j in (2, 5):
            wp[j] = ha_plus(gmn0[j])
            wm[j] = ha_minus(gmx1[j], Rm1[j])
        kom = kom0
        kop = kop1
        if kop < kom:
            kop = kom
        pois_up(Alo0, Qu)
        dpois_lo(Alo0, da)
        dpois_lo(Ahi1 if Ahi1 > Alo0 else Alo0, db)
        for k1 in range(6):
            for k2 in range(6):
                dqm[k1, k2] = 0.0
        for k1 in range(4):
            mval = 1e300
            for k2 in range(k1, 6):
                d = da[k2] if da[k2] < db[k2] else db[k2]
                if d < mval:
                    mval = d
                dqm[k1, k2] = mval
        # bin-independent events (arcs centred at p3, domains)
        n3 = 0
        n3 = _push_c0(v3, s3, t3, n3, wm[0], 0)      # sR3
        n3 = _push_c0(v3, s3, t3, n3, wm[1], 1)      # sG3
        n3 = _push_c0(v3, s3, t3, n3, wp[2], 2)      # pB3
        n3 = _push_c0(v3, s3, t3, n3, wp[0], 3)      # pR3
        n3 = _push_c0(v3, s3, t3, n3, wp[1], 4)      # pG3
        n3 = _push_c0(v3, s3, t3, n3, wm[2], 5)      # sB3
        n3 = _push(v3, s3, t3, n3, -PI_HI, PI_HI, D_HI)
        n3 = _push(v3, s3, t3, n3, -PI_LO, PI_LO, D_LO)
        _sort_ev(v3, s3, t3, n3)
        fu = up(up(ub - ua) * up(r3hi + up(0.5 * up(ua + ub))))
        fl = dn(dn(ub - ua) * dn(r3lo + dn(0.5 * dn(ua + ub))))
        flc = dn(fl * fcl0)
        if flc < 0.0:
            flc = 0.0
        for b in range(nb):
            phl = edges[b]
            phh = edges[b + 1]
            n2 = 0
            n2 = _push_sure_phi(v2, s2, t2, n2, wm[3], phl, phh, 6)    # sR2
            n2 = _push_sure_phi(v2, s2, t2, n2, wm[4], phl, phh, 7)    # sG2
            n2 = _push_poss_phi(v2, s2, t2, n2, wp[5], phl, phh, 8)    # pB2
            n2 = _push_poss_phi(v2, s2, t2, n2, wp[3], phl, phh, 9)    # pR2
            n2 = _push_poss_phi(v2, s2, t2, n2, wp[4], phl, phh, 10)   # pG2
            n2 = _push_sure_phi(v2, s2, t2, n2, wm[5], phl, phh, 11)   # sB2
            _sort_ev(v2, s2, t2, n2)
            _far_sweep(v3, s3, t3, n3, v2, s2, t2, n2, kom, kop, Qu, dqm, res, cnt)
            for j in range(4):
                out[b, j] = up(out[b, j] + up(fu * res[j]))
                out[b, 4 + j] = dn(out[b, 4 + j] + dn(flc * res[4 + j]))
        # early stop: for u >= u_b every upper integrand is at most Q(0, A-(u_b))
        if ub < umax:
            pois_up(Alo1, Qu)
            rem = up(up(TWO_PI_HI * up(umax - ub)) * up(r3hi + up(0.5 * up(ub + umax))))
            rem = up(rem * Qu[0])
            if rem < REM_TOL:
                for b in range(nb):
                    for j in range(4):
                        out[b, j] = up(out[b, j] + rem)
                rem_added = rem
                break
        for j in range(6):
            gmn0[j] = gmn1[j]
            gmx0[j] = gmx1[j]
            Rm0[j] = Rm1[j]
        Alo0 = Alo1
        Ahi0 = Ahi1
        kom0 = kom1
        kop0 = kop1
        fcl0 = fcl1
    for b in range(nb):
        for j in range(4, 8):
            if out[b, j] < 0.0:
                out[b, j] = 0.0
    info[0] = tail_tau(t, r3lo, r3hi, slo, shi, umax)
    info[1] = used
    info[2] = n - 1
    info[3] = rem_added
    info[4] = nfall


# ------------------------------------------------------------------------------------------- bonus tables
@njit(cache=True)
def _bonus_x(r1, r3lo, r3hi, slo, shi, ikl, ikh, k1l, k1h, w0l, w0h):
    """lower bounds of the half-angles of {p1 in B3} (centre 0) and {p1 in B2} (centre phi) on |p1| = r1, minimum
    over the box; returns (w3m, w2m, nfallback)"""
    a, b, c, f1 = gbox(r1, 0.0, 0.0, 0.0, 1.0, 0.0, w0l, w0h, k1l, k1h, 0.0, 0.0, r3lo, r3hi, slo, shi)
    x3 = ha_minus(b, c)
    a, b, c, f2 = gbox(r1, 0.0, 0.0, 0.0, 1.0, -1.0, w0l, w0h, k1l, k1h, -ikh, -ikl, r3lo, r3hi, slo, shi)
    x2 = ha_minus(b, c)
    return x3, x2, f1 + f2


@njit(cache=True)
def _bonus_sweep(v3, s3, t3, n3, v2, s2, t2, n2, ko1, P, acc, cnt):
    """sets 0 sP3, 1 sX3, 2 domain [-PI_LO, PI_LO], 3 sP2, 4 sX2; acc[0:4] = lower angular integrals"""
    for j in range(5):
        cnt[j] = 0
    for j in range(4):
        acc[j] = 0.0
    i = 0
    k = 0
    cur = -1e300
    while i < n3 or k < n2:
        if k >= n2 or (i < n3 and v3[i] <= v2[k]):
            v = v3[i]
            sid = s3[i]
            ty = t3[i]
            i += 1
        else:
            v = v2[k]
            sid = s2[k]
            ty = t2[k]
            k += 1
        if v > cur and cnt[2] > 0:
            k1 = ko1 + (1 if cnt[0] > 0 else 0) + (1 if cnt[3] > 0 else 0)
            if k1 > 3:
                k1 = 3
            val = dn(dn(v - cur) * P[k1])
            acc[0] = dn(acc[0] + val)
            if cnt[4] > 0:
                acc[1] = dn(acc[1] + val)
            if cnt[1] > 0:
                acc[2] = dn(acc[2] + val)
            if cnt[4] > 0 and cnt[1] > 0:
                acc[3] = dn(acc[3] + val)
        cnt[sid] += ty
        cur = v


@njit(cache=True)
def bonus_tables(t, r3lo, r3hi, slo, shi, edges, h1, out, info):
    """Psi_X- of the bonus rule of Lemma 11 for all phi bins of the box; see the module docstring"""
    nb = edges.shape[0] - 1
    for b in range(nb):
        for j in range(4):
            out[b, j] = 0.0
    for j in range(info.shape[0]):
        info[j] = 0.0
    if not (r3lo > 0.0 and r3hi > r3lo and slo >= 0.0 and shi > slo and dn(r3lo - shi) > 0.0 and h1 > 0.0):
        info[1] = 1.0
        return
    ikl, ikh, k1l, k1h, ctl, cth, w0l, w0h = level_consts(t)
    r2lo = dn(r3lo - shi)
    r2hi = up(r3hi - slo)
    den = up(PI_HI * up(r2hi * r2hi))
    # w1 = (r1 - c - t)/kappa - r3 <= 0 at r3 = r3hi for r1 <= kappa r3hi + c + t: no contribution there
    r10 = dn(dn(dn(KAPPA * r3hi) + C) + t)
    a = r10 if r10 > 0.0 else 0.0
    if a <= 0.0:
        a = h1          # the step [0, h1] is dropped (its contribution is >= 0)
    if a >= r2lo:
        return
    v3 = np.empty(16)
    s3 = np.empty(16, np.int64)
    t3 = np.empty(16, np.int64)
    v2 = np.empty(16)
    s2 = np.empty(16, np.int64)
    t2 = np.empty(16, np.int64)
    cnt = np.zeros(5, np.int64)
    acc = np.empty(4)
    P = np.empty(4)
    x3a, x2a, nfb = _bonus_x(a, r3lo, r3hi, slo, shi, ikl, ikh, k1l, k1h, w0l, w0h)
    nst = 0
    while a < r2lo:
        b = a + h1
        if b > r2lo:
            b = r2lo
        x3b, x2b, f = _bonus_x(b, r3lo, r3hi, slo, shi, ikl, ikh, k1l, k1h, w0l, w0h)
        nfb += f
        nst += 1
        # w1 at (a, r3hi): its minimum over the box (w1 decreases in r3)
        wl = dn(dn(dn(a + ctl) / KAPPA) - r3hi)
        wh = up(up(up(a + cth) / KAPPA) - r3hi)
        if wh > 0.0 and wl > 0.0:
            # A1 at its minimum (r1 = a, r3 = r3hi): A1 increases in r1 and decreases in r3
            _, Lh = lens_bounds(wh, r3hi, a)
            A1 = dn(dn(PI_LO * dn(wl * wl)) - Lh)
            if A1 < 0.0:
                A1 = 0.0
            ko1 = 1 if dn(wl - a) >= 0.0 else 0
            pge_lo(A1, P)
            # sure arcs at r1 = a of p3 in B(p1, w1) (centre 0) and p2 in B(p1, w1) (centre phi), R = w1
            R0l = dn(dn(a + ctl) / KAPPA)
            R0h = up(up(a + cth) / KAPPA)
            g1, g2, rm, f1 = gbox(a, 0.0, 0.0, 0.0, 1.0, 0.0, R0l, R0h, -1.0, -1.0, 0.0, 0.0, r3lo, r3hi, slo, shi)
            sP3 = ha_minus(g2, rm)
            g1, g2, rm, f2 = gbox(a, 0.0, 0.0, 0.0, 1.0, -1.0, R0l, R0h, -1.0, -1.0, 0.0, 0.0, r3lo, r3hi, slo, shi)
            sP2 = ha_minus(g2, rm)
            nfb += f1 + f2
            # sure membership of p1 in B3, B2 over the whole step: the cosine argument is convex or increasing in
            # r1, so the smallest half-angle over [a, b] is at an end
            sX3 = x3a if x3a < x3b else x3b
            sX2 = x2a if x2a < x2b else x2b
            fac = dn(dn(0.5 * dn(dn(b - a) * dn(b + a))) / den)
            n3 = 0
            n3 = _push_c0(v3, s3, t3, n3, sP3, 0)
            n3 = _push_c0(v3, s3, t3, n3, sX3, 1)
            n3 = _push(v3, s3, t3, n3, -PI_LO, PI_LO, 2)
            _sort_ev(v3, s3, t3, n3)
            for bb in range(nb):
                phl = edges[bb]
                phh = edges[bb + 1]
                n2 = 0
                n2 = _push_sure_phi(v2, s2, t2, n2, sP2, phl, phh, 3)
                n2 = _push_sure_phi(v2, s2, t2, n2, sX2, phl, phh, 4)
                _sort_ev(v2, s2, t2, n2)
                _bonus_sweep(v3, s3, t3, n3, v2, s2, t2, n2, ko1, P, acc, cnt)
                for j in range(4):
                    out[bb, j] = dn(out[bb, j] + dn(fac * acc[j]))
        a = b
        x3a = x3b
        x2a = x2b
    for bb in range(nb):
        for j in range(4):
            if out[bb, j] < 0.0:
                out[bb, j] = 0.0
    info[0] = nst
    info[2] = nfb


# ------------------------------------------------------------------------------------------- Python wrappers
def far_table_cell(t, r3lo, r3hi, slo, shi, phlo, phhi, ugrid=None):
    """(tab[8], tau, info) for one table cell; tab = T00+, IQ10+, IQ01+, IQ11+, K00-, K10-, K01-, K11-"""
    if ugrid is None:
        ugrid = default_ugrid()
    out = np.zeros((1, 8))
    info = np.zeros(8)
    far_tables(float(t), float(r3lo), float(r3hi), float(slo), float(shi), np.array([phlo, phhi], dtype=np.float64),
               ugrid, out, info)
    return out[0].copy(), info[0], info


def bonus_table_cell(t, r3lo, r3hi, slo, shi, phlo, phhi, h1=0.0025):
    """Psi_X- (4 values: B(o, r2), B2, B3, B2 n B3) for one table cell"""
    out = np.zeros((1, 4))
    info = np.zeros(4)
    bonus_tables(float(t), float(r3lo), float(r3hi), float(slo), float(shi), np.array([phlo, phhi], dtype=np.float64),
                 float(h1), out, info)
    return out[0].copy(), info
