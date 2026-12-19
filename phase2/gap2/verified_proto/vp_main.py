"""Verified main-cell bounds of Option 1 (gap2/design/DESIGN.md Sections 2, 2.1 Lemma 12, 3.3), task A4.

Cells are plain boxes [r3lo, r3hi] x [slo, shi] x [phlo, phhi] in (r3, s, phi), s = r3 - r2 (Jacobian 1), at a level
t.  Notation as in DESIGN Section 2: kappa = 0.54 and c = -0.08 are the binary64 values, r2 = r3 - s,
p2 = r2 (cos phi, sin phi), p3 = (r3, 0), w2 = (r2 - c - t)/kappa - r3, w3 = (r3 - c - t)/kappa - r3,
rho = 4 pi^2 r3 r2^3 exp(-pi r3^2).  Areas: B2O = |B2 n O| = lens(r2; r3, w2), B3O = lens(r3; r3, w3),
B23 = lens(d23; w2, w3), Q2 = |D1 n B2| = lens(r2; r2, w2), Q3 = |D1 n B3| = lens(r3; r2, w3), B23O = |B2 n B3 n O|,
Q23 = |D1 n B2 n B3| (D1 = B(o, r2)); U = B23 - B23O, a2 = pi w2^2 - B2O - U, a3 = pi w3^2 - B3O - U,
pi_11 = Q23/(pi r2^2), pi_10 = (Q2 - Q23)/(pi r2^2), pi_01 = (Q3 - Q23)/(pi r2^2), pi_00 = 1 - the others.
For counts (k2, k3) and m2 = 3 - k2, m3 = 3 - k3: J_i = J(m2 - i2, m3 - i3; a2, a3, U), G = sum_i pi_i J_i,
v_ab(i) = Poisson masses at (m2 - i2, m3 - i3) (vp_poisson.vab_tabs), Ebar v_ab = sum_i pi_i v_ab(i).
Since J(e, i) depends on e + i only, Delta_all = v_00(00), Delta_B2 = v_10(00), Delta_B3 = v_01(00) and
Delta_B23 = v_11(00), so I_X = W_ab and both are returned with the same value.

Integrand index (columns of the jets): 0 rho (h = 1), 1 rho G, 2 rho v_00(00), 3 rho v_10(00), 4 rho v_01(00),
5 rho v_11(00), 6 rho Ebar v_10, 7 rho Ebar v_01, 8 rho Ebar v_11.

A jet is a float64 array (7, 2): row 0 value, rows 1-3 first partial derivatives in (r3, s, phi), rows 4-6 pure
second derivatives (r3 r3, s s, phi phi); column 0 lower and column 1 upper bound.  Over a box every row encloses
the range of that quantity over the box.  Jets are built by the chain rule from closed-form derivatives:
lens areas from vp_geom_lens (task A2a), three-disc areas from vp_geom_tri (A2b), J and the masses from vp_poisson
(A1).  A pure second derivative of a composite F(Y(x)) is sum_kl F_kl Y_k,i Y_l,i + sum_k F_k Y_k,ii, so only the
pure second derivatives of the inner functions are carried.  Value rows of every intermediate quantity are
intersected with the mean-value form (centre value + gradient enclosure x half-width), which is valid because every
quantity is Lipschitz on the cell and differentiable off a set that meets each segment from the centre in a null set.

Every floating-point operation is rounded outward (vp_interval, which uses up and dn of cert/verified.py); no
library transcendental function is called here (sin and cos come from vp_interval, exp from cert expneg).

Cell bounds (Lemma 12, x-coordinates): with [L_i, U_i] enclosing dF/dx_i over the cell, V the volume and m the
centre of a region (the cell or one of its 2 x 2 sub-cells in (r3, s)) with widths h_i,
  gradient:  |int_region F - V F(m)| <= V sum_i (U_i - L_i) h_i / 8          (F Lipschitz)
  Peano:     V (F(m) + sum_i h_i^2/24 inf F_ii) <= int_region F <= V (F(m) + sum_i h_i^2/24 sup F_ii)
Peano is used only when (a) the cell is certified free of the 19 singular surfaces of e4 cells.sing_funcs by interval
enclosures of those functions over the whole cell (verify_math issue 6), (b) the cell has one count state, and
(c) every lens Hessian and three-disc Hessian is certified (lens_hess_iv nonsmooth = 0, tri_hess_iv hess_ok = 1).
rho alone is analytic, so D+ always uses the better of both bounds.

Count states: the four memberships o in B2 (r2 <= w2), p3 in B2 (d23 <= w2), o in B3 (r3 <= w3), p2 in B3 (d23 <= w3)
are decided by interval tests over the cell; the implications o in B2 => o in B3 and p3 in B2 => p2 in B3 (exact,
because w3 - w2 = s/kappa >= 0 and r3 - w3 = r2 - w2 - s(1/kappa - 1)) remove impossible combinations.  One state:
plain cell.  Two states (DESIGN Section 3.3): M- and W_00- = I_all- from the componentwise smaller counts (J increases
in the counts), W_ab- = I_X- = 0 for ab != 00, V_ab+ = sum over the two states.  Three or more states
(verify_math issue 1): the cell gets the value 0 (M-, W-, I- = 0 and V+ = D+).

Structure (task B1): geom_jets = base_jets (jets in (r3, s, phi)) followed by geom_from_base, point_eval =
geom_jets at order 0 followed by point_eval_X, _box_jets = geom_jets followed by _box_jets_X.  vp_cells.py calls
geom_from_base, point_eval_X and _box_jets_X with base jets in the coordinates u of an aligned cell.  Non-finite
derivative rows or centre values count as unbounded in l12_bounds and j_tighten (defect D1 of README_V1.md).

Output of cell_bounds (out, float64 (5, NOUT)): row 0 the cell, rows 1-4 the sub-cells k = 1 + ir + 2 js with
r3 in [r3lo, r3m] (ir = 0) or [r3m, r3hi] (ir = 1), s in [slo, sm] (js = 0) or [sm, shi] (js = 1), phi the whole
range, r3m = fl((r3lo + r3hi)/2), sm = fl((slo + shi)/2) (binary64 round to nearest; the sub-cells tile the cell
exactly).  Columns: OUT_M (M-), OUT_W00, OUT_W10, OUT_W01, OUT_W11 (W_ab-), OUT_V10, OUT_V01, OUT_V11 (V_ab+),
OUT_IALL, OUT_IB2, OUT_IB3, OUT_IB23 (I_X-), OUT_D (D+).  Lower bounds are clipped at 0 and V+ at D+ (Ebar v_ab <= 1).
info (int64 array of length NINFO): INFO_TYPE (cell type, constants T_*), INFO_NSTATES, INFO_K2, INFO_K3 (counts of
a plain cell or the smaller counts), INFO_PEANO (1 if Peano was used), INFO_SINGFREE (1 if the 19 functions are
certified nonzero), INFO_HESSOK, INFO_TRICODE_B (code of B2 n B3 n O), INFO_TRICODE_Q (code of D1 n B2 n B3).
"""
import math
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
if "NUMBA_CACHE_DIR" not in os.environ:
    os.environ["NUMBA_CACHE_DIR"] = os.path.join(_HERE, "numba_cache")
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import numba  # noqa: E402

if not numba.config.CACHE_DIR:
    numba.config.CACHE_DIR = os.environ["NUMBA_CACHE_DIR"]

import numpy as np  # noqa: E402
from numba import njit  # noqa: E402

import vp_interval  # noqa: E402,F401  (puts cert/ on sys.path)
from vp_interval import (iv_add, iv_sub, iv_mul, iv_div, iv_sqr, iv_sqrt, iv_exp_neg, iv_sin, iv_cos,  # noqa: E402
                         iv_pow_int, up, dn, PI_LO, PI_HI)
from vp_poisson import (pois_tabs_iv, J_tabs, vab_tabs, J_grad_tabs, J_hess_tabs, vab_grad_tabs,  # noqa: E402
                        vab_hess_tabs, NROW, KC)
from vp_geom_lens import lens_iv, lens_grad_iv, lens_hess_iv  # noqa: E402
from vp_geom_tri import tri_iv, tri_area_grad_iv, tri_hess_iv  # noqa: E402

KAPPA = 0.54
C = -0.08
ONE_MK = 1.0 - KAPPA                                   # exact (Sterbenz)
_ik = 1.0 / KAPPA
INVK_LO = float(np.nextafter(_ik, -np.inf))            # 1/kappa in [INVK_LO, INVK_HI]
INVK_HI = float(np.nextafter(_ik, np.inf))
IK1_LO = float(np.nextafter(INVK_LO - 1.0, -np.inf))   # 1/kappa - 1 = (1 - kappa)/kappa
IK1_HI = float(np.nextafter(INVK_HI - 1.0, np.inf))
FOURPI2_LO = float(np.nextafter(4.0 * PI_LO * PI_LO, -np.inf))
FOURPI2_HI = float(np.nextafter(4.0 * PI_HI * PI_HI, np.inf))

# quantity indices of the geometry array X (NQ, 7, 2)
Q_R3 = 0
Q_S = 1
Q_PH = 2
Q_R2 = 3
Q_W2 = 4
Q_W3 = 5
Q_CO = 6
Q_SI = 7
Q_P2X = 8
Q_P2Y = 9
Q_D23 = 10
Q_B2O = 11
Q_B3O = 12
Q_B23 = 13
Q_Q2 = 14
Q_Q3 = 15
Q_B23O = 16
Q_Q23 = 17
Q_U = 18
Q_A2 = 19
Q_A3 = 20
Q_D1 = 21
Q_PI00 = 22
Q_PI10 = 23
Q_PI01 = 24
Q_PI11 = 25
Q_RHO = 26
Q_ZERO = 27
NQ = 28

NH = 9          # integrands: rho, rho G, rho v00..v11 (at i = 00), rho Ebar v10, v01, v11
NJP = 16        # J-part values per count state: J_i (4), then masses v10, v01, v11 for i = 00, 10, 01, 11

OUT_M = 0
OUT_W00 = 1
OUT_W10 = 2
OUT_W01 = 3
OUT_W11 = 4
OUT_V10 = 5
OUT_V01 = 6
OUT_V11 = 7
OUT_IALL = 8
OUT_IB2 = 9
OUT_IB3 = 10
OUT_IB23 = 11
OUT_D = 12
NOUT = 13
# 1 for upper bounds (V+, D+), 0 for lower bounds
OUT_IS_UPPER = np.array([0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1], np.int64)

INFO_TYPE = 0
INFO_NSTATES = 1
INFO_K2 = 2
INFO_K3 = 3
INFO_PEANO = 4
INFO_SINGFREE = 5
INFO_HESSOK = 6
INFO_TRICODE_B = 7
INFO_TRICODE_Q = 8
INFO_NREF = 9
NINFO = 10

T_ZERO = 0        # w2 <= 0 or w3 <= 0 on the whole cell: every main integrand is 0
T_TRIVIAL = 1     # w2, w3 or r2 may reach 0 inside, or a corner cell: value 0 (M-, W-, I- = 0, V+ = D+)
T_PLAIN = 2       # one count state, gradient bound (a singular surface is possible or a Hessian is not certified)
T_PEANO = 3       # one count state, Peano and gradient bounds
T_COUNT2 = 4      # two count states (DESIGN Section 3.3 rule)
T_DROP3 = 5       # three or more count states (verify_math issue 1): value 0


# =========================================================================================== small helpers
@njit(cache=True)
def _imax(a, b):
    return a if a > b else b


@njit(cache=True)
def _amax(lo, hi):
    """max |x| over [lo, hi]"""
    a = -lo if -lo > hi else hi
    return a if a > 0.0 else 0.0


@njit(cache=True)
def _iv_scal(lo, hi, c):
    """[lo, hi] * c for an exact double c"""
    return iv_mul(lo, hi, c, c)


@njit(cache=True)
def _cap(o, lo, hi):
    """intersect the value row of jet o with [lo, hi] (a known range)"""
    if o[0, 0] < lo:
        o[0, 0] = lo
    if o[0, 1] > hi:
        o[0, 1] = hi


@njit(cache=True)
def j_zero(o):
    for r in range(7):
        o[r, 0] = 0.0
        o[r, 1] = 0.0


@njit(cache=True)
def j_copy(a, o):
    for r in range(7):
        o[r, 0] = a[r, 0]
        o[r, 1] = a[r, 1]


@njit(cache=True)
def j_add(a, b, o):
    for r in range(7):
        o[r, 0], o[r, 1] = iv_add(a[r, 0], a[r, 1], b[r, 0], b[r, 1])


@njit(cache=True)
def j_sub(a, b, o):
    for r in range(7):
        o[r, 0], o[r, 1] = iv_sub(a[r, 0], a[r, 1], b[r, 0], b[r, 1])


@njit(cache=True)
def j_scale(a, clo, chi, o):
    """o = [c] a, c a constant interval"""
    for r in range(7):
        o[r, 0], o[r, 1] = iv_mul(clo, chi, a[r, 0], a[r, 1])


@njit(cache=True)
def j_mul(a, b, o, order):
    """o = a b (o must not alias a or b)"""
    o[0, 0], o[0, 1] = iv_mul(a[0, 0], a[0, 1], b[0, 0], b[0, 1])
    if order < 1:
        return
    for i in range(3):
        x0, x1 = iv_mul(a[1 + i, 0], a[1 + i, 1], b[0, 0], b[0, 1])
        y0, y1 = iv_mul(a[0, 0], a[0, 1], b[1 + i, 0], b[1 + i, 1])
        o[1 + i, 0], o[1 + i, 1] = iv_add(x0, x1, y0, y1)
    if order < 2:
        return
    for i in range(3):
        x0, x1 = iv_mul(a[4 + i, 0], a[4 + i, 1], b[0, 0], b[0, 1])
        y0, y1 = iv_mul(a[1 + i, 0], a[1 + i, 1], b[1 + i, 0], b[1 + i, 1])
        z0, z1 = iv_mul(a[0, 0], a[0, 1], b[4 + i, 0], b[4 + i, 1])
        s0, s1 = iv_add(x0, x1, 2.0 * y0, 2.0 * y1)
        o[4 + i, 0], o[4 + i, 1] = iv_add(s0, s1, z0, z1)


@njit(cache=True)
def j_madd(a, b, acc, tmp, order):
    """acc += a b"""
    j_mul(a, b, tmp, order)
    nr = 1 if order < 1 else (4 if order < 2 else 7)
    for r in range(nr):
        acc[r, 0], acc[r, 1] = iv_add(acc[r, 0], acc[r, 1], tmp[r, 0], tmp[r, 1])


@njit(cache=True)
def j_recip(a, o, order):
    """o = 1/a for a value interval of a with a positive lower end"""
    o[0, 0], o[0, 1] = iv_div(1.0, 1.0, a[0, 0], a[0, 1])
    if order < 1:
        return
    q0, q1 = iv_sqr(a[0, 0], a[0, 1])                  # a^2
    for i in range(3):
        x0, x1 = iv_div(a[1 + i, 0], a[1 + i, 1], q0, q1)
        o[1 + i, 0] = -x1
        o[1 + i, 1] = -x0
    if order < 2:
        return
    c0, c1 = iv_mul(q0, q1, a[0, 0], a[0, 1])          # a^3
    for i in range(3):
        x0, x1 = iv_div(a[4 + i, 0], a[4 + i, 1], q0, q1)      # a_ii / a^2
        d0, d1 = iv_sqr(a[1 + i, 0], a[1 + i, 1])
        y0, y1 = iv_div(d0, d1, c0, c1)                        # a_i^2 / a^3
        o[4 + i, 0], o[4 + i, 1] = iv_sub(2.0 * y0, 2.0 * y1, x0, x1)


@njit(cache=True)
def j_compose(X, idx, nin, vlo, vhi, g, H, o, order):
    """o = F(Y_1, ..., Y_nin) with Y_k = X[idx[k]]; [vlo, vhi] encloses F over the box of the inputs, g (nin, 2) its
    gradient and H (nin, nin, 2) its Hessian (used for order 2 only; symmetric, upper triangle read)"""
    o[0, 0] = vlo
    o[0, 1] = vhi
    if order < 1:
        return
    for i in range(3):
        slo = 0.0
        shi = 0.0
        for k in range(nin):
            q = idx[k]
            a0 = X[q, 1 + i, 0]
            a1 = X[q, 1 + i, 1]
            if a0 == 0.0 and a1 == 0.0:
                continue
            p0, p1 = iv_mul(g[k, 0], g[k, 1], a0, a1)
            slo, shi = iv_add(slo, shi, p0, p1)
        o[1 + i, 0] = slo
        o[1 + i, 1] = shi
    if order < 2:
        return
    for i in range(3):
        slo = 0.0
        shi = 0.0
        for k in range(nin):
            q = idx[k]
            a0 = X[q, 4 + i, 0]
            a1 = X[q, 4 + i, 1]
            if not (a0 == 0.0 and a1 == 0.0):
                p0, p1 = iv_mul(g[k, 0], g[k, 1], a0, a1)
                slo, shi = iv_add(slo, shi, p0, p1)
            d0 = X[q, 1 + i, 0]
            d1 = X[q, 1 + i, 1]
            if d0 == 0.0 and d1 == 0.0:
                continue
            s0, s1 = iv_sqr(d0, d1)
            p0, p1 = iv_mul(H[k, k, 0], H[k, k, 1], s0, s1)
            slo, shi = iv_add(slo, shi, p0, p1)
            for m in range(k + 1, nin):
                qm = idx[m]
                e0 = X[qm, 1 + i, 0]
                e1 = X[qm, 1 + i, 1]
                if e0 == 0.0 and e1 == 0.0:
                    continue
                m0, m1 = iv_mul(d0, d1, e0, e1)
                p0, p1 = iv_mul(H[k, m, 0], H[k, m, 1], m0, m1)
                slo, shi = iv_add(slo, shi, 2.0 * p0, 2.0 * p1)
        o[4 + i, 0] = slo
        o[4 + i, 1] = shi


@njit(cache=True)
def j_tighten(o, clo, chi, hw):
    """intersect the value row of jet o with [clo, chi] + sum_i [o_i] [-hw_i, hw_i] (mean-value form; [clo, chi]
    encloses the value at the centre, hw[i] >= half-width of the cell in coordinate i).  A gradient row or a centre
    value that is NaN or infinite leaves the value row unchanged (defect D1 of README_V1.md)."""
    if not (clo > -np.inf and chi < np.inf):        # also catches nan
        return
    rad = 0.0
    for i in range(3):
        if not (o[1 + i, 0] > -np.inf and o[1 + i, 1] < np.inf):
            return
        m = _amax(o[1 + i, 0], o[1 + i, 1])
        if m > 0.0:
            rad = up(rad + up(m * hw[i]))
    if not (rad < np.inf):
        return
    lo = dn(clo - rad)
    hi = up(chi + rad)
    if lo > o[0, 0]:
        o[0, 0] = lo
    if hi < o[0, 1]:
        o[0, 1] = hi


# =========================================================================================== base quantities
@njit(cache=True)
def w2_pt(r3, s, t):
    """enclosure of w2 = (r3 - s - c - t)/kappa - r3 at the point (r3, s)"""
    a0, a1 = iv_sub(r3, r3, s, s)
    a0, a1 = iv_sub(a0, a1, C, C)
    a0, a1 = iv_sub(a0, a1, t, t)
    a0, a1 = iv_mul(a0, a1, INVK_LO, INVK_HI)
    return iv_sub(a0, a1, r3, r3)


@njit(cache=True)
def w3_pt(r3, t):
    """enclosure of w3 = ((1 - kappa) r3 - c - t)/kappa at r3"""
    a0, a1 = iv_mul(ONE_MK, ONE_MK, r3, r3)
    a0, a1 = iv_sub(a0, a1, C, C)
    a0, a1 = iv_sub(a0, a1, t, t)
    return iv_mul(a0, a1, INVK_LO, INVK_HI)


@njit(cache=True)
def w2_range(r3lo, r3hi, slo, shi, t):
    """w2 increases in r3 (1/kappa - 1 > 0) and decreases in s: exact range from two corners"""
    l0, _ = w2_pt(r3lo, shi, t)
    _, h1 = w2_pt(r3hi, slo, t)
    return l0, h1


@njit(cache=True)
def w3_range(r3lo, r3hi, t):
    l0, _ = w3_pt(r3lo, t)
    _, h1 = w3_pt(r3hi, t)
    return l0, h1


@njit(cache=True)
def sig_range(phlo, phhi):
    """sin^2(phi/2) over [phlo, phhi] inside [0, pi] (increasing)"""
    a0, a1 = iv_sin(0.5 * phlo, 0.5 * phhi)       # halving exact
    if a0 < 0.0:
        a0 = 0.0
    return iv_sqr(a0, a1)


@njit(cache=True)
def d23sq_range(r3lo, r3hi, slo, shi, phlo, phhi):
    """range of D = d23^2 = s^2 + 4 r2 r3 sin^2(phi/2) = (s - 2 r3 sig)^2 + 4 r3^2 sig (1 - sig) over the box.
    D increases in r3 at fixed s (dD/dr3 = 4 sig (r2 + r3)) and in phi; it is a convex quadratic in s.  Minimum: at
    (r3lo, phlo), by the completed square with the s interval.  Maximum: at (r3hi, phhi) and an end of [slo, shi]."""
    # lower end
    sg0, sg1 = sig_range(phlo, phlo)
    t0, t1 = iv_mul(2.0 * r3lo, 2.0 * r3lo, sg0, sg1)            # 2 r3 sig
    u0, u1 = iv_sub(slo, shi, t0, t1)
    q0, _ = iv_sqr(u0, u1)
    r0, r1 = iv_sqr(r3lo, r3lo)
    om0, om1 = iv_sub(1.0, 1.0, sg0, sg1)
    if om0 < 0.0:
        om0 = 0.0
    e0, e1 = iv_mul(sg0, sg1, om0, om1)
    e0, e1 = iv_mul(4.0 * r0, 4.0 * r1, e0, e1)
    lo, _ = iv_add(q0, q0, e0, e1)
    if lo < 0.0:
        lo = 0.0
    # upper end
    sh0, sh1 = sig_range(phhi, phhi)
    hi = 0.0
    for k in range(2):
        s = slo if k == 0 else shi
        a0, a1 = iv_sub(r3hi, r3hi, s, s)            # r2
        if a0 < 0.0:
            a0 = 0.0
        b0, b1 = iv_mul(a0, a1, 4.0 * r3hi, 4.0 * r3hi)
        b0, b1 = iv_mul(b0, b1, sh0, sh1)
        c0, c1 = iv_sqr(s, s)
        _, v1 = iv_add(c0, c1, b0, b1)
        if v1 > hi:
            hi = v1
    return lo, hi


@njit(cache=True)
def base_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, X):
    """jets of r3, s, phi, r2, w2, w3, cos, sin, p2x, p2y, d23, rho and the zero quantity (all to order 2; these
    quantities are analytic on the cell when d23 > 0)"""
    for q in range(NQ):
        j_zero(X[q])
    X[Q_R3, 0, 0] = r3lo
    X[Q_R3, 0, 1] = r3hi
    X[Q_R3, 1, 0] = 1.0
    X[Q_R3, 1, 1] = 1.0
    X[Q_S, 0, 0] = slo
    X[Q_S, 0, 1] = shi
    X[Q_S, 2, 0] = 1.0
    X[Q_S, 2, 1] = 1.0
    X[Q_PH, 0, 0] = phlo
    X[Q_PH, 0, 1] = phhi
    X[Q_PH, 3, 0] = 1.0
    X[Q_PH, 3, 1] = 1.0
    X[Q_R2, 0, 0], X[Q_R2, 0, 1] = iv_sub(r3lo, r3hi, slo, shi)
    X[Q_R2, 1, 0] = 1.0
    X[Q_R2, 1, 1] = 1.0
    X[Q_R2, 2, 0] = -1.0
    X[Q_R2, 2, 1] = -1.0
    X[Q_W2, 0, 0], X[Q_W2, 0, 1] = w2_range(r3lo, r3hi, slo, shi, t)
    X[Q_W2, 1, 0] = IK1_LO
    X[Q_W2, 1, 1] = IK1_HI
    X[Q_W2, 2, 0] = -INVK_HI
    X[Q_W2, 2, 1] = -INVK_LO
    X[Q_W3, 0, 0], X[Q_W3, 0, 1] = w3_range(r3lo, r3hi, t)
    X[Q_W3, 1, 0] = IK1_LO
    X[Q_W3, 1, 1] = IK1_HI
    c0, c1 = iv_cos(phlo, phhi)
    s0, s1 = iv_sin(phlo, phhi)
    X[Q_CO, 0, 0] = c0
    X[Q_CO, 0, 1] = c1
    X[Q_CO, 3, 0] = -s1
    X[Q_CO, 3, 1] = -s0
    X[Q_CO, 6, 0] = -c1
    X[Q_CO, 6, 1] = -c0
    X[Q_SI, 0, 0] = s0
    X[Q_SI, 0, 1] = s1
    X[Q_SI, 3, 0] = c0
    X[Q_SI, 3, 1] = c1
    X[Q_SI, 6, 0] = -s1
    X[Q_SI, 6, 1] = -s0
    j_mul(X[Q_R2], X[Q_CO], X[Q_P2X], 2)
    j_mul(X[Q_R2], X[Q_SI], X[Q_P2Y], 2)
    # d23 = |p2 - p3|
    D0, D1 = d23sq_range(r3lo, r3hi, slo, shi, phlo, phhi)
    d0, d1 = iv_sqrt(D0, D1)
    X[Q_D23, 0, 0] = d0
    X[Q_D23, 0, 1] = d1
    sg0, sg1 = sig_range(phlo, phhi)
    hs0, hs1 = iv_sin(0.5 * phlo, 0.5 * phhi)        # sin(phi/2) >= 0
    r20 = X[Q_R2, 0, 0]
    r21 = X[Q_R2, 0, 1]
    # d/dr3 = 2 (r2 + r3) sig / d23, in [0, 2 sin(phi/2)]
    a0, a1 = iv_add(r20, r21, r3lo, r3hi)
    a0, a1 = iv_mul(2.0 * a0, 2.0 * a1, sg0, sg1)
    g0, g1 = iv_div(a0, a1, d0, d1)
    if g0 < 0.0:
        g0 = 0.0
    if g1 > 2.0 * hs1:
        g1 = 2.0 * hs1
    X[Q_D23, 1, 0] = g0
    X[Q_D23, 1, 1] = g1
    # d/ds = (s - 2 r3 sig)/d23, in [-1, 1]
    b0, b1 = iv_mul(2.0 * r3lo, 2.0 * r3hi, sg0, sg1)
    b0, b1 = iv_sub(slo, shi, b0, b1)
    g0, g1 = iv_div(b0, b1, d0, d1)
    if g0 < -1.0:
        g0 = -1.0
    if g1 > 1.0:
        g1 = 1.0
    X[Q_D23, 2, 0] = g0
    X[Q_D23, 2, 1] = g1
    # d/dphi = r2 r3 sin(phi)/d23, in [0, r2]
    e0, e1 = iv_mul(r20, r21, r3lo, r3hi)
    e0, e1 = iv_mul(e0, e1, s0, s1)
    g0, g1 = iv_div(e0, e1, d0, d1)
    if g0 < 0.0:
        g0 = 0.0
    if g1 > r21:
        g1 = r21
    X[Q_D23, 3, 0] = g0
    X[Q_D23, 3, 1] = g1
    # pure second derivatives (D_ii/2 - d23_i^2)/d23 with D_r3r3/2 = 4 sig, D_ss/2 = 1, D_phph/2 = r2 r3 cos(phi)
    for i in range(3):
        if i == 0:
            n0 = 4.0 * sg0
            n1 = 4.0 * sg1
        elif i == 1:
            n0 = 1.0
            n1 = 1.0
        else:
            n0, n1 = iv_mul(r20, r21, r3lo, r3hi)
            n0, n1 = iv_mul(n0, n1, c0, c1)
        q0, q1 = iv_sqr(X[Q_D23, 1 + i, 0], X[Q_D23, 1 + i, 1])
        n0, n1 = iv_sub(n0, n1, q0, q1)
        X[Q_D23, 4 + i, 0], X[Q_D23, 4 + i, 1] = iv_div(n0, n1, d0, d1)
    # rho = 4 pi^2 r3 r2^3 exp(-pi r3^2)
    E = np.zeros((7, 2))
    x0, x1 = iv_sqr(r3lo, r3hi)
    x0, x1 = iv_mul(PI_LO, PI_HI, x0, x1)
    e0, e1 = iv_exp_neg(x0, x1)
    E[0, 0] = e0
    E[0, 1] = e1
    y0, y1 = iv_mul(2.0 * PI_LO, 2.0 * PI_HI, r3lo, r3hi)
    y0, y1 = iv_mul(y0, y1, e0, e1)
    E[1, 0] = -y1
    E[1, 1] = -y0
    # d^2/dr3^2 exp(-pi r3^2) = (4 pi^2 r3^2 - 2 pi) exp(-pi r3^2) = (4 pi x - 2 pi) E with x = pi r3^2
    z0, z1 = iv_mul(4.0 * PI_LO, 4.0 * PI_HI, x0, x1)
    z0, z1 = iv_sub(z0, z1, 2.0 * PI_LO, 2.0 * PI_HI)
    z0, z1 = iv_mul(z0, z1, e0, e1)
    E[4, 0] = z0
    E[4, 1] = z1
    T1 = np.zeros((7, 2))
    T2 = np.zeros((7, 2))
    j_mul(X[Q_R2], X[Q_R2], T1, 2)
    j_mul(T1, X[Q_R2], T2, 2)
    j_mul(T2, X[Q_R3], T1, 2)
    j_mul(T1, E, T2, 2)
    j_scale(T2, FOURPI2_LO, FOURPI2_HI, X[Q_RHO])
    if X[Q_RHO, 0, 0] < 0.0:
        X[Q_RHO, 0, 0] = 0.0


# =========================================================================================== areas
@njit(cache=True)
def lens_jet(X, qd, qa, qb, qo, order, idx, g, H):
    """X[qo] = lens(d; a, b) with d, a, b = X[qd], X[qa], X[qb]; returns 1 if the Hessian is certified (order 2)"""
    dl = X[qd, 0, 0]
    dh = X[qd, 0, 1]
    al = X[qa, 0, 0]
    ah = X[qa, 0, 1]
    bl = X[qb, 0, 0]
    bh = X[qb, 0, 1]
    v0, v1 = lens_iv(dl, dh, al, ah, bl, bh)
    if v0 < 0.0:
        v0 = 0.0
    idx[0] = qd
    idx[1] = qa
    idx[2] = qb
    ok = 1
    if order >= 1:
        gd0, gd1, ga0, ga1, gb0, gb1 = lens_grad_iv(dl, dh, al, ah, bl, bh)
        g[0, 0] = gd0
        g[0, 1] = gd1
        g[1, 0] = ga0
        g[1, 1] = ga1
        g[2, 0] = gb0
        g[2, 1] = gb1
    if order >= 2:
        res = lens_hess_iv(dl, dh, al, ah, bl, bh)
        if res[0] != 0:
            ok = 0
        H[0, 0, 0] = res[1]
        H[0, 0, 1] = res[2]
        H[0, 1, 0] = res[3]
        H[0, 1, 1] = res[4]
        H[0, 2, 0] = res[5]
        H[0, 2, 1] = res[6]
        H[1, 1, 0] = res[7]
        H[1, 1, 1] = res[8]
        H[1, 2, 0] = res[9]
        H[1, 2, 1] = res[10]
        H[2, 2, 0] = res[11]
        H[2, 2, 1] = res[12]
        for k in range(3):
            for m in range(k):
                H[k, m, 0] = H[m, k, 0]
                H[k, m, 1] = H[m, k, 1]
    j_compose(X, idx, 3, v0, v1, g, H, X[qo], order)
    return ok


@njit(cache=True)
def tri_jet(X, idx, qo, order, g, H):
    """X[qo] = |D1 n D2 n D3| with (c1x, c1y, r1, c2x, c2y, r2, c3x, c3y, r3) = X[idx[0..8]]; returns
    (code, hess_ok)"""
    a = np.empty(18)
    for k in range(9):
        a[2 * k] = X[idx[k], 0, 0]
        a[2 * k + 1] = X[idx[k], 0, 1]
    hok = 1
    if order == 0:
        v0, v1, code = tri_iv(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                              a[12], a[13], a[14], a[15], a[16], a[17])
    else:
        v0, v1, code = tri_area_grad_iv(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                                        a[12], a[13], a[14], a[15], a[16], a[17], g)
        if order >= 2:
            code2, hok = tri_hess_iv(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
                                     a[12], a[13], a[14], a[15], a[16], a[17], g, H)
    if v0 < 0.0:
        v0 = 0.0
    j_compose(X, idx, 9, v0, v1, g, H, X[qo], order)
    return code, hok


@njit(cache=True)
def geom_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, order, use_mvt, Xc, hw, X, flags):
    """all geometric jets on the box at the given order (0: values only).  With use_mvt = 1, Xc[q] (NQ, 2) holds
    enclosures of the values at the cell centre and hw (3) the half-widths: value rows are intersected with the
    mean-value form.  flags[0] = 1 if every area Hessian is certified (order 2), flags[1], flags[2] = tri codes."""
    base_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, X)
    geom_from_base(order, use_mvt, Xc, hw, X, flags)


@njit(cache=True)
def geom_from_base(order, use_mvt, Xc, hw, X, flags):
    """the geometric jets that follow from the base jets X[Q_R3 .. Q_D23], X[Q_RHO], X[Q_ZERO] (filled by base_jets,
    or by vp_cells.base_jets_u in the coordinates of an aligned cell): areas, U, a2, a3, D1 and the pattern
    fractions.  Every rule below is a chain rule or a mean-value form, so it holds in any coordinates in which the
    base jets are given (derivative rows with respect to those coordinates, hw the half-widths in them)."""
    idx = np.empty(9, np.int64)
    g = np.zeros((9, 2))
    H = np.zeros((9, 9, 2))
    hok = 1
    if use_mvt == 1:
        for q in (Q_P2X, Q_P2Y, Q_D23, Q_RHO):
            j_tighten(X[q], Xc[q, 0], Xc[q, 1], hw)
    # lenses
    hok &= lens_jet(X, Q_R2, Q_R3, Q_W2, Q_B2O, order, idx, g, H)     # |B2 n O|
    hok &= lens_jet(X, Q_R3, Q_R3, Q_W3, Q_B3O, order, idx, g, H)     # |B3 n O|
    hok &= lens_jet(X, Q_D23, Q_W2, Q_W3, Q_B23, order, idx, g, H)    # |B2 n B3|
    hok &= lens_jet(X, Q_R2, Q_R2, Q_W2, Q_Q2, order, idx, g, H)      # |D1 n B2|
    hok &= lens_jet(X, Q_R3, Q_R2, Q_W3, Q_Q3, order, idx, g, H)      # |D1 n B3|
    # three-disc areas
    idx[0] = Q_P2X
    idx[1] = Q_P2Y
    idx[2] = Q_W2
    idx[3] = Q_R3
    idx[4] = Q_ZERO
    idx[5] = Q_W3
    idx[6] = Q_ZERO
    idx[7] = Q_ZERO
    idx[8] = Q_R3
    cb, hb = tri_jet(X, idx, Q_B23O, order, g, H)                     # |B2 n B3 n O|
    idx[0] = Q_ZERO
    idx[1] = Q_ZERO
    idx[2] = Q_R2
    idx[3] = Q_P2X
    idx[4] = Q_P2Y
    idx[5] = Q_W2
    idx[6] = Q_R3
    idx[7] = Q_ZERO
    idx[8] = Q_W3
    cq, hq = tri_jet(X, idx, Q_Q23, order, g, H)                      # |D1 n B2 n B3|
    hok &= hb
    hok &= hq
    if use_mvt == 1:
        for q in (Q_B2O, Q_B3O, Q_B23, Q_Q2, Q_Q3, Q_B23O, Q_Q23):
            j_tighten(X[q], Xc[q, 0], Xc[q, 1], hw)
            _cap(X[q], 0.0, np.inf)
    # U = B23 - B23O, a2 = pi w2^2 - B2O - U, a3 = pi w3^2 - B3O - U
    T = np.zeros((7, 2))
    T2 = np.zeros((7, 2))
    j_sub(X[Q_B23], X[Q_B23O], X[Q_U])
    _cap(X[Q_U], 0.0, np.inf)
    if use_mvt == 1:
        j_tighten(X[Q_U], Xc[Q_U, 0], Xc[Q_U, 1], hw)
    j_mul(X[Q_W2], X[Q_W2], T, order)
    j_scale(T, PI_LO, PI_HI, T2)
    j_sub(T2, X[Q_B2O], T)
    j_sub(T, X[Q_U], X[Q_A2])
    _cap(X[Q_A2], 0.0, np.inf)
    j_mul(X[Q_W3], X[Q_W3], T, order)
    j_scale(T, PI_LO, PI_HI, T2)
    j_sub(T2, X[Q_B3O], T)
    j_sub(T, X[Q_U], X[Q_A3])
    _cap(X[Q_A3], 0.0, np.inf)
    if use_mvt == 1:
        j_tighten(X[Q_A2], Xc[Q_A2, 0], Xc[Q_A2, 1], hw)
        j_tighten(X[Q_A3], Xc[Q_A3, 0], Xc[Q_A3, 1], hw)
    # pattern fractions
    j_mul(X[Q_R2], X[Q_R2], T, 2)
    j_scale(T, PI_LO, PI_HI, X[Q_D1])
    R = np.zeros((7, 2))
    j_recip(X[Q_D1], R, order)
    j_mul(X[Q_Q23], R, X[Q_PI11], order)
    j_sub(X[Q_Q2], X[Q_Q23], T)
    j_mul(T, R, X[Q_PI10], order)
    j_sub(X[Q_Q3], X[Q_Q23], T)
    j_mul(T, R, X[Q_PI01], order)
    j_add(X[Q_Q2], X[Q_Q3], T)
    j_sub(T, X[Q_Q23], T2)
    j_mul(T2, R, T, order)
    j_zero(T2)
    T2[0, 0] = 1.0
    T2[0, 1] = 1.0
    j_sub(T2, T, X[Q_PI00])
    for q in (Q_PI00, Q_PI10, Q_PI01, Q_PI11):
        if use_mvt == 1:
            j_tighten(X[q], Xc[q, 0], Xc[q, 1], hw)
        _cap(X[q], 0.0, 1.0)
    flags[0] = hok
    flags[1] = cb
    flags[2] = cq


# =========================================================================================== J parts and integrands
@njit(cache=True)
def _jidx(X):
    idx = np.empty(3, np.int64)
    idx[0] = Q_A2
    idx[1] = Q_A3
    idx[2] = Q_U
    return idx


@njit(cache=True)
def jpart_jets(X, k2, k3, order, ta, tb, ts, use_mvt, JPc, hw, JP):
    """JP (NJP, 7, 2): jets of J_i (rows 0-3, i = 00, 10, 01, 11) and of the masses v10, v01, v11 at i
    (rows 4 + 3 i + (0, 1, 2)); tables ta, tb, ts must be filled over the value box of (a2, a3, U)."""
    m2 = 3 - k2
    m3 = 3 - k3
    idx = _jidx(X)
    g = np.zeros((3, 2))
    H = np.zeros((3, 3, 2))
    vg = np.zeros((3, 3, 2))
    vh = np.zeros((3, 6, 2))
    for ii in range(4):
        i2 = 1 if (ii == 1 or ii == 3) else 0
        i3 = 1 if (ii == 2 or ii == 3) else 0
        n2 = m2 - i2
        n3 = m3 - i3
        v0, v1 = J_tabs(n2, n3, ta, tb, ts)
        if order >= 1:
            r = J_grad_tabs(n2, n3, ta, tb, ts)
            for k in range(3):
                g[k, 0] = r[2 * k]
                g[k, 1] = r[2 * k + 1]
        if order >= 2:
            h = J_hess_tabs(n2, n3, ta, tb, ts)
            H[0, 0, 0] = h[0]
            H[0, 0, 1] = h[1]
            H[1, 1, 0] = h[2]
            H[1, 1, 1] = h[3]
            H[2, 2, 0] = h[4]
            H[2, 2, 1] = h[5]
            H[0, 1, 0] = h[6]
            H[0, 1, 1] = h[7]
            H[0, 2, 0] = h[8]
            H[0, 2, 1] = h[9]
            H[1, 2, 0] = h[10]
            H[1, 2, 1] = h[11]
        j_compose(X, idx, 3, v0, v1, g, H, JP[ii], order)
        if use_mvt == 1:
            j_tighten(JP[ii], JPc[ii, 0], JPc[ii, 1], hw)
        _cap(JP[ii], 0.0, 1.0)
        vv = vab_tabs(n2, n3, ta, tb, ts)
        if order >= 1:
            vab_grad_tabs(n2, n3, ta, tb, ts, vg)
        if order >= 2:
            vab_hess_tabs(n2, n3, ta, tb, ts, vh)
        for iv in range(3):
            if order >= 1:
                for k in range(3):
                    g[k, 0] = vg[iv, k, 0]
                    g[k, 1] = vg[iv, k, 1]
            if order >= 2:
                H[0, 0, 0] = vh[iv, 0, 0]
                H[0, 0, 1] = vh[iv, 0, 1]
                H[1, 1, 0] = vh[iv, 1, 0]
                H[1, 1, 1] = vh[iv, 1, 1]
                H[2, 2, 0] = vh[iv, 2, 0]
                H[2, 2, 1] = vh[iv, 2, 1]
                H[0, 1, 0] = vh[iv, 3, 0]
                H[0, 1, 1] = vh[iv, 3, 1]
                H[0, 2, 0] = vh[iv, 4, 0]
                H[0, 2, 1] = vh[iv, 4, 1]
                H[1, 2, 0] = vh[iv, 5, 0]
                H[1, 2, 1] = vh[iv, 5, 1]
            row = 4 + 3 * ii + iv
            j_compose(X, idx, 3, vv[2 * iv], vv[2 * iv + 1], g, H, JP[row], order)
            if use_mvt == 1:
                j_tighten(JP[row], JPc[row, 0], JPc[row, 1], hw)
            _cap(JP[row], 0.0, 1.0)


@njit(cache=True)
def h_jets(X, JP, order, use_mvt, Hc, hw, HJ, FJ):
    """HJ (NH, 7, 2): jets of h (1, G, v00(00), v10(00), v01(00), v11(00), Ebar v10, Ebar v01, Ebar v11);
    FJ (NH, 7, 2): jets of the integrands rho h"""
    tmp = np.zeros((7, 2))
    for q in range(NH):
        j_zero(HJ[q])
    HJ[0, 0, 0] = 1.0
    HJ[0, 0, 1] = 1.0
    # G = sum_i pi_i J_i
    for ii in range(4):
        j_madd(X[Q_PI00 + ii], JP[ii], HJ[1], tmp, order)
    j_copy(JP[0], HJ[2])
    j_copy(JP[4], HJ[3])
    j_copy(JP[5], HJ[4])
    j_copy(JP[6], HJ[5])
    for iv in range(3):
        for ii in range(4):
            j_madd(X[Q_PI00 + ii], JP[4 + 3 * ii + iv], HJ[6 + iv], tmp, order)
    for q in range(1, NH):
        if use_mvt == 1:
            j_tighten(HJ[q], Hc[q, 0], Hc[q, 1], hw)
        _cap(HJ[q], 0.0, 1.0)
    for q in range(NH):
        j_mul(X[Q_RHO], HJ[q], FJ[q], order if q > 0 else 2)
        if FJ[q, 0, 0] < 0.0:
            FJ[q, 0, 0] = 0.0


@njit(cache=True)
def fill_tabs(X, need, ta, tb, ts):
    pois_tabs_iv(X[Q_A2, 0, 0], X[Q_A2, 0, 1], X[Q_A3, 0, 0], X[Q_A3, 0, 1], X[Q_U, 0, 0], X[Q_U, 0, 1], 3, need,
                 ta, tb, ts)


# =========================================================================================== point values
@njit(cache=True)
def _centre(lo, hi):
    """enclosure of the exact midpoint of [lo, hi]"""
    m = 0.5 * (lo + hi)
    if m < lo:
        m = lo
    if m > hi:
        m = hi
    a = dn(m)
    b = up(m)
    if a < lo:
        a = lo
    if b > hi:
        b = hi
    return a, b


@njit(cache=True)
def point_eval(r3lo, r3hi, slo, shi, phlo, phhi, t, nk, K2, K3, Xc, JPc, Hc):
    """values over a tiny box (a point enclosure): Xc (NQ, 2) geometry, JPc (nk, NJP, 2) J parts and Hc (nk, NH, 2)
    the integrands rho h, for the count combinations (K2[j], K3[j]), j < nk"""
    X = np.empty((NQ, 7, 2))
    flags = np.zeros(3, np.int64)
    hw = np.zeros(3)
    geom_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, 0, 0, Xc, hw, X, flags)
    point_eval_X(X, nk, K2, K3, Xc, JPc, Hc)


@njit(cache=True)
def point_eval_X(X, nk, K2, K3, Xc, JPc, Hc):
    """point_eval after the geometry: X (NQ, 7, 2) holds the geometric values (order 0) at the point (tiny box)"""
    hw = np.zeros(3)
    for q in range(NQ):
        Xc[q, 0] = X[q, 0, 0]
        Xc[q, 1] = X[q, 0, 1]
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    fill_tabs(X, 1, ta, tb, ts)
    JP = np.empty((NJP, 7, 2))
    HJ = np.empty((NH, 7, 2))
    FJ = np.empty((NH, 7, 2))
    dummy = np.zeros((NJP, 2))
    for j in range(nk):
        jpart_jets(X, K2[j], K3[j], 0, ta, tb, ts, 0, dummy, hw, JP)
        h_jets(X, JP, 0, 0, dummy, hw, HJ, FJ)
        for r in range(NJP):
            JPc[j, r, 0] = JP[r, 0, 0]
            JPc[j, r, 1] = JP[r, 0, 1]
        for q in range(NH):
            Hc[j, q, 0] = HJ[q, 0, 0]
            Hc[j, q, 1] = HJ[q, 0, 1]
            if q == 0:
                Hc[j, q, 0] = FJ[q, 0, 0]
                Hc[j, q, 1] = FJ[q, 0, 1]


@njit(cache=True)
def point_integrands(r3, s, phi, t, k2, k3, out):
    """out (NH, 2): enclosures of the nine integrands rho h at the point (r3, s, phi) (doubles, read exactly) with
    fixed counts (k2, k3).  Requires w2 > 0, w3 > 0 and r2 > 0 at the point."""
    Xc = np.empty((NQ, 2))
    JPc = np.empty((1, NJP, 2))
    Hc = np.empty((1, NH, 2))
    K2 = np.empty(1, np.int64)
    K3 = np.empty(1, np.int64)
    K2[0] = k2
    K3[0] = k3
    point_eval(r3, r3, s, s, phi, phi, t, 1, K2, K3, Xc, JPc, Hc)
    for q in range(NH):
        if q == 0:
            out[q, 0] = Hc[0, 0, 0]
            out[q, 1] = Hc[0, 0, 1]
        else:
            out[q, 0], out[q, 1] = iv_mul(Xc[Q_RHO, 0], Xc[Q_RHO, 1], Hc[0, q, 0], Hc[0, q, 1])


@njit(cache=True)
def centre_integrands(r3lo, r3hi, slo, shi, phlo, phhi, t, nk, K2, K3, Fc, Xc, JPc, Hc):
    """Fc (nk, NH, 2): integrand values at the centre of the box; Xc, JPc, Hc as in point_eval (h values)"""
    a0, a1 = _centre(r3lo, r3hi)
    b0, b1 = _centre(slo, shi)
    c0, c1 = _centre(phlo, phhi)
    point_eval(a0, a1, b0, b1, c0, c1, t, nk, K2, K3, Xc, JPc, Hc)
    for j in range(nk):
        for q in range(NH):
            if q == 0:
                Fc[j, q, 0] = Xc[Q_RHO, 0]
                Fc[j, q, 1] = Xc[Q_RHO, 1]
            else:
                Fc[j, q, 0], Fc[j, q, 1] = iv_mul(Xc[Q_RHO, 0], Xc[Q_RHO, 1], Hc[j, q, 0], Hc[j, q, 1])
                if Fc[j, q, 0] < 0.0:
                    Fc[j, q, 0] = 0.0


# =========================================================================================== box jets of a cell
@njit(cache=True)
def cell_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, nk, K2, K3, order, FJ, flags):
    """FJ (nk, NH, 7, 2): jets over the box of the nine integrands for the count combinations (K2[j], K3[j]), at the
    given order (1: values and gradients, 2: also pure second derivatives).  flags (3): [Hessians certified,
    tri code B2nB3nO, tri code D1nB2nB3].  Requires w2 > 0, w3 > 0, r2 > 0 on the box."""
    Xc = np.empty((NQ, 2))
    JPc = np.empty((nk, NJP, 2))
    Hc = np.empty((nk, NH, 2))
    a0, a1 = _centre(r3lo, r3hi)
    b0, b1 = _centre(slo, shi)
    c0, c1 = _centre(phlo, phhi)
    point_eval(a0, a1, b0, b1, c0, c1, t, nk, K2, K3, Xc, JPc, Hc)
    _box_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, nk, K2, K3, order, Xc, JPc, Hc, FJ, flags)


@njit(cache=True)
def geom_box_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, order, X, flags):
    """X (NQ, 7, 2): the geometric jets over the box as cell_bounds uses them (centre evaluation, then the box jets at
    the given order with the mean-value intersection); flags as in cell_jets.  Quantity indices Q_R3 ... Q_RHO.
    Requires w2 > 0, w3 > 0, r2 > 0 on the box."""
    a0, a1 = _centre(r3lo, r3hi)
    b0, b1 = _centre(slo, shi)
    c0, c1 = _centre(phlo, phhi)
    Xp = np.empty((NQ, 7, 2))
    Xc = np.empty((NQ, 2))
    hw = np.zeros(3)
    geom_jets(a0, a1, b0, b1, c0, c1, t, 0, 0, Xc, hw, Xp, flags)
    for q in range(NQ):
        Xc[q, 0] = Xp[q, 0, 0]
        Xc[q, 1] = Xp[q, 0, 1]
    hw[0] = _halfw(r3lo, r3hi)
    hw[1] = _halfw(slo, shi)
    hw[2] = _halfw(phlo, phhi)
    geom_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, order, 1, Xc, hw, X, flags)


@njit(cache=True)
def _halfw(lo, hi):
    w0, w1 = iv_sub(hi, hi, lo, lo)
    return up(0.5 * w1)


@njit(cache=True)
def _box_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, nk, K2, K3, order, Xc, JPc, Hc, FJ, flags):
    hw = np.empty(3)
    hw[0] = _halfw(r3lo, r3hi)
    hw[1] = _halfw(slo, shi)
    hw[2] = _halfw(phlo, phhi)
    X = np.empty((NQ, 7, 2))
    geom_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, order, 1, Xc, hw, X, flags)
    _box_jets_X(X, nk, K2, K3, order, JPc, Hc, hw, FJ)


@njit(cache=True)
def _box_jets_X(X, nk, K2, K3, order, JPc, Hc, hw, FJ):
    """_box_jets after the geometry: X (NQ, 7, 2) holds the geometric box jets (mean-value form applied)"""
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    fill_tabs(X, 3 if order >= 2 else 2, ta, tb, ts)
    JP = np.empty((NJP, 7, 2))
    HJ = np.empty((NH, 7, 2))
    for j in range(nk):
        jpart_jets(X, K2[j], K3[j], order, ta, tb, ts, 1, JPc[j], hw, JP)
        h_jets(X, JP, order, 1, Hc[j], hw, HJ, FJ[j])


# =========================================================================================== count states, singular surfaces
@njit(cache=True)
def _status(lo, hi):
    """membership 1{f <= 0} over the cell: 1 sure, 0 surely not, -1 undecided"""
    if hi <= 0.0:
        return 1
    if lo > 0.0:
        return 0
    return -1


@njit(cache=True)
def _nz(lo, hi):
    """certified nonzero"""
    return lo > 0.0 or hi < 0.0


@njit(cache=True)
def membership_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, f):
    """f (4, 2): enclosures over the cell of r2 - w2, r3 - w3, d23 - w2, d23 - w3"""
    # r2 - w2 increases in r3 (2 - 1/kappa > 0) and in s (1/kappa - 1 > 0)
    w0, w1 = w2_pt(r3lo, slo, t)
    a0, a1 = iv_sub(r3lo, r3lo, slo, slo)
    f[0, 0], _ = iv_sub(a0, a1, w0, w1)
    w0, w1 = w2_pt(r3hi, shi, t)
    a0, a1 = iv_sub(r3hi, r3hi, shi, shi)
    _, f[0, 1] = iv_sub(a0, a1, w0, w1)
    # r3 - w3 increases in r3 ((2 kappa - 1)/kappa > 0)
    w0, w1 = w3_pt(r3lo, t)
    f[1, 0], _ = iv_sub(r3lo, r3lo, w0, w1)
    w0, w1 = w3_pt(r3hi, t)
    _, f[1, 1] = iv_sub(r3hi, r3hi, w0, w1)
    D0, D1 = d23sq_range(r3lo, r3hi, slo, shi, phlo, phhi)
    d0, d1 = iv_sqrt(D0, D1)
    w0, w1 = w2_range(r3lo, r3hi, slo, shi, t)
    f[2, 0], f[2, 1] = iv_sub(d0, d1, w0, w1)
    w0, w1 = w3_range(r3lo, r3hi, t)
    f[3, 0], f[3, 1] = iv_sub(d0, d1, w0, w1)


NSING = 19


@njit(cache=True)
def j_sqrt1(a, o):
    """o = sqrt(a) to first order (value and gradient); the gradient is (-inf, inf) if sqrt(a) may vanish"""
    v0, v1 = iv_sqrt(a[0, 0], a[0, 1])
    o[0, 0] = v0
    o[0, 1] = v1
    for i in range(3):
        o[1 + i, 0], o[1 + i, 1] = iv_div(a[1 + i, 0], a[1 + i, 1], 2.0 * v0, 2.0 * v1)


@njit(cache=True)
def sing_jets(X, S):
    """S (NSING, 7, 2): first-order jets of the 19 functions of e4 cells.sing_funcs (same order) from the base jets X.
    The four triple-point functions use |p2 - X|^2 - w2^2 and |p2 - Y|^2 - w2^2, which have the sign of
    |p2 - X| - w2 and |p2 - Y| - w2 when w2 > 0; where the triple points X (Y) do not exist (|cX| >= 1) they are the
    constant 1, as in sing_funcs.  Returns (hasX, hasY): 1 if |cX| < 1 (|cY| < 1) is certified on the box."""
    for f in range(NSING):
        j_zero(S[f])
    T1 = np.zeros((7, 2))
    T2 = np.zeros((7, 2))
    T3 = np.zeros((7, 2))
    j_sub(X[Q_R2], X[Q_W2], S[0])
    j_sub(X[Q_R3], X[Q_W3], S[1])
    j_sub(X[Q_D23], X[Q_W2], S[2])
    j_sub(X[Q_D23], X[Q_W3], S[3])
    j_add(X[Q_W2], X[Q_W3], T1)
    j_sub(X[Q_D23], T1, S[4])
    j_sub(X[Q_W3], X[Q_W2], T1)
    j_sub(X[Q_D23], T1, S[5])
    j_sub(X[Q_W2], X[Q_S], S[6])
    j_add(X[Q_R2], X[Q_R3], T1)
    j_sub(X[Q_W2], T1, S[7])
    j_scale(X[Q_R3], 2.0, 2.0, T1)
    j_sub(X[Q_W3], T1, S[8])
    j_scale(X[Q_R2], 2.0, 2.0, T1)
    j_sub(X[Q_W2], T1, S[9])
    j_sub(X[Q_R3], X[Q_R2], T1)
    j_sub(T1, X[Q_W3], S[10])
    j_add(X[Q_R2], X[Q_R3], T1)
    j_sub(X[Q_W3], T1, S[11])
    j_copy(X[Q_W2], S[12])
    ONE = np.zeros((7, 2))
    ONE[0, 0] = 1.0
    ONE[0, 1] = 1.0
    W2S = np.zeros((7, 2))
    j_mul(X[Q_W2], X[Q_W2], W2S, 1)
    R2S = np.zeros((7, 2))
    j_mul(X[Q_R2], X[Q_R2], R2S, 1)
    R3S = np.zeros((7, 2))
    j_mul(X[Q_R3], X[Q_R3], R3S, 1)
    M = np.zeros((7, 2))
    j_mul(X[Q_R2], X[Q_R3], T1, 1)
    j_scale(T1, 2.0, 2.0, M)                     # 2 r2 r3
    # X: cX = 1 - (w3/r3)^2/2
    j_recip(X[Q_R3], T1, 1)
    j_mul(X[Q_W3], T1, T2, 1)
    j_mul(T2, T2, T1, 1)
    j_scale(T1, 0.5, 0.5, T2)
    CX = np.zeros((7, 2))
    j_sub(ONE, T2, CX)
    j_mul(CX, CX, T1, 1)
    j_sub(T1, ONE, S[17])
    hasX = 1 if (CX[0, 1] < 1.0 and CX[0, 0] > -1.0) else 0
    if hasX == 1:
        j_sub(ONE, T1, T2)                      # 1 - cX^2
        SX = np.zeros((7, 2))
        j_sqrt1(T2, SX)
        A = np.zeros((7, 2))
        j_add(R2S, R3S, T1)
        j_sub(T1, W2S, A)                       # r2^2 + r3^2 - w2^2
        E = np.zeros((7, 2))
        j_mul(X[Q_CO], CX, E, 1)
        Gs = np.zeros((7, 2))
        j_mul(X[Q_SI], SX, Gs, 1)
        j_add(E, Gs, T1)
        j_mul(M, T1, T2, 1)
        j_sub(A, T2, S[13])
        j_sub(E, Gs, T1)
        j_mul(M, T1, T2, 1)
        j_sub(A, T2, S[14])
    else:
        j_copy(ONE, S[13])
        j_copy(ONE, S[14])
    # Y: cY = (r2^2 + r3^2 - w3^2)/(2 r2 r3)
    j_add(R2S, R3S, T1)
    j_mul(X[Q_W3], X[Q_W3], T2, 1)
    j_sub(T1, T2, T3)
    j_recip(M, T1, 1)
    CY = np.zeros((7, 2))
    j_mul(T3, T1, CY, 1)
    j_mul(CY, CY, T1, 1)
    j_sub(T1, ONE, S[18])
    hasY = 1 if (CY[0, 1] < 1.0 and CY[0, 0] > -1.0) else 0
    if hasY == 1:
        j_sub(ONE, T1, T2)
        SY = np.zeros((7, 2))
        j_sqrt1(T2, SY)
        E = np.zeros((7, 2))
        j_mul(X[Q_CO], CY, E, 1)
        Gs = np.zeros((7, 2))
        j_mul(X[Q_SI], SY, Gs, 1)
        TW = np.zeros((7, 2))
        j_scale(R2S, 2.0, 2.0, TW)              # 2 r2^2
        for sg in range(2):
            if sg == 0:
                j_add(E, Gs, T1)
            else:
                j_sub(E, Gs, T1)
            j_sub(ONE, T1, T2)
            j_mul(TW, T2, T1, 1)
            j_sub(T1, W2S, S[15 + sg])
    else:
        j_copy(ONE, S[15])
        j_copy(ONE, S[16])
    return hasX, hasY


@njit(cache=True)
def sing_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, F):
    """F (NSING, 2): enclosures over the cell of the 19 functions of e4 cells.sing_funcs (triple-point functions
    squared as in sing_jets): natural jet value intersected with the mean-value form around the centre.  Rows 0-3 are
    the membership functions r2 - w2, r3 - w3, d23 - w2, d23 - w3.  A row is set to (-inf, inf) when the centre and the
    cell disagree on the existence of the triple points (never certified then)."""
    X = np.empty((NQ, 7, 2))
    base_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, X)
    S = np.empty((NSING, 7, 2))
    hx, hy = sing_jets(X, S)
    a0, a1 = _centre(r3lo, r3hi)
    b0, b1 = _centre(slo, shi)
    c0, c1 = _centre(phlo, phhi)
    Xc = np.empty((NQ, 7, 2))
    base_jets(a0, a1, b0, b1, c0, c1, t, Xc)
    Sc = np.empty((NSING, 7, 2))
    hxc, hyc = sing_jets(Xc, Sc)
    hw = np.empty(3)
    hw[0] = _halfw(r3lo, r3hi)
    hw[1] = _halfw(slo, shi)
    hw[2] = _halfw(phlo, phhi)
    for f in range(NSING):
        if (f == 13 or f == 14) and hx != hxc:
            F[f, 0] = -np.inf
            F[f, 1] = np.inf
            continue
        if (f == 15 or f == 16) and hy != hyc:
            F[f, 0] = -np.inf
            F[f, 1] = np.inf
            continue
        j_tighten(S[f], Sc[f, 0, 0], Sc[f, 0, 1], hw)
        F[f, 0] = S[f, 0, 0]
        F[f, 1] = S[f, 0, 1]
    # the membership functions also have exact or tight separate enclosures
    G = np.empty((4, 2))
    membership_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, G)
    for f in range(4):
        if G[f, 0] > F[f, 0]:
            F[f, 0] = G[f, 0]
        if G[f, 1] < F[f, 1]:
            F[f, 1] = G[f, 1]


@njit(cache=True)
def count_states(r3lo, r3hi, slo, shi, phlo, phhi, t, K2, K3):
    """possible count states (k2', k3') over the cell; returns their number n (K2[:n], K3[:n] filled, at most 9)"""
    f = np.empty((NSING, 2))
    sing_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, f)
    st = np.empty(4, np.int64)
    for k in range(4):
        st[k] = _status(f[k, 0], f[k, 1])
    n = 0
    for o2 in range(2):
        if (st[0] == 1 and o2 == 0) or (st[0] == 0 and o2 == 1):
            continue
        for o3 in range(2):
            if (st[1] == 1 and o3 == 0) or (st[1] == 0 and o3 == 1):
                continue
            if o2 > o3:
                continue
            for p32 in range(2):
                if (st[2] == 1 and p32 == 0) or (st[2] == 0 and p32 == 1):
                    continue
                for p23 in range(2):
                    if (st[3] == 1 and p23 == 0) or (st[3] == 0 and p23 == 1):
                        continue
                    if p32 > p23:
                        continue
                    k2 = o2 + p32
                    k3 = o3 + p23
                    new = True
                    for j in range(n):
                        if K2[j] == k2 and K3[j] == k3:
                            new = False
                    if new:
                        K2[n] = k2
                        K3[n] = k3
                        n += 1
    return n


@njit(cache=True)
def _lin_range(r3lo, r3hi, slo, shi, t, cw2, cr3, cs, cw3):
    """range of cw2 w2 + cw3 w3 + cr3 r3 + cs s over the box (a linear function: exact range from the corner signs
    of its derivative; evaluated with outward rounding at the two extreme corners)"""
    # derivatives: d/dr3 = cw2 (1/kappa - 1) + cw3 (1/kappa - 1) + cr3, d/ds = -cw2/kappa + cs
    dr3 = (cw2 + cw3) * (1.0 / KAPPA - 1.0) + cr3
    ds = -cw2 / KAPPA + cs
    # these signs are far from 0 for the coefficients used (|.| >= 0.08), so the rounded test decides them
    lo = 0.0
    hi = 0.0
    for e in range(2):
        r3 = (r3lo if dr3 >= 0.0 else r3hi) if e == 0 else (r3hi if dr3 >= 0.0 else r3lo)
        s = (slo if ds >= 0.0 else shi) if e == 0 else (shi if ds >= 0.0 else slo)
        w20, w21 = w2_pt(r3, s, t)
        w30, w31 = w3_pt(r3, t)
        a0, a1 = iv_mul(cw2, cw2, w20, w21)
        b0, b1 = iv_mul(cw3, cw3, w30, w31)
        a0, a1 = iv_add(a0, a1, b0, b1)
        b0, b1 = iv_mul(cr3, cr3, r3, r3)
        a0, a1 = iv_add(a0, a1, b0, b1)
        b0, b1 = iv_mul(cs, cs, s, s)
        a0, a1 = iv_add(a0, a1, b0, b1)
        if e == 0:
            lo = a0
        else:
            hi = a1
    return lo, hi


@njit(cache=True)
def sing_free(r3lo, r3hi, slo, shi, phlo, phhi, t):
    """True if all 19 functions of e4 cells.sing_funcs are certified nonzero on the whole cell: first by the
    mean-value enclosures of sing_ranges, then (if that fails) by the natural interval enclosures below"""
    F = np.empty((NSING, 2))
    sing_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, F)
    allnz = True
    for k in range(NSING):
        if not _nz(F[k, 0], F[k, 1]):
            allnz = False
            break
    if allnz:
        return True
    return sing_free_nat(r3lo, r3hi, slo, shi, phlo, phhi, t)


@njit(cache=True)
def sing_free_nat(r3lo, r3hi, slo, shi, phlo, phhi, t):
    """True if all 19 functions are certified nonzero by natural interval enclosures (and corner rules for the
    linear ones)"""
    f = np.empty((4, 2))
    membership_ranges(r3lo, r3hi, slo, shi, phlo, phhi, t, f)
    for k in range(4):
        if not _nz(f[k, 0], f[k, 1]):
            return False
    D0, D1 = d23sq_range(r3lo, r3hi, slo, shi, phlo, phhi)
    d0, d1 = iv_sqrt(D0, D1)
    w20, w21 = w2_range(r3lo, r3hi, slo, shi, t)
    w30, w31 = w3_range(r3lo, r3hi, t)
    # 5: ell - (w2 + w3)
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 1.0, 0.0, 0.0, 1.0)
    b0, b1 = iv_sub(d0, d1, a0, a1)
    if not _nz(b0, b1):
        return False
    # 6: ell - (w3 - w2) = ell - s/kappa
    a0, a1 = iv_mul(slo, shi, INVK_LO, INVK_HI)
    b0, b1 = iv_sub(d0, d1, a0, a1)
    if not _nz(b0, b1):
        return False
    # 7: w2 - s; 8: w2 - (r2 + r3) = w2 - 2 r3 + s; 9: w3 - 2 r3; 10: w2 - 2 r2 = w2 - 2 r3 + 2 s;
    # 11: s - w3; 12: w3 - r2 - r3 = w3 - 2 r3 + s; 13: w2
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 1.0, 0.0, -1.0, 0.0)
    if not _nz(a0, a1):
        return False
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 1.0, -2.0, 1.0, 0.0)
    if not _nz(a0, a1):
        return False
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 0.0, -2.0, 0.0, 1.0)
    if not _nz(a0, a1):
        return False
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 1.0, -2.0, 2.0, 0.0)
    if not _nz(a0, a1):
        return False
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 0.0, 0.0, 1.0, -1.0)
    if not _nz(a0, a1):
        return False
    a0, a1 = _lin_range(r3lo, r3hi, slo, shi, t, 0.0, -2.0, 1.0, 1.0)
    if not _nz(a0, a1):
        return False
    if not _nz(w20, w21):
        return False
    # triple points: X = r3 (cX, +-sX) on dO n dB3, cX = 1 - (w3/r3)^2/2;
    # Y = r2 (cY, +-sY) on dD1 n dB3, cY = (r2^2 + r3^2 - w3^2)/(2 r2 r3)
    r20, r21 = iv_sub(r3lo, r3hi, slo, shi)
    c0, c1 = iv_cos(phlo, phhi)
    s0, s1 = iv_sin(phlo, phhi)
    w2s0, w2s1 = iv_sqr(w20, w21)
    # w3/r3 = (1 - kappa)/kappa - (c + t)/(kappa r3): one occurrence of r3
    q0, q1 = iv_mul(r3lo, r3hi, KAPPA, KAPPA)
    ct0, ct1 = iv_add(C, C, t, t)
    q0, q1 = iv_div(ct0, ct1, q0, q1)
    p0, p1 = iv_mul(ONE_MK, ONE_MK, INVK_LO, INVK_HI)
    q0, q1 = iv_sub(p0, p1, q0, q1)
    q0, q1 = iv_sqr(q0, q1)
    cx0, cx1 = iv_sub(1.0, 1.0, 0.5 * q0, 0.5 * q1)
    if not (cx1 < 1.0 and cx0 > -1.0):
        if not (cx0 > 1.0 or cx1 < -1.0):
            return False                  # 18: cX^2 - 1 may vanish
    else:
        y0, y1 = iv_sqr(cx0, cx1)
        y0, y1 = iv_sub(1.0, 1.0, y0, y1)
        sx0, sx1 = iv_sqrt(y0, y1)
        # |p2 - X|^2 - w2^2 = r2^2 + r3^2 - 2 r2 r3 (cos(phi) cX +- sin(phi) sX) - w2^2
        a0, a1 = iv_sqr(r20, r21)
        b0, b1 = iv_sqr(r3lo, r3hi)
        a0, a1 = iv_add(a0, a1, b0, b1)
        a0, a1 = iv_sub(a0, a1, w2s0, w2s1)
        m0, m1 = iv_mul(r20, r21, r3lo, r3hi)
        m0, m1 = iv_mul(2.0 * m0, 2.0 * m1, 1.0, 1.0)
        e0, e1 = iv_mul(c0, c1, cx0, cx1)
        g0, g1 = iv_mul(s0, s1, sx0, sx1)
        for sg in range(2):
            if sg == 0:
                h0, h1 = iv_add(e0, e1, g0, g1)
            else:
                h0, h1 = iv_sub(e0, e1, g0, g1)
            h0, h1 = iv_mul(m0, m1, h0, h1)
            v0, v1 = iv_sub(a0, a1, h0, h1)
            if not _nz(v0, v1):
                return False
    # Y
    a0, a1 = iv_sqr(r20, r21)
    b0, b1 = iv_sqr(r3lo, r3hi)
    a0, a1 = iv_add(a0, a1, b0, b1)
    b0, b1 = iv_sqr(w30, w31)
    a0, a1 = iv_sub(a0, a1, b0, b1)
    m0, m1 = iv_mul(r20, r21, r3lo, r3hi)
    cy0, cy1 = iv_div(a0, a1, 2.0 * m0, 2.0 * m1)
    if not (cy1 < 1.0 and cy0 > -1.0):
        if not (cy0 > 1.0 or cy1 < -1.0):
            return False                  # 19: cY^2 - 1 may vanish
    else:
        y0, y1 = iv_sqr(cy0, cy1)
        y0, y1 = iv_sub(1.0, 1.0, y0, y1)
        sy0, sy1 = iv_sqrt(y0, y1)
        # |p2 - Y|^2 - w2^2 = 2 r2^2 (1 - cos(phi) cY -+ sin(phi) sY) - w2^2
        r2s0, r2s1 = iv_sqr(r20, r21)
        e0, e1 = iv_mul(c0, c1, cy0, cy1)
        g0, g1 = iv_mul(s0, s1, sy0, sy1)
        for sg in range(2):
            if sg == 0:
                h0, h1 = iv_add(e0, e1, g0, g1)
            else:
                h0, h1 = iv_sub(e0, e1, g0, g1)
            h0, h1 = iv_sub(1.0, 1.0, h0, h1)
            h0, h1 = iv_mul(2.0 * r2s0, 2.0 * r2s1, h0, h1)
            v0, v1 = iv_sub(h0, h1, w2s0, w2s1)
            if not _nz(v0, v1):
                return False
    return True


@njit(cache=True)
def sing_free_split(r3lo, r3hi, slo, shi, phlo, phhi, t, nsplit):
    """sing_free on the cell, and if that fails on each of its nsplit^3 sub-boxes: a continuous function that is
    certified nonzero on every closed sub-box of a connected cover is nonzero on the whole cell"""
    if sing_free(r3lo, r3hi, slo, shi, phlo, phhi, t):
        return True
    if nsplit <= 1:
        return False
    e = np.empty((3, nsplit + 1))
    lo3 = (r3lo, slo, phlo)
    hi3 = (r3hi, shi, phhi)
    for i in range(3):
        e[i, 0] = lo3[i]
        e[i, nsplit] = hi3[i]
        for m in range(1, nsplit):
            v = lo3[i] + (hi3[i] - lo3[i]) * m / nsplit
            if v < lo3[i]:
                v = lo3[i]
            if v > hi3[i]:
                v = hi3[i]
            e[i, m] = v
    for a in range(nsplit):
        for b in range(nsplit):
            for c in range(nsplit):
                if not sing_free(e[0, a], e[0, a + 1], e[1, b], e[1, b + 1], e[2, c], e[2, c + 1], t):
                    return False
    return True


# =========================================================================================== Lemma 12
@njit(cache=True)
def l12_bounds(fc0, fc1, F, w, peano):
    """(lower, upper) of int_region F for a region with widths w (3, 2) (intervals), centre value in [fc0, fc1] and
    box jet F of the whole cell (gradient rows; pure second rows if peano).  A centre value or a gradient row that is
    NaN or infinite gives (-inf, inf); a pure second-derivative end that is NaN or infinite switches the Peano bound
    off on that side (defect D1 of README_V1.md)."""
    if not (fc0 > -np.inf and fc1 < np.inf):        # also catches nan
        return -np.inf, np.inf
    rad = 0.0
    for i in range(3):
        if not (F[1 + i, 0] > -np.inf and F[1 + i, 1] < np.inf):
            return -np.inf, np.inf
        d = up(F[1 + i, 1] - F[1 + i, 0])
        if d > 0.0:
            rad = up(rad + up(up(d * w[i, 1]) * 0.125))
    if not (rad < np.inf):
        return -np.inf, np.inf
    lo = dn(fc0 - rad)
    hi = up(fc1 + rad)
    if peano:
        plo = fc0
        phi = fc1
        oklo = True
        okhi = True
        for i in range(3):
            if not (F[4 + i, 0] > -np.inf):
                oklo = False
            if not (F[4 + i, 1] < np.inf):
                okhi = False
        for i in range(3):
            h0 = dn(dn(w[i, 0] * w[i, 0]) / 24.0)
            h1 = up(up(w[i, 1] * w[i, 1]) / 24.0)
            if oklo:
                a0, _ = iv_mul(h0, h1, F[4 + i, 0], F[4 + i, 0])
                plo = dn(plo + a0)
            if okhi:
                _, b1 = iv_mul(h0, h1, F[4 + i, 1], F[4 + i, 1])
                phi = up(phi + b1)
        if oklo and plo > lo:
            lo = plo
        if okhi and phi < hi:
            hi = phi
    v0 = w[0, 0]
    v1 = w[0, 1]
    v0, v1 = iv_mul(v0, v1, w[1, 0], w[1, 1])
    v0, v1 = iv_mul(v0, v1, w[2, 0], w[2, 1])
    L, _ = iv_mul(v0, v1, lo, lo)
    _, U = iv_mul(v0, v1, hi, hi)
    return L, U


@njit(cache=True)
def region_geometry(r3lo, r3hi, slo, shi, phlo, phhi, RB, W):
    """RB (5, 6): boxes of the cell and its 4 sub-cells; W (5, 3, 2): their width intervals"""
    r3m = 0.5 * (r3lo + r3hi)
    sm = 0.5 * (slo + shi)
    RB[0, 0] = r3lo
    RB[0, 1] = r3hi
    RB[0, 2] = slo
    RB[0, 3] = shi
    for js in range(2):
        for ir in range(2):
            k = 1 + ir + 2 * js
            RB[k, 0] = r3lo if ir == 0 else r3m
            RB[k, 1] = r3m if ir == 0 else r3hi
            RB[k, 2] = slo if js == 0 else sm
            RB[k, 3] = sm if js == 0 else shi
    for k in range(5):
        RB[k, 4] = phlo
        RB[k, 5] = phhi
        for i in range(3):
            W[k, i, 0], W[k, i, 1] = iv_sub(RB[k, 2 * i + 1], RB[k, 2 * i + 1], RB[k, 2 * i], RB[k, 2 * i])
            if W[k, i, 0] < 0.0:
                W[k, i, 0] = 0.0


@njit(cache=True)
def _rho_only(RB, W, out, r3lo, r3hi, slo, shi, phlo, phhi, t, nreg):
    """D+ for the first nreg regions (rho is analytic: gradient and Peano bounds)"""
    X = np.empty((NQ, 7, 2))
    base_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, X)
    Xc = np.empty((NQ, 7, 2))
    for k in range(nreg):
        a0, a1 = _centre(RB[k, 0], RB[k, 1])
        b0, b1 = _centre(RB[k, 2], RB[k, 3])
        c0, c1 = _centre(RB[k, 4], RB[k, 5])
        base_jets(a0, a1, b0, b1, c0, c1, t, Xc)
        _, U = l12_bounds(Xc[Q_RHO, 0, 0], Xc[Q_RHO, 0, 1], X[Q_RHO], W[k], True)
        out[k, OUT_D] = U


@njit(cache=True)
def _set_value0(out, nreg):
    """value 0 for the cell: lower bounds 0, V+ = D+ (valid because 0 <= Ebar v_ab <= 1)"""
    for k in range(nreg):
        for c in range(NOUT):
            if c != OUT_D:
                out[k, c] = 0.0
        out[k, OUT_V10] = out[k, OUT_D]
        out[k, OUT_V01] = out[k, OUT_D]
        out[k, OUT_V11] = out[k, OUT_D]


@njit(cache=True)
def _bounds_box(r3lo, r3hi, slo, shi, phlo, phhi, t, nreg, out, info):
    """Lemma-12 bounds over the box (row 0 of out) and, for nreg = 5, over its 2 x 2 sub-cells in (r3, s) (rows 1-4),
    from one set of derivative enclosures of the box; no refinement."""
    for k in range(NINFO):
        info[k] = 0
    RB = np.empty((5, 6))
    W = np.empty((5, 3, 2))
    region_geometry(r3lo, r3hi, slo, shi, phlo, phhi, RB, W)
    _rho_only(RB, W, out, r3lo, r3hi, slo, shi, phlo, phhi, t, nreg)
    w20, w21 = w2_range(r3lo, r3hi, slo, shi, t)
    w30, w31 = w3_range(r3lo, r3hi, t)
    r20, r21 = iv_sub(r3lo, r3hi, slo, shi)
    if r20 <= 0.0:
        # the density is 0 for r2 <= 0, where the polynomial formula of rho is not; D+ = volume x max of rho over the
        # part r2 > 0 of each region
        for k in range(nreg):
            q0, q1 = iv_sub(RB[k, 1], RB[k, 1], RB[k, 2], RB[k, 2])     # largest r2 in region k
            if q1 <= 0.0:
                out[k, OUT_D] = 0.0
                continue
            _, m1 = iv_pow_int(q1, q1, 3)
            _, m1 = iv_mul(m1, m1, RB[k, 1], RB[k, 1])
            x0, _ = iv_sqr(RB[k, 0], RB[k, 0])
            _, e1 = iv_exp_neg(dn(PI_LO * x0), dn(PI_LO * x0))
            _, m1 = iv_mul(m1, m1, e1, e1)
            _, m1 = iv_mul(m1, m1, FOURPI2_HI, FOURPI2_HI)
            v0, v1 = iv_mul(W[k, 0, 0], W[k, 0, 1], W[k, 1, 0], W[k, 1, 1])
            v0, v1 = iv_mul(v0, v1, W[k, 2, 0], W[k, 2, 1])
            _, out[k, OUT_D] = iv_mul(v0, v1, m1, m1)
    if w21 <= 0.0 or w31 <= 0.0:
        # B2 or B3 empty or a point at every configuration: E2 E3 impossible, every main integrand is 0; V+ = D+
        # is returned so that no convention for the coefficients is needed there
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_ZERO
        return
    if w20 <= 0.0 or w30 <= 0.0 or r20 <= 0.0 or (slo <= 0.0 and phlo <= 0.0):
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_TRIVIAL
        return
    K2 = np.zeros(9, np.int64)
    K3 = np.zeros(9, np.int64)
    ns = count_states(r3lo, r3hi, slo, shi, phlo, phhi, t, K2, K3)
    info[INFO_NSTATES] = ns
    if ns >= 3 or ns == 0:
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_DROP3
        return
    # count combinations: plain: (K2[0], K3[0]); two states: 0 = componentwise minimum, 1 and 2 = the states
    nk = 1
    KK2 = np.zeros(3, np.int64)
    KK3 = np.zeros(3, np.int64)
    if ns == 1:
        KK2[0] = K2[0]
        KK3[0] = K3[0]
    else:
        KK2[0] = K2[0] if K2[0] < K2[1] else K2[1]
        KK3[0] = K3[0] if K3[0] < K3[1] else K3[1]
        KK2[1] = K2[0]
        KK3[1] = K3[0]
        KK2[2] = K2[1]
        KK3[2] = K3[1]
        nk = 3
    info[INFO_K2] = KK2[0]
    info[INFO_K3] = KK3[0]
    sfree = sing_free_split(r3lo, r3hi, slo, shi, phlo, phhi, t, 2) if ns == 1 else False
    info[INFO_SINGFREE] = 1 if sfree else 0
    order = 2 if sfree else 1
    # centre values of the cell (also used for the mean-value form)
    Xc = np.empty((NQ, 2))
    JPc = np.empty((nk, NJP, 2))
    Hc = np.empty((nk, NH, 2))
    Fc = np.empty((5, nk, NH, 2))
    centre_integrands(RB[0, 0], RB[0, 1], RB[0, 2], RB[0, 3], RB[0, 4], RB[0, 5], t, nk, KK2, KK3, Fc[0], Xc, JPc,
                      Hc)
    FJ = np.empty((nk, NH, 7, 2))
    flags = np.zeros(3, np.int64)
    _box_jets(r3lo, r3hi, slo, shi, phlo, phhi, t, nk, KK2, KK3, order, Xc, JPc, Hc, FJ, flags)
    info[INFO_HESSOK] = flags[0]
    info[INFO_TRICODE_B] = flags[1]
    info[INFO_TRICODE_Q] = flags[2]
    peano = order == 2 and flags[0] == 1
    info[INFO_PEANO] = 1 if peano else 0
    Xs = np.empty((NQ, 2))
    JPs = np.empty((nk, NJP, 2))
    Hs = np.empty((nk, NH, 2))
    for k in range(1, nreg):
        centre_integrands(RB[k, 0], RB[k, 1], RB[k, 2], RB[k, 3], RB[k, 4], RB[k, 5], t, nk, KK2, KK3, Fc[k], Xs,
                          JPs, Hs)
    LB = np.empty((5, nk, NH))
    UB = np.empty((5, nk, NH))
    for k in range(nreg):
        for j in range(nk):
            for q in range(1, NH):
                LB[k, j, q], UB[k, j, q] = l12_bounds(Fc[k, j, q, 0], Fc[k, j, q, 1], FJ[j, q], W[k], peano)
    for k in range(nreg):
        D = out[k, OUT_D]
        if ns == 1:
            out[k, OUT_M] = LB[k, 0, 1]
            out[k, OUT_W00] = LB[k, 0, 2]
            out[k, OUT_W10] = LB[k, 0, 3]
            out[k, OUT_W01] = LB[k, 0, 4]
            out[k, OUT_W11] = LB[k, 0, 5]
            out[k, OUT_V10] = UB[k, 0, 6]
            out[k, OUT_V01] = UB[k, 0, 7]
            out[k, OUT_V11] = UB[k, 0, 8]
        else:
            out[k, OUT_M] = LB[k, 0, 1]
            out[k, OUT_W00] = LB[k, 0, 2]
            out[k, OUT_W10] = 0.0
            out[k, OUT_W01] = 0.0
            out[k, OUT_W11] = 0.0
            for iv in range(3):
                out[k, OUT_V10 + iv] = up(UB[k, 1, 6 + iv] + UB[k, 2, 6 + iv])
        out[k, OUT_IALL] = out[k, OUT_W00]
        out[k, OUT_IB2] = out[k, OUT_W10]
        out[k, OUT_IB3] = out[k, OUT_W01]
        out[k, OUT_IB23] = out[k, OUT_W11]
        for c in (OUT_M, OUT_W00, OUT_W10, OUT_W01, OUT_W11, OUT_IALL, OUT_IB2, OUT_IB3, OUT_IB23):
            v = out[k, c]
            if not (v > 0.0):             # also catches nan
                out[k, c] = 0.0
        for c in (OUT_V10, OUT_V01, OUT_V11):
            v = out[k, c]
            if not (v < D):               # nan or above D+
                out[k, c] = D
    if ns == 1:
        info[INFO_TYPE] = T_PEANO if peano else T_PLAIN
    else:
        info[INFO_TYPE] = T_COUNT2


@njit(cache=True)
def _accumulate(acc, row):
    for c in range(NOUT):
        if OUT_IS_UPPER[c] == 1:
            acc[c] = up(acc[c] + row[c])
        else:
            acc[c] = dn(acc[c] + row[c])


@njit(cache=True)
def _mid(lo, hi):
    m = 0.5 * (lo + hi)
    if m < lo:
        m = lo
    if m > hi:
        m = hi
    return m


@njit(cache=True)
def refine_region(r3lo, r3hi, slo, shi, phlo, phhi, t, maxdepth, acc, cnt):
    """acc (NOUT) += bounds over the box [r3lo, r3hi] x [slo, shi] x [phlo, phhi]: the box is bounded as one region;
    a box with two or more count states is split into its 8 halves (up to maxdepth times) and the halves are bounded
    instead (the halves tile the box, so the sums are valid bounds).  cnt[0] += number of boxes evaluated."""
    stack = np.empty((8 * (maxdepth + 1) + 8, 7))
    top = 0
    stack[0, 0] = r3lo
    stack[0, 1] = r3hi
    stack[0, 2] = slo
    stack[0, 3] = shi
    stack[0, 4] = phlo
    stack[0, 5] = phhi
    stack[0, 6] = 0.0
    top = 1
    tmp = np.empty((5, NOUT))
    inf2 = np.empty(NINFO, np.int64)
    while top > 0:
        top -= 1
        a0 = stack[top, 0]
        a1 = stack[top, 1]
        b0 = stack[top, 2]
        b1 = stack[top, 3]
        c0 = stack[top, 4]
        c1 = stack[top, 5]
        dep = stack[top, 6]
        _bounds_box(a0, a1, b0, b1, c0, c1, t, 1, tmp, inf2)
        cnt[0] += 1
        tp = inf2[INFO_TYPE]
        if (tp == T_COUNT2 or tp == T_DROP3) and dep < maxdepth:
            am = _mid(a0, a1)
            bm = _mid(b0, b1)
            cm = _mid(c0, c1)
            for i in range(2):
                for j in range(2):
                    for k in range(2):
                        stack[top, 0] = a0 if i == 0 else am
                        stack[top, 1] = am if i == 0 else a1
                        stack[top, 2] = b0 if j == 0 else bm
                        stack[top, 3] = bm if j == 0 else b1
                        stack[top, 4] = c0 if k == 0 else cm
                        stack[top, 5] = cm if k == 0 else c1
                        stack[top, 6] = dep + 1.0
                        top += 1
        else:
            _accumulate(acc, tmp[0])


@njit(cache=True)
def cell_bounds_ref(r3lo, r3hi, slo, shi, phlo, phhi, t, depth_count, refine_sing, out, info):
    """cell_bounds with refinement.  Cells with two or more count states (if depth_count >= 0): each of the 4
    sub-cells is bounded by refine_region with maxdepth = depth_count (pieces with one count state get their own
    derivative enclosures and possibly Peano, pieces with two states the rule of DESIGN Section 3.3, pieces with three
    or more states the value 0).  Single-state cells without Peano (if refine_sing = 1): each sub-cell is bounded as a
    box of its own.  The cell row is the sum of the sub-cell rows, and each final bound is the better of the refined
    and the unrefined value (both valid).  info[INFO_TYPE] keeps the type of the unrefined cell; info[INFO_NREF] =
    number of boxes evaluated in the refinement (0 if none)."""
    _bounds_box(r3lo, r3hi, slo, shi, phlo, phhi, t, 5, out, info)
    tp = info[INFO_TYPE]
    dep = -1
    if (tp == T_COUNT2 or tp == T_DROP3) and depth_count >= 0:
        dep = depth_count
    elif tp == T_PLAIN and refine_sing == 1:
        dep = 0
    if dep < 0:
        return
    RB = np.empty((5, 6))
    W = np.empty((5, 3, 2))
    region_geometry(r3lo, r3hi, slo, shi, phlo, phhi, RB, W)
    acc = np.zeros((5, NOUT))
    cnt = np.zeros(1, np.int64)
    for k in range(1, 5):
        refine_region(RB[k, 0], RB[k, 1], RB[k, 2], RB[k, 3], RB[k, 4], RB[k, 5], t, dep, acc[k], cnt)
    for k in range(1, 5):
        _accumulate(acc[0], acc[k])
    for k in range(5):
        for c in range(NOUT):
            if OUT_IS_UPPER[c] == 1:
                if acc[k, c] < out[k, c]:
                    out[k, c] = acc[k, c]
            else:
                if acc[k, c] > out[k, c]:
                    out[k, c] = acc[k, c]
        for c in (OUT_M, OUT_W00, OUT_W10, OUT_W01, OUT_W11, OUT_IALL, OUT_IB2, OUT_IB3, OUT_IB23):
            if not (out[k, c] > 0.0):
                out[k, c] = 0.0
        D = out[k, OUT_D]
        for c in (OUT_V10, OUT_V01, OUT_V11):
            if not (out[k, c] < D):
                out[k, c] = D
    info[INFO_NREF] = cnt[0]


DEPTH_COUNT_DEFAULT = 1
REFINE_SING_DEFAULT = 1


@njit(cache=True)
def cell_bounds(r3lo, r3hi, slo, shi, phlo, phhi, t, out, info):
    """Verified Lemma-12 bounds of the main-term integrals over the cell [r3lo, r3hi] x [slo, shi] x [phlo, phhi]
    (0 <= slo, 0 <= phlo < phhi <= pi) and over its 2 x 2 sub-cells in (r3, s); out (5, NOUT) and info (NINFO) as in
    the module docstring.  Cells with two or more count states are refined by bisection of the multi-state pieces of
    each sub-cell, at most once, and single-state cells without the Peano bound are bounded sub-cell by sub-cell
    (cell_bounds_ref with depth_count = DEPTH_COUNT_DEFAULT = 1, refine_sing = REFINE_SING_DEFAULT = 1)."""
    cell_bounds_ref(r3lo, r3hi, slo, shi, phlo, phhi, t, DEPTH_COUNT_DEFAULT, REFINE_SING_DEFAULT, out, info)
