"""Verified bounds on the aligned main cells of Option 1 (gap2/design/DESIGN.md Section 3.3, Lemma 12), task B1.

Cells.  At a level t the membership surfaces in (r3, s, phi), s = r3 - r2, are
  r3 = r3* = (-c - t)/(2 kappa - 1)                  (o in B3 for r3 < r3*; only for t < -c = 0.08),
  s  = s*(r3) = ((1 - 2 kappa) r3 - c - t)/(1 - kappa)   (o in B2 for s < s*(r3); s* >= 0 exactly when r3 <= r3*),
  phi = phi2*(r3, s), phi3*(r3, s), phik* = acos(cc_k), cc_k = (r2^2 + r3^2 - w_k^2)/(2 r2 r3)
                                                      (p3 in B2 for phi < phi2*, p2 in B3 for phi < phi3*).
kappa = 0.54 and c = -0.08 are the binary64 values; every surface is an exact real function of them and of t.
A cell is the image x(u) of the unit cube u in [0, 1]^3 under
  r3  = (1 - u1) r3a + u1 r3b,
  s   = s_lo(r3) + u2 (s_hi(r3) - s_lo(r3)),        s_face(r3) = (N/D) s*(r3) + d  (N, D integers, d a double),
  phi = plo(r3, s) + f(u3) (phh(r3, s) - plo(r3, s)), f(u3) = flo + u3 (fhi - flo), flo, fhi rationals,
where plo, phh are constants (0, pi, or k pi/n) or the curves phi2*, phi3*.  The map is triangular, so its Jacobian is
Jac = (r3b - r3a) (s_hi(r3) - s_lo(r3)) (phh - plo) (fhi - flo) >= 0.  Every parameter is an exact real enclosed by
an interval (r3* and the rationals are not doubles), so every enclosure below holds for the exact cell; neighbouring
cells share the same exact face functions, so the cells of one level are disjoint and tile the enumerated part of the
domain (Lemma 2 needs disjointness only).

Grid (column_edges, column_cells): r3 edges i/ndiv (doubles) with r3* inserted (a double edge whose interval meets
the interval of r3* is dropped), r3 <= rmax; in columns left of r3* the s cells are trapezoids
[k/n s*, (k+1)/n s*] below s* and [s* + j h, s* + (j+1) h] above it, elsewhere [j h, (j+1) h], h = 1/ndiv, up to the
support edge smx(r3) = ((1 - kappa) r3 - c - t)/(1 + kappa) (beyond it w2 < s and G = 0; such cells are skipped).
In each (r3, s) cell the states of the two curves are certified at the four corners: w_k - s and r2 + r3 - w_k are
linear in (r3, s), so their signs at the corners hold on the whole cell, and
  1 - cc_k = (w_k - s)(w_k + s)/(2 r2 r3),  1 + cc_k = (r2 + r3 - w_k)(r2 + r3 + w_k)/(2 r2 r3);
state 1 (curve present, |cc_k| < 1 on the closed cell) if both are > 0 at all corners, state 0 (p never in B_k up to a
null set) if w_k - s <= 0, state 2 (always in) if r2 + r3 - w_k <= 0.  If both curves have a state, phi is cut at the
present curves and each piece is divided into ceil(arc length / hphi) parts in f (aligned cells, one count state).
Otherwise the cell keeps a uniform phi grid of ceil(pi r2 / hphi) (at least 4) parts (fallback cells) and the count
rule of DESIGN Section 3.3 (with verify_math issue 1): one state as above, two states: M- and W_00- = I_all- from the
componentwise smaller counts, the other W_ab- and I_X- = 0, V_ab+ = the sum over the two states; three or more
states: the value 0.

Cell parameters P (float64, NP entries, layout P_* below).  The count statuses of a cell (o in B2, o in B3, p3 in B2,
p2 in B3) and the domain s >= 0 are written by the enumeration and certified by check_structure from the symbolic faces
before any bound is computed; a cell that fails the check gets the value 0 (info INFO_BADP = 1).

Empty intervals (task H1, audit v3 finding F5).  Every place where two enclosures of one quantity are intersected, or
an enclosure is clamped to a known range (curve faces, phi, the face difference, the Jacobian, the corner values,
the mean-value forms of the base jets, the local ranges of d23_compose, the geometry of vp_main.geom_from_base, the
J parts, the integrand jets and the centre values, the fallback p statuses, the singular-surface certificates, the
sub-cell hulls) is followed by a test lo <= hi.  An empty interval can only come from an invalid enclosure upstream;
the cell then gets the value 0 with INFO_BADP = 1 (subcell_hulls returns False, which the driver counts the same
way), so no empty interval reaches an interval operation that could divide by 0.  NaN ends are left to the rules of
defect D1 (vp_main.l12_bounds, j_tighten).  Internally _ubox_bounds marks an empty interval with INFO_BADP = 2 so that
cell_bounds_c_ref can tell it from a curve face that is only not certified on a refinement box (that box alone gets 0).

Jets.  base_jets_u gives the jets (value, first and pure second derivatives in u1, u2, u3, each an interval over the
u-box) of r3, s, phi, r2, w2, w3, cos phi, sin phi, p2, d23 and rho * Jac in the slots of vp_main's geometry array, so
vp_main.geom_from_base, the J parts and the integrand jets apply unchanged: every rule there is a chain rule or a
mean-value form, valid in any coordinates.  The curve faces use the one-variable chain rule of acos with
sqrt(1 - cc^2) taken from the factored form above; d23 uses the x-gradient and the full x-Hessian of
|p2 - p3| over the (r3, s, phi) hull of the box and the chain rule through x(u).  Lemma 12 is applied on the unit cube
(and on its 2 x 2 sub-boxes in (u1, u2), the sub-cells of Proposition 9) to F~ = rho h Jac; int_cell rho h dx =
int_cube F~ du.  Peano is used only for cells with one count state whose 15 non-jump singular functions (e4
cells.sing_funcs rows 4 to 18) are certified nonzero on the closed cell and whose area Hessians are certified; the
jump functions (rows 0 to 3) vanish only on cell faces of aligned cells, where the fixed-count integrand is smooth.

Corner.  A box whose (s, phi) hull meets s = 0 and phi = 0 (where B2 and B3 can coincide) gets the value 0, and its
sub-cells are split 2 x 2 x 2 up to CORNER_DEPTH_DEFAULT = 2 times, so only the pieces at the corner get 0 (README_A4
Section 7 item 5, as variant V1 of vp_slice_variants.py).

Refinement (cell_bounds_c_ref): as vp_main.cell_bounds_ref, in u.  depth_count >= 0: boxes with two or more count
states are bisected (8 halves) up to depth_count times; refine_sing = 1: a single-state cell without the Peano bound
is bounded sub-cell by sub-cell, refine_sing = k > 1: in addition its single-state pieces without Peano are bisected
up to k - 1 times; corner_depth: corner boxes are bisected up to corner_depth times.  Every final bound is the better
of the refined and the unrefined value (both valid, the pieces tile the region).

API (all numba njit, cache=True):
  column_edges(t, ndiv, rmax, E, FS) -> n_edges
  column_cells(t, E, FS, i, ndiv, hphi, PS) -> n_cells (PS (cap, NP) rows; -1 if cap is too small)
  plain_column_cells(t, i, ndiv, PS) -> n_cells   (plain boxes of vp_main: the flag P_KIND = KIND_PLAIN)
  cell_bounds_c(P, out, info)                     default refinement (out (5, NOUT), info (NINFO_C))
  cell_bounds_c_ref(P, depth_count, refine_sing, corner_depth, out, info)
  subcell_hulls(P, HB)                            HB (5, 6): r3lo, r3hi, slo, shi, phlo, phhi of cell and sub-cells
  check_structure(P, CK) -> bool, curve_states(P, CK) -> (st2, st3), cell_consts(P, CK)
Rows of out and HB: 0 the cell, 1 + ir + 2 js the sub-cell u1 in [ir/2, (ir+1)/2], u2 in [js/2, (js+1)/2], u3 in [0, 1].
Columns of out: as vp_main (OUT_M ... OUT_D).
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

import vp_main as VM  # noqa: E402
from vp_interval import (iv_add, iv_sub, iv_mul, iv_div, iv_sqr, iv_sqrt, iv_exp_neg, iv_sin, iv_cos,  # noqa: E402
                         iv_acos, iv_pow_int, up, dn, PI_LO, PI_HI)
from vp_main import (j_zero, j_add, j_sub, j_scale, j_mul, j_recip, j_compose, j_tighten, _cap,  # noqa: E402
                     _centre, _halfw, geom_from_base, point_eval_X, _box_jets_X, l12_bounds, sing_jets,
                     _accumulate, _set_value0, _status, _nz, w2_pt, w3_pt, d23sq_range, sig_range,
                     fill_tabs, jpart_jets, h_jets, NROW, KC,
                     NQ, NH, NJP, NOUT, NSING, OUT_IS_UPPER,
                     Q_R3, Q_S, Q_PH, Q_R2, Q_W2, Q_W3, Q_CO, Q_SI, Q_P2X, Q_P2Y, Q_D23, Q_RHO,
                     OUT_M, OUT_W00, OUT_W10, OUT_W01, OUT_W11, OUT_V10, OUT_V01, OUT_V11, OUT_IALL, OUT_IB2,
                     OUT_IB3, OUT_IB23, OUT_D,
                     T_ZERO, T_TRIVIAL, T_PLAIN, T_PEANO, T_COUNT2, T_DROP3,
                     INFO_TYPE, INFO_NSTATES, INFO_K2, INFO_K3, INFO_PEANO, INFO_SINGFREE, INFO_HESSOK,
                     INFO_TRICODE_B, INFO_TRICODE_Q, INFO_NREF,
                     KAPPA, C, ONE_MK, INVK_LO, INVK_HI, IK1_LO, IK1_HI, FOURPI2_LO, FOURPI2_HI)

# ------------------------------------------------------------------------------------------------ constants
MC = -C                               # 0.08 (exact negation)
TWO_KM1 = 2.0 * KAPPA - 1.0           # exact (doubling, then Sterbenz)
ONE_M2K = 1.0 - 2.0 * KAPPA           # exact
ONE_PK = 1.0 + KAPPA                  # 1.54 rounded; used only in floating-point decisions (enumeration)

# cell parameter vector P
P_R3A = 0          # r3a interval at 0, 1
P_R3B = 2          # r3b interval at 2, 3
P_R3A_STAR = 4     # 1 if r3a is exactly r3*
P_R3B_STAR = 5     # 1 if r3b is exactly r3*
P_SLN = 6          # lower s face: s = (SLN/SLD) s*(r3) + SLC
P_SLD = 7
P_SLC = 8
P_SHN = 9          # upper s face
P_SHD = 10
P_SHC = 11
P_TLO = 12         # lower phi face: type (FT_*), constant value interval at 13, 14
P_VLO = 13
P_THI = 15         # upper phi face
P_VHI = 16
P_FLN = 18         # f lo = FLN/FLD, f hi = FHN/FHD
P_FLD = 19
P_FHN = 20
P_FHD = 21
P_T = 22
P_KIND = 23        # KIND_ALIGNED: cell of the aligned grid (aligned or fallback); KIND_PLAIN: plain box of vp_main
P_ALIGNED = 24     # 1 aligned piece (faces on the curves), 0 fallback (uniform phi grid)
P_ST2 = 25         # curve states over the (r3, s) cell: 0 absent, 1 present, 2 full, -1 undecided
P_ST3 = 26
P_O2 = 27          # count statuses: 1 member a.e., 0 not, -1 undecided (fallback p statuses only)
P_O3 = 28
P_P32 = 29
P_P23 = 30
P_COL = 31         # bookkeeping: column, s row, phi piece
P_ROW = 32
P_PIECE = 33
NP = 34

FT_CONST = 0
FT_C2 = 2
FT_C3 = 3
KIND_ALIGNED = 0
KIND_PLAIN = 1

# interval constants of a cell (CK rows, each (lo, hi))
K_H1 = 0
K_A0 = 1
K_A1 = 2
K_B0 = 3
K_B1 = 4
K_SW0 = 5
K_SW1 = 6
K_FLO = 7
K_FHI = 8
K_DF = 9
K_R3A = 10
K_R3B = 11
NCK = 12

# centre values carried for the mean-value forms of the face jets
BC_CCL = 0
BC_PL = 1
BC_CCH = 2
BC_PH = 3
BC_PW = 4
BC_PHI = 5
NBC = 6

INFO_ALIGNED = 10
INFO_CORNER = 11
INFO_BADP = 12
INFO_KIND = 13
NINFO_C = 14

DEPTH_COUNT_DEFAULT = 1
REFINE_SING_DEFAULT = 1
CORNER_DEPTH_DEFAULT = 2
EDGE_GAP = 1e-6          # double r3 edges closer than this to r3* are dropped (column_edges)

# status of the base jets (base_jets_u_st, centre_base_st, box_base_st)
ST_OK = 0
ST_UNCERT = 1            # a curve face is not certified on the box
ST_EMPTY = 2             # an interval came out empty (audit v3, F5)
BADP_EMPTY = 2           # internal value of info[INFO_BADP] from _ubox_bounds for an empty interval


# ================================================================================================ exact constants
@njit(cache=True)
def r3star_iv(t):
    """enclosure of r3* = (-c - t)/(2 kappa - 1) (meaningful for t < -c)"""
    a0, a1 = iv_sub(MC, MC, t, t)
    return iv_div(a0, a1, TWO_KM1, TWO_KM1)


@njit(cache=True)
def sstar_iv(t):
    """s*(r3) = A0 + B0 r3: enclosures of A0 = (-c - t)/(1 - kappa) and B0 = (1 - 2 kappa)/(1 - kappa) < 0"""
    a0, a1 = iv_sub(MC, MC, t, t)
    A0, A1 = iv_div(a0, a1, ONE_MK, ONE_MK)
    B0, B1 = iv_div(ONE_M2K, ONE_M2K, ONE_MK, ONE_MK)
    return A0, A1, B0, B1


@njit(cache=True)
def _rat(n, d):
    """enclosure of the rational n/d (n, d small integers stored exactly as doubles, d > 0)"""
    if n == 0.0:
        return 0.0, 0.0
    if n == d:
        return 1.0, 1.0
    return iv_div(n, n, d, d)


@njit(cache=True)
def _face(n, d, cc, A0, A1, B0, B1):
    """s face (n/d) s*(r3) + cc = c0 + c1 r3: enclosures of c0 = (n/d) A0 + cc and c1 = (n/d) B0"""
    g0, g1 = _rat(n, d)
    x0, x1 = iv_mul(g0, g1, A0, A1)
    c00, c01 = iv_add(x0, x1, cc, cc)
    c10, c11 = iv_mul(g0, g1, B0, B1)
    return c00, c01, c10, c11


@njit(cache=True)
def cell_consts(P, CK):
    """CK (NCK, 2): interval constants of the cell map (r3b - r3a, s-face coefficients, s width, fractions)"""
    t = P[P_T]
    A0, A1, B0, B1 = sstar_iv(t)
    CK[K_R3A, 0] = P[P_R3A]
    CK[K_R3A, 1] = P[P_R3A + 1]
    CK[K_R3B, 0] = P[P_R3B]
    CK[K_R3B, 1] = P[P_R3B + 1]
    h0, h1 = iv_sub(P[P_R3B], P[P_R3B + 1], P[P_R3A], P[P_R3A + 1])
    if h0 < 0.0:
        h0 = 0.0                       # r3b > r3a exactly
    CK[K_H1, 0] = h0
    CK[K_H1, 1] = h1
    CK[K_A0, 0], CK[K_A0, 1], CK[K_A1, 0], CK[K_A1, 1] = _face(P[P_SLN], P[P_SLD], P[P_SLC], A0, A1, B0, B1)
    CK[K_B0, 0], CK[K_B0, 1], CK[K_B1, 0], CK[K_B1, 1] = _face(P[P_SHN], P[P_SHD], P[P_SHC], A0, A1, B0, B1)
    # width s_hi - s_lo = (SHN/SHD - SLN/SLD) s*(r3) + (SHC - SLC), the rational difference formed exactly
    dn_ = P[P_SHN] * P[P_SLD] - P[P_SLN] * P[P_SHD]       # small integers: exact
    dd_ = P[P_SHD] * P[P_SLD]
    c0, c1 = iv_sub(P[P_SHC], P[P_SHC], P[P_SLC], P[P_SLC])
    CK[K_SW0, 0], CK[K_SW0, 1], CK[K_SW1, 0], CK[K_SW1, 1] = _face(dn_, dd_, 0.0, A0, A1, B0, B1)
    CK[K_SW0, 0], CK[K_SW0, 1] = iv_add(CK[K_SW0, 0], CK[K_SW0, 1], c0, c1)
    CK[K_FLO, 0], CK[K_FLO, 1] = _rat(P[P_FLN], P[P_FLD])
    CK[K_FHI, 0], CK[K_FHI, 1] = _rat(P[P_FHN], P[P_FHD])
    CK[K_DF, 0], CK[K_DF, 1] = _rat(P[P_FHN] * P[P_FLD] - P[P_FLN] * P[P_FHD], P[P_FHD] * P[P_FLD])


@njit(cache=True)
def _lin(CK, k0, k1, r0, r1):
    """c0 + c1 r3 for r3 in [r0, r1] (CK rows k0, k1)"""
    x0, x1 = iv_mul(CK[k1, 0], CK[k1, 1], r0, r1)
    return iv_add(CK[k0, 0], CK[k0, 1], x0, x1)


@njit(cache=True)
def r3_at(CK, u):
    """enclosure of r3 = (1 - u) r3a + u r3b at the double u in [0, 1]"""
    if u == 0.0:
        return CK[K_R3A, 0], CK[K_R3A, 1]
    if u == 1.0:
        return CK[K_R3B, 0], CK[K_R3B, 1]
    o0, o1 = iv_sub(1.0, 1.0, u, u)
    a0, a1 = iv_mul(o0, o1, CK[K_R3A, 0], CK[K_R3A, 1])
    b0, b1 = iv_mul(u, u, CK[K_R3B, 0], CK[K_R3B, 1])
    return iv_add(a0, a1, b0, b1)


@njit(cache=True)
def s_at(CK, r0, r1, u):
    """enclosure of s = s_lo(r3) + u (s_hi(r3) - s_lo(r3)) for r3 in [r0, r1] at the double u in [0, 1]"""
    if u == 0.0:
        return _lin(CK, K_A0, K_A1, r0, r1)
    if u == 1.0:
        return _lin(CK, K_B0, K_B1, r0, r1)
    a0, a1 = _lin(CK, K_A0, K_A1, r0, r1)
    w0, w1 = _lin(CK, K_SW0, K_SW1, r0, r1)
    if w0 < 0.0:
        w0 = 0.0                       # s_hi >= s_lo
    x0, x1 = iv_mul(u, u, w0, w1)
    return iv_add(a0, a1, x0, x1)


@njit(cache=True)
def f_at(CK, u):
    """enclosure of f(u3) = flo + u (fhi - flo)"""
    if u == 0.0:
        return CK[K_FLO, 0], CK[K_FLO, 1]
    if u == 1.0:
        return CK[K_FHI, 0], CK[K_FHI, 1]
    x0, x1 = iv_mul(u, u, CK[K_DF, 0], CK[K_DF, 1])
    return iv_add(CK[K_FLO, 0], CK[K_FLO, 1], x0, x1)


@njit(cache=True)
def w2_iv(r0, r1, s0, s1, t):
    """w2 over the box [r0, r1] x [s0, s1]: increasing in r3, decreasing in s (exact range from two corners)"""
    l0, _ = w2_pt(r0, s1, t)
    _, h1 = w2_pt(r1, s0, t)
    return l0, h1


@njit(cache=True)
def w3_iv(r0, r1, t):
    l0, _ = w3_pt(r0, t)
    _, h1 = w3_pt(r1, t)
    return l0, h1


@njit(cache=True)
def corners(CK, ub, RC, SC):
    """RC (2, 2): r3 at u1 = ub[0, a]; SC (2, 2, 2): s at (ub[0, a], ub[1, b])"""
    for a in range(2):
        RC[a, 0], RC[a, 1] = r3_at(CK, ub[0, a])
        for b in range(2):
            SC[a, b, 0], SC[a, b, 1] = s_at(CK, RC[a, 0], RC[a, 1], ub[1, b])


@njit(cache=True)
def lin_corner_range(RC, SC, t, cw2, cw3, cr3, cs):
    """range of cw2 w2 + cw3 w3 + cr3 r3 + cs s over the image of the u-box: the function is linear in (r3, s) and
    (r3, s) is bilinear in (u1, u2), so its extremes lie at the four corners (u1, u2) of the box"""
    lo = np.inf
    hi = -np.inf
    for a in range(2):
        r0 = RC[a, 0]
        r1 = RC[a, 1]
        for b in range(2):
            s0 = SC[a, b, 0]
            s1 = SC[a, b, 1]
            v0 = 0.0
            v1 = 0.0
            if cw2 != 0.0:
                x0, x1 = w2_iv(r0, r1, s0, s1, t)
                x0, x1 = iv_mul(cw2, cw2, x0, x1)
                v0, v1 = iv_add(v0, v1, x0, x1)
            if cw3 != 0.0:
                x0, x1 = w3_iv(r0, r1, t)
                x0, x1 = iv_mul(cw3, cw3, x0, x1)
                v0, v1 = iv_add(v0, v1, x0, x1)
            if cr3 != 0.0:
                x0, x1 = iv_mul(cr3, cr3, r0, r1)
                v0, v1 = iv_add(v0, v1, x0, x1)
            if cs != 0.0:
                x0, x1 = iv_mul(cs, cs, s0, s1)
                v0, v1 = iv_add(v0, v1, x0, x1)
            if v0 < lo:
                lo = v0
            if v1 > hi:
                hi = v1
    return lo, hi


# ================================================================================================ structure
@njit(cache=True)
def curve_states(P, CK):
    """certified states of the curves phi2*, phi3* over the (r3, s) cell (0 absent, 1 present, 2 full, -1 undecided),
    from the signs of the linear functions w_k - s and r2 + r3 - w_k at the four corners of the (r3, s) cell"""
    ub = np.empty((3, 2))
    ub[0, 0] = 0.0
    ub[0, 1] = 1.0
    ub[1, 0] = 0.0
    ub[1, 1] = 1.0
    RC = np.empty((2, 2))
    SC = np.empty((2, 2, 2))
    corners(CK, ub, RC, SC)
    t = P[P_T]
    st = np.empty(2, np.int64)
    for k in range(2):
        cw2 = 1.0 if k == 0 else 0.0
        cw3 = 1.0 - cw2
        f1lo, f1hi = lin_corner_range(RC, SC, t, cw2, cw3, 0.0, -1.0)          # w - s
        f2lo, f2hi = lin_corner_range(RC, SC, t, -cw2, -cw3, 2.0, -1.0)       # r2 + r3 - w = 2 r3 - s - w
        if f1lo > 0.0 and f2lo > 0.0:
            st[k] = 1
        elif f1hi <= 0.0:
            st[k] = 0
        elif f2hi <= 0.0:
            st[k] = 2
        else:
            st[k] = -1
    return st[0], st[1]


@njit(cache=True)
def _rank(ft, v0, v1, is_lo):
    """position of a phi face in the order 0 < phi2* <= phi3* < pi: 0, 1, 2, 3; -1 if not a face of an aligned cell"""
    if ft == FT_C2:
        return 1
    if ft == FT_C3:
        return 2
    if ft == FT_CONST:
        if v0 == 0.0 and v1 == 0.0:
            return 0
        if v0 == PI_LO and v1 == PI_HI:
            return 3
    return -1


@njit(cache=True)
def check_structure(P, CK):
    """True if the count statuses written in P hold on the cell (up to a null set), the cell lies in the domain s >= 0
    and the map is a valid cell map (s_lo <= s_hi, plo <= phh, 0 <= flo < fhi <= 1); every claim is certified from the
    symbolic faces"""
    t = P[P_T]
    lo3 = t < MC                      # r3* > 0 exists
    rs0, rs1 = r3star_iv(t)
    o3 = P[P_O3]
    if o3 == 1.0:
        if not lo3:
            return False
        if not (P[P_R3B_STAR] == 1.0 or P[P_R3B + 1] <= rs0):
            return False              # r3 <= r3b <= r3*: o in B3
    elif o3 == 0.0:
        if lo3 and not (P[P_R3A_STAR] == 1.0 or P[P_R3A] >= rs1):
            return False              # r3 >= r3a >= r3*: o not in B3 (or t >= -c: r3* <= 0)
    else:
        return False
    if P[P_R3A_STAR] == 1.0 and not (P[P_R3A] == rs0 and P[P_R3A + 1] == rs1):
        return False
    if P[P_R3B_STAR] == 1.0 and not (P[P_R3B] == rs0 and P[P_R3B + 1] == rs1):
        return False
    if not (P[P_R3A + 1] <= P[P_R3B + 1] and P[P_R3A] <= P[P_R3B]):
        return False
    # s faces: integers, denominators > 0, fractions in [0, 1]
    for kk in (P_SLN, P_SHN):
        n = P[kk]
        d = P[kk + 1]
        if not (d > 0.0 and n >= 0.0 and n <= d and n == math.floor(n) and d == math.floor(d) and d < 1e6):
            return False
    o2 = P[P_O2]
    if o2 == 1.0:
        # s <= (SHN/SHD) s*(r3) <= s*(r3) because s* >= 0 for r3 <= r3* (o3 = 1)
        if not (o3 == 1.0 and P[P_SHC] == 0.0):
            return False
    elif o2 == 0.0:
        # s >= s*(r3) + SLC >= s*(r3) (SLN = SLD), or s >= SLC >= 0 >= s*(r3) for r3 >= r3* (SLN = 0, o3 = 0)
        if not (P[P_SLC] >= 0.0):
            return False
        if not (P[P_SLN] == P[P_SLD] or (P[P_SLN] == 0.0 and o3 == 0.0)):
            return False
    else:
        return False
    # domain s >= 0 (r2 <= r3) on the whole cell (task H1, audit v3 F4): s >= s_lo(r3) = (SLN/SLD) s*(r3) + SLC with
    # SLN/SLD in [0, 1]; the s* term is 0 for SLN = 0 and >= 0 for o3 = 1, because s* decreases in r3, s*(r3*) = 0 and
    # r3 <= r3b <= r3* (certified above).  With the rules above this is the audit's rule: o3 = 1 when SLN = SLD (the
    # lower face s* + SLC of o2 = 0), and SLC >= 0 when o2 = 1.
    if not (P[P_SLC] >= 0.0 and (P[P_SLN] == 0.0 or o3 == 1.0)):
        return False
    # s_lo <= s_hi on the column: same slope and SLC < SHC, or (s* >= 0 there, o3 = 1) larger fraction and SLC <= SHC
    gl = P[P_SLN] * P[P_SHD]
    gh = P[P_SHN] * P[P_SLD]
    if gl == gh:
        if not (P[P_SLC] < P[P_SHC]):
            return False
    elif gl < gh:
        if not (o3 == 1.0 and P[P_SLC] <= P[P_SHC]):
            return False
    else:
        return False
    # fractions
    for kk in (P_FLN, P_FHN):
        n = P[kk]
        d = P[kk + 1]
        if not (d > 0.0 and n >= 0.0 and n <= d and n == math.floor(n) and d == math.floor(d) and d < 1e6):
            return False
    if not (P[P_FLN] * P[P_FHD] < P[P_FHN] * P[P_FLD]):
        return False
    st2, st3 = curve_states(P, CK)
    if not (P[P_ST2] == st2 and P[P_ST3] == st3):
        return False                  # the bounds read the curve states from P (fallback p statuses)
    tlo = P[P_TLO]
    thi = P[P_THI]
    if P[P_ALIGNED] == 1.0:
        if not (st2 >= 0 and st3 >= 0):
            return False
        rl = _rank(tlo, P[P_VLO], P[P_VLO + 1], True)
        rh = _rank(thi, P[P_VHI], P[P_VHI + 1], False)
        if rl < 0 or rh < 0 or not (rl < rh) or rl == 3 or rh == 0:
            return False
        # consecutive faces among the present ones: no present curve strictly between them
        if rl == 0 and rh >= 2 and st2 == 1:
            return False
        if rl <= 1 and rh == 3 and st3 == 1:
            return False
        if (tlo == FT_C2 and st2 != 1) or (thi == FT_C2 and st2 != 1):
            return False
        if (tlo == FT_C3 and st3 != 1) or (thi == FT_C3 and st3 != 1):
            return False
        # p3 in B2 (phi < phi2*), p2 in B3 (phi < phi3*), with phi2* <= phi3*
        if st2 == 0:
            p32 = 0.0
        elif st2 == 2:
            p32 = 1.0
        else:
            p32 = 1.0 if rh == 1 else 0.0          # below phi2* iff the upper face is phi2*; above iff lo >= phi2*
            if rh != 1 and rl < 1:
                return False
        if st3 == 0:
            p23 = 0.0
        elif st3 == 2:
            p23 = 1.0
        else:
            p23 = 1.0 if rh <= 2 else 0.0
            if rh > 2 and rl < 2:
                return False
        if not (P[P_P32] == p32 and P[P_P23] == p23):
            return False
        if p32 == 1.0 and p23 == 0.0:
            return False
    else:
        # fallback: constant faces with 0 <= plo < phh <= pi
        if not (tlo == FT_CONST and thi == FT_CONST):
            return False
        if not (P[P_VLO] >= 0.0 and P[P_VHI + 1] <= PI_HI and P[P_VLO + 1] < P[P_VHI]):
            return False
        for kk, st in ((P_P32, st2), (P_P23, st3)):
            v = P[kk]
            if v == -1.0:
                continue
            if st == 0 and v == 0.0:
                continue
            if st == 2 and v == 1.0:
                continue
            return False
    if o2 == 1.0 and o3 == 0.0:
        return False
    return True


# ================================================================================================ u-jets
@njit(cache=True)
def _jconst(o, lo, hi):
    j_zero(o)
    o[0, 0] = lo
    o[0, 1] = hi


@njit(cache=True)
def _fn1(a, f0, f1, d0, d1, e0, e1, o):
    """o = f(a) along coordinate lines: value [f0, f1] (range of f over the range of a), o_i = f'(a) a_i,
    o_ii = f''(a) a_i^2 + f'(a) a_ii, with f' in [d0, d1] and f'' in [e0, e1] over the range of a"""
    o[0, 0] = f0
    o[0, 1] = f1
    for i in range(3):
        o[1 + i, 0], o[1 + i, 1] = iv_mul(d0, d1, a[1 + i, 0], a[1 + i, 1])
        q0, q1 = iv_sqr(a[1 + i, 0], a[1 + i, 1])
        x0, x1 = iv_mul(e0, e1, q0, q1)
        y0, y1 = iv_mul(d0, d1, a[4 + i, 0], a[4 + i, 1])
        o[4 + i, 0], o[4 + i, 1] = iv_add(x0, x1, y0, y1)


@njit(cache=True)
def _isect(o, lo, hi):
    if lo > o[0, 0]:
        o[0, 0] = lo
    if hi < o[0, 1]:
        o[0, 1] = hi


@njit(cache=True)
def _jet_empty(o, nrow):
    """True if one of the first nrow rows of the jet o is an empty interval (lower end above upper end; F5).  A NaN end
    is not reported (defect D1: l12_bounds and j_tighten treat it as unbounded)."""
    for r in range(nrow):
        if o[r, 0] > o[r, 1]:
            return True
    return False


@njit(cache=True)
def _slots_empty(X, nrow):
    """True if a row r < nrow of a jet X[q] (all NQ slots) is empty"""
    for q in range(NQ):
        if _jet_empty(X[q], nrow):
            return True
    return False


@njit(cache=True)
def _vals_empty(V):
    """True if a row of the (n, 2) array of value intervals V is empty"""
    for q in range(V.shape[0]):
        if V[q, 0] > V[q, 1]:
            return True
    return False


@njit(cache=True)
def curve_jet(X, which, RC, SC, t, use_mvt, Bc, bcc, bph, hw, o):
    """o = phi_k* = acos(cc_k) (k = which = 2 or 3) as a u-jet over the box, from the jets X[Q_R2], X[Q_R3],
    X[Q_S], X[Q_W2 or Q_W3].  sqrt(1 - cc^2) and the value of cc come from the factored forms with linear factors,
    whose ranges are exact at the corners RC, SC.  Bc rows bcc (cc) and bph (phi*): centre values (written when
    use_mvt = 0, used for the mean-value form when use_mvt = 1).  Returns ST_UNCERT if |cc| < 1 is not certified,
    ST_EMPTY if the value of cc or of phi* is empty after its intersections (F5), else ST_OK."""
    qw = Q_W2 if which == 2 else Q_W3
    cw2 = 1.0 if which == 2 else 0.0
    cw3 = 1.0 - cw2
    T1 = np.zeros((7, 2))
    T2 = np.zeros((7, 2))
    N = np.zeros((7, 2))
    j_mul(X[Q_R2], X[Q_R2], T1, 2)
    j_mul(X[Q_R3], X[Q_R3], T2, 2)
    j_add(T1, T2, N)
    j_mul(X[qw], X[qw], T1, 2)
    j_sub(N, T1, T2)                                   # N = r2^2 + r3^2 - w^2
    DN = np.zeros((7, 2))
    j_mul(X[Q_R2], X[Q_R3], T1, 2)
    j_scale(T1, 2.0, 2.0, DN)                          # 2 r2 r3
    R = np.zeros((7, 2))
    j_recip(DN, R, 2)
    CC = np.zeros((7, 2))
    j_mul(T2, R, CC, 2)
    # factored forms
    f10, f11 = lin_corner_range(RC, SC, t, cw2, cw3, 0.0, -1.0)      # w - s
    f20, f21 = lin_corner_range(RC, SC, t, cw2, cw3, 0.0, 1.0)       # w + s
    f30, f31 = lin_corner_range(RC, SC, t, -cw2, -cw3, 2.0, -1.0)    # r2 + r3 - w
    f40, f41 = lin_corner_range(RC, SC, t, cw2, cw3, 2.0, -1.0)      # r2 + r3 + w
    if not (f10 > 0.0 and f30 > 0.0 and f20 > 0.0 and f40 > 0.0):
        return ST_UNCERT
    d0 = DN[0, 0]
    d1 = DN[0, 1]
    if not (d0 > 0.0):
        return ST_UNCERT
    a0, a1 = iv_mul(f10, f11, f20, f21)
    a0, a1 = iv_div(a0, a1, d0, d1)                    # 1 - cc
    c0, c1 = iv_sub(1.0, 1.0, a0, a1)
    b0, b1 = iv_mul(f30, f31, f40, f41)
    b0, b1 = iv_div(b0, b1, d0, d1)                    # 1 + cc
    e0, e1 = iv_sub(b0, b1, 1.0, 1.0)
    _isect(CC, c0, c1)
    _isect(CC, e0, e1)
    if use_mvt == 1:
        j_tighten(CC, Bc[bcc, 0], Bc[bcc, 1], hw)
    else:
        Bc[bcc, 0] = CC[0, 0]
        Bc[bcc, 1] = CC[0, 1]
    if CC[0, 0] > CC[0, 1]:
        return ST_EMPTY
    # sqrt(1 - cc^2) = sqrt((1 - cc)(1 + cc)) with both factors > 0
    p0, p1 = iv_mul(a0, a1, b0, b1)
    sn0, sn1 = iv_sqrt(p0, p1)
    if not (sn0 > 0.0):
        return ST_UNCERT
    # acos: value, f' = -1/sn, f'' = -cc/sn^3
    v0, v1 = iv_acos(CC[0, 0], CC[0, 1])
    g0, g1 = iv_div(-1.0, -1.0, sn0, sn1)
    q0, q1 = iv_pow_int(sn0, sn1, 3)
    h0, h1 = iv_div(CC[0, 0], CC[0, 1], q0, q1)
    _fn1(CC, v0, v1, g0, g1, -h1, -h0, o)
    if use_mvt == 1:
        j_tighten(o, Bc[bph, 0], Bc[bph, 1], hw)
    else:
        Bc[bph, 0] = o[0, 0]
        Bc[bph, 1] = o[0, 1]
    _isect(o, 0.0, PI_HI)
    if o[0, 0] > o[0, 1]:
        return ST_EMPTY
    return ST_OK


@njit(cache=True)
def face_jet(P, X, lohi, RC, SC, use_mvt, Bc, hw, o):
    """jet of the lower (lohi = 0) or upper (lohi = 1) phi face of the cell; status as curve_jet (a constant face with
    an empty value interval in P gives ST_EMPTY)"""
    ft = P[P_TLO] if lohi == 0 else P[P_THI]
    if ft == FT_CONST:
        k = P_VLO if lohi == 0 else P_VHI
        _jconst(o, P[k], P[k + 1])
        return ST_EMPTY if P[k] > P[k + 1] else ST_OK
    bcc = BC_CCL if lohi == 0 else BC_CCH
    bph = BC_PL if lohi == 0 else BC_PH
    return curve_jet(X, 2 if ft == FT_C2 else 3, RC, SC, P[P_T], use_mvt, Bc, bcc, bph, hw, o)


@njit(cache=True)
def d23_compose(X):
    """X[Q_D23] = |p2 - p3| from the jets of (r3, s, phi) and the x-gradient and full x-Hessian of
    d = sqrt(s^2 + 4 r2 r3 sin^2(phi/2)) over the (r3, s, phi) hull of the box (D/2 derivatives: r3: 2 sg (r2 + r3),
    s: s - 2 r3 sg, phi: r2 r3 sin phi; r3r3 4 sg, ss 1, phph r2 r3 cos phi, r3s -2 sg, r3phi (r2 + r3) sin phi,
    sphi -r3 sin phi; d_i = (D/2)_i / d, d_ij = ((D/2)_ij - d_i d_j)/d).  Returns False (X[Q_D23] not written) if the
    range of s clamped at 0 is empty, or, on a box with r2 > 0, a capped gradient range is empty (F5)."""
    r30 = X[Q_R3, 0, 0]
    r31 = X[Q_R3, 0, 1]
    s0 = X[Q_S, 0, 0]
    s1 = X[Q_S, 0, 1]
    if s0 < 0.0:
        s0 = 0.0
    if s0 > s1:
        return False
    p0 = X[Q_PH, 0, 0]
    p1 = X[Q_PH, 0, 1]
    r20 = X[Q_R2, 0, 0]
    r21 = X[Q_R2, 0, 1]
    D0, D1 = d23sq_range(r30, r31, s0, s1, p0, p1)
    d0, d1 = iv_sqrt(D0, D1)
    sg0, sg1 = sig_range(p0, p1)
    hs0, hs1 = iv_sin(0.5 * p0, 0.5 * p1)
    sp0, sp1 = iv_sin(p0, p1)
    cp0, cp1 = iv_cos(p0, p1)
    g = np.zeros((3, 2))
    H = np.zeros((3, 3, 2))
    # first derivatives (capped as in vp_main.base_jets)
    a0, a1 = iv_add(r20, r21, r30, r31)
    a0, a1 = iv_mul(2.0 * a0, 2.0 * a1, sg0, sg1)
    g[0, 0], g[0, 1] = iv_div(a0, a1, d0, d1)
    if g[0, 0] < 0.0:
        g[0, 0] = 0.0
    if g[0, 1] > 2.0 * hs1:
        g[0, 1] = 2.0 * hs1
    b0, b1 = iv_mul(2.0 * r30, 2.0 * r31, sg0, sg1)
    b0, b1 = iv_sub(s0, s1, b0, b1)
    g[1, 0], g[1, 1] = iv_div(b0, b1, d0, d1)
    if g[1, 0] < -1.0:
        g[1, 0] = -1.0
    if g[1, 1] > 1.0:
        g[1, 1] = 1.0
    e0, e1 = iv_mul(r20, r21, r30, r31)
    e0, e1 = iv_mul(e0, e1, sp0, sp1)
    g[2, 0], g[2, 1] = iv_div(e0, e1, d0, d1)
    if g[2, 0] < 0.0:
        g[2, 0] = 0.0
    if g[2, 1] > r21:
        g[2, 1] = r21
    if r20 > 0.0:
        # the caps hold for r2 > 0; a box that may reach r2 <= 0 gets the value 0 and its jets are not used
        for i in range(3):
            if g[i, 0] > g[i, 1]:
                return False
    # (D/2)_ij
    Dh = np.zeros((3, 3, 2))
    Dh[0, 0, 0] = 4.0 * sg0
    Dh[0, 0, 1] = 4.0 * sg1
    Dh[1, 1, 0] = 1.0
    Dh[1, 1, 1] = 1.0
    x0, x1 = iv_mul(r20, r21, r30, r31)
    Dh[2, 2, 0], Dh[2, 2, 1] = iv_mul(x0, x1, cp0, cp1)
    Dh[0, 1, 0] = -2.0 * sg1
    Dh[0, 1, 1] = -2.0 * sg0
    y0, y1 = iv_add(r20, r21, r30, r31)
    Dh[0, 2, 0], Dh[0, 2, 1] = iv_mul(y0, y1, sp0, sp1)
    z0, z1 = iv_mul(r30, r31, sp0, sp1)
    Dh[1, 2, 0] = -z1
    Dh[1, 2, 1] = -z0
    for i in range(3):
        for j in range(i, 3):
            m0, m1 = iv_mul(g[i, 0], g[i, 1], g[j, 0], g[j, 1])
            n0, n1 = iv_sub(Dh[i, j, 0], Dh[i, j, 1], m0, m1)
            H[i, j, 0], H[i, j, 1] = iv_div(n0, n1, d0, d1)
            H[j, i, 0] = H[i, j, 0]
            H[j, i, 1] = H[i, j, 1]
    idx = np.empty(3, np.int64)
    idx[0] = Q_R3
    idx[1] = Q_S
    idx[2] = Q_PH
    j_compose(X, idx, 3, d0, d1, g, H, X[Q_D23], 2)
    return True


@njit(cache=True)
def base_jets_u(P, CK, ub, X, use_mvt, Bc, hw, FL, FH):
    """u-jets (order 2) over the u-box ub (3, 2) of r3, s, phi, r2, w2, w3, cos phi, sin phi, p2x, p2y, d23 and
    rho Jac (slot Q_RHO), all other slots 0; FL, FH receive the jets of the lower and upper phi face.  use_mvt = 0:
    centre evaluation (ub a tiny box), Bc receives the centre values of the face quantities; use_mvt = 1: the face
    quantities are intersected with their mean-value forms around Bc (hw the half-widths of ub).  Returns False if a
    curve face is not certified on the box or an interval came out empty (then X is undefined); base_jets_u_st tells
    the two apart."""
    return base_jets_u_st(P, CK, ub, X, use_mvt, Bc, hw, FL, FH) == ST_OK


@njit(cache=True)
def base_jets_u_st(P, CK, ub, X, use_mvt, Bc, hw, FL, FH):
    """base_jets_u with a status: ST_OK, ST_UNCERT (a curve face not certified on the box) or ST_EMPTY (an empty
    interval at a corner, in a face, phi, the face difference, a local range of d23_compose, the Jacobian, or in any
    row of the finished jets; F5)"""
    t = P[P_T]
    for q in range(NQ):
        j_zero(X[q])
    RC = np.empty((2, 2))
    SC = np.empty((2, 2, 2))
    corners(CK, ub, RC, SC)
    for a in range(2):
        if RC[a, 0] > RC[a, 1]:
            return ST_EMPTY
        for b in range(2):
            if SC[a, b, 0] > SC[a, b, 1]:
                return ST_EMPTY
    # r3 (u1 only, linear)
    X[Q_R3, 0, 0] = RC[0, 0]
    X[Q_R3, 0, 1] = RC[1, 1]
    X[Q_R3, 1, 0] = CK[K_H1, 0]
    X[Q_R3, 1, 1] = CK[K_H1, 1]
    r30 = RC[0, 0]
    r31 = RC[1, 1]
    # s (bilinear in u1, u2): value from the corners; s_u1 = ((1 - u2) a1 + u2 b1) H1, s_u2 = s_hi - s_lo at r3
    lo = np.inf
    hi = -np.inf
    for a in range(2):
        for b in range(2):
            if SC[a, b, 0] < lo:
                lo = SC[a, b, 0]
            if SC[a, b, 1] > hi:
                hi = SC[a, b, 1]
    X[Q_S, 0, 0] = lo
    X[Q_S, 0, 1] = hi
    glo = np.inf
    ghi = -np.inf
    for b in range(2):
        u = ub[1, b]
        o0, o1 = iv_sub(1.0, 1.0, u, u)
        x0, x1 = iv_mul(o0, o1, CK[K_A1, 0], CK[K_A1, 1])
        y0, y1 = iv_mul(u, u, CK[K_B1, 0], CK[K_B1, 1])
        z0, z1 = iv_add(x0, x1, y0, y1)
        if z0 < glo:
            glo = z0
        if z1 > ghi:
            ghi = z1
    X[Q_S, 1, 0], X[Q_S, 1, 1] = iv_mul(glo, ghi, CK[K_H1, 0], CK[K_H1, 1])
    sw0, sw1 = _lin(CK, K_SW0, K_SW1, r30, r31)
    if sw0 < 0.0:
        sw0 = 0.0
    X[Q_S, 2, 0] = sw0
    X[Q_S, 2, 1] = sw1
    # r2 = r3 - s: value from the corners
    lo = np.inf
    hi = -np.inf
    for a in range(2):
        for b in range(2):
            x0, x1 = iv_sub(RC[a, 0], RC[a, 1], SC[a, b, 0], SC[a, b, 1])
            if x0 < lo:
                lo = x0
            if x1 > hi:
                hi = x1
    j_sub(X[Q_R3], X[Q_S], X[Q_R2])
    X[Q_R2, 0, 0] = lo
    X[Q_R2, 0, 1] = hi
    # w2 = r3 (1/kappa - 1) - s/kappa - (c + t)/kappa, w3 = r3 (1/kappa - 1) - (c + t)/kappa
    lo = np.inf
    hi = -np.inf
    for a in range(2):
        for b in range(2):
            x0, x1 = w2_iv(RC[a, 0], RC[a, 1], SC[a, b, 0], SC[a, b, 1], t)
            if x0 < lo:
                lo = x0
            if x1 > hi:
                hi = x1
    X[Q_W2, 0, 0] = lo
    X[Q_W2, 0, 1] = hi
    for i in range(3):
        x0, x1 = iv_mul(IK1_LO, IK1_HI, X[Q_R3, 1 + i, 0], X[Q_R3, 1 + i, 1])
        y0, y1 = iv_mul(INVK_LO, INVK_HI, X[Q_S, 1 + i, 0], X[Q_S, 1 + i, 1])
        X[Q_W2, 1 + i, 0], X[Q_W2, 1 + i, 1] = iv_sub(x0, x1, y0, y1)
        X[Q_W3, 1 + i, 0], X[Q_W3, 1 + i, 1] = x0, x1
    X[Q_W3, 0, 0], X[Q_W3, 0, 1] = w3_iv(r30, r31, t)
    # phi faces (functions of u1, u2), f(u3), phi
    st = face_jet(P, X, 0, RC, SC, use_mvt, Bc, hw, FL)
    if st != ST_OK:
        return st
    st = face_jet(P, X, 1, RC, SC, use_mvt, Bc, hw, FH)
    if st != ST_OK:
        return st
    PW = np.zeros((7, 2))
    j_sub(FH, FL, PW)
    if PW[0, 0] < 0.0:
        PW[0, 0] = 0.0
    if use_mvt == 1:
        j_tighten(PW, Bc[BC_PW, 0], Bc[BC_PW, 1], hw)
    else:
        Bc[BC_PW, 0] = PW[0, 0]
        Bc[BC_PW, 1] = PW[0, 1]
    if PW[0, 0] > PW[0, 1]:
        return ST_EMPTY
    F3 = np.zeros((7, 2))
    F3[0, 0], _ = f_at(CK, ub[2, 0])
    _, F3[0, 1] = f_at(CK, ub[2, 1])
    F3[3, 0] = CK[K_DF, 0]
    F3[3, 1] = CK[K_DF, 1]
    T = np.zeros((7, 2))
    j_mul(F3, PW, T, 2)
    j_add(FL, T, X[Q_PH])
    if use_mvt == 1:
        j_tighten(X[Q_PH], Bc[BC_PHI, 0], Bc[BC_PHI, 1], hw)
    else:
        Bc[BC_PHI, 0] = X[Q_PH, 0, 0]
        Bc[BC_PHI, 1] = X[Q_PH, 0, 1]
    _isect(X[Q_PH], 0.0, PI_HI)
    if X[Q_PH, 0, 0] > X[Q_PH, 0, 1]:
        return ST_EMPTY
    # cos, sin
    p0 = X[Q_PH, 0, 0]
    p1 = X[Q_PH, 0, 1]
    c0, c1 = iv_cos(p0, p1)
    s0, s1 = iv_sin(p0, p1)
    _fn1(X[Q_PH], c0, c1, -s1, -s0, -c1, -c0, X[Q_CO])
    _fn1(X[Q_PH], s0, s1, c0, c1, -s1, -s0, X[Q_SI])
    j_mul(X[Q_R2], X[Q_CO], X[Q_P2X], 2)
    j_mul(X[Q_R2], X[Q_SI], X[Q_P2Y], 2)
    if not d23_compose(X):
        return ST_EMPTY
    # rho = 4 pi^2 r3 r2^3 exp(-pi r3^2)
    x0, x1 = iv_sqr(r30, r31)
    x0, x1 = iv_mul(PI_LO, PI_HI, x0, x1)
    e0, e1 = iv_exp_neg(x0, x1)
    y0, y1 = iv_mul(2.0 * PI_LO, 2.0 * PI_HI, r30, r31)
    y0, y1 = iv_mul(y0, y1, e0, e1)
    z0, z1 = iv_mul(4.0 * PI_LO, 4.0 * PI_HI, x0, x1)
    z0, z1 = iv_sub(z0, z1, 2.0 * PI_LO, 2.0 * PI_HI)
    z0, z1 = iv_mul(z0, z1, e0, e1)
    E = np.zeros((7, 2))
    _fn1(X[Q_R3], e0, e1, -y1, -y0, z0, z1, E)
    T1 = np.zeros((7, 2))
    T2 = np.zeros((7, 2))
    j_mul(X[Q_R2], X[Q_R2], T1, 2)
    j_mul(T1, X[Q_R2], T2, 2)
    j_mul(T2, X[Q_R3], T1, 2)
    j_mul(T1, E, T2, 2)
    RHO = np.zeros((7, 2))
    j_scale(T2, FOURPI2_LO, FOURPI2_HI, RHO)
    # Jacobian (r3b - r3a)(s_hi - s_lo)(phh - plo)(fhi - flo)
    SWJ = np.zeros((7, 2))
    SWJ[0, 0] = sw0
    SWJ[0, 1] = sw1
    SWJ[1, 0], SWJ[1, 1] = iv_mul(CK[K_SW1, 0], CK[K_SW1, 1], CK[K_H1, 0], CK[K_H1, 1])
    k0, k1 = iv_mul(CK[K_H1, 0], CK[K_H1, 1], CK[K_DF, 0], CK[K_DF, 1])
    j_mul(SWJ, PW, T1, 2)
    JAC = np.zeros((7, 2))
    j_scale(T1, k0, k1, JAC)
    if JAC[0, 0] < 0.0:
        JAC[0, 0] = 0.0
    if JAC[0, 0] > JAC[0, 1]:
        return ST_EMPTY
    j_mul(RHO, JAC, X[Q_RHO], 2)
    # every row of the finished jets, on a box with r2 > 0 (a box that may reach r2 <= 0 gets the value 0, and the
    # caps of d23_compose do not hold there)
    if X[Q_R2, 0, 0] > 0.0 and _slots_empty(X, 7):
        return ST_EMPTY
    return ST_OK


# ================================================================================================ helpers on u-boxes
@njit(cache=True)
def _ubox_centre(ub, uc):
    for i in range(3):
        uc[i, 0], uc[i, 1] = _centre(ub[i, 0], ub[i, 1])


@njit(cache=True)
def _ubox_hw(ub, hw):
    for i in range(3):
        hw[i] = _halfw(ub[i, 0], ub[i, 1])


@njit(cache=True)
def region_uboxes(ub, RU, W):
    """RU (5, 3, 2): the u-box and its 2 x 2 sub-boxes in (u1, u2) (row 1 + ir + 2 js); W (5, 3, 2) widths"""
    for i in range(3):
        RU[0, i, 0] = ub[i, 0]
        RU[0, i, 1] = ub[i, 1]
    m1 = 0.5 * (ub[0, 0] + ub[0, 1])
    m2 = 0.5 * (ub[1, 0] + ub[1, 1])
    for js in range(2):
        for ir in range(2):
            k = 1 + ir + 2 * js
            RU[k, 0, 0] = ub[0, 0] if ir == 0 else m1
            RU[k, 0, 1] = m1 if ir == 0 else ub[0, 1]
            RU[k, 1, 0] = ub[1, 0] if js == 0 else m2
            RU[k, 1, 1] = m2 if js == 0 else ub[1, 1]
            RU[k, 2, 0] = ub[2, 0]
            RU[k, 2, 1] = ub[2, 1]
    for k in range(5):
        for i in range(3):
            W[k, i, 0], W[k, i, 1] = iv_sub(RU[k, i, 1], RU[k, i, 1], RU[k, i, 0], RU[k, i, 0])
            if W[k, i, 0] < 0.0:
                W[k, i, 0] = 0.0


@njit(cache=True)
def centre_base(P, CK, ub, Xp, Bc, FL, FH):
    """base jets at the centre of the u-box (tiny box enclosing the exact centre); fills Bc"""
    return centre_base_st(P, CK, ub, Xp, Bc, FL, FH) == ST_OK


@njit(cache=True)
def centre_base_st(P, CK, ub, Xp, Bc, FL, FH):
    """centre_base with the status of base_jets_u_st"""
    uc = np.empty((3, 2))
    _ubox_centre(ub, uc)
    hw0 = np.zeros(3)
    return base_jets_u_st(P, CK, uc, Xp, 0, Bc, hw0, FL, FH)


@njit(cache=True)
def centre_integrands_u(P, CK, ub, nk, K2, K3, Fc, Xc, JPc, Hc):
    """Fc (nk, NH, 2): integrands rho h Jac at the centre of the u-box; Xc, JPc, Hc as vp_main.point_eval_X"""
    Xp = np.empty((NQ, 7, 2))
    Bc = np.empty((NBC, 2))
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    ok = centre_base(P, CK, ub, Xp, Bc, FL, FH)
    if not ok:
        return False
    centre_integrands_from(Xp, nk, K2, K3, Fc, Xc, JPc, Hc)
    return True


@njit(cache=True)
def centre_integrands_from(Xp, nk, K2, K3, Fc, Xc, JPc, Hc):
    """centre_integrands_u from the centre base jets Xp (base_jets_u on the tiny centre box; the area slots of Xp
    are filled here)"""
    hw0 = np.zeros(3)
    flags = np.zeros(3, np.int64)
    geom_from_base(0, 0, Xc, hw0, Xp, flags)
    point_eval_X(Xp, nk, K2, K3, Xc, JPc, Hc)
    for j in range(nk):
        for q in range(NH):
            if q == 0:
                Fc[j, q, 0] = Xc[Q_RHO, 0]
                Fc[j, q, 1] = Xc[Q_RHO, 1]
            else:
                Fc[j, q, 0], Fc[j, q, 1] = iv_mul(Xc[Q_RHO, 0], Xc[Q_RHO, 1], Hc[j, q, 0], Hc[j, q, 1])
                if Fc[j, q, 0] < 0.0:
                    Fc[j, q, 0] = 0.0


@njit(cache=True)
def box_base(P, CK, ub, X, Xp, Bc, hw, FL, FH):
    """centre base values (Xp, Bc) and the base jets over the u-box with the mean-value forms (X); the base slots
    P2X, P2Y, D23, RHO are also intersected with their mean-value forms here"""
    return box_base_st(P, CK, ub, X, Xp, Bc, hw, FL, FH) == ST_OK


@njit(cache=True)
def box_base_st(P, CK, ub, X, Xp, Bc, hw, FL, FH):
    """box_base with a status (ST_OK, ST_UNCERT, ST_EMPTY); the rows of X are tested after the mean-value
    intersections on a box with r2 > 0 (F5)"""
    FLc = np.zeros((7, 2))
    FHc = np.zeros((7, 2))
    st = centre_base_st(P, CK, ub, Xp, Bc, FLc, FHc)
    if st != ST_OK:
        return st
    _ubox_hw(ub, hw)
    st = base_jets_u_st(P, CK, ub, X, 1, Bc, hw, FL, FH)
    if st != ST_OK:
        return st
    for q in (Q_P2X, Q_P2Y, Q_D23, Q_RHO):
        j_tighten(X[q], Xp[q, 0, 0], Xp[q, 0, 1], hw)
    if X[Q_R2, 0, 0] > 0.0 and _slots_empty(X, 7):
        return ST_EMPTY
    return ST_OK


# ================================================================================================ singular surfaces
@njit(cache=True)
def sing_free_u(P, CK, ub):
    """True if the 15 non-jump functions of e4 cells.sing_funcs (rows 4 to 18) are certified nonzero on the image of
    the closed u-box: first-order u-jets with the mean-value form (as vp_main.sing_ranges); the linear rows 6 to 12
    also by their exact corner ranges; row 17 (cX^2 - 1) from w3 > 0 and row 8 (w3 = 2 r3 is the only other zero),
    row 18 (cY^2 - 1 = cc3^2 - 1) from rows 10 and 11 (1 - cc3^2 has the sign of (w3 - s)(r2 + r3 - w3))"""
    return sing_free_u_st(P, CK, ub) == 1


@njit(cache=True)
def sing_free_u_st(P, CK, ub):
    """sing_free_u as 1 (certified), 0 (not certified) or -1 (an empty interval, F5)"""
    X = np.empty((NQ, 7, 2))
    Xp = np.empty((NQ, 7, 2))
    Bc = np.empty((NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    st = box_base_st(P, CK, ub, X, Xp, Bc, hw, FL, FH)
    if st == ST_EMPTY:
        return -1
    if st != ST_OK:
        return 0
    return sing_free_given_st(P, CK, ub, X, Xp, hw)


@njit(cache=True)
def sing_free_given(P, CK, ub, X, Xp, hw):
    """sing_free_u with the box base jets X and the centre base jets Xp already computed"""
    return sing_free_given_st(P, CK, ub, X, Xp, hw) == 1


@njit(cache=True)
def sing_free_given_st(P, CK, ub, X, Xp, hw):
    """sing_free_given as 1, 0 or -1 (a singular-function jet empty after its mean-value intersection, F5)"""
    S = np.empty((NSING, 7, 2))
    hx, hy = sing_jets(X, S)
    Sc = np.empty((NSING, 7, 2))
    hxc, hyc = sing_jets(Xp, Sc)
    ok = np.zeros(NSING, np.int64)
    for f in range(4, NSING):
        if (f == 13 or f == 14) and hx != hxc:
            continue
        if (f == 15 or f == 16) and hy != hyc:
            continue
        j_tighten(S[f], Sc[f, 0, 0], Sc[f, 0, 1], hw)
        if S[f, 0, 0] > S[f, 0, 1]:
            return -1
        if _nz(S[f, 0, 0], S[f, 0, 1]):
            ok[f] = 1
    RC = np.empty((2, 2))
    SC = np.empty((2, 2, 2))
    corners(CK, ub, RC, SC)
    t = P[P_T]
    # rows 6..12 as cw2 w2 + cw3 w3 + cr3 r3 + cs s
    CO = ((1.0, 0.0, 0.0, -1.0), (1.0, 0.0, -2.0, 1.0), (0.0, 1.0, -2.0, 0.0), (1.0, 0.0, -2.0, 2.0),
          (0.0, -1.0, 0.0, 1.0), (0.0, 1.0, -2.0, 1.0), (1.0, 0.0, 0.0, 0.0))
    for m in range(7):
        a0, a1 = lin_corner_range(RC, SC, t, CO[m][0], CO[m][1], CO[m][2], CO[m][3])
        if _nz(a0, a1):
            ok[6 + m] = 1
    w30 = X[Q_W3, 0, 0]
    if ok[17] == 0 and w30 > 0.0 and ok[8] == 1:
        ok[17] = 1
    if ok[18] == 0 and w30 > 0.0 and X[Q_R2, 0, 0] > 0.0 and ok[10] == 1 and ok[11] == 1:
        ok[18] = 1
    for f in range(4, NSING):
        if ok[f] == 0:
            return 0
    return 1


@njit(cache=True)
def sing_free_u_split(P, CK, ub, nsplit, X, Xp, hw):
    """sing_free_given on the box, and if that fails sing_free_u on each of its nsplit^3 sub-boxes (a continuous
    function certified nonzero on every closed sub-box of a connected cover is nonzero on the box)"""
    return sing_free_u_split_st(P, CK, ub, nsplit, X, Xp, hw) == 1


@njit(cache=True)
def sing_free_u_split_st(P, CK, ub, nsplit, X, Xp, hw):
    """sing_free_u_split as 1 (certified), 0 (not certified) or -1 (an empty interval on the box or on a sub-box
    evaluated before the first sub-box that is not certified, F5)"""
    r = sing_free_given_st(P, CK, ub, X, Xp, hw)
    if r != 0:
        return r
    if nsplit <= 1:
        return 0
    e = np.empty((3, nsplit + 1))
    for i in range(3):
        e[i, 0] = ub[i, 0]
        e[i, nsplit] = ub[i, 1]
        for m in range(1, nsplit):
            v = ub[i, 0] + (ub[i, 1] - ub[i, 0]) * m / nsplit
            if v < ub[i, 0]:
                v = ub[i, 0]
            if v > ub[i, 1]:
                v = ub[i, 1]
            e[i, m] = v
    sb = np.empty((3, 2))
    for a in range(nsplit):
        for b in range(nsplit):
            for c in range(nsplit):
                sb[0, 0] = e[0, a]
                sb[0, 1] = e[0, a + 1]
                sb[1, 0] = e[1, b]
                sb[1, 1] = e[1, b + 1]
                sb[2, 0] = e[2, c]
                sb[2, 1] = e[2, c + 1]
                r = sing_free_u_st(P, CK, sb)
                if r != 1:
                    return r
    return 1


# ================================================================================================ bounds on a u-box
@njit(cache=True)
def _rho_bounds_u(CK, W, nreg, X, XpR, okc, out):
    """D+ for the first nreg regions: rho Jac is analytic on a cell (gradient and Peano bounds, centre values from the
    centre base jets XpR[k]); where r2 <= 0 is possible, D+ = volume x an upper bound of rho Jac with r2 replaced by
    max(r2, 0)"""
    r20 = X[Q_R2, 0, 0]
    for k in range(nreg):
        if r20 > 0.0:
            if okc[k] == 1:
                _, U = l12_bounds(XpR[k, Q_RHO, 0, 0], XpR[k, Q_RHO, 0, 1], X[Q_RHO], W[k], True)
            else:
                U = np.inf
            out[k, OUT_D] = U
        else:
            # upper bound of rho Jac over the box: 4 pi^2 r3 max(r2, 0)^3 exp(-pi r3^2) Jac
            q1 = X[Q_R2, 0, 1]
            if q1 <= 0.0:
                out[k, OUT_D] = 0.0
                continue
            _, m1 = iv_pow_int(q1, q1, 3)
            _, m1 = iv_mul(m1, m1, X[Q_R3, 0, 1], X[Q_R3, 0, 1])
            x0, _ = iv_sqr(X[Q_R3, 0, 0], X[Q_R3, 0, 0])
            _, e1 = iv_exp_neg(dn(PI_LO * x0), dn(PI_LO * x0))
            _, m1 = iv_mul(m1, m1, e1, e1)
            _, m1 = iv_mul(m1, m1, FOURPI2_HI, FOURPI2_HI)
            # Jacobian upper bound: (r3b - r3a) sw_max pw_max (fhi - flo), from the jets' factors
            _, j1 = iv_mul(CK[K_H1, 1], CK[K_H1, 1], CK[K_DF, 1], CK[K_DF, 1])
            _, sw1 = _lin(CK, K_SW0, K_SW1, X[Q_R3, 0, 0], X[Q_R3, 0, 1])
            _, j1 = iv_mul(j1, j1, sw1, sw1)
            _, j1 = iv_mul(j1, j1, PI_HI, PI_HI)          # phh - plo <= pi
            _, m1 = iv_mul(m1, m1, j1, j1)
            v0, v1 = iv_mul(W[k, 0, 0], W[k, 0, 1], W[k, 1, 0], W[k, 1, 1])
            v0, v1 = iv_mul(v0, v1, W[k, 2, 0], W[k, 2, 1])
            _, out[k, OUT_D] = iv_mul(v0, v1, m1, m1)


@njit(cache=True)
def _pstatus(st, X, Xp, qw, hw):
    """membership 1{d23 <= w} over the box of a fallback cell: from the curve state if decided, else by the sign of
    the jet of d23 - w with its mean-value form; -2 if that jet is empty after the intersection (F5)"""
    if st == 0:
        return 0
    if st == 2:
        return 1
    T = np.zeros((7, 2))
    j_sub(X[Q_D23], X[qw], T)
    c0, c1 = iv_sub(Xp[Q_D23, 0, 0], Xp[Q_D23, 0, 1], Xp[qw, 0, 0], Xp[qw, 0, 1])
    j_tighten(T, c0, c1, hw)
    if T[0, 0] > T[0, 1]:
        return -2
    return _status(T[0, 0], T[0, 1])


@njit(cache=True)
def box_states(P, X, Xp, hw, K2, K3):
    """count states (k2', k3') possible on the image of the u-box (X box base jets, Xp centre base jets): o in B2 and
    o in B3 from the certified structure of P; p3 in B2 and p2 in B3 from P for aligned cells, else from the curve
    states or the sign of d23 - w; the implication p3 in B2 => p2 in B3 removes one combination.  K2, K3 (length
    >= 4) receive the states; returns their number, or -1 if a p status found an empty interval (F5)."""
    o2 = 1 if P[P_O2] == 1.0 else 0
    o3 = 1 if P[P_O3] == 1.0 else 0
    if P[P_ALIGNED] == 1.0:
        s32 = 1 if P[P_P32] == 1.0 else 0
        s23 = 1 if P[P_P23] == 1.0 else 0
    else:
        s32 = _pstatus(int(P[P_ST2]), X, Xp, Q_W2, hw)
        s23 = _pstatus(int(P[P_ST3]), X, Xp, Q_W3, hw)
        if s32 == -2 or s23 == -2:
            return -1
    ns = 0
    for p32 in range(2):
        if (s32 == 1 and p32 == 0) or (s32 == 0 and p32 == 1):
            continue
        for p23 in range(2):
            if (s23 == 1 and p23 == 0) or (s23 == 0 and p23 == 1):
                continue
            if p32 > p23:
                continue
            K2[ns] = o2 + p32
            K3[ns] = o3 + p23
            ns += 1
    return ns


@njit(cache=True)
def _box_jets_chk(X, nk, K2, K3, order, JPc, Hc, hw, FJ):
    """vp_main._box_jets_X (the same calls in the same order, so FJ is the same) with a test for empty intervals
    after the J parts and the integrand jets of each count combination (rows 0-3 at order 1, where rows 4-6 are not
    computed, rows 0-6 at order 2).  Returns True if an interval came out empty (F5)."""
    nrow = 7 if order >= 2 else 4
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    fill_tabs(X, 3 if order >= 2 else 2, ta, tb, ts)
    JP = np.empty((NJP, 7, 2))
    HJ = np.empty((NH, 7, 2))
    for j in range(nk):
        jpart_jets(X, K2[j], K3[j], order, ta, tb, ts, 1, JPc[j], hw, JP)
        for r in range(NJP):
            if _jet_empty(JP[r], nrow):
                return True
        h_jets(X, JP, order, 1, Hc[j], hw, HJ, FJ[j])
        for q in range(NH):
            if _jet_empty(HJ[q], nrow) or _jet_empty(FJ[j, q], nrow):
                return True
    return False


@njit(cache=True)
def _centre_empty(Xc, JPc, Hc, Fc, nk):
    """True if a centre value (geometry Xc, J parts JPc, h values Hc, integrands Fc) is an empty interval (F5)"""
    if _vals_empty(Xc):
        return True
    for j in range(nk):
        if _vals_empty(JPc[j]) or _vals_empty(Hc[j]) or _vals_empty(Fc[j]):
            return True
    return False


@njit(cache=True)
def _mark_empty(out, nreg, info):
    """value 0 for an empty interval (F5): lower bounds 0, V+ = D+ = inf; info as for failed parameters, with
    INFO_BADP = BADP_EMPTY (cell_bounds_c_ref reports 1)"""
    for k in range(nreg):
        out[k, OUT_D] = np.inf
    _set_value0(out, nreg)
    for k in range(NINFO_C):
        if k != INFO_ALIGNED and k != INFO_KIND:
            info[k] = 0
    info[INFO_TYPE] = T_TRIVIAL
    info[INFO_BADP] = BADP_EMPTY


@njit(cache=True)
def _ubox_bounds(P, CK, ub, nreg, out, info):
    """Lemma-12 bounds over the image of the u-box (row 0 of out) and, for nreg = 5, over its 2 x 2 sub-boxes in
    (u1, u2) (rows 1-4), from one set of derivative enclosures of the box; no refinement.  info[INFO_BADP] = 1 if the
    parameters fail check_structure or a curve face is not certified on the box or at the centre of the box (value
    0), BADP_EMPTY = 2 if an interval came out empty (value 0, F5); a sub-box whose centre face is not certified gets
    no bounds of its own (value 0 for that row)."""
    for k in range(NINFO_C):
        info[k] = 0
    info[INFO_ALIGNED] = 1 if P[P_ALIGNED] == 1.0 else 0
    info[INFO_KIND] = KIND_ALIGNED
    RU = np.empty((5, 3, 2))
    W = np.empty((5, 3, 2))
    region_uboxes(ub, RU, W)
    X = np.empty((NQ, 7, 2))
    XpR = np.empty((5, NQ, 7, 2))
    BcR = np.empty((5, NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    FLc = np.zeros((7, 2))
    FHc = np.zeros((7, 2))
    for k in range(nreg):
        out[k, OUT_D] = np.inf
    # the structure of P is certified before any jet is formed
    if not check_structure(P, CK):
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_TRIVIAL
        info[INFO_BADP] = 1
        return
    if _vals_empty(CK):
        _mark_empty(out, nreg, info)
        return
    okc = np.zeros(5, np.int64)
    for k in range(nreg):
        st = centre_base_st(P, CK, RU[k], XpR[k], BcR[k], FLc, FHc)
        if st == ST_EMPTY:
            _mark_empty(out, nreg, info)
            return
        if st == ST_OK:
            okc[k] = 1
    _ubox_hw(ub, hw)
    if okc[0] == 0:
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_TRIVIAL
        info[INFO_BADP] = 1
        return
    st = base_jets_u_st(P, CK, ub, X, 1, BcR[0], hw, FL, FH)
    if st == ST_EMPTY:
        _mark_empty(out, nreg, info)
        return
    if st != ST_OK:
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_TRIVIAL
        info[INFO_BADP] = 1
        return
    for q in (Q_P2X, Q_P2Y, Q_D23, Q_RHO):
        j_tighten(X[q], XpR[0, q, 0, 0], XpR[0, q, 0, 1], hw)
    if X[Q_R2, 0, 0] > 0.0 and _slots_empty(X, 7):
        _mark_empty(out, nreg, info)
        return
    Xp = XpR[0]
    _rho_bounds_u(CK, W, nreg, X, XpR, okc, out)
    w20 = X[Q_W2, 0, 0]
    w21 = X[Q_W2, 0, 1]
    w30 = X[Q_W3, 0, 0]
    w31 = X[Q_W3, 0, 1]
    r20 = X[Q_R2, 0, 0]
    if w21 <= 0.0 or w31 <= 0.0:
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_ZERO
        return
    corner = X[Q_S, 0, 0] <= 0.0 and X[Q_PH, 0, 0] <= 0.0
    if corner:
        info[INFO_CORNER] = 1
    if w20 <= 0.0 or w30 <= 0.0 or r20 <= 0.0 or corner:
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_TRIVIAL
        return
    K2 = np.zeros(4, np.int64)
    K3 = np.zeros(4, np.int64)
    ns = box_states(P, X, Xp, hw, K2, K3)
    if ns < 0:
        _mark_empty(out, nreg, info)
        return
    info[INFO_NSTATES] = ns
    if ns >= 3 or ns == 0:
        _set_value0(out, nreg)
        info[INFO_TYPE] = T_DROP3
        return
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
    sres = sing_free_u_split_st(P, CK, ub, 2, X, Xp, hw) if ns == 1 else 0
    if sres < 0:
        _mark_empty(out, nreg, info)
        return
    sfree = sres == 1
    info[INFO_SINGFREE] = 1 if sfree else 0
    order = 2 if sfree else 1
    nrow = 7 if order >= 2 else 4
    Xc = np.empty((NQ, 2))
    JPc = np.empty((nk, NJP, 2))
    Hc = np.empty((nk, NH, 2))
    Fc = np.empty((5, nk, NH, 2))
    centre_integrands_from(XpR[0], nk, KK2, KK3, Fc[0], Xc, JPc, Hc)
    if _centre_empty(Xc, JPc, Hc, Fc[0], nk):
        _mark_empty(out, nreg, info)
        return
    flags = np.zeros(3, np.int64)
    geom_from_base(order, 1, Xc, hw, X, flags)
    if _slots_empty(X, nrow):
        _mark_empty(out, nreg, info)
        return
    FJ = np.empty((nk, NH, 7, 2))
    if _box_jets_chk(X, nk, KK2, KK3, order, JPc, Hc, hw, FJ):
        _mark_empty(out, nreg, info)
        return
    info[INFO_HESSOK] = flags[0]
    info[INFO_TRICODE_B] = flags[1]
    info[INFO_TRICODE_Q] = flags[2]
    peano = order == 2 and flags[0] == 1
    info[INFO_PEANO] = 1 if peano else 0
    Xs = np.empty((NQ, 2))
    JPs = np.empty((nk, NJP, 2))
    Hs = np.empty((nk, NH, 2))
    okr = np.ones(5, np.int64)
    for k in range(1, nreg):
        if okc[k] == 1:
            centre_integrands_from(XpR[k], nk, KK2, KK3, Fc[k], Xs, JPs, Hs)
            if _centre_empty(Xs, JPs, Hs, Fc[k], nk):
                _mark_empty(out, nreg, info)
                return
        else:
            okr[k] = 0
    LB = np.empty((5, nk, NH))
    UB = np.empty((5, nk, NH))
    for k in range(nreg):
        for j in range(nk):
            for q in range(1, NH):
                if okr[k] == 1:
                    LB[k, j, q], UB[k, j, q] = l12_bounds(Fc[k, j, q, 0], Fc[k, j, q, 1], FJ[j, q], W[k], peano)
                else:
                    LB[k, j, q] = -np.inf
                    UB[k, j, q] = np.inf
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


# ================================================================================================ test access
@njit(cache=True)
def geom_box_jets_u(P, ub, order, X, flags):
    """X (NQ, 7, 2): the geometric u-jets over the u-box as _ubox_bounds uses them (base jets with the mean-value
    forms, then vp_main.geom_from_base at the given order); flags as vp_main.cell_jets.  False if the box geometry is
    not certified."""
    CK = np.empty((NCK, 2))
    cell_consts(P, CK)
    Xp = np.empty((NQ, 7, 2))
    Bc = np.empty((NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    if not box_base(P, CK, ub, X, Xp, Bc, hw, FL, FH):
        return False
    Xc = np.empty((NQ, 2))
    hw0 = np.zeros(3)
    fl0 = np.zeros(3, np.int64)
    geom_from_base(0, 0, Xc, hw0, Xp, fl0)
    for q in range(NQ):
        Xc[q, 0] = Xp[q, 0, 0]
        Xc[q, 1] = Xp[q, 0, 1]
    geom_from_base(order, 1, Xc, hw, X, flags)
    return True


@njit(cache=True)
def cell_jets_u(P, ub, nk, K2, K3, order, FJ, flags):
    """FJ (nk, NH, 7, 2): u-jets over the u-box of the nine integrands rho h Jac for the counts (K2[j], K3[j]), as
    _ubox_bounds computes them; flags as vp_main.cell_jets.  False if the box geometry is not certified."""
    CK = np.empty((NCK, 2))
    cell_consts(P, CK)
    X = np.empty((NQ, 7, 2))
    Xp = np.empty((NQ, 7, 2))
    Bc = np.empty((NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    if not box_base(P, CK, ub, X, Xp, Bc, hw, FL, FH):
        return False
    Fc = np.empty((nk, NH, 2))
    Xc = np.empty((NQ, 2))
    JPc = np.empty((nk, NJP, 2))
    Hc = np.empty((nk, NH, 2))
    centre_integrands_from(Xp, nk, K2, K3, Fc, Xc, JPc, Hc)
    geom_from_base(order, 1, Xc, hw, X, flags)
    _box_jets_X(X, nk, K2, K3, order, JPc, Hc, hw, FJ)
    return True


@njit(cache=True)
def cell_states_u(P, ub, K2, K3):
    """count states of the image of the u-box as _ubox_bounds determines them (-1 if the geometry is not certified)"""
    CK = np.empty((NCK, 2))
    cell_consts(P, CK)
    X = np.empty((NQ, 7, 2))
    Xp = np.empty((NQ, 7, 2))
    Bc = np.empty((NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    if not box_base(P, CK, ub, X, Xp, Bc, hw, FL, FH):
        return -1
    return box_states(P, X, Xp, hw, K2, K3)


@njit(cache=True)
def check_cell(P):
    """check_structure with the constants of P (for tests and drivers)"""
    CK = np.empty((NCK, 2))
    cell_consts(P, CK)
    return check_structure(P, CK)


# ================================================================================================ refinement
@njit(cache=True)
def _mid(lo, hi):
    m = 0.5 * (lo + hi)
    if m < lo:
        m = lo
    if m > hi:
        m = hi
    return m


@njit(cache=True)
def refine_ubox(P, CK, ub, maxdepth, cdepth, pdepth, acc, cnt):
    """acc (NOUT) += bounds over the image of the u-box: a box with two or more count states (up to maxdepth times),
    a corner box (up to cdepth times) or a single-state box without the Peano bound (up to pdepth times) is split
    into its 8 halves, which tile it, and the halves are bounded instead; the result of a split box is the sum over
    its halves or, if better, its own bound; cnt[0] += boxes evaluated, cnt[1] += corner boxes given the value 0,
    cnt[2] += boxes with an empty interval (F5; cell_bounds_c_ref then gives the whole cell the value 0)"""
    if pdepth > 0:
        _refine_plain(P, CK, ub, maxdepth, cdepth, pdepth, acc, cnt)
        return
    stack = np.empty((8 * (maxdepth + cdepth + 2) + 8, 8))
    for i in range(3):
        stack[0, 2 * i] = ub[i, 0]
        stack[0, 2 * i + 1] = ub[i, 1]
    stack[0, 6] = 0.0
    stack[0, 7] = 0.0
    top = 1
    tmp = np.empty((5, NOUT))
    inf2 = np.empty(NINFO_C, np.int64)
    bx = np.empty((3, 2))
    while top > 0:
        top -= 1
        for i in range(3):
            bx[i, 0] = stack[top, 2 * i]
            bx[i, 1] = stack[top, 2 * i + 1]
        dep = stack[top, 6]
        cdp = stack[top, 7]
        _ubox_bounds(P, CK, bx, 1, tmp, inf2)
        cnt[0] += 1
        if inf2[INFO_BADP] == BADP_EMPTY:
            cnt[2] += 1
        tp = inf2[INFO_TYPE]
        multi = (tp == T_COUNT2 or tp == T_DROP3) and dep < maxdepth
        corner = inf2[INFO_CORNER] == 1 and cdp < cdepth
        if multi or corner:
            m = np.empty(3)
            for i in range(3):
                m[i] = _mid(bx[i, 0], bx[i, 1])
            for a in range(2):
                for b in range(2):
                    for c in range(2):
                        stack[top, 0] = bx[0, 0] if a == 0 else m[0]
                        stack[top, 1] = m[0] if a == 0 else bx[0, 1]
                        stack[top, 2] = bx[1, 0] if b == 0 else m[1]
                        stack[top, 3] = m[1] if b == 0 else bx[1, 1]
                        stack[top, 4] = bx[2, 0] if c == 0 else m[2]
                        stack[top, 5] = m[2] if c == 0 else bx[2, 1]
                        stack[top, 6] = dep + (1.0 if multi else 0.0)
                        stack[top, 7] = cdp + (1.0 if corner else 0.0)
                        top += 1
        else:
            if inf2[INFO_CORNER] == 1:
                cnt[1] += 1
            _accumulate(acc, tmp[0])


@njit(cache=True)
def _refine_plain(P, CK, ub, maxdepth, cdepth, pdepth, acc, cnt):
    """refine_ubox with pdepth > 0 (recursive form): the box is bounded; if it has one count state without Peano and
    pdepth > 0, or several states (maxdepth > 0), or is a corner box (cdepth > 0), the sum over its 8 halves is
    formed and every final column is the better of the two (both are valid bounds over the same region)"""
    tmp = np.empty((5, NOUT))
    inf2 = np.empty(NINFO_C, np.int64)
    _ubox_bounds(P, CK, ub, 1, tmp, inf2)
    cnt[0] += 1
    if inf2[INFO_BADP] == BADP_EMPTY:
        cnt[2] += 1
    tp = inf2[INFO_TYPE]
    multi = (tp == T_COUNT2 or tp == T_DROP3) and maxdepth > 0
    corner = inf2[INFO_CORNER] == 1 and cdepth > 0
    plain = tp == T_PLAIN and pdepth > 0
    if not (multi or corner or plain):
        if inf2[INFO_CORNER] == 1:
            cnt[1] += 1
        _accumulate(acc, tmp[0])
        return
    sub = np.zeros(NOUT)
    m = np.empty(3)
    for i in range(3):
        m[i] = _mid(ub[i, 0], ub[i, 1])
    bx = np.empty((3, 2))
    for a in range(2):
        for b in range(2):
            for c in range(2):
                bx[0, 0] = ub[0, 0] if a == 0 else m[0]
                bx[0, 1] = m[0] if a == 0 else ub[0, 1]
                bx[1, 0] = ub[1, 0] if b == 0 else m[1]
                bx[1, 1] = m[1] if b == 0 else ub[1, 1]
                bx[2, 0] = ub[2, 0] if c == 0 else m[2]
                bx[2, 1] = m[2] if c == 0 else ub[2, 1]
                _refine_plain(P, CK, bx, maxdepth - (1 if multi else 0), cdepth - (1 if corner else 0),
                              pdepth - (1 if plain else 0), sub, cnt)
    for c in range(NOUT):
        if OUT_IS_UPPER[c] == 1:
            v = tmp[0, c] if tmp[0, c] < sub[c] else sub[c]
        else:
            v = tmp[0, c] if tmp[0, c] > sub[c] else sub[c]
        tmp[0, c] = v
    _accumulate(acc, tmp[0])


@njit(cache=True)
def _plain_bounds(P, depth_count, refine_sing, out, info):
    """plain box of vp_main (P_KIND = KIND_PLAIN): vp_main.cell_bounds_ref on [r3a, r3b] x [SLC, SHC] x [VLO, VHI]"""
    inf0 = np.zeros(VM.NINFO, np.int64)
    VM.cell_bounds_ref(P[P_R3A], P[P_R3B], P[P_SLC], P[P_SHC], P[P_VLO], P[P_VHI], P[P_T], depth_count,
                       refine_sing, out, inf0)
    for k in range(NINFO_C):
        info[k] = 0
    for k in range(VM.NINFO):
        info[k] = inf0[k]
    info[INFO_KIND] = KIND_PLAIN


@njit(cache=True)
def cell_bounds_c_ref(P, depth_count, refine_sing, corner_depth, out, info):
    """bounds of the 13 main-term integrals over the cell P and its four sub-cells (out (5, NOUT), info (NINFO_C)).
    Aligned-grid cells: Lemma 12 on the unit cube of the cell map; refinement as vp_main.cell_bounds_ref
    (multi-state boxes bisected depth_count times, single-state boxes without Peano bounded sub-cell by sub-cell if
    refine_sing = 1) and corner boxes bisected corner_depth times; every final bound is the better of the refined and
    the unrefined value.  A cell whose parameters fail check_structure, whose curve face is not certified, or where an
    interval came out empty on the cell or on any refinement box (F5) gets the value 0 with INFO_BADP = 1.  Plain
    boxes (P_KIND = KIND_PLAIN): vp_main.cell_bounds_ref."""
    if P[P_KIND] == KIND_PLAIN:
        _plain_bounds(P, depth_count, refine_sing, out, info)
        return
    CK = np.empty((NCK, 2))
    cell_consts(P, CK)
    ub = np.empty((3, 2))
    for i in range(3):
        ub[i, 0] = 0.0
        ub[i, 1] = 1.0
    _ubox_bounds(P, CK, ub, 5, out, info)
    if info[INFO_BADP] != 0:
        info[INFO_BADP] = 1           # value 0 (set by _ubox_bounds), no refinement
        return
    tp = info[INFO_TYPE]
    dep = -1
    cdep = 0
    if (tp == T_COUNT2 or tp == T_DROP3) and depth_count >= 0:
        dep = depth_count
    elif tp == T_PLAIN and refine_sing >= 1:
        dep = 0
    if info[INFO_CORNER] == 1 and corner_depth > 0:
        cdep = corner_depth
        if dep < 0:
            dep = depth_count if depth_count >= 0 else 0
    if dep < 0:
        return
    RU = np.empty((5, 3, 2))
    W = np.empty((5, 3, 2))
    region_uboxes(ub, RU, W)
    acc = np.zeros((5, NOUT))
    cnt = np.zeros(3, np.int64)
    pdep = refine_sing - 1 if refine_sing > 1 else 0
    for k in range(1, 5):
        refine_ubox(P, CK, RU[k], dep, cdep, pdep, acc[k], cnt)
    if cnt[2] > 0:
        _mark_empty(out, 5, info)
        info[INFO_BADP] = 1
        info[INFO_NREF] = cnt[0]
        return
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


@njit(cache=True)
def cell_bounds_c(P, out, info):
    """cell_bounds_c_ref with the default refinement (depth_count 1, refine_sing 1, corner_depth 2)"""
    cell_bounds_c_ref(P, DEPTH_COUNT_DEFAULT, REFINE_SING_DEFAULT, CORNER_DEPTH_DEFAULT, out, info)


# ================================================================================================ hulls for Z_k
@njit(cache=True)
def subcell_hulls(P, HB):
    """HB (5, 6): outward-rounded boxes [r3lo, r3hi] x [slo, shi] x [phlo, phhi] containing the cell (row 0) and its
    sub-cells (rows 1 + ir + 2 js), for the table cells Z_k of Proposition 9.  phi range: the lower face of a region
    is (1 - f(u3a)) plo + f(u3a) phh over its (u1, u2) range, the upper one (1 - f(u3b)) plo + f(u3b) phh, each
    enclosed by its jet with the mean-value form; for plain boxes the exact sub-boxes of vp_main.  Returns False if a
    curve face is not certified or an interval came out empty (F5: in the base jets, in a face value after its
    mean-value form, or a range of HB), then HB is undefined."""
    if P[P_KIND] == KIND_PLAIN:
        r3m = 0.5 * (P[P_R3A] + P[P_R3B])
        sm = 0.5 * (P[P_SLC] + P[P_SHC])
        HB[0, 0] = P[P_R3A]
        HB[0, 1] = P[P_R3B]
        HB[0, 2] = P[P_SLC]
        HB[0, 3] = P[P_SHC]
        for js in range(2):
            for ir in range(2):
                k = 1 + ir + 2 * js
                HB[k, 0] = P[P_R3A] if ir == 0 else r3m
                HB[k, 1] = r3m if ir == 0 else P[P_R3B]
                HB[k, 2] = P[P_SLC] if js == 0 else sm
                HB[k, 3] = sm if js == 0 else P[P_SHC]
        for k in range(5):
            HB[k, 4] = P[P_VLO]
            HB[k, 5] = P[P_VHI]
        return True
    CK = np.empty((NCK, 2))
    cell_consts(P, CK)
    ub = np.empty((3, 2))
    for i in range(3):
        ub[i, 0] = 0.0
        ub[i, 1] = 1.0
    RU = np.empty((5, 3, 2))
    W = np.empty((5, 3, 2))
    region_uboxes(ub, RU, W)
    X = np.empty((NQ, 7, 2))
    Xp = np.empty((NQ, 7, 2))
    Bc = np.empty((NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    FLc = np.zeros((7, 2))
    FHc = np.zeros((7, 2))
    PWc = np.zeros((7, 2))
    PW = np.zeros((7, 2))
    T = np.zeros((7, 2))
    L = np.zeros((7, 2))
    for k in range(5):
        if centre_base_st(P, CK, RU[k], Xp, Bc, FLc, FHc) != ST_OK:
            return False
        _ubox_hw(RU[k], hw)
        if base_jets_u_st(P, CK, RU[k], X, 1, Bc, hw, FL, FH) != ST_OK:
            return False
        HB[k, 0] = X[Q_R3, 0, 0]
        HB[k, 1] = X[Q_R3, 0, 1]
        HB[k, 2] = X[Q_S, 0, 0]
        HB[k, 3] = X[Q_S, 0, 1]
        j_sub(FH, FL, PW)
        j_sub(FHc, FLc, PWc)
        for e in range(2):
            u = RU[k, 2, e]
            f0, f1 = f_at(CK, u)
            j_scale(PW, f0, f1, T)
            j_add(FL, T, L)
            c0, c1 = iv_mul(f0, f1, PWc[0, 0], PWc[0, 1])
            c0, c1 = iv_add(FLc[0, 0], FLc[0, 1], c0, c1)
            j_tighten(L, c0, c1, hw)
            if L[0, 0] > L[0, 1]:
                return False
            if e == 0:
                v = L[0, 0]
                if X[Q_PH, 0, 0] > v:
                    v = X[Q_PH, 0, 0]
                HB[k, 4] = v if v > 0.0 else 0.0
            else:
                v = L[0, 1]
                if X[Q_PH, 0, 1] < v:
                    v = X[Q_PH, 0, 1]
                HB[k, 5] = v if v < PI_HI else PI_HI
        if not (HB[k, 0] <= HB[k, 1] and HB[k, 2] <= HB[k, 3] and HB[k, 4] <= HB[k, 5]):
            return False
    return True


# ================================================================================================ enumeration
@njit(cache=True)
def column_edges(t, ndiv, rmax, E, FS):
    """r3 edges of level t: i/ndiv (doubles, i = 0 .. floor(rmax ndiv)) with r3* inserted for t < -c (a double edge
    within EDGE_GAP of the enclosure of r3* is dropped, so no column is narrower than about 1/ndiv - EDGE_GAP).
    E (cap, 2) intervals, FS (cap) 1 for r3*.  Returns the number of edges."""
    imax = int(math.floor(rmax * ndiv + 1e-9))
    n = 0
    have = t < MC
    rs0, rs1 = r3star_iv(t)
    if not (have and rs0 > 0.0 and rs1 < imax / ndiv):
        have = False
    done = not have
    for i in range(imax + 1):
        e = i / ndiv
        if have and rs0 - EDGE_GAP <= e <= rs1 + EDGE_GAP:
            continue
        if not done and rs1 < e:
            E[n, 0] = rs0
            E[n, 1] = rs1
            FS[n] = 1
            n += 1
            done = True
        E[n, 0] = e
        E[n, 1] = e
        FS[n] = 0
        n += 1
    if not done:
        E[n, 0] = rs0
        E[n, 1] = rs1
        FS[n] = 1
        n += 1
    return n


@njit(cache=True)
def _fl_phistar(which, r3, s, t):
    """floating-point phi_k* (for the choice of the number of pieces only)"""
    r2 = r3 - s
    if which == 2:
        w = (r2 - C - t) / KAPPA - r3
    else:
        w = (r3 - C - t) / KAPPA - r3
    if r2 <= 0.0:
        return 0.0
    cc = (r2 * r2 + r3 * r3 - w * w) / (2.0 * r2 * r3)
    if cc >= 1.0:
        return 0.0
    if cc <= -1.0:
        return math.pi
    return math.acos(cc)


@njit(cache=True)
def _emit(PS, n, base, tlo, vl0, vl1, thi, vh0, vh1, fln, fld, fhn, fhd, aligned, st2, st3, p32, p23, piece):
    for k in range(NP):
        PS[n, k] = base[k]
    PS[n, P_TLO] = tlo
    PS[n, P_VLO] = vl0
    PS[n, P_VLO + 1] = vl1
    PS[n, P_THI] = thi
    PS[n, P_VHI] = vh0
    PS[n, P_VHI + 1] = vh1
    PS[n, P_FLN] = fln
    PS[n, P_FLD] = fld
    PS[n, P_FHN] = fhn
    PS[n, P_FHD] = fhd
    PS[n, P_ALIGNED] = aligned
    PS[n, P_ST2] = st2
    PS[n, P_ST3] = st3
    PS[n, P_P32] = p32
    PS[n, P_P23] = p23
    PS[n, P_PIECE] = piece


@njit(cache=True)
def _pieces(base, CK, t, hphi, PS, n0):
    """phi pieces of the (r3, s) cell described by base (faces of r3 and s set); returns the new count or -1"""
    cap = PS.shape[0]
    n = n0
    st2, st3 = curve_states(base, CK)
    r3c = 0.5 * (0.5 * (base[P_R3A] + base[P_R3A + 1]) + 0.5 * (base[P_R3B] + base[P_R3B + 1]))
    A0 = (MC - t) / ONE_MK
    B0 = ONE_M2K / ONE_MK
    ss = A0 + B0 * r3c
    sl = base[P_SLN] / base[P_SLD] * ss + base[P_SLC]
    sh = base[P_SHN] / base[P_SHD] * ss + base[P_SHC]
    sc = 0.5 * (sl + sh)
    r2c = r3c - sc
    if r2c < 1e-9:
        r2c = 1e-9
    if st2 < 0 or st3 < 0:
        # fallback: uniform grid k pi/nph
        nph = int(math.ceil(math.pi * r2c / hphi))
        if nph < 4:
            nph = 4
        p32 = -1.0
        p23 = -1.0
        if st2 == 0:
            p32 = 0.0
        elif st2 == 2:
            p32 = 1.0
        if st3 == 0:
            p23 = 0.0
        elif st3 == 2:
            p23 = 1.0
        for ip in range(nph):
            if n >= cap:
                return -1
            if ip == 0:
                a0, a1 = 0.0, 0.0
            else:
                a0, a1 = iv_mul(PI_LO, PI_HI, float(ip), float(ip))
                a0, a1 = iv_div(a0, a1, float(nph), float(nph))
            if ip == nph - 1:
                b0, b1 = PI_LO, PI_HI
            else:
                b0, b1 = iv_mul(PI_LO, PI_HI, float(ip + 1), float(ip + 1))
                b0, b1 = iv_div(b0, b1, float(nph), float(nph))
            _emit(PS, n, base, FT_CONST, a0, a1, FT_CONST, b0, b1, 0.0, 1.0, 1.0, 1.0, 0.0, float(st2),
                  float(st3), p32, p23, float(ip))
            n += 1
        return n
    # aligned: faces 0, phi2* (st2 == 1), phi3* (st3 == 1), pi
    bt = np.zeros(4)
    nb = 0
    bt[nb] = -1.0          # constant 0
    nb += 1
    if st2 == 1:
        bt[nb] = FT_C2
        nb += 1
    if st3 == 1:
        bt[nb] = FT_C3
        nb += 1
    bt[nb] = -2.0          # constant pi
    nb += 1
    piece = 0
    for q in range(nb - 1):
        tl = bt[q]
        th = bt[q + 1]
        lo = 0.0 if tl == -1.0 else _fl_phistar(int(tl), r3c, sc, t)
        hi = math.pi if th == -2.0 else _fl_phistar(int(th), r3c, sc, t)
        npc = int(math.ceil(max(hi - lo, 0.0) * r2c / hphi))
        if npc < 1:
            npc = 1
        # rank of the piece: below phi2* iff the upper face is phi2*; below phi3* iff the upper face is a curve
        if st2 == 0:
            p32 = 0.0
        elif st2 == 2:
            p32 = 1.0
        else:
            p32 = 1.0 if th == FT_C2 else 0.0
        if st3 == 0:
            p23 = 0.0
        elif st3 == 2:
            p23 = 1.0
        else:
            p23 = 1.0 if (th == FT_C2 or th == FT_C3) else 0.0
        for k in range(npc):
            if n >= cap:
                return -1
            if tl == -1.0:
                tlo, vl0, vl1 = FT_CONST, 0.0, 0.0
            else:
                tlo, vl0, vl1 = tl, 0.0, 0.0
            if th == -2.0:
                thi, vh0, vh1 = FT_CONST, PI_LO, PI_HI
            else:
                thi, vh0, vh1 = th, 0.0, 0.0
            _emit(PS, n, base, tlo, vl0, vl1, thi, vh0, vh1, float(k), float(npc), float(k + 1), float(npc), 1.0,
                  float(st2), float(st3), p32, p23, float(piece))
            n += 1
            piece += 1
    return n


@njit(cache=True)
def column_cells(t, E, FS, i, ndiv, hphi, PS):
    """cells of column i (r3 in [E[i], E[i+1]]) at level t on the aligned grid: rows (r3, s cells) and phi pieces.
    PS (cap, NP) receives one P per cell; returns the number of cells, or -1 if cap is too small.  Rows whose s range
    lies beyond the support edge smx (w2 < s there, so G = 0) or above s = r3 are not emitted (Lemma 2)."""
    h = 1.0 / ndiv
    base = np.zeros(NP)
    base[P_R3A] = E[i, 0]
    base[P_R3A + 1] = E[i, 1]
    base[P_R3B] = E[i + 1, 0]
    base[P_R3B + 1] = E[i + 1, 1]
    base[P_R3A_STAR] = FS[i]
    base[P_R3B_STAR] = FS[i + 1]
    base[P_T] = t
    base[P_KIND] = KIND_ALIGNED
    base[P_COL] = i
    rs0, rs1 = r3star_iv(t)
    left = (t < MC) and (FS[i + 1] == 1 or E[i + 1, 1] <= rs0)
    base[P_O3] = 1.0 if left else 0.0
    ra = 0.5 * (E[i, 0] + E[i, 1])
    rb = 0.5 * (E[i + 1, 0] + E[i + 1, 1])
    A0 = (MC - t) / ONE_MK
    B0 = ONE_M2K / ONE_MK
    smxa = (ONE_MK * ra - C - t) / ONE_PK
    smxb = (ONE_MK * rb - C - t) / ONE_PK
    CK = np.empty((NCK, 2))
    n = 0
    row = 0
    if left:
        sa = A0 + B0 * ra
        sb = A0 + B0 * rb
        sc = 0.5 * (sa + sb)
        nlow = int(round(sc * ndiv))
        if nlow < 1:
            nlow = 1
        for k in range(nlow):
            # beyond smx and r3 at both ends: stop
            if (k / nlow) * sa >= min(smxa, ra) and (k / nlow) * sb >= min(smxb, rb):
                break
            base[P_SLN] = k
            base[P_SLD] = nlow
            base[P_SLC] = 0.0
            base[P_SHN] = k + 1
            base[P_SHD] = nlow
            base[P_SHC] = 0.0
            base[P_O2] = 1.0
            base[P_ROW] = row
            cell_consts(base, CK)
            n = _pieces(base, CK, t, hphi, PS, n)
            if n < 0:
                return -1
            row += 1
        j = 0
        while True:
            d0 = j / ndiv
            if sa + d0 >= min(smxa, ra) and sb + d0 >= min(smxb, rb):
                break
            base[P_SLN] = 1.0
            base[P_SLD] = 1.0
            base[P_SLC] = d0
            base[P_SHN] = 1.0
            base[P_SHD] = 1.0
            base[P_SHC] = (j + 1) / ndiv
            base[P_O2] = 0.0
            base[P_ROW] = row
            cell_consts(base, CK)
            n = _pieces(base, CK, t, hphi, PS, n)
            if n < 0:
                return -1
            row += 1
            j += 1
    else:
        j = 0
        while True:
            d0 = j / ndiv
            if d0 >= min(smxb, rb) and d0 >= min(smxa, ra):
                break
            base[P_SLN] = 0.0
            base[P_SLD] = 1.0
            base[P_SLC] = d0
            base[P_SHN] = 0.0
            base[P_SHD] = 1.0
            base[P_SHC] = (j + 1) / ndiv
            base[P_O2] = 0.0
            base[P_ROW] = row
            cell_consts(base, CK)
            n = _pieces(base, CK, t, hphi, PS, n)
            if n < 0:
                return -1
            row += 1
            j += 1
    return n


@njit(cache=True)
def plain_column_cells(t, i, ndiv, PS):
    """plain boxes of vp_main (P_KIND = KIND_PLAIN) of column [i/ndiv, (i+1)/ndiv]: s rows [j/ndiv, (j+1)/ndiv] up to
    the support edge, phi cells [k/ndiv, (k+1)/ndiv] with the last one ending at PI_LO (as task A5)"""
    cap = PS.shape[0]
    ra = i / ndiv
    rb = (i + 1) / ndiv
    smx = (ONE_MK * rb - C - t) / ONE_PK
    nph = int(math.floor(PI_LO * ndiv))
    n = 0
    j = 0
    while j / ndiv < min(smx, ra):
        for k in range(nph + 1):
            if n >= cap:
                return -1
            for q in range(NP):
                PS[n, q] = 0.0
            PS[n, P_R3A] = ra
            PS[n, P_R3A + 1] = ra
            PS[n, P_R3B] = rb
            PS[n, P_R3B + 1] = rb
            PS[n, P_SLD] = 1.0
            PS[n, P_SHD] = 1.0
            PS[n, P_SLC] = j / ndiv
            PS[n, P_SHC] = (j + 1) / ndiv
            PS[n, P_TLO] = FT_CONST
            PS[n, P_THI] = FT_CONST
            lo = k / ndiv
            hi = (k + 1) / ndiv if k < nph else PI_LO
            PS[n, P_VLO] = lo
            PS[n, P_VLO + 1] = lo
            PS[n, P_VHI] = hi
            PS[n, P_VHI + 1] = hi
            PS[n, P_FLD] = 1.0
            PS[n, P_FHN] = 1.0
            PS[n, P_FHD] = 1.0
            PS[n, P_T] = t
            PS[n, P_KIND] = KIND_PLAIN
            PS[n, P_COL] = i
            PS[n, P_ROW] = j
            PS[n, P_PIECE] = k
            PS[n, P_ST2] = -1.0
            PS[n, P_ST3] = -1.0
            PS[n, P_O2] = -1.0
            PS[n, P_O3] = -1.0
            PS[n, P_P32] = -1.0
            PS[n, P_P23] = -1.0
            n += 1
        j += 1
    return n


# ================================================================================================ floating-point model
@njit(cache=True)
def xmap_fl(P, u1, u2, u3):
    """floating-point cell map (midpoints of the parameter intervals): (r3, s, phi, Jac); for tests and the driver's
    floating-point pre-selection only"""
    t = P[P_T]
    r3a = 0.5 * (P[P_R3A] + P[P_R3A + 1])
    r3b = 0.5 * (P[P_R3B] + P[P_R3B + 1])
    r3 = r3a + u1 * (r3b - r3a)
    A0 = (MC - t) / ONE_MK
    B0 = ONE_M2K / ONE_MK
    ss = A0 + B0 * r3
    slo = P[P_SLN] / P[P_SLD] * ss + P[P_SLC]
    shi = P[P_SHN] / P[P_SHD] * ss + P[P_SHC]
    if P[P_KIND] == KIND_PLAIN:
        slo = P[P_SLC]
        shi = P[P_SHC]
    s = slo + u2 * (shi - slo)
    if P[P_TLO] == FT_CONST:
        plo = 0.5 * (P[P_VLO] + P[P_VLO + 1])
    else:
        plo = _fl_phistar(int(P[P_TLO]), r3, s, t)
    if P[P_THI] == FT_CONST:
        phh = 0.5 * (P[P_VHI] + P[P_VHI + 1])
    else:
        phh = _fl_phistar(int(P[P_THI]), r3, s, t)
    flo = P[P_FLN] / P[P_FLD]
    fhi = P[P_FHN] / P[P_FHD]
    f = flo + u3 * (fhi - flo)
    phi = plo + f * (phh - plo)
    J = (r3b - r3a) * (shi - slo) * (phh - plo) * (fhi - flo)
    return r3, s, phi, J
