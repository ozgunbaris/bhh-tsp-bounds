"""Full-run driver of Option 1 of gap2/design/DESIGN.md (task D): Theorem 10 over the 150 levels of grid G1.

Bound (Theorem 10, Lemma 1):  (1/2)E°[A(o)] >= sum_j w_j sum_k max(0, L_k(t_j)),  w_j = t_j - t_{j-1}, t_0 = 0,
t_j = k_j/1600 (binary64, correctly rounded) with k_j the G1 grid of DESIGN 3.3: steps 0.000625 up to 0.02, 0.00125 up
to 0.06, 0.0025 up to 0.15, 0.005 up to 0.3, 0.01 up to 0.5 (150 levels).  vp_sum.py forms the weighted sum exactly.

Per level t (parameters of DESIGN 3.3 and 3.4):
- Main cells: the aligned grid of vp_cells.py (column_edges with ndiv 100 and r3 <= 2.3, column_cells with arc 0.01),
  bounds by vp_cells.cell_bounds_c_ref (depth_count 1, refine_sing 1, corner_depth 2 unless the manifest says
  otherwise), 2 x 2 sub-cells C_k (rows 1 + ir + 2 js of out).
- Table boxes: one (r3, s) box per (column, row, ir, js), the union of the outward-rounded sub-cell hulls of
  vp_cells.subcell_hulls over the phi pieces of the row, with s_lo clamped at 0 (every configuration has s > 0).  In
  columns right of r3* this is the 0.005 grid box of the sub-cell up to outward rounding; in the trapezoid rows left
  of r3* it is the hull of the trapezoid (verify_math issue 5).  Far tables vp_tables.far_tables (64 phi bins, the
  490-step u grid of default_ugrid plus the two aligned points) and bonus tables vp_tables.bonus_tables (r1 step
  0.0025) are computed once per box.
- Z_k = the table box of the sub-cell times the phi bins [e_b, e_{b+1}] that meet [max(phlo, 0), min(phhi, PI_HI)] of
  the sub-cell hull (closed ranges, exact comparisons of doubles).  The driver checks that the box contains the
  hull.  T00+, IQ_ab+ are the maxima and K_ab-, Psi_X- the minima over those bins, tau is the tau of the box.
- Defect D2 (README_V1.md): a sub-cell whose far or bonus box has the invalid flag, or whose table values are not
  finite, or whose upper table values are negative, gets L_k = 0.  So does every sub-cell of a cell whose hull or
  structure check failed (INFO_BADP) and every sub-cell whose main bounds are not finite or whose upper main bounds
  are negative.
- L_k of Proposition 9 with outward rounding (lk_verified, the rule of vp_slice.lk_verified); T00+ > 1 gives 0; the
  shard value sum_k max(0, L_k) is summed with rounding down in the fixed order (column, row, piece, k).
- Shadow (c) per sub-cell: the floating-point L_k with the same verified tables and Z_k and accurate main integrals
  (Gauss-Legendre in u over the sub-cell, NQ points per direction; fallback cells 2 subdivisions per direction and
  u3 cut where phi crosses phi2* or phi3*), integrands from gap2/verify_numbers/vn_core.setup as in
  test_vp_main.true_vals_p.  shadow - verified is the main-cell loss.  The shadow is a floating-point estimate and
  never enters a verified sum.
- Floating-point pre-selection: a cell whose four shadow values are all <= skip_eps * (1/2) int rho G (skip_eps = 0
  by default) is not bounded (its value 0 is allowed by Lemma 2).  Every audit_mod-th skipped cell of a column
  (cell index = audit_mod/2 mod audit_mod) is bounded anyway; its verified value is logged and not summed.

Shards: (level j, band b of r3), band b = columns whose left edge lies in [b W, (b + 1) W), W = 0.1.  Each shard
writes <work>/shards/<id>.npz (deterministic content: positive verified L_k in order, a bit mask of the positive
sub-cells, counts, per-column and per-class aggregates, metadata with the code hashes), then
<work>/done/<id>.json (sha256 of the npz, counts, sums, times), and prints one line
  SHARD <id> j=<j> t=<t> band=<b> cells=<n> computed=<n> skipped=<n> subpos=<n> zinv=<n> badp=<n>
        vsum=<verified sum, repr> ssum=<shadow sum> sha256=<hex>
A shard with a done record whose hash matches its npz is not run again (resume).  The manifest records for every
selected level its number of columns n_cols and cells n_cells (task H1); vp_sum.py checks that the shards of the level
cover exactly these columns, and run_shard checks n_cols against column_edges.

Modes (from verified_proto; every run under nice -n 15, PYTHONDONTWRITEBYTECODE=1):
  python3 vp_run.py plan   --work W [--band 0.1] [--kind aligned] [--skip-eps 0] [--audit 50] [--nq 2]
                                   [--refine-sing 1] [--levels t1,t2] (default: the 150 levels of G1)
  python3 vp_run.py shard ID --work W          one shard (NUMBA_NUM_THREADS as set; the kernels are serial)
  python3 vp_run.py run    --work W --workers N [--levels t1,t2] [--bands b1,b2] [--max M]
                                   N worker processes with NUMBA_NUM_THREADS=1, largest shards first, resume
  python3 vp_run.py status --work W
  python3 vp_run.py test   [--n N] [--seed S]   unit tests of the driver; last line 'total failures: K'
  python3 vp_run.py replay                       A5 slice with plain boxes through the driver kernels, compared
                                                  sub-cell by sub-cell with vp_slice_values.npz
  python3 vp_run.py shadowcheck --work W --level T --col I   shadow quadrature NQ against Gauss 4 x 2 on a column
Numba cache: verified_proto/numba_cache (set by vp_tables/vp_cells).  After a change of vp_main.py, vp_cells.py,
vp_tables.py or their dependencies delete numba_cache/verified_proto_*/vp_run.* as well.
"""
import argparse
import hashlib
import json
import math
import os
import socket
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
os.environ.setdefault('NUMBA_CACHE_DIR', os.path.join(HERE, 'numba_cache'))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
import vp_tables as VP  # noqa: E402  (sets NUMBA_CACHE_DIR, imports cert/verified.py)
import vp_main as VM  # noqa: E402
import vp_cells as VC  # noqa: E402
import vp_interval as VI  # noqa: E402
_VN_DIR = os.path.normpath(os.path.join(HERE, '..', 'verify_numbers'))
if _VN_DIR not in sys.path:
    sys.path.insert(1, _VN_DIR)
import vn_core as VN  # noqa: E402
from numba import njit  # noqa: E402

KAPPA = VM.KAPPA
C = VM.C
PI = math.pi
NOUT = VM.NOUT
NINFO_C = VC.NINFO_C
NP = VC.NP
NDIV = 100.0
RMAX = 2.3
HPHI = 0.01
NBINS = 64
H1 = 0.0025
TUNIT = 1600
G1_SPEC = ((32, 1), (96, 2), (240, 4), (480, 8), (800, 16))   # (end, step) in units of 1/1600
COL_CAP = 60000                                              # largest column: 44,867 cells (README_A6)
FORMAT_VERSION = 1

# sub-cell flags
F_OK = 0          # L computed (may be <= 0)
F_T00 = 1         # T00+ > 1 (value 0, Theorem 10)
F_NONFIN = 2      # L not finite
F_ZINV = 3        # Z_k invalid: invalid far or bonus box (D2), non-finite or negative-upper table value, no hull,
#                   box does not contain the hull, empty phi range
F_MAININV = 4     # main bounds not finite or an upper main bound negative
F_BADP = 5        # cell failed its structure check (INFO_BADP) or hull
F_SKIP = 6        # skipped by the floating-point pre-selection

# cell classes
CL_SKIP = 0
CL_BAD = 1
CL_TRIV = 2
CL_PEANO = 3
CL_GRAD = 4
CL_FB1 = 5
CL_FB2 = 6
CL_DROP3 = 7
CL_CORNER = 8
NCLS = 9
CLS_NAMES = ['skipped', 'bad', 'trivial', 'peano', 'gradient', 'fallback1', 'twostate', 'threestate', 'corner']
# per-class aggregates
CA_N = 0          # cells
CA_SUBPOS = 1     # sub-cells with verified L > 0
CA_VER = 2        # sum of positive verified L (floating point)
CA_SH = 3         # sum of positive shadow L
CA_MSH = 4        # accurate int rho G over the sub-cells (all cells of the class)
CA_MVER = 5       # M- over the sub-cells of bounded cells
CA_MSHC = 6       # accurate int rho G over the sub-cells of bounded cells
CA_SHB = 7        # positive shadow L over bounded cells
NCA = 8
CA_NAMES = ['cells', 'subpos', 'ver', 'shadow', 'M_acc', 'M_ver', 'M_acc_bounded', 'shadow_bounded']
# per-column aggregates
AG_N = 0
AG_NCOMP = 1
AG_NSKIP = 2
AG_NPOS = 3
AG_VER = 4        # sequential round-down sum of the positive verified L of the column
AG_SH = 5
AG_MSH = 6
AG_NROWS = 7
AG_NBOX = 8
AG_BOXINV = 9     # boxes with the far or bonus invalid flag
AG_SUBT00 = 10
AG_SUBZINV = 11
AG_SUBNF = 12     # sub-cells with F_NONFIN or F_MAININV
AG_NBADP = 13     # cells with F_BADP
AG_AUDN = 14      # audited skipped cells
AG_AUDVER = 15    # positive verified L of audited skipped cells (not summed)
AG_AUDPOS = 16
AG_SKSHPOS = 17   # positive shadow L of skipped cells
AG_SKSHNEG = 18   # sum of -min(0, shadow L) over skipped cells
AG_USTEPS = 19    # u steps evaluated, summed over boxes
AG_EARLY = 20     # boxes with an early-stop remainder
AG_FALLB = 21     # mean-value fallbacks of the tables
AG_HULLDIFF = 22  # rows whose pieces have different (r3, s) hulls
AG_BINS = 23      # sum over sub-cells of the number of phi bins in Z_k (bounded cells)
NAG = 24
AG_NAMES = ['cells', 'computed', 'skipped', 'subpos', 'ver_dn', 'shadow', 'M_acc', 'rows', 'boxes', 'box_invalid',
            'sub_T00gt1', 'sub_zinv', 'sub_nonfinite', 'cells_badp', 'audit_cells', 'audit_ver', 'audit_subpos',
            'skip_shadow_pos', 'skip_shadow_neg', 'u_steps', 'early_stop', 'mv_fallbacks', 'rows_hull_differ',
            'bins_used']
CODE_FILES = ['vp_run.py', 'vp_cells.py', 'vp_main.py', 'vp_tables.py', 'vp_interval.py', 'vp_poisson.py',
              'vp_geom_lens.py', 'vp_geom_tri.py', '../../cert/verified.py', '../verify_numbers/vn_core.py']


# ================================================================================================ verified L_k
@njit(cache=True)
def lk_verified(o, tmax, tmin, pmin, tau):
    """L_k of Proposition 9 with outward rounding (the rule of vp_slice.lk_verified).  o: the 13 main bounds of the
    sub-cell (vp_main column order); tmax = T00+, IQ10+, IQ01+, IQ11+; tmin = K00-, K10-, K01-, K11-;
    pmin = Psi_all-, Psi_B2-, Psi_B3-, Psi_B23-; tau.  Returns (L, flag): flag F_T00 if T00+ > 1 or NaN (value 0),
    F_NONFIN if L is not finite (value 0)."""
    T00 = tmax[0]
    if not (T00 <= 1.0):
        return 0.0, F_T00
    a = VI.dn(1.0 - T00)
    if a < 0.0:
        a = 0.0              # 1 - T00 >= 1 - T00+ >= 0 for every configuration of the sub-cell
    pos = VI.dn(a * o[VM.OUT_M])
    pos = VI.dn(pos + VI.dn(tmin[0] * o[VM.OUT_W00]))
    pos = VI.dn(pos + VI.dn(tmin[1] * o[VM.OUT_W10]))
    pos = VI.dn(pos + VI.dn(tmin[2] * o[VM.OUT_W01]))
    pos = VI.dn(pos + VI.dn(tmin[3] * o[VM.OUT_W11]))
    pos = VI.dn(pos + VI.dn(pmin[0] * o[VM.OUT_IALL]))
    pos = VI.dn(pos + VI.dn(pmin[1] * o[VM.OUT_IB2]))
    pos = VI.dn(pos + VI.dn(pmin[2] * o[VM.OUT_IB3]))
    pos = VI.dn(pos + VI.dn(pmin[3] * o[VM.OUT_IB23]))
    neg = VI.up(tmax[1] * o[VM.OUT_V10])
    neg = VI.up(neg + VI.up(tmax[2] * o[VM.OUT_V01]))
    neg = VI.up(neg + VI.up(tmax[3] * o[VM.OUT_V11]))
    neg = VI.up(neg + VI.up(tau * o[VM.OUT_D]))
    L = VI.dn(VI.dn(pos - neg) * 0.5)
    if not np.isfinite(L):
        return 0.0, F_NONFIN
    return L, F_OK


@njit(cache=True)
def main_row_ok(o):
    """the 13 main bounds are usable: all finite, upper bounds (V_ab+, D+) >= 0.  Negative lower bounds are valid
    (every integrand is >= 0) and are kept."""
    for j in range(NOUT):
        if not np.isfinite(o[j]):
            return False
    for j in (VM.OUT_V10, VM.OUT_V01, VM.OUT_V11, VM.OUT_D):
        if o[j] < 0.0:
            return False
    return True


@njit(cache=True)
def lk_float(A, tmx, tmn, pmn, tau):
    """floating-point L_k (the shadow): A = accurate integrals of rho, rho G, rho v_ab(00) (4), rho Ebar v_ab (3);
    the I_X integrands equal the v_ab(00) integrands; T00+ > 1 gives 0"""
    if not (tmx[0] <= 1.0):
        return 0.0
    v = (1.0 - tmx[0]) * A[1]
    for j in range(4):
        v += (tmn[j] + pmn[j]) * A[2 + j]
    for j in range(3):
        v -= tmx[1 + j] * A[6 + j]
    v -= tau * A[0]
    return 0.5 * v


@njit(cache=True)
def dn_sum(x):
    """sum of the entries of x with rounding down after each addition (fixed order)"""
    s = 0.0
    for i in range(x.shape[0]):
        s = VI.dn(s + x[i])
    return s


# ================================================================================================ Z_k
@njit(cache=True)
def gather_z(hb, box, edges, tab, tinfo, psi, pinfo, tmx, tmn, pmn):
    """table extremes over Z_k = box x (bins meeting the phi range of the hull hb (6,)); tab (nb, 8), tinfo (8),
    psi (nb, 4), pinfo (4) of the box.  Returns (ok, tau, nbins); ok = False means L_k = 0 (D2 and the checks of the
    module docstring)."""
    nb = edges.shape[0] - 1
    if not (tinfo[5] == 0.0 and pinfo[1] == 0.0):
        return False, 0.0, 0
    slo = hb[2] if hb[2] > 0.0 else 0.0
    if not (box[0] <= hb[0] and box[1] >= hb[1] and box[2] <= slo and box[3] >= hb[3]):
        return False, 0.0, 0
    phl = hb[4] if hb[4] > 0.0 else 0.0
    phh = hb[5] if hb[5] < edges[nb] else edges[nb]
    if not (phl <= phh):
        return False, 0.0, 0
    for j in range(4):
        tmx[j] = -np.inf
        tmn[j] = np.inf
        pmn[j] = np.inf
    nbin = 0
    for b in range(nb):
        if edges[b] <= phh and edges[b + 1] >= phl:
            nbin += 1
            for j in range(4):
                v = tab[b, j]
                if not (np.isfinite(v) and v >= 0.0):
                    return False, 0.0, 0
                if v > tmx[j]:
                    tmx[j] = v
                v = tab[b, 4 + j]
                if not np.isfinite(v):
                    return False, 0.0, 0
                if v < 0.0:
                    v = 0.0            # K_ab >= 0, so 0 is a valid lower bound
                if v < tmn[j]:
                    tmn[j] = v
                v = psi[b, j]
                if not np.isfinite(v):
                    return False, 0.0, 0
                if v < 0.0:
                    v = 0.0            # Psi_X >= 0
                if v < pmn[j]:
                    pmn[j] = v
    if nbin == 0:
        return False, 0.0, 0
    tau = tinfo[0]
    if not (np.isfinite(tau) and tau >= 0.0):
        return False, 0.0, 0
    return True, tau, nbin


# ================================================================================================ shadow integrals
@njit(cache=True)
def fl_true_vals(r3, s, phi, t, out, par, Jt):
    """the nine integrands rho, rho G, rho v_ab(00), rho Ebar v_ab with the true counts (vn_core.setup, floating
    point); 0 where w2 <= 0 or w3 <= 0 (rho always where r2 > 0); as test_vp_main.true_vals"""
    r2 = r3 - s
    for q in range(9):
        out[q] = 0.0
    if r2 <= 0.0:
        return
    rho = 4.0 * PI * PI * r3 * r2 ** 3 * math.exp(-PI * r3 * r3)
    out[0] = rho
    if not VN.setup(r2, r3, phi, t, par, Jt):
        return
    out[1] = rho * par[11]
    out[2] = rho * Jt[0, 0, 0, 0]
    out[3] = rho * (Jt[1, 0, 0, 0] - Jt[0, 0, 0, 0])
    out[4] = rho * (Jt[0, 1, 0, 0] - Jt[0, 0, 0, 0])
    out[5] = rho * (Jt[1, 1, 0, 0] - Jt[1, 0, 0, 0] - Jt[0, 1, 0, 0] + Jt[0, 0, 0, 0])
    e10 = 0.0
    e01 = 0.0
    e11 = 0.0
    for ii in range(4):
        i2 = 1 if (ii == 1 or ii == 3) else 0
        i3 = 1 if (ii == 2 or ii == 3) else 0
        p = par[7 + ii]
        e10 += p * (Jt[1, 0, i2, i3] - Jt[0, 0, i2, i3])
        e01 += p * (Jt[0, 1, i2, i3] - Jt[0, 0, i2, i3])
        e11 += p * (Jt[1, 1, i2, i3] - Jt[1, 0, i2, i3] - Jt[0, 1, i2, i3] + Jt[0, 0, i2, i3])
    out[6] = rho * e10
    out[7] = rho * e01
    out[8] = rho * e11


@njit(cache=True)
def fl_vals_k(r3, s, phi, t, k2, k3, out):
    """the nine integrands with forced counts (k2, k3), floating point (as test_vp_main.vals_k)"""
    r2 = r3 - s
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    rho = 4.0 * PI * PI * r3 * r2 ** 3 * math.exp(-PI * r3 * r3)
    p2x = r2 * math.cos(phi)
    p2y = r2 * math.sin(phi)
    d23 = math.sqrt((p2x - r3) ** 2 + p2y ** 2)
    cx = np.empty(3)
    cy = np.empty(3)
    rr = np.empty(3)
    cx[0] = p2x
    cy[0] = p2y
    rr[0] = w2
    cx[1] = r3
    cy[1] = 0.0
    rr[1] = w3
    cx[2] = 0.0
    cy[2] = 0.0
    rr[2] = r3
    b2o = VN.lens(r2, r3, w2)
    b3o = VN.lens(r3, r3, w3)
    b23 = VN.lens(d23, w2, w3)
    b23o = VN.inter_area(cx, cy, rr, 3)
    U = b23 - b23o
    a2 = PI * w2 * w2 - b2o - U
    a3 = PI * w3 * w3 - b3o - U
    U = max(U, 0.0)
    a2 = max(a2, 0.0)
    a3 = max(a3, 0.0)
    rr[2] = r2
    d1 = PI * r2 * r2
    q2 = VN.lens(r2, r2, w2)
    q3 = VN.lens(r3, r2, w3)
    q23 = VN.inter_area(cx, cy, rr, 3)
    pis = np.empty(4)
    pis[3] = q23 / d1
    pis[1] = (q2 - q23) / d1
    pis[2] = (q3 - q23) / d1
    pis[0] = 1.0 - pis[1] - pis[2] - pis[3]
    m2 = 3 - k2
    m3 = 3 - k3
    G = 0.0
    e10 = 0.0
    e01 = 0.0
    e11 = 0.0
    for ii in range(4):
        i2 = 1 if (ii == 1 or ii == 3) else 0
        i3 = 1 if (ii == 2 or ii == 3) else 0
        j00 = VN.Jfun(m2 - i2, m3 - i3, a2, a3, U)
        j10 = VN.Jfun(m2 - i2 - 1, m3 - i3, a2, a3, U)
        j01 = VN.Jfun(m2 - i2, m3 - i3 - 1, a2, a3, U)
        j11 = VN.Jfun(m2 - i2 - 1, m3 - i3 - 1, a2, a3, U)
        G += pis[ii] * j00
        e10 += pis[ii] * (j10 - j00)
        e01 += pis[ii] * (j01 - j00)
        e11 += pis[ii] * (j11 - j10 - j01 + j00)
        if ii == 0:
            out[2] = rho * j00
            out[3] = rho * (j10 - j00)
            out[4] = rho * (j01 - j00)
            out[5] = rho * (j11 - j10 - j01 + j00)
    out[0] = rho
    out[1] = rho * G
    out[6] = rho * e10
    out[7] = rho * e01
    out[8] = rho * e11


@njit(cache=True)
def fl_vals_p(P, r3, s, ph, t, vals, par, Jt):
    """fl_true_vals, except where a membership function (r2 - w2, r3 - w3, d23 - w2, d23 - w3) is within 1e-11 of 0
    and the aligned cell P states that membership: there the stated (certified) status is used (as
    test_vp_main.true_vals_p).  Returns 1 if the stated status was used."""
    r2 = r3 - s
    w2 = (r2 - C - t) / KAPPA - r3
    w3 = (r3 - C - t) / KAPPA - r3
    if r2 <= 0.0 or w2 <= 0.0 or w3 <= 0.0:
        fl_true_vals(r3, s, ph, t, vals, par, Jt)
        return 0
    d23 = math.sqrt(max(r2 * r2 + r3 * r3 - 2.0 * r2 * r3 * math.cos(ph), 0.0))
    f0 = r2 - w2
    f1 = r3 - w3
    f2 = d23 - w2
    f3 = d23 - w3
    st0 = P[VC.P_O2]
    st1 = P[VC.P_O3]
    st2 = P[VC.P_P32]
    st3 = P[VC.P_P23]
    aligned = P[VC.P_KIND] == VC.KIND_ALIGNED
    amb = False
    m0 = 1 if f0 <= 0.0 else 0
    m1 = 1 if f1 <= 0.0 else 0
    m2 = 1 if f2 <= 0.0 else 0
    m3 = 1 if f3 <= 0.0 else 0
    if aligned:
        if abs(f0) < 1e-11 and (st0 == 0.0 or st0 == 1.0):
            if m0 != int(st0):
                amb = True
            m0 = int(st0)
        if abs(f1) < 1e-11 and (st1 == 0.0 or st1 == 1.0):
            if m1 != int(st1):
                amb = True
            m1 = int(st1)
        if abs(f2) < 1e-11 and (st2 == 0.0 or st2 == 1.0):
            if m2 != int(st2):
                amb = True
            m2 = int(st2)
        if abs(f3) < 1e-11 and (st3 == 0.0 or st3 == 1.0):
            if m3 != int(st3):
                amb = True
            m3 = int(st3)
    if not amb:
        fl_true_vals(r3, s, ph, t, vals, par, Jt)
        return 0
    fl_vals_k(r3, s, ph, t, m0 + m2, m1 + m3, vals)
    return 1


@njit(cache=True)
def _ins_sort(a, n):
    for i in range(1, n):
        v = a[i]
        j = i - 1
        while j >= 0 and a[j] > v:
            a[j + 1] = a[j]
            j -= 1
        a[j + 1] = v


@njit(cache=True)
def shadow_ubox(P, ua, xg, wg, nsub, out):
    """accurate floating-point integrals of the nine integrands over the image of the u-box ua (3, 2) of cell P:
    int F(x(u)) Jac(u) du by tensor Gauss-Legendre in u (nsub subdivisions per direction), u3 cut where phi crosses
    phi2* or phi3* (as test_vp_main.ref_ubox).  Plain boxes (KIND_PLAIN) use the same map (xmap_fl)."""
    t = P[VC.P_T]
    nq = xg.shape[0]
    vals = np.empty(9)
    par = np.empty(15)
    Jt = np.empty((2, 2, 2, 2))
    cuts = np.empty(4)
    for q in range(9):
        out[q] = 0.0
    for a in range(nsub):
        l1 = ua[0, 0] + (ua[0, 1] - ua[0, 0]) * a / nsub
        h1 = ua[0, 0] + (ua[0, 1] - ua[0, 0]) * (a + 1) / nsub
        for i in range(nq):
            u1 = l1 + 0.5 * (h1 - l1) * (xg[i] + 1.0)
            w1 = 0.5 * (h1 - l1) * wg[i]
            for b in range(nsub):
                l2 = ua[1, 0] + (ua[1, 1] - ua[1, 0]) * b / nsub
                h2 = ua[1, 0] + (ua[1, 1] - ua[1, 0]) * (b + 1) / nsub
                for j in range(nq):
                    u2 = l2 + 0.5 * (h2 - l2) * (xg[j] + 1.0)
                    w2 = 0.5 * (h2 - l2) * wg[j]
                    r3, s, pa, J0 = VC.xmap_fl(P, u1, u2, ua[2, 0])
                    r3_, s_, pb, J1 = VC.xmap_fl(P, u1, u2, ua[2, 1])
                    cuts[0] = ua[2, 0]
                    cuts[1] = ua[2, 1]
                    m = 2
                    if pb > pa:
                        for which in (2, 3):
                            an = VC._fl_phistar(which, r3, s, t)
                            if pa < an < pb:
                                cuts[m] = ua[2, 0] + (an - pa) / (pb - pa) * (ua[2, 1] - ua[2, 0])
                                m += 1
                    _ins_sort(cuts, m)
                    for cc in range(m - 1):
                        for d in range(nsub):
                            l3 = cuts[cc] + (cuts[cc + 1] - cuts[cc]) * d / nsub
                            h3 = cuts[cc] + (cuts[cc + 1] - cuts[cc]) * (d + 1) / nsub
                            for k in range(nq):
                                u3 = l3 + 0.5 * (h3 - l3) * (xg[k] + 1.0)
                                w3 = 0.5 * (h3 - l3) * wg[k]
                                r3, s, ph, J = VC.xmap_fl(P, u1, u2, u3)
                                if J <= 0.0:
                                    continue
                                fl_vals_p(P, r3, s, ph, t, vals, par, Jt)
                                f = w1 * w2 * w3 * J
                                for q in range(9):
                                    out[q] += f * vals[q]


@njit(cache=True)
def shadow_cell(P, xg, wg, A):
    """A (4, 9): accurate integrals over the four sub-cells (u1 in [ir/2, (ir+1)/2], u2 in [js/2, (js+1)/2],
    row k = ir + 2 js); fallback cells use 2 subdivisions per direction"""
    ub = np.empty((3, 2))
    for i in range(3):
        ub[i, 0] = 0.0
        ub[i, 1] = 1.0
    RU = np.empty((5, 3, 2))
    W = np.empty((5, 3, 2))
    VC.region_uboxes(ub, RU, W)
    nsub = 1
    if P[VC.P_KIND] == VC.KIND_ALIGNED and P[VC.P_ALIGNED] == 0.0:
        nsub = 2
    o = np.empty(9)
    for k in range(4):
        shadow_ubox(P, RU[1 + k], xg, wg, nsub, o)
        for q in range(9):
            A[k, q] = o[q]


# ================================================================================================ column kernels
@njit(cache=True)
def hulls_column(PS, n, HB, OKH):
    hb = np.empty((5, 6))
    for c in range(n):
        ok = VC.subcell_hulls(PS[c], hb)
        OKH[c] = 1 if ok else 0
        for k in range(5):
            for j in range(6):
                HB[c, k, j] = hb[k, j] if ok else 0.0


@njit(cache=True)
def table_boxes(PS, n, HB, OKH, nrow, BOX, BOK):
    """BOX[4 row + k] = union over the phi pieces of the row of the (r3, s) hulls of sub-cell k, s_lo clamped at 0;
    BOK = 1 if the box is a valid table box.  Returns the number of rows whose pieces have different hulls."""
    for b in range(4 * nrow):
        BOX[b, 0] = np.inf
        BOX[b, 1] = -np.inf
        BOX[b, 2] = np.inf
        BOX[b, 3] = -np.inf
        BOK[b] = 0
    for c in range(n):
        if OKH[c] == 0:
            continue
        row = int(PS[c, VC.P_ROW])
        for k in range(4):
            b = 4 * row + k
            hb = HB[c, 1 + k]
            if hb[0] < BOX[b, 0]:
                BOX[b, 0] = hb[0]
            if hb[1] > BOX[b, 1]:
                BOX[b, 1] = hb[1]
            if hb[2] < BOX[b, 2]:
                BOX[b, 2] = hb[2]
            if hb[3] > BOX[b, 3]:
                BOX[b, 3] = hb[3]
    for b in range(4 * nrow):
        if BOX[b, 2] < 0.0:
            BOX[b, 2] = 0.0
        if np.isfinite(BOX[b, 0]) and np.isfinite(BOX[b, 1]) and np.isfinite(BOX[b, 2]) and np.isfinite(BOX[b, 3]) \
                and BOX[b, 0] < BOX[b, 1] and BOX[b, 2] < BOX[b, 3]:
            BOK[b] = 1
    ndiff = 0
    seen = np.zeros(nrow, np.int64)
    for c in range(n):
        if OKH[c] == 0:
            continue
        row = int(PS[c, VC.P_ROW])
        if seen[row] == 2:
            continue
        for k in range(4):
            b = 4 * row + k
            hb = HB[c, 1 + k]
            slo = hb[2] if hb[2] > 0.0 else 0.0
            if hb[0] != BOX[b, 0] or hb[1] != BOX[b, 1] or slo != BOX[b, 2] or hb[3] != BOX[b, 3]:
                seen[row] = 2
        if seen[row] == 2:
            ndiff += 1
        else:
            seen[row] = 1
    return ndiff


@njit(cache=True)
def tables_column(t, BOX, BOK, edges, ubase, h1, TAB, TINFO, PSI, PINFO):
    nb = edges.shape[0] - 1
    out = np.empty((nb, 8))
    info = np.zeros(8)
    ps = np.empty((nb, 4))
    inf2 = np.zeros(4)
    for b in range(BOX.shape[0]):
        for j in range(8):
            TINFO[b, j] = 0.0
        for j in range(4):
            PINFO[b, j] = 0.0
        if BOK[b] == 0:
            TINFO[b, 5] = 1.0
            PINFO[b, 1] = 1.0
            continue
        VP.far_tables(t, BOX[b, 0], BOX[b, 1], BOX[b, 2], BOX[b, 3], edges, ubase, out, info)
        VP.bonus_tables(t, BOX[b, 0], BOX[b, 1], BOX[b, 2], BOX[b, 3], edges, h1, ps, inf2)
        for bb in range(nb):
            for j in range(8):
                TAB[b, bb, j] = out[bb, j]
            for j in range(4):
                PSI[b, bb, j] = ps[bb, j]
        for j in range(8):
            TINFO[b, j] = info[j]
        for j in range(4):
            PINFO[b, j] = inf2[j]


@njit(cache=True)
def cell_class(info, kind_plain):
    if info[VC.INFO_BADP] == 1:
        return CL_BAD
    if info[VC.INFO_CORNER] == 1:
        return CL_CORNER
    tp = info[VM.INFO_TYPE]
    if tp == VM.T_ZERO or tp == VM.T_TRIVIAL:
        return CL_TRIV
    if tp == VM.T_COUNT2:
        return CL_FB2
    if tp == VM.T_DROP3:
        return CL_DROP3
    if info[VC.INFO_ALIGNED] == 0 and not kind_plain:
        return CL_FB1
    if tp == VM.T_PEANO:
        return CL_PEANO
    return CL_GRAD


@njit(cache=True)
def process_cells(PS, n, HB, OKH, BOX, TAB, TINFO, PSI, PINFO, edges, xg, wg, skip_on, skip_eps, audit_mod,
                  depth_count, refine_sing, corner_depth, LV, FLG, LS, MSH, MVER, CLS, AUD, NBIN):
    """per cell: Z_k, shadow, pre-selection, verified bounds and L_k.  Outputs per cell and sub-cell k:
    LV verified L (0 unless flag F_OK), FLG flags, LS shadow L, MSH accurate int rho G, MVER M- (bounded cells),
    CLS class, AUD verified L of audited skipped cells, NBIN number of phi bins of Z_k"""
    out = np.empty((5, NOUT))
    info = np.zeros(NINFO_C, np.int64)
    A = np.empty((4, 9))
    TMX = np.empty((4, 4))
    TMN = np.empty((4, 4))
    PMN = np.empty((4, 4))
    TAU = np.empty(4)
    ZOK = np.zeros(4, np.int64)
    kind_plain = False
    for c in range(n):
        P = PS[c]
        kind_plain = P[VC.P_KIND] == VC.KIND_PLAIN
        row = int(P[VC.P_ROW])
        for k in range(4):
            LV[c, k] = 0.0
            LS[c, k] = 0.0
            MSH[c, k] = 0.0
            MVER[c, k] = 0.0
            AUD[c, k] = 0.0
            FLG[c, k] = F_OK
            NBIN[c, k] = 0
            ZOK[k] = 0
        if OKH[c] == 1:
            for k in range(4):
                b = 4 * row + k
                ok, tau, nbin = gather_z(HB[c, 1 + k], BOX[b], edges, TAB[b], TINFO[b], PSI[b], PINFO[b], TMX[k],
                                         TMN[k], PMN[k])
                if ok:
                    ZOK[k] = 1
                    TAU[k] = tau
                    NBIN[c, k] = nbin
        # shadow
        shadow_cell(P, xg, wg, A)
        mx = -np.inf
        skip = True
        for k in range(4):
            MSH[c, k] = A[k, 1]
            if OKH[c] == 1 and ZOK[k] == 1:
                LS[c, k] = lk_float(A[k], TMX[k], TMN[k], PMN[k], TAU[k])
            if LS[c, k] > skip_eps * 0.5 * A[k, 1]:
                skip = False
        if OKH[c] == 0:
            for k in range(4):
                FLG[c, k] = F_BADP
            CLS[c] = CL_BAD
            continue
        if not skip_on:
            skip = False
        audit = False
        if skip:
            for k in range(4):
                FLG[c, k] = F_SKIP
            CLS[c] = CL_SKIP
            if audit_mod > 0 and c % audit_mod == audit_mod // 2:
                audit = True
            else:
                continue
        VC.cell_bounds_c_ref(P, depth_count, refine_sing, corner_depth, out, info)
        if not audit:
            CLS[c] = cell_class(info, kind_plain)
        if info[VC.INFO_BADP] == 1:
            if not audit:
                for k in range(4):
                    FLG[c, k] = F_BADP
            continue
        for k in range(4):
            o = out[1 + k]
            if not audit:
                MVER[c, k] = o[VM.OUT_M]
            if ZOK[k] == 0:
                if not audit:
                    FLG[c, k] = F_ZINV
                continue
            if not main_row_ok(o):
                if not audit:
                    FLG[c, k] = F_MAININV
                continue
            L, fl = lk_verified(o, TMX[k], TMN[k], PMN[k], TAU[k])
            if audit:
                if fl == F_OK and L > 0.0:
                    AUD[c, k] = L
                continue
            FLG[c, k] = fl
            if fl == F_OK:
                LV[c, k] = L


# ================================================================================================ levels, manifest
def g1_levels():
    """[(j, k_j, t_j)] for the 150 levels of G1, t_j = k_j/1600"""
    out = []
    k = 0
    for end, step in G1_SPEC:
        while k < end:
            k += step
            out.append(k)
    return [(j + 1, kk, kk / TUNIT) for j, kk in enumerate(out)]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''):
            h.update(blk)
    return h.hexdigest()


def code_hashes():
    return {f: sha256_file(os.path.normpath(os.path.join(HERE, f))) for f in CODE_FILES}


def level_columns(t, kind, band_w):
    """columns of level t: list of (i, band, r3lo, r3hi, n_cells, n_rows)"""
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    if kind == 'plain':
        ne = int(math.floor(RMAX * NDIV + 1e-9)) + 1
        for i in range(ne):
            E[i, 0] = E[i, 1] = i / NDIV
    else:
        ne = VC.column_edges(t, NDIV, RMAX, E, FS)
    PS = np.empty((COL_CAP, NP))
    cols = []
    for i in range(ne - 1):
        if kind == 'plain':
            n = VC.plain_column_cells(t, i, NDIV, PS)
        else:
            n = VC.column_cells(t, E, FS, i, NDIV, HPHI, PS)
        if n < 0:
            raise RuntimeError('column capacity exceeded: t %r column %d' % (t, i))
        nrow = int(PS[n - 1, VC.P_ROW]) + 1 if n > 0 else 0
        band = int(math.floor(E[i, 0] / band_w + 1e-9))
        cols.append((i, band, float(E[i, 0]), float(E[i + 1, 1]), int(n), nrow))
    return cols


def make_plan(work, band_w, kind, skip_eps, audit_mod, nq, refine_sing, levels_sel):
    os.makedirs(os.path.join(work, 'shards'), exist_ok=True)
    os.makedirs(os.path.join(work, 'done'), exist_ok=True)
    os.makedirs(os.path.join(work, 'logs'), exist_ok=True)
    mpath = os.path.join(work, 'manifest.json')
    if os.path.exists(mpath):
        raise SystemExit('manifest exists: %s (remove the work directory to plan again)' % mpath)
    levels = g1_levels()
    lev = []
    shards = []
    tprev = 0.0
    for j, k, t in levels:
        sel = levels_sel is None or any(t == x for x in levels_sel)
        lev.append(dict(j=j, k=k, t=repr(t), t_prev=repr(tprev), selected=sel))
        tprev = t
        if not sel:
            continue
        cols = level_columns(t, kind, band_w)
        # completeness (task H1, audit v3 F2 second half, audit v4 item 2): vp_sum.py checks that the shards of the
        # level cover the columns 0 .. n_cols - 1 and hold n_cells cells
        lev[-1]['n_cols'] = len(cols)
        lev[-1]['n_cells'] = sum(c[4] for c in cols)
        bands = sorted(set(c[1] for c in cols))
        for b in bands:
            cs = [c for c in cols if c[1] == b]
            sid = 'L%03d_B%02d' % (j, b)
            shards.append(dict(id=sid, j=j, t=repr(t), band=b, col_lo=cs[0][0], col_hi=cs[-1][0] + 1,
                               r3_lo=cs[0][2], r3_hi=cs[-1][3], n_cells=sum(c[4] for c in cs),
                               n_rows=sum(c[5] for c in cs), col_cells=[c[4] for c in cs],
                               col_rows=[c[5] for c in cs], col_r3lo=[c[2] for c in cs],
                               col_r3hi=[c[3] for c in cs]))
    params = dict(kind=kind, ndiv=NDIV, rmax=RMAX, hphi=HPHI, nbins=NBINS, h1=H1, ugrid='vp_tables.default_ugrid',
                  band_w=band_w, skip_eps=skip_eps, audit_mod=audit_mod, nq=nq, depth_count=1,
                  refine_sing=refine_sing, corner_depth=2, format=FORMAT_VERSION)
    man = dict(created=time.strftime('%Y-%m-%d %H:%M:%S %Z'), grid='G1 (DESIGN 3.3), t_j = k_j/1600',
               levels=lev, params=params, code=code_hashes(), shards=shards)
    tmp = mpath + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(man, f, indent=1)
    os.replace(tmp, mpath)
    ncell = sum(s['n_cells'] for s in shards)
    nbox = 4 * sum(s['n_rows'] for s in shards)
    print('manifest %s: %d levels (%d selected), %d shards, %d cells, %d table boxes' % (
        mpath, len(lev), sum(1 for x in lev if x['selected']), len(shards), ncell, nbox))
    return man


def load_manifest(work):
    with open(os.path.join(work, 'manifest.json')) as f:
        return json.load(f)


def check_code(man, force=False):
    cur = code_hashes()
    bad = [f for f in CODE_FILES if man['code'].get(f) != cur[f]]
    if bad and not force:
        raise SystemExit('code changed since the manifest was written: %s' % ', '.join(bad))
    return bad


# ================================================================================================ one shard
def shard_paths(work, sid):
    return (os.path.join(work, 'shards', sid + '.npz'), os.path.join(work, 'done', sid + '.json'),
            os.path.join(work, 'logs', sid + '.log'))


def done_valid(work, sid):
    npz, done, _ = shard_paths(work, sid)
    if not (os.path.exists(npz) and os.path.exists(done)):
        return False
    try:
        with open(done) as f:
            rec = json.load(f)
        return rec.get('sha256') == sha256_file(npz)
    except (OSError, ValueError):
        return False


def uptime():
    try:
        return subprocess.run(['uptime'], capture_output=True, text=True).stdout.strip()
    except OSError:
        return '?'


def run_shard(work, sid, man=None, verbose=True):
    if man is None:
        man = load_manifest(work)
    check_code(man)
    sh = [s for s in man['shards'] if s['id'] == sid]
    if len(sh) != 1:
        raise SystemExit('shard %s not in the manifest' % sid)
    sh = sh[0]
    prm = man['params']
    npz_path, done_path, log_path = shard_paths(work, sid)
    t = float(sh['t'])
    assert repr(t) == sh['t']
    kind = prm['kind']
    tw0 = time.time()
    up0 = uptime()
    logf = open(log_path, 'w')

    def log(s):
        logf.write(s + '\n')
        logf.flush()

    log('shard %s, level j %d, t %s, band %d, columns %d..%d, start %s, host %s, NUMBA_NUM_THREADS %s' % (
        sid, sh['j'], sh['t'], sh['band'], sh['col_lo'], sh['col_hi'] - 1, time.strftime('%Y-%m-%d %H:%M:%S %Z'),
        socket.gethostname(), os.environ.get('NUMBA_NUM_THREADS', '?')))
    log('uptime before: %s' % up0)
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    if kind == 'plain':
        ne = int(math.floor(RMAX * NDIV + 1e-9)) + 1
        for i in range(ne):
            E[i, 0] = E[i, 1] = i / NDIV
    else:
        ne = VC.column_edges(t, NDIV, RMAX, E, FS)
    lv = [x for x in man['levels'] if x['j'] == sh['j']]
    if len(lv) == 1 and 'n_cols' in lv[0] and ne - 1 != lv[0]['n_cols']:
        raise RuntimeError('level %d: %d columns, manifest %d' % (sh['j'], ne - 1, lv[0]['n_cols']))
    col_r3 = np.array([[E[i, 0], E[i + 1, 1]] for i in range(sh['col_lo'], sh['col_hi'])])
    if not (np.array_equal(col_r3[:, 0], np.array(sh['col_r3lo'])) and
            np.array_equal(col_r3[:, 1], np.array(sh['col_r3hi']))):
        raise RuntimeError('column edges differ from the manifest')
    edges = VP.phi_bin_edges(NBINS)
    ubase = VP.default_ugrid()
    xg, wg = np.polynomial.legendre.leggauss(int(prm['nq']))
    PS = np.empty((COL_CAP, NP))
    ncol = sh['col_hi'] - sh['col_lo']
    AGG = np.zeros((ncol, NAG))
    CAG = np.zeros((NCLS, NCA))
    lpos = []
    masks = []
    tm = np.zeros(3)
    for q, i in enumerate(range(sh['col_lo'], sh['col_hi'])):
        a0 = time.time()
        if kind == 'plain':
            n = VC.plain_column_cells(t, i, NDIV, PS)
        else:
            n = VC.column_cells(t, E, FS, i, NDIV, HPHI, PS)
        if n != sh['col_cells'][q]:
            raise RuntimeError('column %d: %d cells, manifest %d' % (i, n, sh['col_cells'][q]))
        nrow = int(PS[n - 1, VC.P_ROW]) + 1 if n > 0 else 0
        if nrow != sh['col_rows'][q]:
            raise RuntimeError('column %d: %d rows, manifest %d' % (i, nrow, sh['col_rows'][q]))
        P = PS[:n]
        HB = np.empty((n, 5, 6))
        OKH = np.zeros(n, np.int64)
        hulls_column(P, n, HB, OKH)
        BOX = np.empty((4 * nrow, 4))
        BOK = np.zeros(4 * nrow, np.int64)
        ndiff = table_boxes(P, n, HB, OKH, nrow, BOX, BOK)
        a1 = time.time()
        TAB = np.zeros((4 * nrow, NBINS, 8))
        TINFO = np.zeros((4 * nrow, 8))
        PSI = np.zeros((4 * nrow, NBINS, 4))
        PINFO = np.zeros((4 * nrow, 4))
        tables_column(t, BOX, BOK, edges, ubase, H1, TAB, TINFO, PSI, PINFO)
        a2 = time.time()
        LV = np.zeros((n, 4))
        FLG = np.zeros((n, 4), np.int64)
        LS = np.zeros((n, 4))
        MSH = np.zeros((n, 4))
        MVER = np.zeros((n, 4))
        CLS = np.zeros(n, np.int64)
        AUD = np.zeros((n, 4))
        NBIN = np.zeros((n, 4), np.int64)
        process_cells(P, n, HB, OKH, BOX, TAB, TINFO, PSI, PINFO, edges, xg, wg, prm['skip_eps'] >= 0.0,
                      float(max(prm['skip_eps'], 0.0)), int(prm['audit_mod']), int(prm['depth_count']),
                      int(prm['refine_sing']), int(prm['corner_depth']), LV, FLG, LS, MSH, MVER, CLS, AUD, NBIN)
        a3 = time.time()
        tm += (a1 - a0, a2 - a1, a3 - a2)
        pos = (FLG == F_OK) & (LV > 0.0)
        posf = pos.ravel()
        lp = LV.ravel()[posf]
        lpos.append(lp)
        masks.append(posf)
        skipped = CLS == CL_SKIP
        am = int(prm['audit_mod'])
        audited = skipped & (np.arange(n) % am == am // 2) if am > 0 else np.zeros(n, bool)
        lsp = np.maximum(LS, 0.0)
        ag = AGG[q]
        ag[AG_N] = n
        ag[AG_NSKIP] = skipped.sum()
        ag[AG_NBADP] = np.sum(FLG[:, 0] == F_BADP)
        ag[AG_NCOMP] = np.sum((CLS != CL_SKIP) & (OKH == 1))
        ag[AG_NPOS] = lp.size
        ag[AG_VER] = dn_sum(lp)
        ag[AG_SH] = lsp.sum()
        ag[AG_MSH] = MSH.sum()
        ag[AG_NROWS] = nrow
        ag[AG_NBOX] = int(BOK.sum())
        ag[AG_BOXINV] = int(np.sum((BOK == 1) & ((TINFO[:, 5] != 0.0) | (PINFO[:, 1] != 0.0))))
        ag[AG_SUBT00] = np.sum(FLG == F_T00)
        ag[AG_SUBZINV] = np.sum(FLG == F_ZINV)
        ag[AG_SUBNF] = np.sum((FLG == F_NONFIN) | (FLG == F_MAININV))
        ag[AG_AUDN] = audited.sum()
        ag[AG_AUDVER] = AUD.sum()
        ag[AG_AUDPOS] = np.sum(AUD > 0.0)
        ag[AG_SKSHPOS] = lsp[skipped].sum()
        ag[AG_SKSHNEG] = np.maximum(-LS[skipped], 0.0).sum()
        ag[AG_USTEPS] = TINFO[:, 1].sum()
        ag[AG_EARLY] = np.sum(TINFO[:, 3] > 0.0)
        ag[AG_FALLB] = TINFO[:, 4].sum() + PINFO[:, 2].sum()
        ag[AG_HULLDIFF] = ndiff
        bounded = ~skipped & (CLS != CL_BAD)
        ag[AG_BINS] = NBIN[bounded].sum()
        for cl in range(NCLS):
            m = CLS == cl
            if not np.any(m):
                continue
            ca = CAG[cl]
            ca[CA_N] += m.sum()
            ca[CA_SUBPOS] += pos[m].sum()
            ca[CA_VER] += LV[m][pos[m]].sum()
            ca[CA_SH] += lsp[m].sum()
            ca[CA_MSH] += MSH[m].sum()
            mb = m & bounded
            ca[CA_MVER] += MVER[mb].sum()
            ca[CA_MSHC] += MSH[mb].sum()
            ca[CA_SHB] += lsp[mb].sum()
        log('column %d: cells %d, rows %d, boxes %d (invalid %d), hull rows differing %d, skipped %d, bounded %d, '
            'sub-cells with L > 0 %d, verified %.6e, shadow %.6e, audit %d cells (%.3e), T00+ > 1 %d, Z_k invalid %d,'
            ' times hull %.1f s, tables %.1f s, cells %.1f s' % (
                i, n, nrow, ag[AG_NBOX], ag[AG_BOXINV], ndiff, ag[AG_NSKIP], int(bounded.sum()), lp.size,
                ag[AG_VER], ag[AG_SH], ag[AG_AUDN], ag[AG_AUDVER], ag[AG_SUBT00], ag[AG_SUBZINV], a1 - a0, a2 - a1,
                a3 - a2))
    Lpos = np.concatenate(lpos) if lpos else np.zeros(0)
    mask = np.concatenate(masks) if masks else np.zeros(0, bool)
    vsum = dn_sum(Lpos)
    ssum = float(AGG[:, AG_SH].sum())
    counts = dict(n_cells=int(AGG[:, AG_N].sum()), n_sub=int(mask.size), n_pos=int(Lpos.size),
                  n_skipped=int(AGG[:, AG_NSKIP].sum()), n_badp=int(AGG[:, AG_NBADP].sum()),
                  n_rows=int(AGG[:, AG_NROWS].sum()), n_boxes=int(AGG[:, AG_NBOX].sum()),
                  n_box_invalid=int(AGG[:, AG_BOXINV].sum()), n_sub_t00=int(AGG[:, AG_SUBT00].sum()),
                  n_sub_zinv=int(AGG[:, AG_SUBZINV].sum()), n_sub_nonfinite=int(AGG[:, AG_SUBNF].sum()),
                  n_audit=int(AGG[:, AG_AUDN].sum()), n_audit_pos=int(AGG[:, AG_AUDPOS].sum()),
                  n_rows_hull_differ=int(AGG[:, AG_HULLDIFF].sum()))
    counts['n_computed'] = int(AGG[:, AG_NCOMP].sum())
    meta = dict(id=sid, j=sh['j'], t=sh['t'], band=sh['band'], col_lo=sh['col_lo'], col_hi=sh['col_hi'],
                params=prm, code=man['code'], counts=counts, vsum=repr(vsum), ssum=repr(ssum),
                format=FORMAT_VERSION, ag_names=AG_NAMES, ca_names=CA_NAMES, cls_names=CLS_NAMES)
    tmp = npz_path + '.tmp.npz'
    np.savez_compressed(tmp, meta=np.array(json.dumps(meta, sort_keys=True)), Lpos=Lpos,
                        mask=np.packbits(mask), col_idx=np.arange(sh['col_lo'], sh['col_hi'], dtype=np.int64),
                        col_r3=col_r3, col_agg=AGG, cls_agg=CAG, vsum=np.array([vsum]), ssum=np.array([ssum]))
    os.replace(tmp, npz_path)
    hx = sha256_file(npz_path)
    tw = time.time() - tw0
    up1 = uptime()
    rec = dict(id=sid, j=sh['j'], t=sh['t'], band=sh['band'], sha256=hx, counts=counts, vsum=repr(vsum),
               ssum=repr(ssum), wall_s=tw, t_hull_s=tm[0], t_tables_s=tm[1], t_cells_s=tm[2],
               host=socket.gethostname(), end=time.strftime('%Y-%m-%d %H:%M:%S %Z'), uptime_before=up0,
               uptime_after=up1, numba_threads=os.environ.get('NUMBA_NUM_THREADS', '?'))
    tmpd = done_path + '.tmp'
    with open(tmpd, 'w') as f:
        json.dump(rec, f, indent=1)
    os.replace(tmpd, done_path)
    line = ('SHARD %s j=%d t=%s band=%d cells=%d computed=%d skipped=%d subpos=%d zinv=%d badp=%d vsum=%r ssum=%r '
            'sha256=%s' % (sid, sh['j'], sh['t'], sh['band'], counts['n_cells'], counts['n_computed'],
                           counts['n_skipped'], counts['n_pos'], counts['n_sub_zinv'], counts['n_badp'], vsum, ssum,
                           hx))
    log('times: hulls %.1f s, tables %.1f s, cells %.1f s, wall %.1f s' % (tm[0], tm[1], tm[2], tw))
    log('uptime after: %s' % up1)
    log(line)
    logf.close()
    if verbose:
        print(line, flush=True)
    return line


# ================================================================================================ parallel runner
def _worker(arg):
    work, sid = arg
    try:
        return run_shard(work, sid, verbose=False)
    except Exception as e:  # noqa: BLE001  (reported, the shard stays pending)
        return 'ERROR %s %s: %s' % (sid, type(e).__name__, e)


def warmup():
    """compile (or load from the cache) every kernel once in this process, so that the workers find the cache"""
    t = 0.06
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    ne = VC.column_edges(t, NDIV, RMAX, E, FS)
    PS = np.empty((COL_CAP, NP))
    n = VC.column_cells(t, E, FS, 100, NDIV, HPHI, PS)
    n = min(n, 3)
    P = PS[:n]
    HB = np.empty((n, 5, 6))
    OKH = np.zeros(n, np.int64)
    hulls_column(P, n, HB, OKH)
    nrow = int(P[n - 1, VC.P_ROW]) + 1
    BOX = np.empty((4 * nrow, 4))
    BOK = np.zeros(4 * nrow, np.int64)
    table_boxes(P, n, HB, OKH, nrow, BOX, BOK)
    edges = VP.phi_bin_edges(NBINS)
    ubase = VP.default_ugrid()
    TAB = np.zeros((4 * nrow, NBINS, 8))
    TINFO = np.zeros((4 * nrow, 8))
    PSI = np.zeros((4 * nrow, NBINS, 4))
    PINFO = np.zeros((4 * nrow, 4))
    tables_column(t, BOX, BOK, edges, ubase, H1, TAB, TINFO, PSI, PINFO)
    xg, wg = np.polynomial.legendre.leggauss(2)
    LV = np.zeros((n, 4))
    FLG = np.zeros((n, 4), np.int64)
    LS = np.zeros((n, 4))
    MSH = np.zeros((n, 4))
    MVER = np.zeros((n, 4))
    CLS = np.zeros(n, np.int64)
    AUD = np.zeros((n, 4))
    NBIN = np.zeros((n, 4), np.int64)
    process_cells(P, n, HB, OKH, BOX, TAB, TINFO, PSI, PINFO, edges, xg, wg, True, 0.0, 2, 1, 1, 2, LV, FLG, LS, MSH,
                  MVER, CLS, AUD, NBIN)
    dn_sum(LV.ravel())


def run_all(work, workers, levels_sel, bands_sel, maxn):
    import multiprocessing as mp
    man = load_manifest(work)
    check_code(man)
    for d in ('shards', 'done', 'logs'):
        for fn in os.listdir(os.path.join(work, d)):
            if '.tmp' in fn:
                os.remove(os.path.join(work, d, fn))
    todo = []
    for s in man['shards']:
        if levels_sel is not None and not any(float(s['t']) == x for x in levels_sel):
            continue
        if bands_sel is not None and s['band'] not in bands_sel:
            continue
        if done_valid(work, s['id']):
            continue
        todo.append(s)
    todo.sort(key=lambda s: -(s['n_cells'] * 1.2e-3 + 4 * s['n_rows'] * 0.031))
    if maxn is not None:
        todo = todo[:maxn]
    lines_path = os.path.join(work, 'summary_lines.txt')
    print('vp_run.py run: %d shards to do, %d workers, %s; uptime %s' % (
        len(todo), workers, time.strftime('%Y-%m-%d %H:%M:%S %Z'), uptime()), flush=True)
    if not todo:
        return
    warmup()
    os.environ['NUMBA_NUM_THREADS'] = '1'
    os.environ['OMP_NUM_THREADS'] = '1'
    os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
    ctx = mp.get_context('spawn')
    t0 = time.time()
    nerr = 0
    with ctx.Pool(workers, maxtasksperchild=40) as pool:
        for k, line in enumerate(pool.imap_unordered(_worker, [(work, s['id']) for s in todo])):
            print('[%d/%d %.0f s] %s' % (k + 1, len(todo), time.time() - t0, line), flush=True)
            if line.startswith('ERROR'):
                nerr += 1
            with open(lines_path, 'a') as f:
                f.write(line + '\n')
    print('vp_run.py run finished: %d shards, %d errors, %.0f s wall; uptime %s' % (
        len(todo), nerr, time.time() - t0, uptime()), flush=True)


def status(work):
    man = load_manifest(work)
    bad = check_code(man, force=True)
    done = [s for s in man['shards'] if done_valid(work, s['id'])]
    print('manifest: %d shards; done (hash ok) %d; code changed since plan: %s' % (
        len(man['shards']), len(done), ', '.join(bad) if bad else 'no'))
    byj = {}
    for s in man['shards']:
        byj.setdefault(s['j'], [0, 0, s['t']])
        byj[s['j']][0] += 1
    for s in done:
        byj[s['j']][1] += 1
    for j in sorted(byj):
        if byj[j][1] > 0:
            print('  level %3d t = %s: %d of %d shards done' % (j, byj[j][2], byj[j][1], byj[j][0]))
    tw = 0.0
    for s in done:
        with open(shard_paths(work, s['id'])[1]) as f:
            tw += json.load(f)['wall_s']
    print('  wall time of the done shards: %.0f s (%.2f core-hours with one thread each)' % (tw, tw / 3600))


# ================================================================================================ tests
def _rand_inputs(rng, sparse):
    o = 10.0 ** rng.uniform(-12, -2, 13)
    tmax = rng.uniform(0, 1.0, 4) * 10.0 ** rng.uniform(-3, 0, 4)
    tmin = rng.uniform(0, 1.0, 4) * 10.0 ** rng.uniform(-3, 0, 4)
    pmin = rng.uniform(0, 1.0, 4) * 10.0 ** rng.uniform(-3, 0, 4)
    tau = float(10.0 ** rng.uniform(-9, -3))
    if sparse:
        o[rng.random(13) < 0.5] = 0.0
        tmax[1:][rng.random(3) < 0.5] = 0.0
        tmin[rng.random(4) < 0.5] = 0.0
        pmin[rng.random(4) < 0.5] = 0.0
        if rng.random() < 0.5:
            tau = 0.0
    if rng.random() < 0.02:
        tmax[0] = 1.0 + rng.uniform(-1e-15, 1e-15)
    return o, tmax, tmin, pmin, tau


# the 13 terms of Proposition 9 as (main bound column, factor array, factor index): M- with 1 - T00+, W_ab- with K_ab-,
# I_X- with Psi_X-, V_ab+ with IQ_ab+, D+ with tau
_TERMS = [(VM.OUT_M, 'a', 0)] + [(VM.OUT_W00 + j, 'tmin', j) for j in range(4)] + \
    [(VM.OUT_IALL + j, 'pmin', j) for j in range(4)] + [(VM.OUT_V10 + j, 'tmax', 1 + j) for j in range(3)] + \
    [(VM.OUT_D, 'tau', 0)]


def _term_inputs(rng, terms, t00):
    """inputs of lk_verified in which only the given terms are nonzero (task H1, audit v3 F7): every other main bound
    and factor is 0, T00+ = t00.  The main bound is a random double or a power of 2, the factor a random double, so
    that most products are inexact and a single rounding in the wrong direction is not hidden by the others."""
    o = np.zeros(13)
    tmax = np.zeros(4)
    tmin = np.zeros(4)
    pmin = np.zeros(4)
    tau = 0.0
    tmax[0] = t00
    for k in terms:
        col, arr, j = _TERMS[k]
        o[col] = 10.0 ** rng.uniform(-12, -2) if rng.random() < 0.8 else 2.0 ** int(rng.integers(-40, -7))
        v = rng.uniform(0.05, 1.0) * 10.0 ** rng.uniform(-3, 0)
        if arr == 'tmin':
            tmin[j] = v
        elif arr == 'pmin':
            pmin[j] = v
        elif arr == 'tmax':
            tmax[j] = v
        elif arr == 'tau':
            tau = float(10.0 ** rng.uniform(-9, -3))
    return o, tmax, tmin, pmin, tau


def _t00_exact(rng):
    """T00+ with 1 - T00+ exact in binary64: 0, or in [0.5, 1] (Sterbenz)"""
    r = rng.random()
    if r < 0.2:
        return 0.0
    if r < 0.25:
        return 1.0
    return float(rng.uniform(0.5, 1.0))


def _lk_rule(o, tmax, tmin, pmin, tau):
    """lk_verified transcribed in Python from its rule (task H1, audit v3 F7): one math.nextafter step after every
    operation, downward for 1 - T00+, the products and partial sums of the positive terms, the difference and the
    halving, upward for the products and partial sums of the negative terms.  vp_interval.up and dn are such steps
    (np.nextafter), so the exact comparison cannot see one step in the wrong direction (the later downward steps move
    by at least one ulp each, also for terms that are 0); a comparison bit for bit with this transcription can."""
    def d(x):
        return math.nextafter(x, -math.inf)

    def u(x):
        return math.nextafter(x, math.inf)
    o = [float(x) for x in o]
    T00 = float(tmax[0])
    if not (T00 <= 1.0):
        return 0.0, F_T00
    a = d(1.0 - T00)
    if a < 0.0:
        a = 0.0
    pos = d(a * o[VM.OUT_M])
    for j in range(4):
        pos = d(pos + d(float(tmin[j]) * o[VM.OUT_W00 + j]))
    for j in range(4):
        pos = d(pos + d(float(pmin[j]) * o[VM.OUT_IALL + j]))
    neg = u(float(tmax[1]) * o[VM.OUT_V10])
    neg = u(neg + u(float(tmax[2]) * o[VM.OUT_V01]))
    neg = u(neg + u(float(tmax[3]) * o[VM.OUT_V11]))
    neg = u(neg + u(float(tau) * o[VM.OUT_D]))
    L = d(d(pos - neg) * 0.5)
    if not math.isfinite(L):
        return 0.0, F_NONFIN
    return L, F_OK


def _exact_L(o, tmax, tmin, pmin, tau):
    from fractions import Fraction as F
    terms = [(1 - F(tmax[0])) * F(o[0])]
    terms += [F(tmin[j]) * F(o[1 + j]) for j in range(4)]
    terms += [F(pmin[j]) * F(o[8 + j]) for j in range(4)]
    terms += [-F(tmax[1 + j]) * F(o[5 + j]) for j in range(3)]
    terms += [-F(tau) * F(o[12])]
    return sum(terms) / 2, sum(abs(x) for x in terms) / 2


def test_lk(n, seed):
    """lk_verified against exact Fraction arithmetic; edge cases; dn_sum against the exact sum"""
    from fractions import Fraction as F
    rng = np.random.default_rng(seed)
    fails = 0
    nchk = 0
    worst = 0.0
    for sparse in (False, True):
        for _ in range(n):
            o, tmax, tmin, pmin, tau = _rand_inputs(rng, sparse)
            L, fl = lk_verified(o, tmax, tmin, pmin, tau)
            if not (tmax[0] <= 1.0):
                if not (fl == F_T00 and L == 0.0):
                    fails += 1
                continue
            if fl != F_OK:
                fails += 1
                continue
            ex, absum = _exact_L(o, tmax, tmin, pmin, tau)
            nchk += 1
            if not (F(L) <= ex):
                fails += 1
            gap = ex - F(L)
            if gap > F(64.0 * 2.0 ** -52) * absum + F(1e-300):
                fails += 1
            if absum > 0:
                worst = max(worst, float(gap / absum))
    # task H1 (audit v3 F7): inputs with one nonzero term (T00+ = 0 or in [0.5, 1], so 1 - T00+ is exact and the one
    # rounding of the term decides), the M- term with T00+ in (0, 0.5) (1 - T00+ inexact), and inputs with two nonzero
    # terms (one rounding of a partial sum decides).  Each must give L <= the exact value and within the same gap.
    nterm = 0
    nfail0 = fails
    cases = [('one', [k], _t00_exact) for k in range(13) for _ in range(max(n // 20, 100))]
    cases += [('one, T00+ in (0, 0.5)', [0], lambda g: float(g.uniform(1e-3, 0.5))) for _ in range(max(n // 10, 200))]
    cases += [('two', None, _t00_exact) for _ in range(max(n // 2, 1000))]
    for name, terms, tf in cases:
        if terms is None:
            terms = [int(x) for x in rng.choice(13, 2, replace=False)]
        o, tmax, tmin, pmin, tau = _term_inputs(rng, terms, tf(rng))
        L, fl = lk_verified(o, tmax, tmin, pmin, tau)
        nterm += 1
        if fl != F_OK:
            fails += 1
            continue
        ex, absum = _exact_L(o, tmax, tmin, pmin, tau)
        if not (F(L) <= ex) or ex - F(L) > F(64.0 * 2.0 ** -52) * absum + F(1e-300):
            fails += 1
            if fails - nfail0 <= 5:
                print('  FAIL lk_verified %s-term input %s: L %r, exact %r' % (name, terms, L, float(ex)))
    print('[%s] lk_verified: %d inputs with one or two nonzero terms (13 one-term kinds with T00+ = 0 or in [0.5, 1], '
          'the M- term with T00+ in (0, 0.5), two terms); failures %d' % ('ok' if fails == nfail0 else 'FAIL', nterm,
                                                                         fails - nfail0), flush=True)
    # task H1 (F7): bit for bit against the transcription of the rounding rule, on dense, sparse, one-term and
    # two-term inputs and on the edge cases T00+ = 1, nextafter(1), NaN and D+ = inf
    nfail0 = fails
    nrule = 0
    for it in range(n):
        kind = it % 4
        if kind < 2:
            o, tmax, tmin, pmin, tau = _rand_inputs(rng, kind == 1)
        else:
            o, tmax, tmin, pmin, tau = _term_inputs(rng, [int(x) for x in rng.choice(13, kind - 1, replace=False)],
                                                    _t00_exact(rng) if rng.random() < 0.5 else float(rng.random()))
        if it % 997 == 0:
            tmax[0] = (1.0, float(np.nextafter(1.0, 2.0)), float('nan'))[(it // 997) % 3]
        if it % 1009 == 0:
            o[VM.OUT_D] = np.inf
        L, fl = lk_verified(o, tmax, tmin, pmin, tau)
        Lr, flr = _lk_rule(o, tmax, tmin, pmin, tau)
        nrule += 1
        if not (fl == flr and float(L) == Lr and math.copysign(1.0, L) == math.copysign(1.0, Lr)):
            fails += 1
            if fails - nfail0 <= 5:
                print('  FAIL lk_verified (%r, %d) differs from the transcription of its rule (%r, %d)' % (L, fl, Lr,
                                                                                                          flr))
    print('[%s] lk_verified bit for bit against the transcription of its rounding rule: %d inputs; failures %d' % (
        'ok' if fails == nfail0 else 'FAIL', nrule, fails - nfail0), flush=True)
    o = np.full(13, 1e-4)
    t4 = np.full(4, 0.1)
    for T00, want in ((1.0, F_OK), (float(np.nextafter(1.0, 2.0)), F_T00), (float('nan'), F_T00), (2.0, F_T00)):
        tm = t4.copy()
        tm[0] = T00
        L, fl = lk_verified(o, tm, t4, t4, 0.0)
        if fl != want or (want != F_OK and L != 0.0):
            fails += 1
    oi = o.copy()
    oi[12] = np.inf
    L, fl = lk_verified(oi, t4, t4, t4, 1e-3)
    if not (fl == F_NONFIN and L == 0.0):
        fails += 1
    # main_row_ok
    for j, v, want in ((0, np.nan, False), (5, -1e-30, False), (12, -1e-30, False), (0, -1e-30, True),
                       (7, np.inf, False), (3, 0.0, True)):
        oo = o.copy()
        oo[j] = v
        if main_row_ok(oo) != want:
            fails += 1
    # dn_sum
    for _ in range(200):
        x = 10.0 ** rng.uniform(-18, -3, int(rng.integers(1, 3000)))
        s = dn_sum(x)
        ex = sum(F(v) for v in x.tolist())
        if not (F(s) <= ex and ex - F(s) <= F(2.0 ** -52) * x.size * ex):
            fails += 1
    print('[%s] lk_verified: %d inputs checked exactly (largest (exact - L)/sum|terms| %.2e), edge cases, main_row_ok,'
          ' dn_sum on 200 blocks; failures %d' % ('ok' if fails == 0 else 'FAIL', nchk, worst, fails), flush=True)
    return fails


def test_gather(n, seed):
    """gather_z against a brute-force selection of bins, with random tables, hulls and boxes"""
    rng = np.random.default_rng(seed)
    edges = VP.phi_bin_edges(NBINS)
    fails = 0
    nok = 0
    nrej = 0
    tmx = np.empty(4)
    tmn = np.empty(4)
    pmn = np.empty(4)
    for it in range(n):
        tab = rng.random((NBINS, 8))
        psi = rng.random((NBINS, 4))
        tinfo = np.zeros(8)
        pinfo = np.zeros(4)
        tinfo[0] = rng.random() * 1e-6
        r3lo = rng.uniform(0.1, 2.2)
        r3hi = r3lo + 0.005
        slo = rng.uniform(0, 0.5)
        shi = slo + 0.005
        box = np.array([r3lo, r3hi, slo, shi])
        a = rng.uniform(-0.01, PI)
        b = a + rng.choice([0.0, rng.uniform(0, 0.02), rng.uniform(0, 0.3)])
        if rng.random() < 0.05:
            a, b = 0.0, PI + 1e-15
        if rng.random() < 0.05:
            a = edges[int(rng.integers(0, NBINS + 1))]
            b = a
        hb = np.array([r3lo, r3hi, slo, shi, a, b])
        if rng.random() < 0.1:
            box[2] = 0.0
            hb[2] = -1e-17         # outward-rounded hull below s = 0: clamped, accepted
        case = rng.integers(0, 12)
        expect_ok = True
        if case == 0:
            tinfo[5] = 1.0
            expect_ok = False
        elif case == 1:
            pinfo[1] = 1.0
            expect_ok = False
        elif case == 2:
            hb[1] = np.nextafter(r3hi, 9.0)
            expect_ok = False
        elif case == 3:
            hb[3] = np.nextafter(shi, 9.0)
            expect_ok = False
        elif case == 4:
            tinfo[0] = np.nan
            expect_ok = False
        elif case == 5:
            bb = int(rng.integers(0, NBINS))
            tab[bb, int(rng.integers(0, 8))] = np.nan
        elif case == 6:
            bb = int(rng.integers(0, NBINS))
            tab[bb, int(rng.integers(0, 4))] = -1e-3
        elif case == 7:
            hb[0] = np.nextafter(r3lo, -9.0)
            expect_ok = False
        elif case == 8:
            hb[2] = np.nextafter(box[2], -9.0)
            expect_ok = box[2] == 0.0
        ok, tau, nb = gather_z(hb, box, edges, tab, tinfo, psi, pinfo, tmx, tmn, pmn)
        # brute force
        phl = max(hb[4], 0.0)
        phh = min(hb[5], edges[NBINS])
        bins = [k for k in range(NBINS) if edges[k] <= phh and edges[k + 1] >= phl]
        bf_ok = expect_ok and len(bins) > 0
        if bf_ok:
            sub = tab[bins]
            if not np.all(np.isfinite(sub)) or np.any(sub[:, 0:4] < 0.0) or not np.all(np.isfinite(psi[bins])):
                bf_ok = False
        if ok != bf_ok:
            fails += 1
            if fails <= 5:
                print('  FAIL gather ok %s, brute force %s (case %d, bins %s)' % (ok, bf_ok, case, bins))
            continue
        if not ok:
            nrej += 1
            continue
        nok += 1
        want_mx = tab[bins, 0:4].max(axis=0)
        want_mn = np.maximum(tab[bins, 4:8], 0.0).min(axis=0)
        want_pm = np.maximum(psi[bins], 0.0).min(axis=0)
        if not (np.array_equal(tmx, want_mx) and np.array_equal(tmn, want_mn) and np.array_equal(pmn, want_pm)
                and tau == tinfo[0] and nb == len(bins)):
            fails += 1
            if fails <= 5:
                print('  FAIL gather extremes differ (case %d)' % case)
    print('[%s] gather_z: %d random sub-cells (%d accepted, %d rejected) against brute force over the 64 bins; '
          'failures %d' % ('ok' if fails == 0 else 'FAIL', n, nok, nrej, fails), flush=True)
    return fails


def test_columns(seed):
    """on real columns: table boxes contain every sub-cell hull and hulls contain random points of the sub-cells;
    rows with differing hulls are counted; every sub-cell of every cell maps to one box"""
    rng = np.random.default_rng(seed)
    fails = 0
    npts = 0
    nrows_diff = 0
    ncells = 0
    for t, cols in ((0.01, (0, 5, 40, 87, 88, 89, 150, 229)), (0.06, (3, 24, 25, 26, 100, 200)),
                    (0.3, (10, 60, 120))):
        E = np.empty((400, 2))
        FS = np.zeros(400, np.int64)
        ne = VC.column_edges(t, NDIV, RMAX, E, FS)
        PS = np.empty((COL_CAP, NP))
        for i in cols:
            if i >= ne - 1:
                continue
            n = VC.column_cells(t, E, FS, i, NDIV, HPHI, PS)
            if n <= 0:
                continue
            P = PS[:n]
            nrow = int(P[n - 1, VC.P_ROW]) + 1
            HB = np.empty((n, 5, 6))
            OKH = np.zeros(n, np.int64)
            hulls_column(P, n, HB, OKH)
            BOX = np.empty((4 * nrow, 4))
            BOK = np.zeros(4 * nrow, np.int64)
            nd = table_boxes(P, n, HB, OKH, nrow, BOX, BOK)
            nrows_diff += nd
            ncells += n
            if OKH.min() == 0:
                fails += 1
                print('  FAIL hull not certified in %d cells (t %.2f col %d)' % (int((OKH == 0).sum()), t, i))
            for c in range(n):
                row = int(P[c, VC.P_ROW])
                for k in range(4):
                    b = 4 * row + k
                    hb = HB[c, 1 + k]
                    if not (BOK[b] == 1 and BOX[b, 0] <= hb[0] and BOX[b, 1] >= hb[1] and BOX[b, 2] <= max(hb[2], 0)
                            and BOX[b, 3] >= hb[3]):
                        fails += 1
            # random points of sub-cells inside the hull and the box
            for c in rng.choice(n, min(n, 300), replace=False):
                row = int(P[c, VC.P_ROW])
                for k in range(4):
                    ir = k % 2
                    js = k // 2
                    for _ in range(3):
                        u1 = 0.5 * ir + 0.5 * rng.random()
                        u2 = 0.5 * js + 0.5 * rng.random()
                        u3 = rng.random()
                        r3, s, ph, J = VC.xmap_fl(P[c], u1, u2, u3)
                        hb = HB[c, 1 + k]
                        b = 4 * row + k
                        npts += 1
                        tol = 1e-12
                        if not (hb[0] - tol <= r3 <= hb[1] + tol and hb[2] - tol <= s <= hb[3] + tol
                                and hb[4] - tol <= ph <= hb[5] + tol and BOX[b, 0] - tol <= r3 <= BOX[b, 1] + tol
                                and BOX[b, 2] - tol <= s <= BOX[b, 3] + tol):
                            fails += 1
                            if fails <= 5:
                                print('  FAIL point outside hull or box: t %.2f col %d cell %d k %d' % (t, i, c, k))
    print('[%s] columns: %d cells; every sub-cell hull inside its table box; %d random points inside hull and box '
          '(tolerance 1e-12 for the floating-point map); rows whose pieces have different (r3, s) hulls: %d; '
          'failures %d' % ('ok' if fails == 0 else 'FAIL', ncells, npts, nrows_diff, fails), flush=True)
    return fails


def test_shard_mechanics(seed):
    """a small plan (one level, plain boxes restricted to one band) run twice: identical npz hashes (deterministic
    content), resume skips done shards, a corrupted npz is detected by done_valid"""
    import shutil
    import tempfile
    fails = 0
    base = tempfile.mkdtemp(prefix='vp_run_test_', dir=os.environ.get('VP_RUN_TMP', None))
    try:
        hashes = []
        for rep in range(2):
            w = os.path.join(base, 'w%d' % rep)
            man = make_plan(w, 0.1, 'aligned', 0.0, 50, 2, 1, [0.3])
            # restrict to the two cheapest shards with cells
            sh = sorted([s for s in man['shards'] if s['n_cells'] > 0], key=lambda s: s['n_cells'])[:2]
            for s in sh:
                run_shard(w, s['id'], man, verbose=False)
            hashes.append([sha256_file(shard_paths(w, s['id'])[0]) for s in sh])
            for s in sh:
                if not done_valid(w, s['id']):
                    fails += 1
        if hashes[0] != hashes[1]:
            fails += 1
            print('  FAIL npz hashes differ between two identical runs: %s' % hashes)
        w = os.path.join(base, 'w0')
        man = load_manifest(w)
        sh = sorted([s for s in man['shards'] if s['n_cells'] > 0], key=lambda s: s['n_cells'])[:2]
        p = shard_paths(w, sh[0]['id'])[0]
        with open(p, 'r+b') as f:
            f.seek(100)
            bt = f.read(1)
            f.seek(100)
            f.write(bytes([bt[0] ^ 1]))
        if done_valid(w, sh[0]['id']):
            fails += 1
            print('  FAIL corrupted npz not detected')
        print('[%s] shard mechanics: two identical runs of %d shards give identical hashes %s; corrupted npz detected; '
              'failures %d' % ('ok' if fails == 0 else 'FAIL', len(sh), [h[:12] for h in hashes[0]], fails),
              flush=True)
    finally:
        shutil.rmtree(base, ignore_errors=True)
    return fails


def run_tests(n, seed):
    t0 = time.time()
    print('vp_run.py test, n %d, seed %d, %s, NUMBA_NUM_THREADS=%s' % (
        n, seed, time.strftime('%Y-%m-%d %H:%M:%S %Z'), os.environ.get('NUMBA_NUM_THREADS', '?')), flush=True)
    tot = 0
    tot += test_lk(n, seed)
    tot += test_gather(n, seed + 1)
    tot += test_columns(seed + 2)
    tot += test_shard_mechanics(seed + 3)
    print('total failures: %d   (%.0f s)' % (tot, time.time() - t0), flush=True)
    return tot


# ================================================================================================ A5 replay
def replay():
    """the A5 slice (r3 in [1.00, 1.10], plain boxes with the doubles of vp_slice.slice_grid) through hulls_column,
    table_boxes, tables_column and process_cells without pre-selection; per sub-cell comparison with
    vp_slice_values.npz (stored verified L_k of task A5)"""
    print('vp_run.py replay, %s, NUMBA_NUM_THREADS=%s' % (time.strftime('%Y-%m-%d %H:%M:%S %Z'),
                                                         os.environ.get('NUMBA_NUM_THREADS', '?')), flush=True)
    print('uptime before: %s' % uptime(), flush=True)
    stored = np.load(os.path.join(HERE, 'vp_slice_values.npz'))
    edges = VP.phi_bin_edges(NBINS)
    ubase = VP.default_ugrid()
    xg, wg = np.polynomial.legendre.leggauss(2)
    fails = 0
    for t in (0.01, 0.06):
        t0 = time.time()
        H = 0.01
        nr = 10
        r3e = np.array([1.0 + H * i for i in range(nr + 1)])
        smax = (1.0 - KAPPA) * r3e[-1] - C - t
        ns = int(math.ceil(smax / H))
        se = np.array([H * j for j in range(ns + 1)])
        phe = np.array([H * k for k in range(315)] + [VM.PI_LO])
        Lmine = np.zeros((nr, ns, 315, 4))
        Fmine = np.zeros((nr, ns, 315, 4), np.int64)
        allpos_vals = []
        for i in range(nr):
            n = ns * 315
            PS = np.zeros((n, NP))
            c = 0
            for j in range(ns):
                for k in range(315):
                    P = PS[c]
                    P[VC.P_R3A] = P[VC.P_R3A + 1] = r3e[i]
                    P[VC.P_R3B] = P[VC.P_R3B + 1] = r3e[i + 1]
                    P[VC.P_SLD] = P[VC.P_SHD] = 1.0
                    P[VC.P_SLC] = se[j]
                    P[VC.P_SHC] = se[j + 1]
                    P[VC.P_TLO] = P[VC.P_THI] = VC.FT_CONST
                    P[VC.P_VLO] = P[VC.P_VLO + 1] = phe[k]
                    P[VC.P_VHI] = P[VC.P_VHI + 1] = phe[k + 1]
                    P[VC.P_FLD] = P[VC.P_FHN] = P[VC.P_FHD] = 1.0
                    P[VC.P_T] = t
                    P[VC.P_KIND] = VC.KIND_PLAIN
                    P[VC.P_COL] = i
                    P[VC.P_ROW] = j
                    P[VC.P_PIECE] = k
                    for q in (VC.P_ST2, VC.P_ST3, VC.P_O2, VC.P_O3, VC.P_P32, VC.P_P23):
                        P[q] = -1.0
                    c += 1
            HB = np.empty((n, 5, 6))
            OKH = np.zeros(n, np.int64)
            hulls_column(PS, n, HB, OKH)
            BOX = np.empty((4 * ns, 4))
            BOK = np.zeros(4 * ns, np.int64)
            table_boxes(PS, n, HB, OKH, ns, BOX, BOK)
            TAB = np.zeros((4 * ns, NBINS, 8))
            TINFO = np.zeros((4 * ns, 8))
            PSI = np.zeros((4 * ns, NBINS, 4))
            PINFO = np.zeros((4 * ns, 4))
            tables_column(t, BOX, BOK, edges, ubase, H1, TAB, TINFO, PSI, PINFO)
            LV = np.zeros((n, 4))
            FLG = np.zeros((n, 4), np.int64)
            LS = np.zeros((n, 4))
            MSH = np.zeros((n, 4))
            MVER = np.zeros((n, 4))
            CLS = np.zeros(n, np.int64)
            AUD = np.zeros((n, 4))
            NBIN = np.zeros((n, 4), np.int64)
            process_cells(PS, n, HB, OKH, BOX, TAB, TINFO, PSI, PINFO, edges, xg, wg, False, 0.0, 0, 1, 1, 0, LV, FLG,
                          LS, MSH, MVER, CLS, AUD, NBIN)
            Lmine[i] = LV.reshape(ns, 315, 4)
            Fmine[i] = FLG.reshape(ns, 315, 4)
            pos = (FLG == F_OK) & (LV > 0)
            allpos_vals.append(LV.ravel()[pos.ravel()])
            print('  t = %.2f column %d: %d cells, %.1f s' % (t, i, n, time.time() - t0), flush=True)
        tot = dn_sum(np.concatenate(allpos_vals))
        # stored: cells of slice_grid order (i, j, k), active cells only, sub k = ir + 2 js; values with flag 0
        Ls = stored['t%.2f_L_verified' % t]
        fs = stored['t%.2f_flag' % t]
        cell = stored['t%.2f_cell' % t]
        sub = stored['t%.2f_sub' % t]
        ii = cell // (ns * 315)
        jj = (cell // 315) % ns
        kk = cell % 315
        mine = Lmine[ii, jj, kk, sub]
        mflag = Fmine[ii, jj, kk, sub]
        mine_eff = np.where(mflag == F_OK, mine, 0.0)
        st_eff = np.where(fs == 0, Ls, 0.0)
        neq = int(np.sum(mine_eff != st_eff))
        # sub-cells not in the stored list (inactive cells of A5) must have no positive value here
        allpos = (Fmine == F_OK) & (Lmine > 0)
        npos_mine = int(allpos.sum())
        npos_st = int(np.sum((fs == 0) & (Ls > 0)))
        val = stored['t%.2f_values' % t][0]
        same = tot == val
        print('t = %.2f: sub-cells compared %d, differing values %d; positive sub-cells here %d, stored %d; level sum '
              'here %.12e, stored A5 %.12e, equal: %s; %.0f s' % (t, Ls.size, neq, npos_mine, npos_st, tot, val, same,
                                                                 time.time() - t0), flush=True)
        if neq or npos_mine != npos_st or not same:
            fails += 1
            d = np.abs(mine_eff - st_eff)
            print('  largest |difference| %.3e, relative %.3e' % (d.max(), (d / np.maximum(np.abs(st_eff), 1e-300)
                                                                              ).max()), flush=True)
    print('uptime after: %s' % uptime(), flush=True)
    print('total failures: %d' % fails, flush=True)


# ================================================================================================ shadow check
def shadowcheck(t, cols, nsamp, seed):
    """shadow quadrature: Gauss NQ = 2 (nsub 1, fallback 2) against Gauss 4 x 2 on random cells of the columns"""
    rng = np.random.default_rng(seed)
    E = np.empty((400, 2))
    FS = np.zeros(400, np.int64)
    VC.column_edges(t, NDIV, RMAX, E, FS)
    PS = np.empty((COL_CAP, NP))
    x2, w2 = np.polynomial.legendre.leggauss(2)
    x4, w4 = np.polynomial.legendre.leggauss(4)
    A2 = np.empty((4, 9))
    A4 = np.empty(9)
    ub = np.empty((3, 2))
    ub[:, 0] = 0.0
    ub[:, 1] = 1.0
    RU = np.empty((5, 3, 2))
    W = np.empty((5, 3, 2))
    VC.region_uboxes(ub, RU, W)
    print('vp_run.py shadowcheck t = %.4f, columns %s, %d cells per column' % (t, cols, nsamp))
    for i in cols:
        n = VC.column_cells(t, E, FS, i, NDIV, HPHI, PS)
        cs = rng.choice(n, min(n, nsamp), replace=False)
        s2 = np.zeros(9)
        s4 = np.zeros(9)
        worst = 0.0
        a = time.time()
        for c in cs:
            shadow_cell(PS[c], x2, w2, A2)
            s2 += A2.sum(axis=0)
        t2 = time.time() - a
        for c in cs:
            nsub = 2 if PS[c, VC.P_ALIGNED] == 1.0 else 3
            for k in range(4):
                shadow_ubox(PS[c], RU[1 + k], x4, w4, nsub, A4)
                s4 += A4
        for c in cs[:200]:
            shadow_cell(PS[c], x2, w2, A2)
            nsub = 2 if PS[c, VC.P_ALIGNED] == 1.0 else 3
            for k in range(4):
                shadow_ubox(PS[c], RU[1 + k], x4, w4, nsub, A4)
                if A4[1] > 1e-14:
                    worst = max(worst, abs(A2[k, 1] - A4[1]) / A4[1])
        print('  column %d (%d cells, %d drawn): Gauss 2 / Gauss 4x2 - 1 of the sums: rho %.2e, rho G %.2e, rho v00 '
              '%.2e, rho Ev10 %.2e; largest per sub-cell |rel. diff.| of rho G (200 cells) %.2e; Gauss-2 shadow '
              '%.1f us per cell' % (i, n, len(cs), s2[0] / s4[0] - 1, s2[1] / s4[1] - 1, s2[2] / s4[2] - 1,
                                     s2[6] / s4[6] - 1 if s4[6] != 0 else 0.0, worst, t2 / len(cs) * 1e6),
              flush=True)


# ================================================================================================ main
def parse_levels(s):
    if s is None:
        return None
    return [float(x) for x in s.split(',') if x]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('mode', choices=['plan', 'shard', 'run', 'status', 'test', 'replay', 'shadowcheck'])
    ap.add_argument('shard_id', nargs='?')
    ap.add_argument('--work')
    ap.add_argument('--band', type=float, default=0.1)
    ap.add_argument('--kind', default='aligned', choices=['aligned', 'plain'])
    ap.add_argument('--skip-eps', type=float, default=0.0, help='pre-selection; negative: no pre-selection')
    ap.add_argument('--audit', type=int, default=50)
    ap.add_argument('--nq', type=int, default=2)
    ap.add_argument('--refine-sing', type=int, default=1)
    ap.add_argument('--levels')
    ap.add_argument('--bands')
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--max', type=int)
    ap.add_argument('--n', type=int, default=20000)
    ap.add_argument('--seed', type=int, default=9101)
    ap.add_argument('--level', type=float, default=0.01)
    ap.add_argument('--cols', default='60,100,150')
    ap.add_argument('--nsamp', type=int, default=1000)
    a = ap.parse_args()
    if a.mode == 'plan':
        make_plan(a.work, a.band, a.kind, a.skip_eps, a.audit, a.nq, a.refine_sing, parse_levels(a.levels))
    elif a.mode == 'shard':
        run_shard(a.work, a.shard_id)
    elif a.mode == 'run':
        bands = None if a.bands is None else [int(x) for x in a.bands.split(',')]
        run_all(a.work, a.workers, parse_levels(a.levels), bands, a.max)
    elif a.mode == 'status':
        status(a.work)
    elif a.mode == 'test':
        sys.exit(1 if run_tests(a.n, a.seed) else 0)
    elif a.mode == 'replay':
        replay()
    elif a.mode == 'shadowcheck':
        shadowcheck(a.level, [int(x) for x in a.cols.split(',')], a.nsamp, a.seed)


if __name__ == '__main__':
    main()
