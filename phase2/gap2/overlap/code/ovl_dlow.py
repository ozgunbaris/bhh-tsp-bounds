"""Lower bounds D-(C_k) <= int_{C_k} rho of the four sub-cells of an aligned main cell (DESIGN_OVERLAP.md Section 7.1
item 6; Theorem O9 needs 0 <= D-(C_k) <= int_{C_k} rho).

A cell of vp_cells is the image of the unit cube under a triangular map x(u) with Jacobian Jac >= 0, and
int_{C_k} rho dx = int_{U_k} rho(x(u)) Jac(u) du over the u-box U_k = [ir/2, (ir+1)/2] x [js/2, (js+1)/2] x [0, 1]
(k = ir + 2 js, row 1 + k of vp_cells.subcell_hulls).  vp_cells puts rho Jac into slot Q_RHO of its u-jets, and its
D+ uses vp_main.l12_bounds on that jet (Lemma 12 of DESIGN.md); the same call returns a lower bound, which is used here
in exactly the way _ubox_bounds/_rho_bounds_u form D+ (centre values per region, derivative rows over the whole cell
with the mean-value intersection).  The value row of the jet times the u-volume 1/4 is a second valid lower bound;
the larger of the two is returned, clipped at 0.  Any doubt (structure check failed, a face not certified, an empty
interval, r2 <= 0 possible, a non-finite value) gives 0, which is always valid.  Plain boxes (KIND_PLAIN, used only by
the vp_run 'plain' mode) also get 0.
"""
import ovl_env  # noqa: F401
import numpy as np
from numba import njit

import vp_cells as VC  # noqa: E402
import vp_main as VM  # noqa: E402
from vp_interval import dn, iv_mul  # noqa: E402


@njit(cache=True)
def d_lower_cell(P, DL):
    """DL[k] (k = 0..3) = lower bound of int rho over sub-cell k of the cell with parameters P"""
    for k in range(4):
        DL[k] = 0.0
    if P[VC.P_KIND] == VC.KIND_PLAIN:
        return
    CK = np.empty((VC.NCK, 2))
    VC.cell_consts(P, CK)
    if not VC.check_structure(P, CK):
        return
    ub = np.empty((3, 2))
    for i in range(3):
        ub[i, 0] = 0.0
        ub[i, 1] = 1.0
    RU = np.empty((5, 3, 2))
    W = np.empty((5, 3, 2))
    VC.region_uboxes(ub, RU, W)
    X = np.empty((VM.NQ, 7, 2))
    XpR = np.empty((5, VM.NQ, 7, 2))
    BcR = np.empty((5, VC.NBC, 2))
    hw = np.empty(3)
    FL = np.zeros((7, 2))
    FH = np.zeros((7, 2))
    FLc = np.zeros((7, 2))
    FHc = np.zeros((7, 2))
    okc = np.zeros(5, np.int64)
    for k in range(5):
        st = VC.centre_base_st(P, CK, RU[k], XpR[k], BcR[k], FLc, FHc)
        if st == VC.ST_EMPTY:
            return
        if st == VC.ST_OK:
            okc[k] = 1
    if okc[0] == 0:
        return
    VC._ubox_hw(ub, hw)
    st = VC.base_jets_u_st(P, CK, ub, X, 1, BcR[0], hw, FL, FH)
    if st != VC.ST_OK:
        return
    VM.j_tighten(X[VM.Q_RHO], XpR[0, VM.Q_RHO, 0, 0], XpR[0, VM.Q_RHO, 0, 1], hw)
    if not (X[VM.Q_R2, 0, 0] > 0.0):
        return
    if not (X[VM.Q_RHO, 0, 0] <= X[VM.Q_RHO, 0, 1]):
        return
    for k in range(4):
        best = 0.0
        if okc[1 + k] == 1:
            L, _ = VM.l12_bounds(XpR[1 + k, VM.Q_RHO, 0, 0], XpR[1 + k, VM.Q_RHO, 0, 1], X[VM.Q_RHO], W[1 + k], True)
            if np.isfinite(L) and L > best:
                best = L
        # value-row rule on the sub-box: volume (exact widths 1/2, 1/2, 1) times the lower end of rho Jac
        lo = X[VM.Q_RHO, 0, 0]
        if np.isfinite(lo) and lo > 0.0:
            v0, _ = iv_mul(W[1 + k, 0, 0], W[1 + k, 0, 1], W[1 + k, 1, 0], W[1 + k, 1, 1])
            v0, _ = iv_mul(v0, v0, W[1 + k, 2, 0], W[1 + k, 2, 1])
            L2, _ = iv_mul(v0, v0, lo, lo)
            if L2 > best:
                best = L2
        DL[k] = best if best > 0.0 else 0.0


@njit(cache=True)
def d_lower_cells(PS, n, DL):
    """d_lower_cell for the first n rows of PS; DL (n, 4)"""
    tmp = np.empty(4)
    for c in range(n):
        d_lower_cell(PS[c], tmp)
        for k in range(4):
            DL[c, k] = tmp[k]
