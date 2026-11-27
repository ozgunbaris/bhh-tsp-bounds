"""
Independent lower bound for T2 in doubles with directed rounding (paper/bhh_bounds.tex, Section 8.4,
Proposition prop:cells2 with Lemmas lem:ring, lem:free, lem:ringin and Appendix A).

Written from the statements of the paper.  The production cell routine psi2_cell_u2 was not read.  Of the other
production arithmetic only the accumulation lines 500 to 507 of the older routine T2p_lower in cert/verified_ext.py
were seen, printed together with the grid builder uniform_grid (lines 508 to 511); the sums here are formed
differently (fixed blocks, exact rational totals).  Elementary enclosures come from two sources:
  - tind_core.py of the independent check of T (explore/independent_checks/T): np.nextafter helpers up/dn,
    the constants pi and 1/sqrt(2), make_geo and union3 (two-sided enclosure of the area of a union of three disks
    from Green's formula over the exposed arcs) and I52_72 (enclosures of I(U, r) and I7(U, r) from Gamma(5/2, x)
    and Gamma(7/2, x));
  - this file: arctangent and arccosine at a double point from a table of atan(j/128), j = 0..128 (each entry the
    two doubles next to the 50-digit value, checked in test_enclosures.py), the reduction
    atan q = atan q_j + atan t, t = (q - q_j)/(1 + q q_j), |t| <= 2^-8, and the alternating series
    t - t^3/3 + t^5/5 (upper bound for t >= 0) and t - t^3/3 + t^5/5 - t^7/7 (lower bound for t >= 0);
    acos c = 2 atan(sqrt((1 - c)/(1 + c))) for c >= 0 and pi - 2 atan(sqrt((1 + c)/(1 - c))) for c < 0.
Every inexact double operation whose result enters a bound is followed by np.nextafter in the direction of the bound
(up / dn).  No fastmath.

Notation: v1 = (0,0), v2 = (1,0), v3 = z (indices 0, 1, 2); pairs (1,2), (1,3), (2,3) have indices 0, 1, 2.
For the open vertex k the near vertex e and the far vertex f are fixed on D (Section 8.4):
k = 0: (e, f) = (2, 1); k = 1: (2, 0); k = 2: (0, 1).

Square data row (NSQ = 45 doubles):
  0 xc, 1 yc, 2 delta (upper bound of h / sqrt 2),
  3-5 lower side bounds lambda_lo of the pairs, 6-8 upper side bounds lambda_hi,
  9-11 mu_hi (upper bounds of the longer side at v_i), 12-14 mu_lo,
  15-17 omega_hi (upper angle bounds), 18-20 omega_lo, 21-44 make_geo(xc, yc).
"""
import math
import os
import sys
from fractions import Fraction

import numpy as np
from numba import njit, prange

_HERE = os.path.dirname(os.path.abspath(__file__))
_TDIR = os.path.normpath(os.path.join(_HERE, "..", "..", "..", "T"))
if _TDIR not in sys.path:
    sys.path.insert(0, _TDIR)
from tind_core import up, dn, I52_72, union3, make_geo, PI_LO, PI_HI, TWOPI_LO, TWOPI_HI, ISQ2_HI  # noqa: E402

NSQ = 45
E_OF = (2, 2, 0)          # near vertex of the open vertex k
F_OF = (1, 0, 1)          # far vertex
P_EF = (2, 1, 0)          # pair index of (e, f)
P_EK = (1, 2, 1)          # pair index of (e, k)
P_FK = (0, 0, 2)          # pair index of (f, k)
NCNT = 6                  # counters: cells, cells > 0, strips, unions, ring sums, I7 calls

# atan(j/128), j = 0..128: largest double <= value, smallest double >= value (50-digit mpmath values)
ATAN_LO_HEX = (
    '0x0.0p+0', '0x1.fffd555bbba97p-8', '0x1.fff555bbb729ap-7', '0x1.7fee0184a5c35p-6',
    '0x1.ffd55bba97624p-6', '0x1.3fd65f169c9d9p-5', '0x1.7fb818430da29p-5', '0x1.bf8ddf139c443p-5',
    '0x1.ff55bb72cfde9p-5', '0x1.1f86dbf082d58p-4', '0x1.3f59f0e7c559dp-4', '0x1.5f2324fd2d7b2p-4',
    '0x1.7ee182602f10ep-4', '0x1.9e94153cfdcf1p-4', '0x1.be39ebe6f07c3p-4', '0x1.ddd21701eba6ep-4',
    '0x1.fd5ba9aac2f6dp-4', '0x1.0e6adccf40881p-3', '0x1.1e1fafb043726p-3', '0x1.2dcbdb2fba1ffp-3',
    '0x1.3d6eee8c6626cp-3', '0x1.4d087a9da4f17p-3', '0x1.5c9811e3ec269p-3', '0x1.6c1d4898933d8p-3',
    '0x1.7b97b4bce5b02p-3', '0x1.8b06ee2879c28p-3', '0x1.9a6a8e96c8626p-3', '0x1.a9c231b403279p-3',
    '0x1.b90d7529260a2p-3', '0x1.c84bf8a742e6dp-3', '0x1.d77d5df205736p-3', '0x1.e6a148e96ec4dp-3',
    '0x1.f5b75f92c80ddp-3', '0x1.025fa510665b5p-2', '0x1.09dc597d86362p-2', '0x1.1151a362431c9p-2',
    '0x1.18bf5a30bf178p-2', '0x1.2025567e47c95p-2', '0x1.278372057ef45p-2', '0x1.2ed987a823cfep-2',
    '0x1.362773707ebcbp-2', '0x1.3d6d129271134p-2', '0x1.44aa436c2af09p-2', '0x1.4bdee586890e6p-2',
    '0x1.530ad9951cd49p-2', '0x1.5a2e0175e0f4ep-2', '0x1.614840309cfe1p-2', '0x1.685979f5fa6fdp-2',
    '0x1.6f61941e4def0p-2', '0x1.7660752817501p-2', '0x1.7d5604b63b3f7p-2', '0x1.84422b8df95d7p-2',
    '0x1.8b24d394a1b25p-2', '0x1.91fde7cd0c662p-2', '0x1.98cd5454d6b18p-2', '0x1.9f93066168001p-2',
    '0x1.a64eec3cc23fcp-2', '0x1.ad00f5422058bp-2', '0x1.b3a911da65c6cp-2', '0x1.ba473378624a5p-2',
    '0x1.c0db4c94ec9efp-2', '0x1.c76550aad71f8p-2', '0x1.cde53432c1350p-2', '0x1.d45aec9ec862bp-2',
    '0x1.dac670561bb4fp-2', '0x1.e127b6b0744afp-2', '0x1.e77eb7f175a34p-2', '0x1.edcb6d43f8434p-2',
    '0x1.f40dd0b541417p-2', '0x1.fa45dd3029258p-2', '0x1.0039c73c1a40bp-1', '0x1.034b709250488p-1',
    '0x1.0657e94db30cfp-1', '0x1.095f30861a58fp-1', '0x1.0c6145b5b43dap-1', '0x1.0f5e28b67e295p-1',
    '0x1.1255d9bfbd2a8p-1', '0x1.1548596376469p-1', '0x1.1835a88be7c13p-1', '0x1.1b1dc87904284p-1',
    '0x1.1e00babdefeb3p-1', '0x1.20de813e823b1p-1', '0x1.23b71e2cc9e6ap-1', '0x1.268a940696da6p-1',
    '0x1.2958e59308e30p-1', '0x1.2c2215e024465p-1', '0x1.2ee628406cbcap-1', '0x1.31a52048874bep-1',
    '0x1.345f01cce37bbp-1', '0x1.3713d0df6c503p-1', '0x1.39c391cd41719p-1', '0x1.3c6e491c78dc4p-1',
    '0x1.3f13fb89e96f4p-1', '0x1.41b4ae06fea41p-1', '0x1.445065b795b55p-1', '0x1.46e727efe4715p-1',
    '0x1.4978fa3269ee1p-1', '0x1.4c05e22de94e4p-1', '0x1.4e8de5bb6ec04p-1', '0x1.51110adc5ed81p-1',
    '0x1.538f57b89061ep-1', '0x1.5608d29c70c34p-1', '0x1.587d81f732fbap-1', '0x1.5aed6c5909517p-1',
    '0x1.5d58987169b18p-1', '0x1.5fbf0d0d5cc49p-1', '0x1.6220d115d7b8dp-1', '0x1.647deb8e20b8fp-1',
    '0x1.66d663923e086p-1', '0x1.692a40556fb6ap-1', '0x1.6b798920b3d98p-1', '0x1.6dc44551553aep-1',
    '0x1.700a7c5784633p-1', '0x1.724c35b4fae7bp-1', '0x1.748978fba8e0fp-1', '0x1.76c24dcc6c6c0p-1',
    '0x1.78f6bbd5d315ep-1', '0x1.7b26cad2e50fdp-1', '0x1.7d528289fa093p-1', '0x1.7f79eacb97898p-1',
    '0x1.819d0b7158a4cp-1', '0x1.83bbec5cdee22p-1', '0x1.85d69576cc2c5p-1', '0x1.87ed0eadc5a2ap-1',
    '0x1.89ff5ff57f1f7p-1', '0x1.8c0d9145cf49dp-1', '0x1.8e17aa99cc05dp-1', '0x1.901db3eeef187p-1',
    '0x1.921fb54442d18p-1',
)
ATAN_HI_HEX = (
    '0x0.0p+0', '0x1.fffd555bbba98p-8', '0x1.fff555bbb729bp-7', '0x1.7fee0184a5c36p-6',
    '0x1.ffd55bba97625p-6', '0x1.3fd65f169c9dap-5', '0x1.7fb818430da2ap-5', '0x1.bf8ddf139c444p-5',
    '0x1.ff55bb72cfdeap-5', '0x1.1f86dbf082d59p-4', '0x1.3f59f0e7c559ep-4', '0x1.5f2324fd2d7b3p-4',
    '0x1.7ee182602f10fp-4', '0x1.9e94153cfdcf2p-4', '0x1.be39ebe6f07c4p-4', '0x1.ddd21701eba6fp-4',
    '0x1.fd5ba9aac2f6ep-4', '0x1.0e6adccf40882p-3', '0x1.1e1fafb043727p-3', '0x1.2dcbdb2fba200p-3',
    '0x1.3d6eee8c6626dp-3', '0x1.4d087a9da4f18p-3', '0x1.5c9811e3ec26ap-3', '0x1.6c1d4898933d9p-3',
    '0x1.7b97b4bce5b03p-3', '0x1.8b06ee2879c29p-3', '0x1.9a6a8e96c8627p-3', '0x1.a9c231b40327ap-3',
    '0x1.b90d7529260a3p-3', '0x1.c84bf8a742e6ep-3', '0x1.d77d5df205737p-3', '0x1.e6a148e96ec4ep-3',
    '0x1.f5b75f92c80dep-3', '0x1.025fa510665b6p-2', '0x1.09dc597d86363p-2', '0x1.1151a362431cap-2',
    '0x1.18bf5a30bf179p-2', '0x1.2025567e47c96p-2', '0x1.278372057ef46p-2', '0x1.2ed987a823cffp-2',
    '0x1.362773707ebccp-2', '0x1.3d6d129271135p-2', '0x1.44aa436c2af0ap-2', '0x1.4bdee586890e7p-2',
    '0x1.530ad9951cd4ap-2', '0x1.5a2e0175e0f4fp-2', '0x1.614840309cfe2p-2', '0x1.685979f5fa6fep-2',
    '0x1.6f61941e4def1p-2', '0x1.7660752817502p-2', '0x1.7d5604b63b3f8p-2', '0x1.84422b8df95d8p-2',
    '0x1.8b24d394a1b26p-2', '0x1.91fde7cd0c663p-2', '0x1.98cd5454d6b19p-2', '0x1.9f93066168002p-2',
    '0x1.a64eec3cc23fdp-2', '0x1.ad00f5422058cp-2', '0x1.b3a911da65c6dp-2', '0x1.ba473378624a6p-2',
    '0x1.c0db4c94ec9f0p-2', '0x1.c76550aad71f9p-2', '0x1.cde53432c1351p-2', '0x1.d45aec9ec862cp-2',
    '0x1.dac670561bb50p-2', '0x1.e127b6b0744b0p-2', '0x1.e77eb7f175a35p-2', '0x1.edcb6d43f8435p-2',
    '0x1.f40dd0b541418p-2', '0x1.fa45dd3029259p-2', '0x1.0039c73c1a40cp-1', '0x1.034b709250489p-1',
    '0x1.0657e94db30d0p-1', '0x1.095f30861a590p-1', '0x1.0c6145b5b43dbp-1', '0x1.0f5e28b67e296p-1',
    '0x1.1255d9bfbd2a9p-1', '0x1.154859637646ap-1', '0x1.1835a88be7c14p-1', '0x1.1b1dc87904285p-1',
    '0x1.1e00babdefeb4p-1', '0x1.20de813e823b2p-1', '0x1.23b71e2cc9e6bp-1', '0x1.268a940696da7p-1',
    '0x1.2958e59308e31p-1', '0x1.2c2215e024466p-1', '0x1.2ee628406cbcbp-1', '0x1.31a52048874bfp-1',
    '0x1.345f01cce37bcp-1', '0x1.3713d0df6c504p-1', '0x1.39c391cd4171ap-1', '0x1.3c6e491c78dc5p-1',
    '0x1.3f13fb89e96f5p-1', '0x1.41b4ae06fea42p-1', '0x1.445065b795b56p-1', '0x1.46e727efe4716p-1',
    '0x1.4978fa3269ee2p-1', '0x1.4c05e22de94e5p-1', '0x1.4e8de5bb6ec05p-1', '0x1.51110adc5ed82p-1',
    '0x1.538f57b89061fp-1', '0x1.5608d29c70c35p-1', '0x1.587d81f732fbbp-1', '0x1.5aed6c5909518p-1',
    '0x1.5d58987169b19p-1', '0x1.5fbf0d0d5cc4ap-1', '0x1.6220d115d7b8ep-1', '0x1.647deb8e20b90p-1',
    '0x1.66d663923e087p-1', '0x1.692a40556fb6bp-1', '0x1.6b798920b3d99p-1', '0x1.6dc44551553afp-1',
    '0x1.700a7c5784634p-1', '0x1.724c35b4fae7cp-1', '0x1.748978fba8e10p-1', '0x1.76c24dcc6c6c1p-1',
    '0x1.78f6bbd5d315fp-1', '0x1.7b26cad2e50fep-1', '0x1.7d528289fa094p-1', '0x1.7f79eacb97899p-1',
    '0x1.819d0b7158a4dp-1', '0x1.83bbec5cdee23p-1', '0x1.85d69576cc2c6p-1', '0x1.87ed0eadc5a2bp-1',
    '0x1.89ff5ff57f1f8p-1', '0x1.8c0d9145cf49ep-1', '0x1.8e17aa99cc05ep-1', '0x1.901db3eeef188p-1',
    '0x1.921fb54442d19p-1',
)
ATAN_LO = np.array([float.fromhex(x) for x in ATAN_LO_HEX])
ATAN_HI = np.array([float.fromhex(x) for x in ATAN_HI_HEX])
# pi as an exact rational lower bound (40 decimals of pi, truncated; checked in test_enclosures.py)
PI_LO_FRAC = Fraction("3.1415926535897932384626433832795028841971")


# ----------------------------------------------------------------------------------------------- arctangent
@njit(cache=True)
def _atan_pos_hi(t):
    """upper bound of atan(t) for a double 0 <= t <= 1: the alternating series has decreasing terms, so the
    partial sum t - t^3/3 + t^5/5 (after a positive term) is at least atan(t)"""
    t2l = dn(t * t)
    t3l = dn(t2l * t)
    a3 = dn(t3l / 3.0)
    t2h = up(t * t)
    t4h = up(t2h * t2h)
    t5h = up(t4h * t)
    a5 = up(t5h / 5.0)
    return up(up(t - a3) + a5)


@njit(cache=True)
def _atan_pos_lo(t):
    """lower bound of atan(t) for a double 0 <= t <= 1: the partial sum t - t^3/3 + t^5/5 - t^7/7"""
    t2h = up(t * t)
    t3h = up(t2h * t)
    a3 = up(t3h / 3.0)
    t2l = dn(t * t)
    t4l = dn(t2l * t2l)
    t5l = dn(t4l * t)
    a5 = dn(t5l / 5.0)
    t6h = up(t3h * t3h)
    t7h = up(t6h * t)
    a7 = up(t7h / 7.0)
    return dn(dn(dn(t - a3) + a5) - a7)


@njit(cache=True)
def atan_small_hi(t):
    """upper bound of atan(t) for a double |t| <= 1 (atan is odd)"""
    if t < 0.0:
        return -_atan_pos_lo(-t)
    return _atan_pos_hi(t)


@njit(cache=True)
def atan_small_lo(t):
    """lower bound of atan(t) for a double |t| <= 1"""
    if t < 0.0:
        return -_atan_pos_hi(-t)
    return _atan_pos_lo(t)


@njit(cache=True)
def atan01_hi(q):
    """upper bound of atan(q) for a double 0 <= q <= 1 + 2^-30"""
    j = int(q * 128.0 + 0.5)
    if j > 128:
        j = 128
    if j <= 0:
        return atan_small_hi(q)
    qj = j * 0.0078125
    nh = up(q - qj)
    if nh >= 0.0:
        th = up(nh / dn(1.0 + dn(q * qj)))
    else:
        th = up(nh / up(1.0 + up(q * qj)))
    return up(ATAN_HI[j] + atan_small_hi(th))


@njit(cache=True)
def atan01_lo(q):
    """lower bound of atan(q) for a double 0 <= q <= 1 + 2^-30"""
    j = int(q * 128.0 + 0.5)
    if j > 128:
        j = 128
    if j <= 0:
        return atan_small_lo(q)
    qj = j * 0.0078125
    nl = dn(q - qj)
    if nl >= 0.0:
        tl = dn(nl / up(1.0 + up(q * qj)))
    else:
        tl = dn(nl / dn(1.0 + dn(q * qj)))
    return dn(ATAN_LO[j] + atan_small_lo(tl))


@njit(cache=True)
def acos_hi(c):
    """upper bound of acos(c) for a double c (c clamped to [-1, 1])"""
    if c >= 1.0:
        return 0.0
    if c <= -1.0:
        return PI_HI
    if c >= 0.0:
        q = up(math.sqrt(up(up(1.0 - c) / dn(1.0 + c))))
        return 2.0 * atan01_hi(q)
    r = dn(dn(1.0 + c) / up(1.0 - c))
    if r < 0.0:
        r = 0.0
    q = dn(math.sqrt(r))
    if q < 0.0:
        q = 0.0
    return min(up(PI_HI - 2.0 * atan01_lo(q)), PI_HI)


@njit(cache=True)
def acos_lo(c):
    """lower bound of acos(c) for a double c (c clamped to [-1, 1])"""
    if c >= 1.0:
        return 0.0
    if c <= -1.0:
        return PI_LO
    if c >= 0.0:
        r = dn(dn(1.0 - c) / up(1.0 + c))
        if r < 0.0:
            r = 0.0
        q = dn(math.sqrt(r))
        if q < 0.0:
            q = 0.0
        return max(2.0 * atan01_lo(q), 0.0)
    q = up(math.sqrt(up(up(1.0 + c) / dn(1.0 - c))))
    return max(dn(PI_LO - 2.0 * atan01_hi(q)), 0.0)


# ----------------------------------------------------------------------------------------------- half-angles
@njit(cache=True)
def psi_hi(s, llo, lhi, b):
    """upper bound of psi(s; l, b) over l in [llo, lhi], 0 < llo <= lhi (Appendix A, "Angle bounds"): the
    arccosine of a lower bound of l/(2s) + (s^2 - b^2)/(2 l s); psi(0; l, b) = pi; pi when llo <= 0"""
    if s <= 0.0 or llo <= 0.0:
        return PI_HI
    c1 = dn(llo / (2.0 * s))
    if s >= b:
        nlo = dn(dn(s - b) * dn(s + b))
        if nlo >= 0.0:
            c2 = dn(nlo / up(2.0 * lhi * s))
        else:
            c2 = dn(nlo / dn(2.0 * llo * s))
    else:
        nlo = dn(dn(s - b) * up(s + b))
        c2 = dn(nlo / dn(2.0 * llo * s))
    c = dn(c1 + c2)
    if c <= -1.0:
        return PI_HI
    return acos_hi(c)


@njit(cache=True)
def psi_lo(s, llo, lhi, b):
    """lower bound of psi(s; l, b) over l in [llo, lhi] (Section 8.4, "Bounds for angles"): the arccosine of an
    upper bound of the cosine, restricted to [-1, 1]; 0 when llo <= 0"""
    if s <= 0.0:
        return PI_LO
    if llo <= 0.0:
        return 0.0
    c1 = up(lhi / (2.0 * s))
    if s >= b:
        nhi = up(up(s - b) * up(s + b))
        if nhi >= 0.0:
            c2 = up(nhi / dn(2.0 * llo * s))
        else:
            c2 = up(nhi / up(2.0 * lhi * s))
    else:
        nhi = up(up(s - b) * dn(s + b))
        if nhi <= 0.0:
            c2 = up(nhi / up(2.0 * lhi * s))
        else:
            c2 = up(nhi / dn(2.0 * llo * s))
    c = up(c1 + c2)
    return acos_lo(c)


@njit(cache=True)
def omega_hi(p1, p2, w):
    """upper bound of Omega(p1, p2, w) = min{2 pi, max{2 p1 + 2 p2 - (p1 + p2 - w)_+, 2 p1, 2 p2}} at upper bounds of
    its arguments (Omega is nondecreasing in each argument, Lemma lem:ring)"""
    a = up(2.0 * p1 + 2.0 * p2)
    bp = dn(dn(p1 + p2) - w)
    if bp < 0.0:
        bp = 0.0
    first = up(a - bp)
    m = max(first, max(2.0 * p1, 2.0 * p2))
    return min(m, TWOPI_HI)


# ----------------------------------------------------------------------------------------------- areas
@njit(cache=True)
def free_area_lo(lek_lo, lek_hi, xe, lfk_lo, lfk_hi, xf, om_k, muk_lo, nring):
    """Proposition prop:cells2 (v): the bound of Lemma lem:free at v_k for the radii xe at v_e and xf at v_f.
    rho_0 = max{xe - lambda_hi_ek, xf - lambda_hi_fk, 0} rounded down, nring rings of equal width (rounded down)
    up to mu_lo_k, each edge rounded down; psi by upper bounds over the side intervals, omega by omega_hi_k.
    A ring whose first half-angle bound is at least pi_lo has Omega >= 2 pi_lo and contributes 0, so the second
    half-angle is then not computed.  Returns the lower bound of the area."""
    rho0 = dn(xe - lek_hi)
    t = dn(xf - lfk_hi)
    if t > rho0:
        rho0 = t
    if rho0 < 0.0:
        rho0 = 0.0
    if rho0 >= muk_lo:
        return 0.0
    w = dn(dn(muk_lo - rho0) / nring)
    if not (w > 0.0):
        return 0.0
    tot = 0.0
    a = rho0
    for i in range(1, nring + 1):
        b = dn(rho0 + dn(i * w))
        if not (b > a):
            continue
        p1 = psi_hi(a, lek_lo, lek_hi, xe)
        if p1 >= PI_LO:
            a = b
            continue
        p2 = psi_hi(a, lfk_lo, lfk_hi, xf)
        if p2 >= PI_LO:
            a = b
            continue
        th = dn(TWOPI_LO - omega_hi(p1, p2, om_k))
        if th > 0.0:
            ar = dn(dn(dn(b - a) * dn(b + a)) * th) * 0.5
            if ar > 0.0:
                tot = dn(tot + ar)
        a = b
    return tot


@njit(cache=True)
def ring_lo(s_in, s_out, l1lo, l1hi, b1, l2lo, l2hi, b2, om):
    """Lemma lem:ring at a vertex for the radii s_in < s_out and the disks of radii b1 (side interval [l1lo, l1hi])
    and b2 (side [l2lo, l2hi]), with upper bounds of both half-angles at s_in and the angle bound om.
    Returns (area lower bound, the upper bound of the first half-angle)."""
    p1 = psi_hi(s_in, l1lo, l1hi, b1)
    p2 = psi_hi(s_in, l2lo, l2hi, b2)
    th = dn(TWOPI_LO - omega_hi(p1, p2, om))
    if not (th > 0.0):
        return 0.0, p1
    ar = dn(dn(dn(s_out - s_in) * dn(s_out + s_in)) * th) * 0.5
    if ar < 0.0:
        ar = 0.0
    return ar, p1


@njit(cache=True)
def ringin_lo(s_in, s_out, lek_lo, lek_hi, muk_lo, pf_hi, om_lo, om_hi):
    """Proposition prop:cells2 (vii): the expression of Lemma lem:ringin at v_e for the radii s_in < s_out with
    psi'' a lower bound of psi(s_out; l, mu_lo_k) over the side interval of (e, k), psi' = pf_hi an upper bound of
    psi(s_in; l, b_j) over the side interval of (e, f), om_lo in the first and om_hi in the second correction"""
    pin = psi_lo(s_out, lek_lo, lek_hi, muk_lo)
    if not (pin > 0.0):
        return 0.0
    sm = up(pin + pf_hi)
    t1 = up(sm - om_lo)
    if t1 < 0.0:
        t1 = 0.0
    t2 = up(up(sm + om_hi) - TWOPI_LO)
    if t2 < 0.0:
        t2 = 0.0
    ang = dn(dn(2.0 * pin - t1) - t2)
    if not (ang > 0.0):
        return 0.0
    ar = dn(dn(dn(s_out - s_in) * dn(s_out + s_in)) * ang) * 0.5
    if ar < 0.0:
        ar = 0.0
    return ar


@njit(cache=True)
def union_hi(sq, e, f, k, xe, xf, xk):
    """upper bound of the area of the union of the disks of radii xe, xf, xk at v_e, v_f, v_k for the triangle with
    third vertex zhat, with the radius at v_3 increased by delta (rounded up)"""
    r0 = 0.0
    r1 = 0.0
    r2 = 0.0
    if e == 0:
        r0 = xe
    elif e == 1:
        r1 = xe
    else:
        r2 = xe
    if f == 0:
        r0 = xf
    elif f == 1:
        r1 = xf
    else:
        r2 = xf
    if k == 0:
        r0 = xk
    elif k == 1:
        r1 = xk
    else:
        r2 = xk
    r2 = up(r2 + sq[2])
    return union3(r0, r1, r2, sq[21:45])[1]


@njit(cache=True)
def i7_lo(U, r):
    return I52_72(U, U, r, r)[2]


@njit(cache=True)
def i7_hi(U, r):
    return I52_72(U, U, r, r)[3]


# ----------------------------------------------------------------------------------------------- square data
@njit(cache=True)
def square_row(ix, ie, h):
    """data of the square [ix h, (ix+1) h] x [ie h, (ie+1) h] (Proposition prop:Tcells (i), (iii) and
    Proposition prop:cells2): side bounds |zhat| +- delta, angle bounds from the law of cosines at zhat with the
    margins 1.05 delta / |zhat - p| of Appendix A (bound pi, or 0 for the lower bounds, when the quotient may
    exceed 1/2)"""
    row = np.zeros(NSQ)
    x0 = ix * h
    y0 = ie * h
    xc = x0 + 0.5 * h
    yc = y0 + 0.5 * h
    delta = up(h * ISQ2_HI)
    g = make_geo(xc, yc)
    n13lo = g[0]
    n13hi = g[1]
    n23lo = g[2]
    n23hi = g[3]
    row[0] = xc
    row[1] = yc
    row[2] = delta
    row[3] = 1.0
    row[6] = 1.0
    row[4] = dn(n13lo - delta)
    row[7] = up(n13hi + delta)
    row[5] = dn(n23lo - delta)
    row[8] = up(n23hi + delta)
    # longer side at v_i: v1 pairs (0, 1), v2 pairs (0, 2), v3 pairs (1, 2)
    row[9] = max(row[6], row[7])
    row[10] = max(row[6], row[8])
    row[11] = max(row[7], row[8])
    row[12] = max(row[3], row[4])
    row[13] = max(row[3], row[5])
    row[14] = max(row[4], row[5])
    # cosines of the angles of the triangle (0,0), (1,0), zhat: xc/|zhat|, (1 - xc)/|zhat - (1,0)|,
    # (xc^2 + yc^2 - xc)/(|zhat| |zhat - (1,0)|)
    c1lo = dn(xc / n13hi)
    c1hi = up(xc / n13lo)
    omx = 1.0 - xc
    c2lo = dn(dn(omx) / n23hi)
    c2hi = up(up(omx) / n23lo)
    nlo = dn(dn(dn(xc * xc) + dn(yc * yc)) - xc)
    nhi = up(up(up(xc * xc) + up(yc * yc)) - xc)
    dlo = dn(n13lo * n23lo)
    dhi = up(n13hi * n23hi)
    if nlo >= 0.0:
        c3lo = dn(nlo / dhi)
    else:
        c3lo = dn(nlo / dlo)
    if nhi >= 0.0:
        c3hi = up(nhi / dlo)
    else:
        c3hi = up(nhi / dhi)
    w1h = acos_hi(c1lo)
    w2h = acos_hi(c2lo)
    w3h = acos_hi(c3lo)
    w1l = acos_lo(c1hi)
    w2l = acos_lo(c2hi)
    w3l = acos_lo(c3hi)
    q1 = up(delta / n13lo)
    q2 = up(delta / n23lo)
    m1 = up(1.05 * q1)
    m2 = up(1.05 * q2)
    m3 = up(m1 + m2)
    big1 = q1 > 0.5
    big2 = q2 > 0.5
    row[15] = PI_HI if big1 else min(up(w1h + m1), PI_HI)
    row[16] = PI_HI if big2 else min(up(w2h + m2), PI_HI)
    row[17] = PI_HI if (big1 or big2) else min(up(w3h + m3), PI_HI)
    row[18] = 0.0 if big1 else max(dn(w1l - m1), 0.0)
    row[19] = 0.0 if big2 else max(dn(w2l - m2), 0.0)
    row[20] = 0.0 if (big1 or big2) else max(dn(w3l - m3), 0.0)
    for i in range(24):
        row[21 + i] = g[i]
    return row


@njit(cache=True)
def build_rows(corners, h):
    n = corners.shape[0]
    SQ = np.empty((n, NSQ))
    for q in range(n):
        SQ[q] = square_row(corners[q, 0], corners[q, 1], h)
    return SQ


# ----------------------------------------------------------------------------------------------- cell value
@njit(cache=True)
def thresholds(kappa, omk, sq, k, z1):
    """Proposition prop:cells2 (i) and (iii): abar, A_f, A_e (rounded up) and s_0 for the open vertex k and the
    upper level edge z1; omk is an upper bound of 1 - kappa"""
    e = E_OF[k]
    f = F_OF[k]
    lef_hi = sq[6 + P_EF[k]]
    lek_hi = sq[6 + P_EK[k]]
    z2 = 2.0 * z1
    abar = up(z2 + up(lef_hi / kappa))
    Af = max(sq[9 + f], up(z2 + up(up(omk * sq[9 + k]) / kappa)))
    Ae = max(sq[9 + e], up(up(z2 + up(lek_hi / kappa)) - sq[12 + k]))
    s0 = max(Ae, up(abar - Af))
    return abar, Af, Ae, s0


@njit(cache=True)
def next_strip(sp, Ae, abar, Af, d):
    """Proposition prop:cells2 (iii): s_j = max{s_{j-1} - d (rounded down), A_e}, b_j = max{abar - s_j (rounded up),
    A_f}"""
    s = dn(sp - d)
    if s < Ae:
        s = Ae
    b = up(abar - s)
    if b < Af:
        b = Af
    return s, b


@njit(cache=True)
def psi2_k(kappa, omk, sq, k, z1, rbar, d, nring, cnt):
    """Psi_{Z,l,k} of Proposition prop:cells2 (the bracket of Proposition prop:scale2) for the square data sq,
    the upper level edge z1 and rbar; omk is an upper bound of 1 - kappa"""
    e = E_OF[k]
    f = F_OF[k]
    pef = P_EF[k]
    pek = P_EK[k]
    pfk = P_FK[k]
    lef_lo = sq[3 + pef]
    lef_hi = sq[6 + pef]
    lek_lo = sq[3 + pek]
    lek_hi = sq[6 + pek]
    lfk_lo = sq[3 + pfk]
    lfk_hi = sq[6 + pfk]
    muh_k = sq[9 + k]
    mul_k = sq[12 + k]
    omh_k = sq[15 + k]
    omh_e = sq[15 + e]
    oml_e = sq[18 + e]
    abar, Af, Ae, s0 = thresholds(kappa, omk, sq, k, z1)
    val = 0.0
    # quadrant
    cnt[4] += 1
    L0 = free_area_lo(lek_lo, lek_hi, s0, lfk_lo, lfk_hi, Af, omh_k, mul_k, nring)
    if L0 > 0.0:
        U0 = union_hi(sq, e, f, k, s0, Af, muh_k)
        cnt[3] += 1
        cnt[5] += 1
        t = dn(L0 * i7_lo(U0, rbar))
        if t > 0.0:
            val = t
    # strips
    sp = s0
    while sp > Ae:
        s, b = next_strip(sp, Ae, abar, Af, d)
        cnt[2] += 1
        cnt[4] += 1
        Lj = free_area_lo(lek_lo, lek_hi, sp, lfk_lo, lfk_hi, b, omh_k, mul_k, nring)
        Dj, pf = ring_lo(s, sp, lef_lo, lef_hi, b, lek_lo, lek_hi, muh_k, omh_e)
        Lr = ringin_lo(s, sp, lek_lo, lek_hi, mul_k, pf, oml_e, omh_e)
        if Lj > 0.0 or Lr > 0.0:
            Uj = union_hi(sq, e, f, k, s, b, muh_k)
            cnt[3] += 1
            i1 = i7_lo(Uj, rbar)
            cnt[5] += 1
            term = 0.0
            if Lj > 0.0 and Dj > 0.0:
                i2 = i7_hi(dn(Uj + Dj), rbar)
                cnt[5] += 1
                term = dn(Lj * dn(i1 - i2))
            if Lr > 0.0:
                term = dn(term + dn(Lr * i1))
            if term > 0.0:
                val = dn(val + term) if val > 0.0 else term
        sp = s
    return val


@njit(cache=True)
def psi2_cell(kappa, c, sq, z0, z1, d, nring, cnt):
    """sum over k of Psi_{Z,l,k} for the level cell [z0, z1] (c < 0 and z0 > 0, or c = 0)"""
    cnt[0] += 1
    if c < 0.0:
        if not (z0 > 0.0):
            return 0.0
        rbar = up(-c / dn(2.0 * kappa * z0))
        # every union contains a disk of radius A_f >= 1, so U >= pi; if U rbar^2 > 690 is proved for U = pi,
        # every lower bound of I7 is 0 (tind_core.I52_72) and the cell value is 0
        if dn(PI_LO * dn(rbar * rbar)) > 690.0:
            return 0.0
    else:
        rbar = 0.0
    omk = up(1.0 - kappa)
    tot = 0.0
    for k in range(3):
        v = psi2_k(kappa, omk, sq, k, z1, rbar, d, nring, cnt)
        if v > 0.0:
            tot = dn(tot + v) if tot > 0.0 else v
    if tot > 0.0:
        cnt[1] += 1
    return tot


@njit(cache=True)
def psi2_cell_parts(kappa, c, sq, z0, z1, d, nring):
    """the three values Psi_{Z,l,k}, k = 0, 1, 2 (for tests)"""
    out = np.zeros(3)
    cnt = np.zeros(NCNT, dtype=np.int64)
    if c < 0.0:
        if not (z0 > 0.0):
            return out
        rbar = up(-c / dn(2.0 * kappa * z0))
        if dn(PI_LO * dn(rbar * rbar)) > 690.0:
            return out
    else:
        rbar = 0.0
    omk = up(1.0 - kappa)
    for k in range(3):
        out[k] = psi2_k(kappa, omk, sq, k, z1, rbar, d, nring, cnt)
    return out


# ----------------------------------------------------------------------------------------------- grid sums
@njit(parallel=True, cache=True)
def grid_sums(kappa, c, SQ, zeta, l0, l1, d, nring, nblocks):
    """per block b and level cell l (l0 <= l < l1) the sum over the squares q = b, b + nblocks, ... of the cell
    values for [zeta[l], zeta[l+1]], each sum rounded down; the block structure does not depend on the number of
    threads, so the result is the same for every thread count"""
    ncell = l1 - l0
    acc = np.zeros((nblocks, ncell))
    cnts = np.zeros((nblocks, NCNT), dtype=np.int64)
    nsq = SQ.shape[0]
    for b in prange(nblocks):
        cnt = np.zeros(NCNT, dtype=np.int64)
        for q in range(b, nsq, nblocks):
            for l in range(l0, l1):
                v = psi2_cell(kappa, c, SQ[q], zeta[l], zeta[l + 1], d, nring, cnt)
                if v > 0.0:
                    a = acc[b, l - l0]
                    acc[b, l - l0] = dn(a + v) if a > 0.0 else v
        for i in range(NCNT):
            cnts[b, i] = cnt[i]
    return acc, cnts


# ----------------------------------------------------------------------------------------------- grids (Python)
def squares(kxy):
    """integer corners (ix, ie) of the squares [ix h, (ix+1) h] x [ie h, (ie+1) h], h = 2^-(kxy+1), contained in D,
    decided in exact integer arithmetic: N = 1/h, (ix+1) <= N/2 and (N - ix)^2 + (ie+1)^2 <= N^2 (the corner
    (ix h, (ie+1) h) is the corner farthest from (1,0)); order: ie outer, ix inner"""
    N = 1 << (kxy + 1)
    out = []
    for ie in range(N):
        row = [(ix, ie) for ix in range(0, N // 2) if (N - ix) ** 2 + (ie + 1) ** 2 <= N * N]
        if not row:
            break
        out.extend(row)
    return np.array(out, dtype=np.int64)


def zeta_edges(step, zmax):
    """edges i * step, i = 0 .. ceil(zmax / step), each the double product (Section 8.7, "Grids"; the same
    construction as the production runner)"""
    n = int(math.ceil(zmax / step))
    return np.array([i * step for i in range(n + 1)])


def frac(x):
    return Fraction(float(x))


def floor_double(F):
    """largest double <= the rational F"""
    x = float(F)
    while Fraction(x) > F:
        x = float(np.nextafter(x, -np.inf))
    while True:
        y = float(np.nextafter(x, np.inf))
        if Fraction(y) <= F:
            x = y
        else:
            return x


def decimal_down(F, digits=25):
    """decimal string of the rational F > 0 rounded down to the given number of significant digits"""
    if F <= 0:
        return "0" if F == 0 else "-" + decimal_up(-F, digits)
    e = 0
    while F * Fraction(10) ** (-e) >= 1:
        e += 1
    while F * Fraction(10) ** (-e) < Fraction(1, 10):
        e -= 1
    scale = Fraction(10) ** (digits - e)
    m = (F * scale).numerator // (F * scale).denominator
    s = str(m).rjust(digits, "0")
    if e <= 0:
        return "0." + "0" * (-e) + s
    return s[:e] + "." + s[e:]


def decimal_up(F, digits=25):
    if F <= 0:
        return "0" if F == 0 else "-" + decimal_down(-F, digits)
    e = 0
    while F * Fraction(10) ** (-e) >= 1:
        e += 1
    while F * Fraction(10) ** (-e) < Fraction(1, 10):
        e -= 1
    scale = Fraction(10) ** (digits - e)
    q = F * scale
    m = -((-q.numerator) // q.denominator)
    s = str(m).rjust(digits, "0")
    if e <= 0:
        return "0." + "0" * (-e) + s
    return s[:e] + "." + s[e:]


def total_from_levels(kappa, h, zeta, level_sums):
    """4 pi kappa h^2 sum_l (zeta_{l+1} - zeta_l) S_l in exact rational arithmetic with the rational lower bound
    PI_LO_FRAC of pi; level_sums maps the level index l to the exact rational S_l (a sum of rounded-down doubles)"""
    s = Fraction(0)
    for l, S in level_sums.items():
        s += (frac(zeta[l + 1]) - frac(zeta[l])) * S
    return 4 * PI_LO_FRAC * frac(kappa) * frac(h) ** 2 * s
