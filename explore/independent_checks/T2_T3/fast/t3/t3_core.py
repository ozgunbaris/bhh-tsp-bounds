"""
Enclosures for the independent fast lower bound of T3 (paper/bhh_bounds.tex, Section 8.5, Proposition prop:cells3).

Written from the statements of the paper.  No production routine is read or called.  Every inexact double operation
whose result enters a bound is followed by np.nextafter in the direction of the bound (up / dn of tind_core).
Imported from the independent program for T (explore/independent_checks/T): up, dn, imul, idiv_pos, exp_neg,
gamma_25_35 (Gamma(5/2, x), Gamma(7/2, x)), union3 (two-sided union area of three disks by Green's formula) and,
from tind_cells, psibar_paper (upper bound of psi of Appendix A, "Angle bounds") and omega_hi (Omega of Lemma lem:ring).

New here
  atan_lo, atan_hi, atan2_iv   arctangent with a relative width of a few units in the last place: table of
                               atan(j/16) in double-double (checked against mpmath in test_enclosures.py), reduction
                               atan z = atan c + atan((z - c)/(1 + z c)) with c = j/16 nearest to z, six terms of the
                               alternating series of atan u, |u| <= 1/32, and the next term as remainder bound;
                               atan z = pi/2 - atan(1/z) for z > 1.  (The arctangent of tind_core has relative widths up
                               to 9e-15, which is too wide for the differences of free areas below.)
  gam9_11                      Gamma(9/2, x) and Gamma(11/2, x) from Gamma(7/2, x) and Gamma(s+1, x) = s Gamma(s, x)
                               + x^s e^{-x} (Appendix A, "Incomplete gamma function")
  I9_lo, I9_hi, I11_lo         I_p(U, r) = U^{-p/2} Gamma(p/2, U r^2) (Section 8.5, before Proposition prop:scale3)
  pair_geom                    two circles: half chord s, R cos(phi) and the half-width phi of the arc of each circle
                               that lies in the other closed disk (phi = psi(R_C; l, R_D) of Lemma lem:ring, clamped)
  free_angle                   measure of the part of a circle outside two arcs
  green_diff                   integral of x dy - y dx over the arcs of a circle inside one disk and outside another
  lam_hat                      area of B(v_k, rho) outside B(v_e, R_E) u B(v_f, R_F) for the triangle (0,0), (1,0),
                               zhat, which equals Uhat_3(rho) - Uhat_2 of Lemma lem:freeexact (choice (B) of
                               Proposition prop:cells3(vii))
  ring_lo                      the bound of Lemma lem:ring (number (viii) of Proposition prop:cells3)

Area of B(v_k, rho) outside two disks (lam_hat).  Put the origin at v_k.  The boundary of K \\ (E u F), with
K = B(v_k, rho), E = B(v_e, R_E), F = B(v_f, R_F), consists of the arcs of the circle of K outside E u F
(counterclockwise), the arcs of the circle of E inside K and outside F and the arcs of the circle of F inside K and
outside E (both clockwise).  Green's formula gives 2 |K \\ (E u F)| = rho^2 theta_K - G_E - G_F, where theta_K is the
angle of the circle of K outside E u F, and G_C is the integral of x dy - y dx over the arcs of the circle C.  On a
circle with radius R and centre c at distance l from the origin, with the angle tau measured from the direction of
the centre towards the origin, x dy - y dx = (R^2 - l R cos tau) d tau.  The arc of this circle in K is
[-phi_CK, phi_CK]; the arc in the other disk D is [w - phi_CD, w + phi_CD] up to a reflection, which does not change
the integral, with w the interior angle of the triangle at the centre of C.  The radii satisfy R >= l (the centre v_k
lies in E and in F, Lemma lem:freeexact and Proposition prop:cells3, "Free areas"), so Phi(x) = R^2 x - l R sin x is
nondecreasing, and the integral over [-a, a] \\ [w - b, w + b] is 2 Phi(a) - near - far with
  near = (min(Phi(a), Phi(w + b)) - max(-Phi(a), Phi(w - b)))_+ ,  far = (Phi(w + b) - 2 pi R^2 + Phi(a))_+ ,
the parts of [w - b, w + b] and of its translate by -2 pi that meet [-a, a].  The case without a near part, the case
of one partial overlap and the case of a covered circle have shorter formulas that are used when the rounded data
prove them; the general formula is used otherwise, so no case needs a fallback.  The same formulas with R = 1, l = 0
give theta_K.
"""
import math
import os
import sys
import hashlib

_HERE = os.path.dirname(os.path.abspath(__file__))
_TDIR = os.path.normpath(os.path.join(_HERE, "..", "..", "..", "T"))
# The compile cache of Numba goes to the folder numba_cache next to this file unless NUMBA_CACHE_DIR is already set.
os.environ.setdefault("NUMBA_CACHE_DIR", os.path.join(_HERE, "numba_cache"))
import numpy as np                  # noqa: E402
from numba import njit              # noqa: E402
from numba.core import config as _nbconfig   # noqa: E402
if not _nbconfig.CACHE_DIR:         # numba was imported before the variable was set
    _nbconfig.reload_config()

_SOURCES = [os.path.join(_HERE, "t3_core.py"), os.path.join(_HERE, "t3_cells.py"),
            os.path.join(_TDIR, "tind_core.py"), os.path.join(_TDIR, "tind_cells.py")]


def _purge_stale_cache():
    """Numba keys a cached function by its own source file only, so a cached function of t3_cells.py keeps the code
    of the functions of t3_core.py, tind_core.py or tind_cells.py that it called when it was compiled.  The sha256 of
    the four source files is kept in the cache folder; when it differs, the cached code of the four modules is
    deleted before any function is compiled or loaded."""
    cdir = _nbconfig.CACHE_DIR
    if not cdir:
        return
    hsh = hashlib.sha256()
    for p in _SOURCES:
        hsh.update(open(p, "rb").read())
    digest = hsh.hexdigest()
    stamp = os.path.join(cdir, "t3_sources.sha256")
    try:
        old = open(stamp).read().strip()
    except OSError:
        old = ""
    if old == digest:
        return
    mods = ("t3_core", "t3_cells", "tind_core", "tind_cells")
    if os.path.isdir(cdir):
        for root, _dirs, files in os.walk(cdir):
            for fn in files:
                if fn.split(".")[0] in mods and (fn.endswith(".nbi") or fn.endswith(".nbc")):
                    os.remove(os.path.join(root, fn))
    os.makedirs(cdir, exist_ok=True)
    with open(stamp, "w") as fo:
        fo.write(digest + "\n")


_purge_stale_cache()
if _TDIR not in sys.path:
    sys.path.insert(0, _TDIR)
from tind_core import (up, dn, imul, idiv_pos, exp_neg, gamma_25_35, union3, make_geo,   # noqa: E402
                       PI_LO, PI_HI, TWOPI_LO, TWOPI_HI, ISQ2_HI)
from tind_cells import psibar_paper, omega_hi                                            # noqa: E402

INF = np.inf
_F = float.fromhex

# atan(j/16) = H + L with |L - (atan(j/16) - H)| <= ulp(L)/2 (mpmath, 300 bits; test_enclosures.py checks the table)
ATAB_H = np.array([0.0, _F('0x1.ff55bb72cfdeap-5'), _F('0x1.fd5ba9aac2f6ep-4'), _F('0x1.7b97b4bce5b02p-3'),
                   _F('0x1.f5b75f92c80ddp-3'), _F('0x1.362773707ebccp-2'), _F('0x1.6f61941e4def1p-2'),
                   _F('0x1.a64eec3cc23fdp-2'), _F('0x1.dac670561bb4fp-2'), _F('0x1.0657e94db30d0p-1'),
                   _F('0x1.1e00babdefeb4p-1'), _F('0x1.345f01cce37bbp-1'), _F('0x1.4978fa3269ee1p-1'),
                   _F('0x1.5d58987169b18p-1'), _F('0x1.700a7c5784634p-1'), _F('0x1.819d0b7158a4dp-1'),
                   _F('0x1.921fb54442d18p-1')])
_ATAB_L = np.array([0.0, _F('-0x1.c934d86d23f1dp-60'), _F('-0x1.cd37686760c17p-59'), _F('0x1.347b0b4f881cap-58'),
                    _F('0x1.8ab6e3cf7afbdp-57'), _F('-0x1.963a544b672d8p-57'), _F('-0x1.c63aae6f6e918p-56'),
                    _F('-0x1.24dec1b50b7ffp-56'), _F('0x1.a2b7f222f65e2p-56'), _F('-0x1.d5b495f6349e6p-56'),
                    _F('-0x1.928df287a668fp-58'), _F('0x1.1021137c71102p-55'), _F('0x1.2419a87f2a458p-56'),
                    _F('0x1.0028e4bc5e7cap-57'), _F('-0x1.8c34d25aadef6p-56'), _F('-0x1.bf76229d3b917p-56'),
                    _F('0x1.1a62633145c07p-55')])
ATAB_LD = np.nextafter(_ATAB_L, -INF)
ATAB_LU = np.nextafter(_ATAB_L, INF)
ATAB_LD[0] = 0.0
ATAB_LU[0] = 0.0
# pi = PI_H + PI_L and pi/2 = PIH_H + PIH_L with the same convention
PI_H = _F('0x1.921fb54442d18p+1')
PI_LD = float(np.nextafter(_F('0x1.1a62633145c07p-53'), -INF))
PI_LU = float(np.nextafter(_F('0x1.1a62633145c07p-53'), INF))
PIH_H = _F('0x1.921fb54442d18p+0')
PIH_LD = float(np.nextafter(_F('0x1.1a62633145c07p-54'), -INF))
PIH_LU = float(np.nextafter(_F('0x1.1a62633145c07p-54'), INF))
# enclosures of 1/(2n+1): the quotient is correctly rounded, so the true value lies between its neighbours
_R = {n: (float(np.nextafter(1.0 / n, -INF)), float(np.nextafter(1.0 / n, INF))) for n in (3, 5, 7, 9, 11, 13)}
R3_LO, R3_HI = _R[3]
R5_LO, R5_HI = _R[5]
R7_LO, R7_HI = _R[7]
R9_LO, R9_HI = _R[9]
R11_LO, R11_HI = _R[11]
R13_LO, R13_HI = _R[13]


# ----------------------------------------------------------------------------------------------- arctangent
@njit(cache=True)
def _ser_lo(u):
    """lower bound of atan(u) for a double 0 <= u <= 0.0313: u S(u^2), S(v) = 1 - v/3 + v^2/5 - ... ; the partial sum
    S5 through -v^5/11 satisfies S5 <= S <= S5 + v^6/13; S decreases in v, so v is rounded upward."""
    v = up(u * u)
    a5 = dn(R9_LO - up(v * R11_HI))
    a4 = up(R7_HI - dn(v * a5))
    a3 = dn(R5_LO - up(v * a4))
    a2 = up(R3_HI - dn(v * a3))
    s = dn(1.0 - up(v * a2))
    return dn(u * s)


@njit(cache=True)
def _ser_hi(u):
    """upper bound of atan(u) for a double 0 <= u <= 0.0313 (see _ser_lo)"""
    v = dn(u * u)
    a5 = up(R9_HI - dn(v * R11_LO))
    a4 = dn(R7_LO - up(v * a5))
    a3 = up(R5_HI - dn(v * a4))
    a2 = dn(R3_LO - up(v * a3))
    s = up(1.0 - dn(v * a2))
    vu = up(u * u)
    v3 = up(up(vu * vu) * vu)
    s = up(s + up(up(v3 * v3) * R13_HI))
    return up(u * s)


@njit(cache=True)
def _atan01(z, upper):
    """bound of atan(z) for a double 0 <= z <= 1: atan z = atan c + atan((z - c)/(1 + z c)), c = j/16 nearest to z;
    z - c is exact (Sterbenz) for j >= 1 because |z - c| <= 1/32 <= c/2"""
    j = int(z * 16.0 + 0.5)
    if j > 16:
        j = 16
    if j == 0:
        if upper:
            return _ser_hi(z)
        return _ser_lo(z)
    c = j * 0.0625
    d = z - c
    p = z * c
    if upper:
        if d >= 0.0:
            u = up(d / dn(1.0 + dn(p)))
        else:
            u = up(d / up(1.0 + up(p)))
        if u >= 0.0:
            a = _ser_hi(u)
        else:
            a = -_ser_lo(-u)
        return up(ATAB_H[j] + up(ATAB_LU[j] + a))
    if d >= 0.0:
        u = dn(d / up(1.0 + up(p)))
    else:
        u = dn(d / dn(1.0 + dn(p)))
    if u >= 0.0:
        a = _ser_lo(u)
    else:
        a = -_ser_hi(-u)
    return dn(ATAB_H[j] + dn(ATAB_LD[j] + a))


@njit(cache=True)
def atan_lo(z):
    """lower bound of atan(z) for a double z >= 0 (z = inf allowed)"""
    if z <= 1.0:
        return max(_atan01(z, False), 0.0)
    if z == INF:
        return dn(PIH_H + PIH_LD)
    w = min(up(1.0 / z), 1.0)
    return dn(PIH_H + dn(PIH_LD - _atan01(w, True)))


@njit(cache=True)
def atan_hi(z):
    """upper bound of atan(z) for a double z >= 0"""
    if z <= 1.0:
        return _atan01(z, True)
    if z == INF:
        return up(PIH_H + PIH_LU)
    w = dn(1.0 / z)
    return up(PIH_H + up(PIH_LU - _atan01(w, False)))


@njit(cache=True)
def atan2_lo(s, t):
    """lower bound of the angle in [0, pi] of the point (t, s), s >= 0 (the hull [0, pi] for s = t = 0)"""
    if s == 0.0:
        if t < 0.0:
            return dn(PI_H + PI_LD)
        return 0.0
    if t > 0.0:
        if s <= t:
            return atan_lo(dn(s / t))
        return dn(PIH_H + dn(PIH_LD - atan_hi(up(t / s))))
    if t == 0.0:
        return dn(PIH_H + PIH_LD)
    if s <= -t:
        return dn(PI_H + dn(PI_LD - atan_hi(up(s / (-t)))))
    return dn(PIH_H + dn(PIH_LD + atan_lo(dn((-t) / s))))


@njit(cache=True)
def atan2_hi(s, t):
    """upper bound of the angle in [0, pi] of the point (t, s), s >= 0 (the hull [0, pi] for s = t = 0)"""
    if s == 0.0:
        if t > 0.0:
            return 0.0
        return up(PI_H + PI_LU)
    if t > 0.0:
        if s <= t:
            return atan_hi(up(s / t))
        return up(PIH_H + up(PIH_LU - atan_lo(dn(t / s))))
    if t == 0.0:
        return up(PIH_H + PIH_LU)
    if s <= -t:
        return up(PI_H + up(PI_LU - atan_lo(dn(s / (-t)))))
    return up(PIH_H + up(PIH_LU + atan_hi(up((-t) / s))))


@njit(cache=True)
def atan2_iv(slo, shi, tlo, thi):
    """enclosure of the angle in [0, pi] of the points (t, s), slo <= s <= shi (slo >= 0), tlo <= t <= thi.  The angle
    decreases in t; it increases in s for t > 0 and decreases in s for t < 0."""
    if thi > 0.0:
        lo = atan2_lo(slo, thi)
    else:
        lo = atan2_lo(shi, thi)
    if tlo > 0.0:
        hi = atan2_hi(shi, tlo)
    else:
        hi = atan2_hi(slo, tlo)
    return max(lo, 0.0), min(hi, up(PI_H + PI_LU))


# ----------------------------------------------------------------------------------------------- size integrals
@njit(cache=True)
def gam9_11(x, which):
    """bounds of Gamma(9/2, x) and Gamma(11/2, x) at a double x >= 0: which = 0 lower bounds, 1 upper bounds.
    Gamma(9/2, x) = (7/2) Gamma(7/2, x) + x^{7/2} e^{-x},  Gamma(11/2, x) = (9/2) Gamma(9/2, x) + x^{9/2} e^{-x}; all
    terms are positive.  For x >= 700: q^{9/2} e^{-q} <= e^{-q/2} for q >= 700 (4.5 ln 700 < 350), so both values lie
    in [0, 2 e^{-350}] and [0, 1e-151] is used (2 e^{-350} < 2e-152)."""
    if x >= 700.0:
        if which == 0:
            return 0.0, 0.0
        return 1e-151, 1e-151
    g5lo, g5hi, g7lo, g7hi = gamma_25_35(x, x)
    elo, ehi = exp_neg(x, x)
    if which == 0:
        sx = dn(math.sqrt(x))
        x3 = dn(dn(x * x) * x)
        p35 = dn(x3 * sx)
        p45 = dn(p35 * x)
        g9 = dn(dn(3.5 * g7lo) + dn(p35 * elo))
        g11 = dn(dn(4.5 * g9) + dn(p45 * elo))
        return max(g9, 0.0), max(g11, 0.0)
    sx = up(math.sqrt(x))
    x3 = up(up(x * x) * x)
    p35 = up(x3 * sx)
    p45 = up(p35 * x)
    g9 = up(up(3.5 * g7hi) + up(p35 * ehi))
    g11 = up(up(4.5 * g9) + up(p45 * ehi))
    return g9, g11


@njit(cache=True)
def _powm(U, p, upper):
    """bound of U^{-p/2} for p = 9 or 11, U > 0"""
    if upper:
        s = dn(math.sqrt(U))
        u2 = dn(U * U)
        u4 = dn(u2 * u2)
        d = dn(u4 * s) if p == 9 else dn(dn(u4 * U) * s)
        return up(1.0 / d)
    s = up(math.sqrt(U))
    u2 = up(U * U)
    u4 = up(u2 * u2)
    d = up(u4 * s) if p == 9 else up(up(u4 * U) * s)
    return dn(1.0 / d)


@njit(cache=True)
def I9_lo(U, r):
    """lower bound of I_9(U, r) = U^{-9/2} Gamma(9/2, U r^2); I_9 decreases in its second argument U r^2"""
    x = up(U * up(r * r))
    g9, g11 = gam9_11(x, 0)
    return dn(g9 * _powm(U, 9, False))


@njit(cache=True)
def I9_hi(U, r):
    x = max(dn(U * max(dn(r * r), 0.0)), 0.0)
    g9, g11 = gam9_11(x, 1)
    return up(g9 * _powm(U, 9, True))


@njit(cache=True)
def I11_lo(U, r):
    x = up(U * up(r * r))
    g9, g11 = gam9_11(x, 0)
    return dn(g11 * _powm(U, 11, False))


@njit(cache=True)
def I11_hi(U, r):
    x = max(dn(U * max(dn(r * r), 0.0)), 0.0)
    g9, g11 = gam9_11(x, 1)
    return up(g11 * _powm(U, 11, True))


# ----------------------------------------------------------------------------------------------- two circles
@njit(cache=True)
def pair_geom(RC, RD, llo, lhi, l2lo, l2hi):
    """Circles C and D with radii RC, RD > 0 and centre distance l in [llo, lhi] (llo > 0), l^2 in [l2lo, l2hi].
    Returns (slo, shi, tClo, tChi, tDlo, tDhi, pClo, pChi, pDlo, pDhi):
      s    the half chord: (2 l s)^2 = (RC + RD - l)(l + RC - RD)(l - RC + RD)(l + RC + RD) when the circles cross,
           s = 0 otherwise;
      tC   RC cos(phi_C) = ((RC - RD)(RC + RD) + l^2) / (2 l), clamped to [-RC, RC];  tD likewise;
      phi_C = atan2(s, tC) in [0, pi], the half-width of the arc of circle C in the closed disk D (pi: circle C lies
           in D, 0: circle C meets the interior of D in no arc); phi_D likewise."""
    sulo = dn(RC + RD)
    suhi = up(RC + RD)
    dilo = dn(RC - RD)
    dihi = up(RC - RD)
    f1lo = dn(sulo - lhi)
    f1hi = up(suhi - llo)
    f2lo = dn(llo + dilo)
    f2hi = up(lhi + dihi)
    f3lo = dn(llo - dihi)
    f3hi = up(lhi - dilo)
    f4lo = dn(llo + sulo)
    f4hi = up(lhi + suhi)
    if f1hi <= 0.0 or f2hi <= 0.0 or f3hi <= 0.0:
        slo = 0.0
        shi = 0.0
    else:
        plo = dn(dn(max(f1lo, 0.0) * max(f2lo, 0.0)) * dn(max(f3lo, 0.0) * f4lo))
        phi = up(up(f1hi * f2hi) * up(f3hi * f4hi))
        slo = max(dn(dn(math.sqrt(max(plo, 0.0))) / up(2.0 * lhi)), 0.0)
        shi = min(up(up(math.sqrt(phi)) / dn(2.0 * llo)), min(RC, RD))
    nlo, nhi = imul(dilo, dihi, sulo, suhi)
    tClo, tChi = idiv_pos(dn(nlo + l2lo), up(nhi + l2hi), 2.0 * llo, 2.0 * lhi)
    tDlo, tDhi = idiv_pos(dn(l2lo - nhi), up(l2hi - nlo), 2.0 * llo, 2.0 * lhi)
    tClo = min(max(tClo, -RC), RC)
    tChi = min(max(tChi, -RC), RC)
    tDlo = min(max(tDlo, -RD), RD)
    tDhi = min(max(tDhi, -RD), RD)
    pClo, pChi = atan2_iv(slo, shi, tClo, tChi)
    pDlo, pDhi = atan2_iv(slo, shi, tDlo, tDhi)
    return slo, shi, tClo, tChi, tDlo, tDhi, pClo, pChi, pDlo, pDhi


# ----------------------------------------------------------------------------------------------- arcs
@njit(cache=True)
def free_angle(alo, ahi, blo, bhi, wlo, whi):
    """enclosure of the measure of the part of a circle outside the arcs [-a, a] and [w - b, w + b] (angles from the
    centre of the first arc), a, b, w in [0, pi]: 2 pi - 2a - 2b + near + far with
    near = (min(a, w + b) - max(-a, w - b))_+ and far = (a + b + w - 2 pi)_+"""
    wpblo = dn(wlo + blo)
    wpbhi = up(whi + bhi)
    wmblo = dn(wlo - bhi)
    wmbhi = up(whi - blo)
    s3lo = dn(dn(alo + blo) + wlo)
    s3hi = up(up(ahi + bhi) + whi)
    if ahi < wpblo and wmblo > -alo and wmbhi < alo:
        # one overlap on the near side: union [-a, w + b]
        if s3hi < TWOPI_LO:
            return max(dn(TWOPI_LO - s3hi), 0.0), up(TWOPI_HI - s3lo)
        if s3lo >= TWOPI_HI:
            return 0.0, 0.0
    if wmblo >= ahi and s3hi <= TWOPI_LO:
        # no overlap
        lo = dn(dn(TWOPI_LO - 2.0 * ahi) - 2.0 * bhi)
        hi = up(up(TWOPI_HI - 2.0 * alo) - 2.0 * blo)
        return max(lo, 0.0), max(hi, 0.0)
    mnlo = min(alo, wpblo)
    mnhi = min(ahi, wpbhi)
    mxlo = max(-ahi, wmblo)
    mxhi = max(-alo, wmbhi)
    nelo = max(dn(mnlo - mxhi), 0.0)
    nehi = max(up(mnhi - mxlo), 0.0)
    falo = max(dn(s3lo - TWOPI_HI), 0.0)
    fahi = max(up(s3hi - TWOPI_LO), 0.0)
    lo = dn(dn(dn(dn(TWOPI_LO - 2.0 * ahi) - 2.0 * bhi) + nelo) + falo)
    hi = up(up(up(up(TWOPI_HI - 2.0 * alo) - 2.0 * blo) + nehi) + fahi)
    return max(lo, 0.0), min(max(hi, 0.0), TWOPI_HI)


@njit(cache=True)
def green_diff(R, llo, lhi, alo, ahi, salo, sahi, blo, bhi, tblo, tbhi, sblo, sbhi, wlo, whi, swlo, swhi, cwlo, cwhi):
    """Enclosure of the integral of R^2 - l R cos(tau) over the part of [-a, a] outside [w - b, w + b] on a circle of
    radius R whose centre has the distance l <= R from the origin (tau from the direction towards the origin).
    sa = R sin a, tb = R cos b, sb = R sin b, sw = sin w, cw = cos w.  Phi(x) = R^2 x - l R sin x is nondecreasing."""
    r2lo = dn(R * R)
    r2hi = up(R * R)
    # Phi(a) = R^2 a - l (R sin a)
    palo = dn(dn(r2lo * alo) - up(lhi * sahi))
    pahi = up(up(r2hi * ahi) - dn(llo * salo))
    # R sin(w - b) = sw tb - cw sb,  R sin(w + b) = sw tb + cw sb
    p1lo, p1hi = imul(swlo, swhi, tblo, tbhi)
    p2lo, p2hi = imul(cwlo, cwhi, sblo, sbhi)
    wmblo = dn(wlo - bhi)
    wmbhi = up(whi - blo)
    qlo, qhi = imul(llo, lhi, dn(p1lo - p2hi), up(p1hi - p2lo))
    mlo, mhi = imul(r2lo, r2hi, wmblo, wmbhi)
    pmlo = dn(mlo - qhi)                    # Phi(w - b)
    pmhi = up(mhi - qlo)
    s3lo = dn(dn(alo + blo) + wlo)
    s3hi = up(up(ahi + bhi) + whi)
    wpblo = dn(wlo + blo)
    wpbhi = up(whi + bhi)
    if ahi < wpblo and wmblo > -alo and wmbhi < alo and s3hi < TWOPI_LO:
        # one partial overlap: [-a, a] \ [w - b, w + b] = [-a, w - b)
        return max(dn(palo + pmlo), 0.0), up(pahi + pmhi)
    if wmblo >= ahi and s3hi <= TWOPI_LO:
        # no overlap
        return max(2.0 * palo, 0.0), 2.0 * pahi
    q2lo, q2hi = imul(llo, lhi, dn(p1lo + p2lo), up(p1hi + p2hi))
    m2lo, m2hi = imul(r2lo, r2hi, wpblo, wpbhi)
    pplo = dn(m2lo - q2hi)                  # Phi(w + b)
    pphi = up(m2hi - q2lo)
    mnlo = min(palo, pplo)
    mnhi = min(pahi, pphi)
    mxlo = max(-pahi, pmlo)
    mxhi = max(-palo, pmhi)
    nelo = max(dn(mnlo - mxhi), 0.0)
    nehi = max(up(mnhi - mxlo), 0.0)
    falo = max(dn(dn(pplo - up(TWOPI_HI * r2hi)) + palo), 0.0)
    fahi = max(up(up(pphi - dn(TWOPI_LO * r2lo)) + pahi), 0.0)
    glo = dn(dn(2.0 * palo - nehi) - fahi)
    ghi = up(up(2.0 * pahi - nelo) - falo)
    return max(glo, 0.0), max(ghi, 0.0)


# vertex geometry kg (one row per open vertex k), triangle (0,0), (1,0), zhat:
#  0-1 l_E, 2-3 l_E^2, 4-5 l_F, 6-7 l_F^2, 8-9 l_EF, 10-11 l_EF^2 (l_E = |v_e - v_k|, l_F = |v_f - v_k|, l_EF = |v_e - v_f|)
#  12-13 omega_K, 14-15 omega_E, 16-17 omega_F (interior angles at v_k, v_e, v_f)
#  18-19 sin omega_E, 20-21 cos omega_E, 22-23 sin omega_F, 24-25 cos omega_F
NKG = 26


@njit(cache=True)
def lam_hat(rho, RE, RF, kg, pg):
    """Enclosure (lo, hi) of the area of B(v_k, rho) outside B(v_e, RE) u B(v_f, RF) for the triangle (0,0), (1,0),
    zhat (module docstring); pg = pair_geom(RE, RF, l_EF).  Requires RE >= l_E and RF >= l_F."""
    if rho <= 0.0:
        return 0.0, 0.0
    sE = pair_geom(rho, RE, kg[0], kg[1], kg[2], kg[3])
    sF = pair_geom(rho, RF, kg[4], kg[5], kg[6], kg[7])
    thlo, thhi = free_angle(sE[6], sE[7], sF[6], sF[7], kg[12], kg[13])
    # circle E: a = phi_EK (sE[8:10]), R sin a = s_KE (sE[0:2]), b = phi_EF (pg[6:8]), R cos b = pg[2:4],
    # R sin b = s_EF (pg[0:2]), w = omega_E
    gelo, gehi = green_diff(RE, kg[0], kg[1], sE[8], sE[9], sE[0], sE[1], pg[6], pg[7], pg[2], pg[3], pg[0], pg[1],
                            kg[14], kg[15], kg[18], kg[19], kg[20], kg[21])
    gflo, gfhi = green_diff(RF, kg[4], kg[5], sF[8], sF[9], sF[0], sF[1], pg[8], pg[9], pg[4], pg[5], pg[0], pg[1],
                            kg[16], kg[17], kg[22], kg[23], kg[24], kg[25])
    r2lo = dn(rho * rho)
    r2hi = up(rho * rho)
    lo = dn(dn(dn(r2lo * thlo) - gehi) - gfhi) * 0.5
    hi = up(up(up(r2hi * thhi) - gelo) - gflo) * 0.5
    cap = up(PI_HI * r2hi)
    return max(lo, 0.0), min(max(hi, 0.0), cap)


@njit(cache=True)
def ring_lo(s, sp, l1lo, l1hi, b1, l2lo, l2hi, b2, om):
    """Lemma lem:ring: lower bound of the area of the ring s < |q - v| <= sp outside B(v', b1) u B(v'', b2), with the
    upper bounds psibar of psi over the side intervals [l1lo, l1hi], [l2lo, l2hi] and the angle bound om"""
    p1 = psibar_paper(s, l1lo, l1hi, b1)
    p2 = psibar_paper(s, l2lo, l2hi, b2)
    fr = dn(TWOPI_LO - omega_hi(p1, p2, om))
    if not (fr > 0.0):
        return 0.0
    return max(dn(dn(dn(dn(sp * sp) - up(s * s)) * 0.5) * fr), 0.0)
