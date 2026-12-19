"""Two-sided enclosures of Poisson probabilities, of the joint tail J and of its Moebius coefficients and derivatives
for the verified prototype of Option 1 (gap2/design/DESIGN.md Sections 2 and 2.1, Lemma 5), task A1.

Notation (DESIGN Section 2): Ya, Yb, Ys independent Poisson with means a, b, s; Y = Ya + Ys, Y' = Yb + Ys;
  J(m2, m3; a, b, s) = P(Y >= m2, Y' >= m3); a threshold m <= 0 means that its condition always holds.
  v10(m2, m3) = J(m2-1, m3) - J(m2, m3) = P(Y = m2-1, Y' >= m3)
  v01(m2, m3) = J(m2, m3-1) - J(m2, m3) = P(Y >= m2, Y' = m3-1)
  v11(m2, m3) = J(m2-1, m3-1) - J(m2-1, m3) - J(m2, m3-1) + J(m2, m3) = P(Y = m2-1, Y' = m3-1)
  With m2 = 3 - k2' - i2 and m3 = 3 - k3' - i3 these are v_10(i), v_01(i), v_11(i) of DESIGN Section 2; at i = 00
  (m2 = 3 - k2', m3 = 3 - k3') they are Delta_B2, Delta_B3, Delta_B23 (Lemma 5).
Single-mean factors, for a mean lam and an integer k (P_k = 0 for k < 0, S_k = 1 for k <= 0):
  P_k = P(Poisson(lam) = k),  S_k = P(Poisson(lam) >= k),  D_k = dP_k/dlam = P_{k-1} - P_k,
  D2_k = d^2 P_k/dlam^2 = P_{k-2} - 2 P_{k-1} + P_k,  dS_k/dlam = P_{k-1}.
Conditioning on Ys = y gives sums of products of factors, one factor per mean (superscripts name the mean):
  J   = S^s_M + sum_{y<M} P^s_y S^a_{m2-y} S^b_{m3-y},  M = max(m2, m3, 0)
  v10 = sum_{y<m2} P^s_y P^a_{m2-1-y} S^b_{m3-y}
  v01 = sum_{y<m3} P^s_y S^a_{m2-y} P^b_{m3-1-y}
  v11 = sum_{y<min(m2,m3)} P^s_y P^a_{m2-1-y} P^b_{m3-1-y}
Derivatives (d/dlam of a factor: P_k -> D_k -> D2_k, S_k -> P_{k-1} -> D_{k-1}; README_A1.md has the derivation):
  dJ/da = v10, dJ/db = v01, dJ/ds = v10 + v01 + v11, d2J/dadb = v11, d2J/da2 = dv10/da, d2J/db2 = dv01/db,
  d2J/dads = dv10/ds, d2J/dbds = dv01/ds, d2J/ds2 = d(v10 + v01 + v11)/ds.

Enclosure rules.  J increases in a, b and s (its partial derivatives are the masses above), so over a box its range
lies in [J at the lower corner, J at the upper corner]; the point values use lower (upper) bounds of every factor,
which are nonnegative.  For the masses and all derivatives every term is a product of three single-mean factors,
and the range of each factor over its mean interval is enclosed separately (S_k by monotonicity, P_k by
unimodality with mode k, D_k = P_{k-1} (k - lam)/k, D2_k = P_{k-2} ((lam - k)^2 - k)/(k (k-1)), with sign-aware
interval products); the sum of the term enclosures encloses the range of the sum (natural interval extension).
Point values: P_k = e^{-lam} lam^k/k! (e^{-lam} from expneg of cert/verified.py), S_k for lam < 1 by the series
e^{-lam} sum_{j>=k} lam^j/j! with a geometric tail bound (no cancellation), for lam >= 1 as 1 - e^{-lam} sum_{j<k}.
A negative lower end of a mean interval is replaced by 0 (a mean is an area, hence >= 0).  Invalid input does not
stop the program (numba does not propagate exceptions out of prange loops: the loop chunk stops and later outputs stay
unwritten): thresholds above MMAX = 6, and tables filled with a smaller need or kmax than a call requires, give the
trivially valid enclosures [0, 1] for J, the masses and the gradient of J, [-1, 1] for first derivatives of the
masses and [-2, 2] for all second derivatives (every n-th derivative is a signed sum of 2^n probabilities, and the
first derivatives of J are masses).  All public functions are numba-compiled; m arguments are integers.
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import numpy as np  # noqa: E402
from numba import njit  # noqa: E402

from vp_interval import up, dn, dnp, expneg, iv_mul, iv_add, iv_sqr  # noqa: E402

MMAX = 6            # largest threshold accepted
KC = 8              # columns of a factor table (k = 0..7)
NROW = 11           # rows of a factor table
# rows of a factor table over a mean interval [L, H]
R_PLO = 0           # box range of P_k
R_PHI = 1
R_SLO = 2           # box range of S_k: lower bound at L, upper bound at H
R_SHI = 3
R_DLO = 4           # box range of D_k
R_DHI = 5
R_D2LO = 6          # box range of D2_k
R_D2HI = 7
R_PL = 8            # lower bound of P_k at the point L
R_PH = 9            # upper bound of P_k at the point H
R_META = 10         # tab[R_META, 0:4] = need, L, H, kmax (checked by the functions of tables)
# factor kinds
KP = 0
KS = 1
KD = 2
KD2 = 3


# ----------------------------------------------------------------------------------- point values (one mean)
@njit(cache=True)
def _expneg_pt(lam):
    """(lo, hi) of e^{-lam} for a double lam >= 0 (exact at lam = 0)"""
    if lam == 0.0:
        return 1.0, 1.0
    return expneg(lam)


@njit(cache=True)
def _pmf_pt(k, lam, elo, ehi):
    """(lo, hi) of P(Poisson(lam) = k) for a double lam >= 0, given (elo, ehi) enclosing e^{-lam}"""
    if k < 0:
        return 0.0, 0.0
    if lam == 0.0:
        return (1.0, 1.0) if k == 0 else (0.0, 0.0)
    tlo = 1.0
    thi = 1.0
    for j in range(1, k + 1):
        tlo = dnp(dn(tlo * lam) / j)
        thi = up(up(thi * lam) / j)
    lo = dnp(elo * tlo)
    hi = up(ehi * thi)
    return lo, (hi if hi < 1.0 else 1.0)


@njit(cache=True)
def _cdf_pt(m, lam, elo, ehi):
    """(lo, hi) of P(Poisson(lam) <= m)"""
    if m < 0:
        return 0.0, 0.0
    if lam == 0.0:
        return 1.0, 1.0
    slo = 1.0
    shi = 1.0
    tlo = 1.0
    thi = 1.0
    for j in range(1, m + 1):
        tlo = dnp(dn(tlo * lam) / j)
        thi = up(up(thi * lam) / j)
        slo = dn(slo + tlo)
        shi = up(shi + thi)
    lo = dnp(elo * slo)
    hi = up(ehi * shi)
    return lo, (hi if hi < 1.0 else 1.0)


@njit(cache=True)
def _series_tail(m, lam):
    """(lo, hi) of sum_{i>=0} lam^i m!/(m+i)! for 0 <= lam < 1, m >= 1.  Terms q_i, q_{i+1} = q_i lam/(m+i+1); after
    stopping at index i the rest is at most q_i/(1 - lam/(m+i+1)) <= 2 q_i because lam < 1 <= (m+i+1)/2."""
    ulo = 1.0
    uhi = 1.0
    qlo = 1.0
    qhi = 1.0
    i = 0
    while True:
        i += 1
        qlo = dnp(dn(qlo * lam) / (m + i))
        qhi = up(up(qhi * lam) / (m + i))
        if qhi <= 1e-18 or i >= 60:
            break
        ulo = dn(ulo + qlo)
        uhi = up(uhi + qhi)
    uhi = up(uhi + up(2.0 * qhi))
    return ulo, uhi


@njit(cache=True)
def _sf_pt(m, lam, elo, ehi):
    """(lo, hi) of P(Poisson(lam) >= m); series for lam < 1 (no cancellation), 1 - cdf(m - 1) for lam >= 1"""
    if m <= 0:
        return 1.0, 1.0
    if lam == 0.0:
        return 0.0, 0.0
    if lam < 1.0:
        plo, phi = _pmf_pt(m, lam, elo, ehi)          # e^{-lam} lam^m/m!
        ulo, uhi = _series_tail(m, lam)
        lo = dnp(plo * ulo)
        hi = up(phi * uhi)
    else:
        clo, chi = _cdf_pt(m - 1, lam, elo, ehi)
        lo = dnp(1.0 - chi)
        hi = up(1.0 - clo)
    return lo, (hi if hi < 1.0 else 1.0)


@njit(cache=True)
def _mode_pmf_hi(k):
    """upper bound of max_lam P(Poisson(lam) = k) = P(Poisson(k) = k), k >= 1"""
    fk = float(k)
    _, ehi = expneg(fk)
    thi = 1.0
    for j in range(1, k + 1):
        thi = up(up(thi * fk) / j)
    hi = up(ehi * thi)
    return hi if hi < 1.0 else 1.0


# ----------------------------------------------------------------------------------- public single-mean enclosures
@njit(cache=True)
def pois_pmf_iv(k, lam_lo, lam_hi):
    """(lo, hi) enclosing P(Poisson(lam) = k) for all lam in [lam_lo, lam_hi]; unimodal in lam with mode k"""
    if k < 0:
        return 0.0, 0.0
    L = lam_lo if lam_lo > 0.0 else 0.0
    H = lam_hi if lam_hi > 0.0 else 0.0
    eLl, eLh = _expneg_pt(L)
    pLl, pLh = _pmf_pt(k, L, eLl, eLh)
    if H == L:
        return pLl, pLh
    eHl, eHh = _expneg_pt(H)
    pHl, pHh = _pmf_pt(k, H, eHl, eHh)
    if H <= k:                                  # increasing on [L, H]
        return pLl, pHh
    if L >= k:                                  # decreasing on [L, H]
        return pHl, pLh
    return (pLl if pLl < pHl else pHl), _mode_pmf_hi(k)


@njit(cache=True)
def pois_cdf_iv(m, lam_lo, lam_hi):
    """(lo, hi) enclosing P(Poisson(lam) <= m) for all lam in [lam_lo, lam_hi] (decreasing in lam)"""
    if m < 0:
        return 0.0, 0.0
    L = lam_lo if lam_lo > 0.0 else 0.0
    H = lam_hi if lam_hi > 0.0 else 0.0
    eHl, eHh = _expneg_pt(H)
    lo, _ = _cdf_pt(m, H, eHl, eHh)
    eLl, eLh = _expneg_pt(L)
    _, hi = _cdf_pt(m, L, eLl, eLh)
    return lo, hi


@njit(cache=True)
def pois_sf_iv(m, lam_lo, lam_hi):
    """(lo, hi) enclosing P(Poisson(lam) >= m) for all lam in [lam_lo, lam_hi] (increasing in lam)"""
    if m <= 0:
        return 1.0, 1.0
    L = lam_lo if lam_lo > 0.0 else 0.0
    H = lam_hi if lam_hi > 0.0 else 0.0
    eLl, eLh = _expneg_pt(L)
    lo, _ = _sf_pt(m, L, eLl, eLh)
    eHl, eHh = _expneg_pt(H)
    _, hi = _sf_pt(m, H, eHl, eHh)
    return lo, hi


# ----------------------------------------------------------------------------------- factor tables
@njit(cache=True)
def _point_rows(lam, n, plo, phi, slo, shi):
    """point enclosures at lam of P_k (plo, phi) and S_k (slo, shi) for k = 0..n-1 (n >= 1).
    S_k: for lam >= 1 as 1 - e^{-lam} sum_{j<k} lam^j/j!; for lam < 1 the series gives S_{n-1} and
    S_k = S_{k+1} + P_k gives the others (sums of nonnegative terms)."""
    if lam <= 0.0:
        for k in range(n):
            plo[k] = 0.0
            phi[k] = 0.0
            slo[k] = 0.0
            shi[k] = 0.0
        plo[0] = 1.0
        phi[0] = 1.0
        slo[0] = 1.0
        shi[0] = 1.0
        return
    elo, ehi = expneg(lam)
    tlo = 1.0                 # bounds of lam^k/k!
    thi = 1.0
    clo = 0.0                 # bounds of sum_{j<k} lam^j/j!
    chi = 0.0
    big = lam >= 1.0
    for k in range(n):
        if k > 0:
            tlo = dnp(dn(tlo * lam) / k)
            thi = up(up(thi * lam) / k)
        plo[k] = dnp(elo * tlo)
        h = up(ehi * thi)
        phi[k] = h if h < 1.0 else 1.0
        if big:
            if k == 0:
                slo[0] = 1.0
                shi[0] = 1.0
            else:
                slo[k] = dnp(1.0 - up(ehi * chi))
                h = up(1.0 - dn(elo * clo))
                shi[k] = h if h < 1.0 else 1.0
            if k == 0:
                clo = tlo
                chi = thi
            else:
                clo = dn(clo + tlo)
                chi = up(chi + thi)
    if not big:
        m = n - 1
        slo[0] = 1.0
        shi[0] = 1.0
        if m >= 1:
            ulo, uhi = _series_tail(m, lam)
            slo[m] = dnp(plo[m] * ulo)
            h = up(phi[m] * uhi)
            shi[m] = h if h < 1.0 else 1.0
            for k in range(m - 1, 0, -1):
                slo[k] = dn(slo[k + 1] + plo[k])
                h = up(shi[k + 1] + phi[k])
                shi[k] = h if h < 1.0 else 1.0


@njit(cache=True)
def pois_tab_iv(lam_lo, lam_hi, kmax, need, tab):
    """Fill tab (float64, shape (NROW, KC)) for the mean interval [lam_lo, lam_hi] and k = 0..kmax (kmax < KC).
    need = 0: rows R_SLO, R_SHI, R_PL, R_PH (enough for J at the two corners);
    need = 1: also R_PLO, R_PHI (box range of P_k; masses v);  need = 2: also R_DLO, R_DHI;  need = 3: also D2 rows.
    Rows R_SLO/R_SHI: S_k lower bound at L and upper bound at H, which is the box range (S_k increases in lam)."""
    if kmax >= KC:
        tab[R_META, 0] = -1.0             # marks the table as unusable: functions of tables return trivial bounds
        tab[R_META, 3] = -1.0
        return
    if kmax < 0:
        kmax = 0
    L = lam_lo if lam_lo > 0.0 else 0.0
    H = lam_hi if lam_hi > 0.0 else 0.0
    n = kmax + 1
    tab[R_META, 0] = need
    tab[R_META, 1] = L
    tab[R_META, 2] = H
    tab[R_META, 3] = kmax
    # point values at L into rows 0..3, at H into rows 4..7 (scratch)
    _point_rows(L, n, tab[0], tab[1], tab[2], tab[3])
    if H == L:
        for k in range(n):
            tab[4, k] = tab[0, k]
            tab[5, k] = tab[1, k]
            tab[7, k] = tab[3, k]
    else:
        _point_rows(H, n, tab[4], tab[5], tab[6], tab[7])
    for k in range(n):
        tab[R_PL, k] = tab[0, k]          # P lower bound at L
        tab[R_PH, k] = tab[5, k]          # P upper bound at H
        tab[R_SHI, k] = tab[7, k]         # S upper bound at H (R_SLO = row 2 already holds S lower bound at L)
    if need < 1:
        return
    for k in range(n):
        pLl = tab[R_PL, k]
        pLh = tab[1, k]
        pHl = tab[4, k]
        pHh = tab[R_PH, k]
        if H <= k:
            tab[R_PLO, k] = pLl
            tab[R_PHI, k] = pHh
        elif L >= k:
            tab[R_PLO, k] = pHl
            tab[R_PHI, k] = pLh
        else:
            tab[R_PLO, k] = pLl if pLl < pHl else pHl
            tab[R_PHI, k] = _mode_pmf_hi(k)
    if need < 2:
        return
    for k in range(n):
        if k == 0:
            tab[R_DLO, 0] = -tab[R_PHI, 0]
            tab[R_DHI, 0] = -tab[R_PLO, 0]
        else:
            fk = float(k)
            llo = dn(dn(fk - H) / fk)            # (k - lam)/k over [L, H]
            lhi = up(up(fk - L) / fk)
            tab[R_DLO, k], tab[R_DHI, k] = iv_mul(tab[R_PLO, k - 1], tab[R_PHI, k - 1], llo, lhi)
    if need < 3:
        return
    for k in range(n):
        if k == 0:
            tab[R_D2LO, 0] = tab[R_PLO, 0]
            tab[R_D2HI, 0] = tab[R_PHI, 0]
        elif k == 1:
            tab[R_D2LO, 1], tab[R_D2HI, 1] = iv_mul(tab[R_PLO, 0], tab[R_PHI, 0], dn(L - 2.0), up(H - 2.0))
        else:
            fk = float(k)
            sql, sqh = iv_sqr(dn(L - fk), up(H - fk))          # (lam - k)^2
            den = fk * (fk - 1.0)                              # exact
            qlo = dn(dn(sql - fk) / den)
            qhi = up(up(sqh - fk) / den)
            tab[R_D2LO, k], tab[R_D2HI, k] = iv_mul(tab[R_PLO, k - 2], tab[R_PHI, k - 2], qlo, qhi)


@njit(cache=True)
def pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, kmax, need, ta, tb, ts):
    """pois_tab_iv for the three means"""
    pois_tab_iv(a_lo, a_hi, kmax, need, ta)
    pois_tab_iv(b_lo, b_hi, kmax, need, tb)
    pois_tab_iv(s_lo, s_hi, kmax, need, ts)


# ----------------------------------------------------------------------------------- sums of factor products
@njit(inline='always')
def _fac(tab, kind, idx):
    if kind == KS:
        if idx <= 0:
            return 1.0, 1.0
        return tab[R_SLO, idx], tab[R_SHI, idx]
    if idx < 0:
        return 0.0, 0.0
    if kind == KP:
        return tab[R_PLO, idx], tab[R_PHI, idx]
    if kind == KD:
        return tab[R_DLO, idx], tab[R_DHI, idx]
    return tab[R_D2LO, idx], tab[R_D2HI, idx]


@njit(cache=True)
def _tri_sum(Y, ts, ks, ta, ka, ia0, tb, kb, ib0):
    """enclosure of sum_{y=0}^{Y-1} F^s(ks, y) F^a(ka, ia0 - y) F^b(kb, ib0 - y) from the box ranges of the factors"""
    lo = 0.0
    hi = 0.0
    for y in range(Y):
        sl, sh = _fac(ts, ks, y)
        if sl == 0.0 and sh == 0.0:
            continue
        al, ah = _fac(ta, ka, ia0 - y)
        if al == 0.0 and ah == 0.0:
            continue
        bl, bh = _fac(tb, kb, ib0 - y)
        if bl == 0.0 and bh == 0.0:
            continue
        pl, ph = iv_mul(sl, sh, al, ah)
        pl, ph = iv_mul(pl, ph, bl, bh)
        lo, hi = iv_add(lo, hi, pl, ph)
    return lo, hi


@njit(inline='always')
def _dkind(kind, i0, d):
    """kind and index of the d-th derivative (d = 0, 1, 2) of the factor (kind, i0), kind in {KP, KS}"""
    if d == 0:
        return kind, i0
    if kind == KP:
        return (KD if d == 1 else KD2), i0
    return (KP if d == 1 else KD), i0 - 1


@njit(cache=True)
def _vpart(which, m2, m3, ds, da, db, ta, tb, ts):
    """enclosure of d^(ds+da+db) v / ds^ds da^da db^db for v = v10 (which = 0), v01 (1), v11 (2)"""
    if which == 0:
        Y = m2
        ka = KP
        ia = m2 - 1
        kb = KS
        ib = m3
    elif which == 1:
        Y = m3
        ka = KS
        ia = m2
        kb = KP
        ib = m3 - 1
    else:
        Y = m2 if m2 < m3 else m3
        ka = KP
        ia = m2 - 1
        kb = KP
        ib = m3 - 1
    if Y <= 0:
        return 0.0, 0.0
    ks2 = KP if ds == 0 else (KD if ds == 1 else KD2)
    ka2, ia2 = _dkind(ka, ia, da)
    kb2, ib2 = _dkind(kb, ib, db)
    return _tri_sum(Y, ts, ks2, ta, ka2, ia2, tb, kb2, ib2)


@njit(inline='always')
def _clip01(lo, hi):
    return (lo if lo > 0.0 else 0.0), (hi if hi < 1.0 else 1.0)


@njit(inline='always')
def _ok(m2, m3):
    return m2 <= MMAX and m3 <= MMAX


@njit(inline='always')
def _kmax(m2, m3):
    k = m2 if m2 > m3 else m3
    return k if k > 0 else 0


@njit(cache=True)
def _tabs_ok(m2, m3, need, ta, tb, ts):
    """True if the thresholds are at most MMAX and the three tables were filled with at least this need and kmax"""
    if m2 > MMAX or m3 > MMAX:
        return False
    km = _kmax(m2, m3)
    if (ta[R_META, 0] < need or tb[R_META, 0] < need or ts[R_META, 0] < need
            or ta[R_META, 3] < km or tb[R_META, 3] < km or ts[R_META, 3] < km):
        return False
    return True


# ----------------------------------------------------------------------------------- functions of tables
@njit(cache=True)
def J_tabs(m2, m3, ta, tb, ts):
    """(lo, hi) of J(m2, m3) over the box of the tables (need >= 0): lower bound at the lower corner, upper bound at
    the upper corner"""
    if not _tabs_ok(m2, m3, 0, ta, tb, ts):
        return 0.0, 1.0
    M = _kmax(m2, m3)
    if M == 0:
        return 1.0, 1.0
    lo = ts[R_SLO, M]
    hi = ts[R_SHI, M]
    for y in range(M):
        ia = m2 - y
        ib = m3 - y
        sal = 1.0 if ia <= 0 else ta[R_SLO, ia]
        sah = 1.0 if ia <= 0 else ta[R_SHI, ia]
        sbl = 1.0 if ib <= 0 else tb[R_SLO, ib]
        sbh = 1.0 if ib <= 0 else tb[R_SHI, ib]
        pl = ts[R_PL, y]
        ph = ts[R_PH, y]
        if pl > 0.0 and sal > 0.0 and sbl > 0.0:
            tl = dn(dn(pl * sal) * sbl)
            if tl > 0.0:
                lo = dn(lo + tl)
        if ph > 0.0 and sah > 0.0 and sbh > 0.0:
            hi = up(hi + up(up(ph * sah) * sbh))
    return _clip01(lo, hi)


@njit(cache=True)
def vab_tabs(m2, m3, ta, tb, ts):
    """(v10_lo, v10_hi, v01_lo, v01_hi, v11_lo, v11_hi) over the box of the tables (need >= 1)"""
    if not _tabs_ok(m2, m3, 1, ta, tb, ts):
        return 0.0, 1.0, 0.0, 1.0, 0.0, 1.0
    l0, h0 = _vpart(0, m2, m3, 0, 0, 0, ta, tb, ts)
    l1, h1 = _vpart(1, m2, m3, 0, 0, 0, ta, tb, ts)
    l2, h2 = _vpart(2, m2, m3, 0, 0, 0, ta, tb, ts)
    l0, h0 = _clip01(l0, h0)
    l1, h1 = _clip01(l1, h1)
    l2, h2 = _clip01(l2, h2)
    return l0, h0, l1, h1, l2, h2


@njit(cache=True)
def J_grad_tabs(m2, m3, ta, tb, ts):
    """(Ja_lo, Ja_hi, Jb_lo, Jb_hi, Js_lo, Js_hi) over the box of the tables (need >= 1)"""
    if not _tabs_ok(m2, m3, 1, ta, tb, ts):
        return 0.0, 1.0, 0.0, 1.0, 0.0, 1.0
    l0, h0, l1, h1, l2, h2 = vab_tabs(m2, m3, ta, tb, ts)
    sl, sh = iv_add(l0, h0, l1, h1)
    sl, sh = iv_add(sl, sh, l2, h2)
    sl, sh = _clip01(sl, sh)
    return l0, h0, l1, h1, sl, sh


@njit(cache=True)
def J_hess_tabs(m2, m3, ta, tb, ts):
    """(aa_lo, aa_hi, bb_lo, bb_hi, ss_lo, ss_hi, ab_lo, ab_hi, as_lo, as_hi, bs_lo, bs_hi) of the second partial
    derivatives of J over the box of the tables (need >= 2)"""
    if not _tabs_ok(m2, m3, 2, ta, tb, ts):
        return -2.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 2.0
    aal, aah = _vpart(0, m2, m3, 0, 1, 0, ta, tb, ts)          # d v10/da
    bbl, bbh = _vpart(1, m2, m3, 0, 0, 1, ta, tb, ts)          # d v01/db
    asl, ash = _vpart(0, m2, m3, 1, 0, 0, ta, tb, ts)          # d v10/ds
    bsl, bsh = _vpart(1, m2, m3, 1, 0, 0, ta, tb, ts)          # d v01/ds
    c2l, c2h = _vpart(2, m2, m3, 1, 0, 0, ta, tb, ts)          # d v11/ds
    abl, abh = _vpart(2, m2, m3, 0, 0, 0, ta, tb, ts)          # v11
    abl, abh = _clip01(abl, abh)
    ssl, ssh = iv_add(asl, ash, bsl, bsh)
    ssl, ssh = iv_add(ssl, ssh, c2l, c2h)
    return aal, aah, bbl, bbh, ssl, ssh, abl, abh, asl, ash, bsl, bsh


@njit(cache=True)
def vab_grad_tabs(m2, m3, ta, tb, ts, out):
    """out[iv, ix, 0:2] = enclosure of d v / d x, iv = 0 (v10), 1 (v01), 2 (v11), ix = 0 (a), 1 (b), 2 (s);
    tables with need >= 2"""
    if not _tabs_ok(m2, m3, 2, ta, tb, ts):
        for iv in range(3):
            for ix in range(3):
                out[iv, ix, 0] = -1.0
                out[iv, ix, 1] = 1.0
        return
    for iv in range(3):
        l, h = _vpart(iv, m2, m3, 0, 1, 0, ta, tb, ts)
        out[iv, 0, 0] = l
        out[iv, 0, 1] = h
        l, h = _vpart(iv, m2, m3, 0, 0, 1, ta, tb, ts)
        out[iv, 1, 0] = l
        out[iv, 1, 1] = h
        l, h = _vpart(iv, m2, m3, 1, 0, 0, ta, tb, ts)
        out[iv, 2, 0] = l
        out[iv, 2, 1] = h


@njit(cache=True)
def vab_hess_tabs(m2, m3, ta, tb, ts, out):
    """out[iv, ix, 0:2] = enclosure of a second partial derivative of v (iv as in vab_grad_tabs),
    ix = 0 (aa), 1 (bb), 2 (ss), 3 (ab), 4 (as), 5 (bs); tables with need = 3"""
    if not _tabs_ok(m2, m3, 3, ta, tb, ts):
        for iv in range(3):
            for ix in range(6):
                out[iv, ix, 0] = -2.0
                out[iv, ix, 1] = 2.0
        return
    for iv in range(3):
        l, h = _vpart(iv, m2, m3, 0, 2, 0, ta, tb, ts)
        out[iv, 0, 0] = l
        out[iv, 0, 1] = h
        l, h = _vpart(iv, m2, m3, 0, 0, 2, ta, tb, ts)
        out[iv, 1, 0] = l
        out[iv, 1, 1] = h
        l, h = _vpart(iv, m2, m3, 2, 0, 0, ta, tb, ts)
        out[iv, 2, 0] = l
        out[iv, 2, 1] = h
        l, h = _vpart(iv, m2, m3, 0, 1, 1, ta, tb, ts)
        out[iv, 3, 0] = l
        out[iv, 3, 1] = h
        l, h = _vpart(iv, m2, m3, 1, 1, 0, ta, tb, ts)
        out[iv, 4, 0] = l
        out[iv, 4, 1] = h
        l, h = _vpart(iv, m2, m3, 1, 0, 1, ta, tb, ts)
        out[iv, 5, 0] = l
        out[iv, 5, 1] = h


# ----------------------------------------------------------------------------------- public box functions
@njit(cache=True)
def J_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi):
    """(lo, hi) enclosing J(m2, m3; a, b, s) = P(Ya + Ys >= m2, Yb + Ys >= m3) for all (a, b, s) in the box"""
    if not _ok(m2, m3):
        return 0.0, 1.0
    km = _kmax(m2, m3)
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 0, ta, tb, ts)
    return J_tabs(m2, m3, ta, tb, ts)


@njit(cache=True)
def vab_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi):
    """(v10_lo, v10_hi, v01_lo, v01_hi, v11_lo, v11_hi) enclosing the masses v10, v01, v11 at thresholds (m2, m3)
    for all (a, b, s) in the box"""
    if not _ok(m2, m3):
        return 0.0, 1.0, 0.0, 1.0, 0.0, 1.0
    km = _kmax(m2, m3)
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 1, ta, tb, ts)
    return vab_tabs(m2, m3, ta, tb, ts)


@njit(cache=True)
def delta_iv(m2o, m3o, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi):
    """(DB2_lo, DB2_hi, DB3_lo, DB3_hi, DB23_lo, DB23_hi): Delta_B2, Delta_B3, Delta_B23 of DESIGN Section 2 at the
    i = 00 thresholds m2o = 3 - k2', m3o = 3 - k3' (the same masses as vab_iv)"""
    return vab_iv(m2o, m3o, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi)


@njit(cache=True)
def J_grad_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi):
    """(Ja_lo, Ja_hi, Jb_lo, Jb_hi, Js_lo, Js_hi) enclosing dJ/da = v10, dJ/db = v01, dJ/ds = v10 + v01 + v11
    over the box"""
    if not _ok(m2, m3):
        return 0.0, 1.0, 0.0, 1.0, 0.0, 1.0
    km = _kmax(m2, m3)
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 1, ta, tb, ts)
    return J_grad_tabs(m2, m3, ta, tb, ts)


@njit(cache=True)
def J_hess_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi):
    """(aa_lo, aa_hi, bb_lo, bb_hi, ss_lo, ss_hi, ab_lo, ab_hi, as_lo, as_hi, bs_lo, bs_hi) enclosing the six
    second partial derivatives of J over the box"""
    if not _ok(m2, m3):
        return -2.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 2.0, -2.0, 2.0
    km = _kmax(m2, m3)
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 2, ta, tb, ts)
    return J_hess_tabs(m2, m3, ta, tb, ts)


@njit(cache=True)
def vab_grad_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, out):
    """out (float64, shape (3, 3, 2)): out[iv, ix] encloses d v_iv / d x_ix over the box (see vab_grad_tabs)"""
    km = _kmax(m2, m3)
    km = km if km < KC else KC - 1          # above MMAX the functions of tables return trivial bounds
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 2, ta, tb, ts)
    vab_grad_tabs(m2, m3, ta, tb, ts, out)


@njit(cache=True)
def vab_hess_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, out):
    """out (float64, shape (3, 6, 2)): out[iv, ix] encloses a second partial derivative of v_iv over the box
    (see vab_hess_tabs)"""
    km = _kmax(m2, m3)
    km = km if km < KC else KC - 1          # above MMAX the functions of tables return trivial bounds
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 3, ta, tb, ts)
    vab_hess_tabs(m2, m3, ta, tb, ts, out)


@njit(cache=True)
def J_jet_iv(m2, m3, a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, out):
    """out (float64, shape (10, 2)): row 0 J, rows 1-3 dJ/da, dJ/db, dJ/ds, rows 4-9 second derivatives in the
    order aa, bb, ss, ab, as, bs; one set of tables for all (the cheapest way to get all three orders)"""
    km = _kmax(m2, m3)
    km = km if km < KC else KC - 1          # above MMAX the functions of tables return trivial bounds
    ta = np.empty((NROW, KC))
    tb = np.empty((NROW, KC))
    ts = np.empty((NROW, KC))
    pois_tabs_iv(a_lo, a_hi, b_lo, b_hi, s_lo, s_hi, km, 2, ta, tb, ts)
    out[0, 0], out[0, 1] = J_tabs(m2, m3, ta, tb, ts)
    g = J_grad_tabs(m2, m3, ta, tb, ts)
    for j in range(3):
        out[1 + j, 0] = g[2 * j]
        out[1 + j, 1] = g[2 * j + 1]
    h = J_hess_tabs(m2, m3, ta, tb, ts)
    for j in range(6):
        out[4 + j, 0] = h[2 * j]
        out[4 + j, 1] = h[2 * j + 1]
