"""
Verified evaluation of the lower bound

    beta >= 2*kappa*(15/16) + c - J/2 + Ref          (rule y_v = kappa*d3(v) + c/2)

with outward rounding.  Every floating-point operation is followed by a step to the neighbouring
double in the safe direction (np.nextafter), so each computed number is a true bound provided that
IEEE-754 addition, subtraction, multiplication, division and square root are correctly rounded.
exp, atan/acos and erf are implemented here from these five operations with explicit truncation
bounds; no library transcendental function is used.

  J_upper  : upper bound for J (pair integral), monotone cell sum over (rho, sigma)
  T_lower  : lower bound for T (triangle integral of closed triples), cell sum over (xi, eta, zeta)
             and over steps along three curves of corner points; this is the routine behind the claim
  Ref_lower: lower bound for the weaker triangle term with equal thresholds, cell sum over (xi, eta, tau)
  The union area of three disks is bounded above by a strip sum that uses only sqrt.
  The mathematics is in lower_bound_note.md (project root).

The same code with k = 2 and no refund verifies the weaker bound for the rule y = kappa*d2 + c/2.
"""
import math, sys, time
import numpy as np
from numba import njit, prange

PI_LO = 3.141592653589793       # largest double below pi
PI_HI = 3.1415926535897936      # smallest double above pi
SQRT2_HALF_HI = 0.7071067811865477

@njit(inline='always')
def up(x):
    return np.nextafter(x, np.inf)

@njit(inline='always')
def dn(x):
    return np.nextafter(x, -np.inf)

# ---------------------------------------------------------------- elementary functions
@njit(cache=True)
def expneg(x):
    """(lo, hi) with lo <= exp(-x) <= hi for a double x >= 0"""
    if x > 700.0:
        return 0.0, 1e-300
    m = 0
    y = x
    while y > 0.125:
        y *= 0.5            # exact
        m += 1
    N = 14
    # T_j = sum_{i>=0} (-y)^i j!/(j+i)!  satisfies T_{j-1} = 1 - (y/j) T_j,  T_N in [1 - y/(N+1), 1],  T_0 = exp(-y)
    xlo = dn(1.0 - up(y / (N + 1)))
    xhi = 1.0
    for j in range(N, 0, -1):
        qlo = dn(y / j)
        qhi = up(y / j)
        nlo = dn(1.0 - up(qhi * xhi))
        nhi = up(1.0 - dn(qlo * xlo))
        xlo = nlo
        xhi = nhi
    lo = xlo if xlo > 0.0 else 0.0
    hi = xhi
    for _ in range(m):
        lo = dn(lo * lo)
        hi = up(hi * hi)
    if lo < 0.0:
        lo = 0.0
    return lo, hi

@njit(cache=True)
def atan_small_lo(z):
    """lower bound for atan(z), 0 <= z <= 0.3 : z*(P_even_lo - P_odd_hi), P = sum (-1)^n w^n/(2n+1), w = z^2"""
    wlo = dn(z * z)
    whi = up(z * z)
    pos = 0.0     # lower bound of sum over even n (truncate: dropping positive terms is safe)
    neg = 0.0     # upper bound of sum over odd n (all terms needed)
    plo = 1.0     # lower bound of w^n
    phi = 1.0     # upper bound of w^n
    for n in range(0, 24):
        if n % 2 == 0:
            pos = dn(pos + dn(plo / (2 * n + 1)))
        else:
            neg = up(neg + up(phi / (2 * n + 1)))
        plo = dn(plo * wlo)
        phi = up(phi * whi)
    # odd tail n >= 25: sum w^n/(2n+1) <= phi_24 * w/(1-w) <= 2*phi*whi for w <= 0.09
    neg = up(neg + up(2.0 * up(phi * whi)))
    p = dn(pos - neg)
    r = dn(z * p)
    return r if r > 0.0 else 0.0

@njit(cache=True)
def atan_small_hi(z):
    """upper bound for atan(z), 0 <= z <= 0.3"""
    wlo = dn(z * z)
    whi = up(z * z)
    pos = 0.0     # upper bound of sum over even n (all terms needed)
    neg = 0.0     # lower bound of sum over odd n (truncate)
    plo = 1.0
    phi = 1.0
    for n in range(0, 24):
        if n % 2 == 0:
            pos = up(pos + up(phi / (2 * n + 1)))
        else:
            neg = dn(neg + dn(plo / (2 * n + 1)))
        plo = dn(plo * wlo)
        phi = up(phi * whi)
    pos = up(pos + up(2.0 * phi))          # even tail n >= 24
    p = up(pos - neg)
    return up(z * p)

@njit(cache=True)
def atan_lo(z):
    """lower bound for atan(z), z >= 0 (z is treated as an exact double)"""
    k = 0
    while z > 0.25:
        d = up(1.0 + up(math.sqrt(up(1.0 + up(z * z)))))
        z = dn(z / d)                       # lower bound of z/(1+sqrt(1+z^2)), which is increasing in z
        k += 1
    r = atan_small_lo(z)
    for _ in range(k):
        r = r * 2.0                         # exact
    return r

@njit(cache=True)
def atan_hi(z):
    k = 0
    while z > 0.25:
        d = dn(1.0 + dn(math.sqrt(dn(1.0 + dn(z * z)))))
        z = up(z / d)
        k += 1
    r = atan_small_hi(z)
    for _ in range(k):
        r = r * 2.0
    return r

@njit(cache=True)
def acos_lo(v):
    """lower bound for acos(v'), valid for every v' <= v (v in [-1, 1])"""
    if v >= 1.0:
        return 0.0
    if v <= -1.0:
        return PI_LO
    num = dn(1.0 - v)
    den = up(1.0 + v)
    q = dn(num / den)
    if q <= 0.0:
        return 0.0
    z = dn(math.sqrt(q))
    r = 2.0 * atan_lo(z)
    return r if r < PI_LO else PI_LO

@njit(cache=True)
def acos_hi(v):
    """upper bound for acos(v'), valid for every v' >= v (v in [-1, 1])"""
    if v >= 1.0:
        return 0.0
    den = dn(1.0 + v)
    if den <= 0.0:
        return PI_HI
    num = up(1.0 - v)
    q = up(num / den)
    z = up(math.sqrt(q))
    r = 2.0 * atan_hi(z)
    return r if r < PI_HI else PI_HI

@njit(cache=True)
def erf_series(x):
    """(lo, hi) bounds for erf(x), 0 <= x <= 6:  erf(x) = (2/sqrt(pi)) e^{-x^2} sum_{n>=0} 2^n x^{2n+1}/(2n+1)!!"""
    x2lo = dn(x * x)
    x2hi = up(x * x)
    tlo = x                      # term bounds
    thi = x
    slo = 0.0
    shi = 0.0
    N = 140
    for n in range(0, N):
        slo = dn(slo + tlo)
        shi = up(shi + thi)
        tlo = dn(dn(tlo * dn(2.0 * x2lo)) / (2 * n + 3))
        thi = up(up(thi * up(2.0 * x2hi)) / (2 * n + 3))
    # tail: terms n >= N, ratio <= 2 x^2/(2N+3) <= 72/283 < 0.26, so tail <= thi * 1.36
    shi = up(shi + up(1.36 * thi))
    elo, _ = expneg(x2hi)
    _, ehi = expneg(x2lo)
    c_lo = dn(2.0 / up(math.sqrt(PI_HI)))
    c_hi = up(2.0 / dn(math.sqrt(PI_LO)))
    lo = dn(dn(c_lo * elo) * slo)
    hi = up(up(c_hi * ehi) * shi)
    if hi > 1.0:
        hi = 1.0
    if lo < 0.0:
        lo = 0.0
    return lo, hi

@njit(cache=True)
def erfc_hi(x):
    """upper bound for erfc(x'), valid for all x' >= x >= 0"""
    if x > 6.0:
        _, e = expneg(dn(x * x))            # erfc(x) <= exp(-x^2)
        return e
    lo, hi = erf_series(x)
    return up(1.0 - lo)

@njit(cache=True)
def erfc_lo(x):
    """lower bound for erfc(x'), valid for all x' <= x, x >= 0"""
    if x > 6.0:
        return 0.0
    lo, hi = erf_series(x)
    r = dn(1.0 - hi)
    return r if r > 0.0 else 0.0

# ---------------------------------------------------------------- geometry
@njit(cache=True)
def lens_bounds(s, t, rho):
    """(lo, hi) bounds for the area of B(o,s) n B(u,t), |o-u| = rho; s, t, rho are exact doubles >= 0"""
    if s <= 0.0 or t <= 0.0:
        return 0.0, 0.0
    m = s if s < t else t
    M = t if s < t else s
    full_lo = dn(PI_LO * dn(m * m))
    full_hi = up(PI_HI * up(m * m))
    if rho >= up(s + t):
        return 0.0, 0.0
    if rho <= dn(M - m) or rho <= 0.0:
        return full_lo, full_hi
    r2lo = dn(rho * rho); r2hi = up(rho * rho)
    s2lo = dn(s * s); s2hi = up(s * s)
    t2lo = dn(t * t); t2hi = up(t * t)
    # c1 = (rho^2 + s^2 - t^2) / (2 rho s)
    n1lo = dn(dn(r2lo + s2lo) - t2hi); n1hi = up(up(r2hi + s2hi) - t2lo)
    d1lo = dn(2.0 * dn(rho * s)); d1hi = up(2.0 * up(rho * s))
    if n1lo >= 0.0:
        c1lo = dn(n1lo / d1hi)
    else:
        c1lo = dn(n1lo / d1lo)
    if n1hi >= 0.0:
        c1hi = up(n1hi / d1lo)
    else:
        c1hi = up(n1hi / d1hi)
    n2lo = dn(dn(r2lo + t2lo) - s2hi); n2hi = up(up(r2hi + t2hi) - s2lo)
    d2lo = dn(2.0 * dn(rho * t)); d2hi = up(2.0 * up(rho * t))
    if n2lo >= 0.0:
        c2lo = dn(n2lo / d2hi)
    else:
        c2lo = dn(n2lo / d2lo)
    if n2hi >= 0.0:
        c2hi = up(n2hi / d2lo)
    else:
        c2hi = up(n2hi / d2hi)
    if c1lo < -1.0: c1lo = -1.0
    if c1hi > 1.0: c1hi = 1.0
    if c2lo < -1.0: c2lo = -1.0
    if c2hi > 1.0: c2hi = 1.0
    if c1hi < -1.0: c1hi = -1.0
    if c1lo > 1.0: c1lo = 1.0
    if c2hi < -1.0: c2hi = -1.0
    if c2lo > 1.0: c2lo = 1.0
    A1lo = acos_lo(c1hi); A1hi = acos_hi(c1lo)
    A2lo = acos_lo(c2hi); A2hi = acos_hi(c2lo)
    # K = (-rho+s+t)(rho+s-t)(rho-s+t)(rho+s+t)
    f1lo = dn(dn(s + t) - rho); f1hi = up(up(s + t) - rho)
    f2lo = dn(dn(rho + s) - t); f2hi = up(up(rho + s) - t)
    f3lo = dn(dn(rho + t) - s); f3hi = up(up(rho + t) - s)
    f4lo = dn(dn(rho + s) + t); f4hi = up(up(rho + s) + t)
    if f1lo < 0.0: f1lo = 0.0
    if f2lo < 0.0: f2lo = 0.0
    if f3lo < 0.0: f3lo = 0.0
    if f1hi < 0.0: f1hi = 0.0
    if f2hi < 0.0: f2hi = 0.0
    if f3hi < 0.0: f3hi = 0.0
    Klo = dn(dn(dn(f1lo * f2lo) * f3lo) * f4lo)
    Khi = up(up(up(f1hi * f2hi) * f3hi) * f4hi)
    if Klo < 0.0: Klo = 0.0
    sKlo = dn(math.sqrt(Klo)); sKhi = up(math.sqrt(Khi))
    if sKlo < 0.0: sKlo = 0.0
    lo = dn(dn(dn(s2lo * A1lo) + dn(t2lo * A2lo)) - up(0.5 * sKhi))
    hi = up(up(up(s2hi * A1hi) + up(t2hi * A2hi)) - dn(0.5 * sKlo))
    if lo < 0.0: lo = 0.0
    if hi > full_hi: hi = full_hi
    if lo > full_hi: lo = full_lo
    if hi < 0.0: hi = 0.0
    return lo, hi

@njit(cache=True)
def Q_hi(m, x):
    """upper bound for P(Poisson(x') <= m) for all x' >= x (x >= 0 exact double)"""
    if m < 0:
        return 0.0
    _, e = expneg(x)
    term = 1.0
    tot = 1.0
    for j in range(1, m + 1):
        term = up(up(term * x) / j)
        tot = up(tot + term)
    r = up(e * tot)
    return r if r < 1.0 else 1.0

@njit(cache=True)
def G_upper(k, s_min, s_max, t_min, t_max, rho_lo, rho_hi):
    """upper bound for P(d_k(o) > s, d_k(u) > t) over s in [s_min,s_max], t in [t_min,t_max], rho in [rho_lo,rho_hi]"""
    A = k - 1 - (1 if s_min > rho_hi else 0)
    B = k - 1 - (1 if t_min > rho_hi else 0)
    if A < 0 or B < 0:
        return 0.0
    a12, _ = lens_bounds(s_min, t_min, rho_hi)                 # lower bound of the overlap area
    _, l1 = lens_bounds(s_min, t_max, rho_lo)
    a1 = dn(dn(PI_LO * dn(s_min * s_min)) - l1)                # lower bound of |B(o,s) minus B(u,t)|
    _, l2 = lens_bounds(s_max, t_min, rho_lo)
    a2 = dn(dn(PI_LO * dn(t_min * t_min)) - l2)
    if a1 < 0.0: a1 = 0.0
    if a2 < 0.0: a2 = 0.0
    _, pm = expneg(a12)
    tot = 0.0
    mm = A if A < B else B
    for m in range(0, mm + 1):
        if m > 0:
            pm = up(up(pm * a12) / m)
        tot = up(tot + up(up(pm * Q_hi(A - m, a1)) * Q_hi(B - m, a2)))
    return tot if tot < 1.0 else 1.0

@njit(cache=True)
def tail_upper(k, a):
    """upper bound for int_{a'}^inf P(Poisson(pi s^2) <= k-2) ds for all a' >= a  (k = 2 or 3)"""
    x = dn(dn(math.sqrt(PI_LO)) * a)
    e = erfc_hi(x)
    if k == 2:
        return up(0.5 * e)                                   # int_a^inf e^{-pi s^2} ds = erfc(sqrt(pi) a)/2
    _, g = expneg(dn(PI_LO * dn(a * a)))
    return up(up(0.75 * e) + up(up(0.5 * a) * g))            # (3/4) erfc + (a/2) e^{-pi a^2}

@njit(parallel=True, cache=True)
def J_upper(kappa, c, k, kexp):
    """
    upper bound for J = int_0^inf 2 pi rho E[(kappa(S+T)+c-rho)_+] d rho  over rho in [0, 6]
    (the part rho > 6 is below 1e-20, see Section 5 of lower_bound_note.md).  Grid: n_rho = 3*2^kexp cells, n_sig = 2^(kexp+1) cells.
    Requires c <= 0 < kappa < 1.
    """
    n_rho = 3 * (1 << kexp)
    n_sig = 1 << (kexp + 1)
    drho = 6.0 / n_rho           # exact
    dsig = 1.0 / n_sig           # exact
    acc = np.zeros(n_rho)
    mc = -c
    for i in prange(n_rho):
        r0 = i * drho            # exact (dyadic)
        r1 = (i + 1) * drho
        a0 = dn(dn(r0 + mc) / kappa)       # lower bound of a(rho) on the cell
        a1v = up(up(r1 + mc) / kappa)      # upper bound
        # tail part: 2 pi kappa * 2 * int rho d rho * tail(a(r0))
        wt = up(up(up(4.0 * PI_HI) * kappa) * up(0.5 * up(up(r1 * r1) - dn(r0 * r0))))
        part_tail = up(wt * tail_upper(k, a0))
        # mid part: 2 pi * int rho (rho - c) d rho * dsig * sum G_up
        cube = up(up(up(up(r1 * r1) * r1) - dn(dn(r0 * r0) * r0)) / 3.0)
        sq = up(up(mc * up(up(r1 * r1) - dn(r0 * r0))) * 0.5)
        w = up(up(2.0 * PI_HI) * up(cube + sq))
        ssum = 0.0
        for j in range(n_sig):
            sg0 = j * dsig
            sg1 = (j + 1) * dsig
            s_min = dn(a0 * sg0)
            s_max = up(a1v * sg1)
            t_min = dn(a0 * (1.0 - sg1))
            t_max = up(a1v * (1.0 - sg0))
            ssum = up(ssum + G_upper(k, s_min, s_max, t_min, t_max, r0, r1))
        acc[i] = up(part_tail + up(up(w * dsig) * ssum))
    tot = 0.0
    for i in range(n_rho):
        tot = up(tot + acc[i])
    return up(tot + 1e-20)

# ---------------------------------------------------------------- refund part
@njit(cache=True)
def union3_upper(r1, r2, r3, cx, cy, nstrip):
    """upper bound for the area of B((0,0),r1) U B((1,0),r2) U B((cx,cy),r3) by vertical strips (sqrt only)"""
    X = np.array([0.0, 1.0, cx])
    Y = np.array([0.0, 0.0, cy])
    R = np.array([r1, r2, r3])
    xmin = min(dn(-r1), dn(1.0 - r2), dn(cx - r3))
    xmax = max(r1, up(1.0 + r2), up(cx + r3))
    width = up(xmax - xmin)
    dx = up(width / nstrip)
    lo_e = np.empty(3)
    hi_e = np.empty(3)
    tot = 0.0
    for q in range(nstrip + 1):
        xa = dn(xmin + dn(q * dx))
        xb = up(xmin + up((q + 1) * dx))
        if xa > xmax:
            break
        cnt = 0
        for i in range(3):
            # smallest |x - X_i| on [xa, xb]
            if X[i] < xa:
                dmin = dn(xa - X[i])
            elif X[i] > xb:
                dmin = dn(X[i] - xb)
            else:
                dmin = 0.0
            if dmin >= R[i]:
                continue
            h = up(math.sqrt(up(up(R[i] * R[i]) - dn(dmin * dmin))))
            lo_e[cnt] = dn(Y[i] - h)
            hi_e[cnt] = up(Y[i] + h)
            cnt += 1
        if cnt == 0:
            continue
        # measure of the union of cnt intervals (simple insertion sort by lower end)
        for a in range(cnt):
            for b in range(a + 1, cnt):
                if lo_e[b] < lo_e[a]:
                    tmp = lo_e[a]; lo_e[a] = lo_e[b]; lo_e[b] = tmp
                    tmp = hi_e[a]; hi_e[a] = hi_e[b]; hi_e[b] = tmp
        length = 0.0
        cur_lo = lo_e[0]
        cur_hi = hi_e[0]
        for a in range(1, cnt):
            if lo_e[a] <= cur_hi:
                if hi_e[a] > cur_hi:
                    cur_hi = hi_e[a]
            else:
                length = up(length + up(cur_hi - cur_lo))
                cur_lo = lo_e[a]
                cur_hi = hi_e[a]
        length = up(length + up(cur_hi - cur_lo))
        tot = up(tot + up(length * up(xb - xa)))
    return tot

@njit(cache=True)
def union3_upper_fast(r1, r2, r3, cx, cy, nstrip):
    """
    Same bound as union3_upper with plain double operations and explicit padding (faster).
    Assumption: all radii are at most 8, so every quantity is below 128 in absolute value and each
    operation has absolute error below 128 * 2^-53 < 1.5e-14.  The distance d from a centre to a strip
    carries an error below 1e-13, which changes d^2 by less than 2 * 16 * 1e-13 < 4e-12.  The radicand
    R^2 - d^2 therefore has absolute error below 5e-12, so the true half-chord is at most the computed
    one plus sqrt(5e-12) < 2.3e-6.  We add 4e-6 to every half-chord, 1e-12 to every strip length and
    strip width, and multiply the total by (1 + 1e-12).  run_T.py refuses zeta grids beyond 6.1, which
    keeps all radii below 8.
    """
    xmin = min(-r1, 1.0 - r2, cx - r3) - 1e-9
    xmax = max(r1, 1.0 + r2, cx + r3) + 1e-9
    dx = (xmax - xmin) / nstrip
    tot = 0.0
    for q in range(nstrip):
        xa = xmin + q * dx - 1e-12
        xb = xmin + (q + 1) * dx + 1e-12
        # disk 0
        n = 0
        lo0 = 0.0; hi0 = 0.0; lo1 = 0.0; hi1 = 0.0; lo2 = 0.0; hi2 = 0.0
        # distance from centre to the strip
        d = 0.0
        if 0.0 < xa:
            d = xa
        elif 0.0 > xb:
            d = -xb
        if d < r1:
            hh = math.sqrt(r1 * r1 - d * d) + 4e-6
            lo0 = -hh; hi0 = hh; n = 1
        d = 0.0
        if 1.0 < xa:
            d = xa - 1.0
        elif 1.0 > xb:
            d = 1.0 - xb
        has1 = False
        if d < r2:
            hh = math.sqrt(r2 * r2 - d * d) + 4e-6
            lo1 = -hh; hi1 = hh; has1 = True
        d = 0.0
        if cx < xa:
            d = xa - cx
        elif cx > xb:
            d = cx - xb
        has2 = False
        if d < r3:
            hh = math.sqrt(r3 * r3 - d * d) + 4e-6
            lo2 = cy - hh; hi2 = cy + hh; has2 = True
        # union of up to three intervals: [lo0,hi0] (if n), [lo1,hi1] (if has1), [lo2,hi2] (if has2)
        # intervals 0 and 1 are both centred at 0, so their union is the larger one
        length = 0.0
        if n == 1 or has1:
            a_lo = lo0; a_hi = hi0
            if has1 and (n == 0 or hi1 > hi0):
                a_lo = lo1; a_hi = hi1
            if has2:
                if lo2 <= a_hi and hi2 >= a_lo:
                    length = max(a_hi, hi2) - min(a_lo, lo2)
                else:
                    length = (a_hi - a_lo) + (hi2 - lo2)
            else:
                length = a_hi - a_lo
        elif has2:
            length = hi2 - lo2
        if length > 0.0:
            tot += (length + 1e-12) * (xb - xa)
    return tot * (1.0 + 1e-12) + 1e-12

@njit(cache=True)
def gamma52_lo(z):
    """lower bound for Gamma(5/2, z') for all z' <= z:  (3/4) sqrt(pi) erfc(sqrt z) + e^{-z} sqrt(z) (z + 3/2)"""
    sz_hi = up(math.sqrt(z))
    sz_lo = dn(math.sqrt(z))
    if sz_lo < 0.0:
        sz_lo = 0.0
    e_lo, _ = expneg(z)
    a = dn(dn(0.75 * dn(math.sqrt(PI_LO))) * erfc_lo(sz_hi))
    b = dn(dn(e_lo * sz_lo) * dn(z + 1.5))
    return dn(a + b)

@njit(cache=True)
def pow_m52_lo(U):
    """lower bound for U^(-5/2), U > 0"""
    return dn(1.0 / up(up(U * U) * up(math.sqrt(U))))

@njit(parallel=True, cache=True)
def Ref_lower(kappa, c, kxy, tau_edges, nstrip):
    """
    lower bound for Ref = 4 pi int_D dc' { BT(c') + kappa int_1^inf U(tau)^(-5/2) Gamma(5/2, U(tau) rm(tau)^2) dtau }
    cells of side h = 2^-(kxy+1) in (xi, eta); only cells inside D are used; tau cells from tau_edges.
    Requires c < 0 and 2*kappa > 1.
    """
    n_xy = 1 << kxy
    h = 0.5 / n_xy                                   # exact
    delta = up(h * SQRT2_HALF_HI)                    # >= half diagonal of a cell
    n_eta = int(0.8660254037844387 / h) + 1
    ntau = tau_edges.shape[0] - 1
    mc = -c
    two_k_m1_lo = dn(dn(2.0 * kappa) - 1.0)          # lower bound of 2 kappa - 1 (2*kappa exact)
    rm1 = up(mc / two_k_m1_lo)
    acc = np.zeros(n_eta)
    for ie in prange(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        tot = 0.0
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0                             # exact for dyadic x0 of this size
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            xc = 0.5 * (x0 + x1)
            yc = 0.5 * (e0 + e1)
            # boundary term at tau = 1
            U1 = union3_upper(1.0, 1.0, up(1.0 + delta), xc, yc, nstrip)
            z = up(up(U1 * rm1) * rm1)
            g2_e, _ = expneg(z)                        # not used for the negative term (needs upper bound)
            _, e_hi = expneg(z)
            term1 = dn(dn(dn(0.5 * two_k_m1_lo) * pow_m52_lo(U1)) * gamma52_lo(z))
            # second term: c/2 * U^-2 * Gamma(2,z) with c<0 -> subtract an upper bound of (mc/2) U^-2 e^{-z}(1+z)
            term2 = up(up(up(0.5 * mc) / dn(U1 * U1)) * up(e_hi * up(1.0 + z)))
            bt = dn(term1 - term2)
            if bt < 0.0:
                bt = 0.0
            it = 0.0
            for q in range(ntau):
                tl = tau_edges[q]
                th = tau_edges[q + 1]
                U = union3_upper(th, th, up(th + delta), xc, yc, nstrip)
                den = dn(dn(dn(2.0 * kappa) * tl) - 1.0)
                rm = up(mc / den)
                zz = up(up(U * rm) * rm)
                it = dn(it + dn(dn(dn(th - tl) * pow_m52_lo(U)) * gamma52_lo(zz)))
            tot = dn(tot + dn(dn(h * h) * dn(bt + dn(kappa * it))))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(4.0 * PI_LO) * s)

# ---------------------------------------------------------------- sharper triangle term (closed triples)
@njit(cache=True)
def gamma52_hi(z):
    """upper bound for Gamma(5/2, z') for all z' >= z (z >= 0 exact double)"""
    sz_lo = dn(math.sqrt(z))
    if sz_lo < 0.0:
        sz_lo = 0.0
    sz_hi = up(math.sqrt(z))
    _, e_hi = expneg(z)
    a = up(up(0.75 * up(math.sqrt(PI_HI))) * erfc_hi(sz_lo))
    b = up(up(e_hi * sz_hi) * up(z + 1.5))
    return up(a + b)

@njit(cache=True)
def pow_m52_hi(U):
    """upper bound for U^(-5/2), U > 0"""
    return up(1.0 / dn(dn(U * U) * dn(math.sqrt(U))))

@njit(cache=True)
def H_lo(U, r):
    """lower bound for H(U', r') = U'^(-5/2) Gamma(5/2, U' r'^2) for all U' <= U, r' <= r"""
    return dn(pow_m52_lo(U) * gamma52_lo(up(up(U * r) * r)))

@njit(cache=True)
def H_hi(U, r):
    """upper bound for H(U', r') for all U' >= U, r' >= r"""
    return up(pow_m52_hi(U) * gamma52_hi(dn(dn(U * r) * r)))

@njit(cache=True)
def cov_angle_hi(l_lo, l_hi, rho, B):
    """
    upper bound for the half-angle of the arc of the circle {|z - v| = rho} that lies in a disk of radius B
    whose centre is at distance l in [l_lo, l_hi] from v.   cos(half-angle) = l/(2 rho) + (rho^2 - B^2)/(2 l rho).
    """
    if l_lo <= 0.0 or rho <= 0.0:
        return PI_HI
    t1 = dn(l_lo / (2.0 * rho))
    num_lo = dn(dn(rho * rho) - up(B * B))
    if num_lo >= 0.0:
        t2 = dn(num_lo / up((2.0 * l_hi) * rho))
    else:
        t2 = dn(num_lo / dn((2.0 * l_lo) * rho))
    arg = dn(t1 + t2)
    if arg >= 1.0:
        return 0.0
    if arg <= -1.0:
        return PI_HI
    return acos_hi(arg)

@njit(cache=True)
def angle_hi(a_lo, a_hi, b_lo, b_hi, o_lo, o_hi):
    """upper bound for the angle between two sides of lengths a, b when the opposite side has length o"""
    num = dn(dn(dn(a_lo * a_lo) + dn(b_lo * b_lo)) - up(o_hi * o_hi))
    if num >= 0.0:
        den = up((2.0 * a_hi) * b_hi)
    else:
        den = dn((2.0 * a_lo) * b_lo)
    if den <= 0.0:
        return PI_HI
    cs = dn(num / den)
    if cs >= 1.0:
        return 0.0
    if cs <= -1.0:
        return PI_HI
    return acos_hi(cs)

@njit(cache=True)
def arcs_union_hi(fp, fq, om):
    """upper bound for the measure of the union of two arcs with half-widths fp, fq and centres om apart"""
    u = up(up(2.0 * fp + 2.0 * fq) - max(0.0, dn(dn(fp + fq) - om)))
    u = max(u, 2.0 * fp, 2.0 * fq)
    two_pi = 2.0 * PI_HI
    return u if u < two_pi else two_pi

@njit(parallel=True, cache=True)
def T_lower(kappa, c, kxy, zeta_edges, dleg, nstrip):
    """
    Lower bound for the triangle term of closed triples,
        T = 4 pi kappa int_D dc' int_0^inf dzeta P(zeta; c'),
    where, at unit scale (longest side 1) and after the analytic integration over the physical scale r,
        P = H(U_apex) + sum over legs and steps of [ H(U_j) - H(U_j + dA_j) ],     H(U) = U^(-5/2) Gamma(5/2, U rmin^2),
        rmin(zeta) = (-c)/(2 kappa zeta).
    Cells of side h = 2^-(kxy+1) in c' = (xi, eta); only cells inside D are used.
    """
    n_xy = 1 << kxy
    h = 0.5 / n_xy
    delta = up(h * SQRT2_HALF_HI)
    n_eta = int(0.8660254037844387 / h) + 1
    nz = zeta_edges.shape[0] - 1
    mc = -c
    two_k = 2.0 * kappa                      # exact
    acc = np.zeros(n_eta)
    two_pi_lo = 2.0 * PI_LO
    for ie in prange(n_eta):
        e0 = ie * h
        e1 = (ie + 1) * h
        tot = 0.0
        rad = np.zeros(3)
        tplus = np.zeros(3); tminus = np.zeros(3); mm = np.zeros(3)
        om = np.zeros(3)
        Llo = np.zeros((3, 3)); Lhi = np.zeros((3, 3)); al = np.zeros((3, 3))
        for ix in range(-n_xy, n_xy):
            x0 = ix * h
            x1 = (ix + 1) * h
            if x1 > 0.5:
                continue
            dxx = 1.0 - x0
            if up(up(dxx * dxx) + up(e1 * e1)) > 1.0:
                continue
            xc = 0.5 * (x0 + x1)
            yc = 0.5 * (e0 + e1)
            # centre lengths (tiny rounding intervals) and their ranges over the cell
            c02_lo = dn(math.sqrt(dn(dn(xc * xc) + dn(yc * yc))))
            c02_hi = up(math.sqrt(up(up(xc * xc) + up(yc * yc))))
            xb = 1.0 - xc                                        # exact (dyadic)
            c12_lo = dn(math.sqrt(dn(dn(xb * xb) + dn(yc * yc))))
            c12_hi = up(math.sqrt(up(up(xb * xb) + up(yc * yc))))
            Llo[0, 1] = 1.0; Lhi[0, 1] = 1.0
            Llo[0, 2] = dn(c02_lo - delta); Lhi[0, 2] = up(c02_hi + delta)
            Llo[1, 2] = dn(c12_lo - delta); Lhi[1, 2] = up(c12_hi + delta)
            for a in range(3):
                for b in range(a + 1, 3):
                    Llo[b, a] = Llo[a, b]; Lhi[b, a] = Lhi[a, b]
            mm[0] = max(Lhi[0, 1], Lhi[0, 2]); mm[1] = max(Lhi[0, 1], Lhi[1, 2]); mm[2] = max(Lhi[0, 2], Lhi[1, 2])
            # upper bounds for the three angles over the cell
            m02 = PI_HI
            if c02_lo > 0.0 and up(delta / c02_lo) <= 0.5:
                m02 = up(1.05 * up(delta / c02_lo))
            m12 = PI_HI
            if c12_lo > 0.0 and up(delta / c12_lo) <= 0.5:
                m12 = up(1.05 * up(delta / c12_lo))
            om[0] = up(angle_hi(1.0, 1.0, c02_lo, c02_hi, c12_lo, c12_hi) + m02)
            om[1] = up(angle_hi(1.0, 1.0, c12_lo, c12_hi, c02_lo, c02_hi) + m12)
            om[2] = up(up(angle_hi(c02_lo, c02_hi, c12_lo, c12_hi, 1.0, 1.0) + m02) + m12)
            for v in range(3):
                if om[v] > PI_HI:
                    om[v] = PI_HI
            wcell = dn(h * h)
            for iz in range(nz):
                z0 = zeta_edges[iz]
                z1 = zeta_edges[iz + 1]
                if z0 <= 0.0:
                    continue
                rmin = up(mc / dn(two_k * z0))                  # upper bound of rmin on the zeta cell
                for a in range(3):
                    for b in range(a + 1, 3):
                        al[a, b] = up(2.0 * z1 + up(Lhi[a, b] / kappa))
                        al[b, a] = al[a, b]
                tplus[0] = up(0.5 * up(up(al[0, 1] + al[0, 2]) - al[1, 2]))
                tplus[1] = up(0.5 * up(up(al[0, 1] + al[1, 2]) - al[0, 2]))
                tplus[2] = up(0.5 * up(up(al[0, 2] + al[1, 2]) - al[0, 1]))
                tminus[0] = dn(0.5 * dn(dn(al[0, 1] + al[0, 2]) - al[1, 2]))
                tminus[1] = dn(0.5 * dn(dn(al[0, 1] + al[1, 2]) - al[0, 2]))
                tminus[2] = dn(0.5 * dn(dn(al[0, 2] + al[1, 2]) - al[0, 1]))
                wz = dn(wcell * dn(z1 - z0))
                # apex
                r0 = max(tplus[0], mm[0]); r1 = max(tplus[1], mm[1]); r2 = max(tplus[2], mm[2])
                U = union3_upper_fast(r0, r1, up(r2 + delta), xc, yc, nstrip)
                val = H_lo(U, rmin)
                # legs
                for v in range(3):
                    if tminus[v] <= mm[v]:
                        continue
                    p = (v + 1) % 3
                    q = (v + 2) % 3
                    s_prev = tminus[v]
                    while s_prev > mm[v]:
                        s = dn(s_prev - dleg)
                        if s < mm[v]:
                            s = mm[v]
                        Bp = max(up(al[v, p] - s), mm[p])
                        Bq = max(up(al[v, q] - s), mm[q])
                        fp = cov_angle_hi(Llo[v, p], Lhi[v, p], s, Bp)
                        fq = cov_angle_hi(Llo[v, q], Lhi[v, q], s, Bq)
                        th = dn(two_pi_lo - arcs_union_hi(fp, fq, om[v]))
                        if th <= 0.0:
                            break
                        dA = dn(dn(0.5 * dn(dn(s_prev * s_prev) - up(s * s))) * th)
                        if dA > 0.0:
                            rad[v] = s; rad[p] = Bp; rad[q] = Bq
                            Uj = union3_upper_fast(rad[0], rad[1], up(rad[2] + delta), xc, yc, nstrip)
                            d = dn(H_lo(Uj, rmin) - H_hi(dn(Uj + dA), rmin))
                            if d > 0.0:
                                val = dn(val + d)
                        s_prev = s
                tot = dn(tot + dn(wz * val))
        acc[ie] = tot
    s = 0.0
    for ie in range(n_eta):
        s = dn(s + acc[ie])
    return dn(dn(dn(4.0 * PI_LO) * kappa) * s)

def zeta_grid(first_step, growth, zmax):
    edges = [0.0]
    step = first_step
    while edges[-1] < zmax:
        edges.append(edges[-1] + step)
        step *= growth
    return np.array(edges)

def tau_grid(first_step, growth, tau_max):
    edges = [1.0]
    step = first_step
    while edges[-1] < tau_max:
        edges.append(edges[-1] + step)
        step *= growth
    return np.array(edges)

if __name__ == "__main__":
    kappa = 0.555
    c = -0.12
    kexp = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    kxy = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    nstrip = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
    main_lo = dn(dn(dn(2.0 * kappa) * 0.9375) + c)       # 2*kappa*(15/16) + c ; 0.9375 exact
    t0 = time.time()
    J_up = J_upper(kappa, c, 3, kexp)
    print(f"J <= {J_up:.10f}   (grid {3*(1<<kexp)} x {1<<(kexp+1)})   [{time.time()-t0:.0f}s]", flush=True)
    t0 = time.time()
    edges = tau_grid(0.004 * 64 / (1 << kxy), 1.01 ** (64 / (1 << kxy)), 6.0)
    Ref_lo = Ref_lower(kappa, c, kxy, edges, nstrip)
    print(f"Ref >= {Ref_lo:.10f}   (h = {0.5/(1<<kxy)}, {len(edges)-1} tau cells, {nstrip} strips)   [{time.time()-t0:.0f}s]", flush=True)
    B = dn(dn(main_lo - up(0.5 * J_up)) + Ref_lo)
    print(f"2E[y] >= {main_lo:.10f}")
    print(f"beta >= {B:.6f}")
