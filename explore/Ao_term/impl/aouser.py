"""The user's level bound (explore/Ao_term/user_derivation/degree_two_lower_bound.tex) as a special case of the
cell code of aoverified.py: one cell C = {r1 >= R} (no condition on r2; D_o in bins (s, s+ks] from R to 3.1),
the user's decimal grid (units of 0.001), the user's midpoint position d* = l + h/2, the user's guarded
threshold v = max(0, 10^-3 floor(10^3((l + 0.079999 - t)/0.540001 - h - s - ks))) and the user's two tails.

Each fine bin is  P(N(R) <= 0, N(s) <= 2, D_x > v) - P(N(R) <= 0, N(s+ks) <= 2, D_x > v)
(the corners with a1 = infinity or b1 = infinity vanish and b0 = 0 is no constraint), computed by
aoverified.poly_corner and aoverified.exp_union with decimal enclosures of the radii and lens areas.
The level value is P(r1 >= R) - E_hi/2 = e^{-pi R^2} - E_hi/2, rounded down to a multiple of 1e-7 (b_j).

usage: python3 aouser.py            (35 levels of the note and the one-level example)
"""
import os
import sys
import time
import math
import numpy as np
from numba import njit, prange

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from aoverified import poly_corner, exp_union, up, dn, dnp, expneg, lens_bounds, PI_LO, PI_HI  # noqa: E402


@njit(cache=True)
def enc(n):
    q = n / 1000.0
    return dn(q), up(q)


@njit(cache=True)
def lens_dec(r_mm, v_mm, d_mm):
    """(lo, hi) of |B(o,r) n B(x,v)|, |ox| = d, exact decimals n/1000; cases decided in integers, generic case
    by monotonicity (the area increases in r and v and decreases in d)"""
    if r_mm <= 0 or v_mm <= 0 or d_mm >= r_mm + v_mm:
        return 0.0, 0.0
    if d_mm <= abs(r_mm - v_mm):
        m = r_mm if r_mm < v_mm else v_mm
        ml, mh = enc(m)
        return dnp(PI_LO * dnp(ml * ml)), up(PI_HI * up(mh * mh))
    rl, rh = enc(r_mm); vl, vh = enc(v_mm); dl, dh = enc(d_mm)
    lo, _ = lens_bounds(rl, vl, dh)
    _, hi = lens_bounds(rh, vh, dl)
    return lo, hi


@njit(cache=True)
def v_user(l_mm, s_mm, t_um, h_mm, ks_mm):
    X = 1000 * l_mm + 79999 - t_um
    q = (1000 * X) // 540001
    v = q - (h_mm + s_mm + ks_mm)
    return v if v > 0 else 0


@njit(cache=True)
def corner_dec(R_mm, s_mm, d_mm, v_mm, wb):
    """(lo, hi) of P(N(R) <= 0, N(s) <= 2, #background in B(x, v) <= nmax), partner at d (all in 0.001)"""
    Rl, Rh = enc(R_mm); sl, sh = enc(s_mm); vl, vh = enc(v_mm)
    qRl = dnp(Rl * Rl); qRh = up(Rh * Rh)
    qsl = dnp(sl * sl); qsh = up(sh * sh)
    LRl, LRh = lens_dec(R_mm, v_mm, d_mm)
    Lsl, Lsh = lens_dec(s_mm, v_mm, d_mm)
    Vl = dnp(PI_LO * dnp(vl * vl)); Vh = up(PI_HI * up(vh * vh))
    nmax = 1 if d_mm <= v_mm else 2
    xR = 1 if d_mm <= R_mm else 0
    xs = 1 if d_mm <= s_mm else 0
    if s_mm >= R_mm:
        el, eh, gl, gh = exp_union(qsl, qsh, Vl, Vh, Lsl, Lsh, True)
    else:
        el, eh, gl, gh = exp_union(qRl, qRh, Vl, Vh, LRl, LRh, True)
    pl, ph = poly_corner(R_mm, 0, qRl, qRh, LRl, LRh, xR,
                         0, 1, 0.0, 0.0, 0.0, 0.0, 0,
                         s_mm, 2, qsl, qsh, Lsl, Lsh, xs,
                         nmax, gl, gh, True, wb)
    return dnp(pl * el), up(ph * eh)


@njit(parallel=True, cache=True)
def finite_sum(R_mm, t_um, h_mm, ks_mm, dmax_mm, smax_mm):
    nl = (dmax_mm - R_mm) // h_mm
    ns = (smax_mm - R_mm) // ks_mm
    rows = np.zeros(nl)
    for il in prange(nl):
        wb = np.zeros((2, 2, 3, 3))
        l_mm = R_mm + il * h_mm
        d_mm = l_mm + h_mm // 2
        acc = 0.0
        for js in range(ns):
            s_mm = R_mm + js * ks_mm
            v_mm = v_user(l_mm, s_mm, t_um, h_mm, ks_mm)
            _, g1 = corner_dec(R_mm, s_mm, d_mm, v_mm, wb)
            g2, _ = corner_dec(R_mm, s_mm + ks_mm, d_mm, v_mm, wb)
            u = up(g1 - g2)
            if u > 0.0:
                acc = up(acc + u)
        ll, lh = enc(l_mm)
        hl, hh = enc(h_mm)
        w = up(PI_HI * up(hh * up(up(2.0 * lh) + hh)))
        rows[il] = up(w * acc)
    tot = 0.0
    for il in range(nl):
        tot = up(tot + rows[il])
    return tot


def user_tails(R_mm, dmax_mm=4100, smax_mm=3100):
    """the note's two tails (conditional on H_R), upper bounds"""
    Rl, Rh = enc(R_mm); Dl, Dh = enc(dmax_mm); Sml, _ = enc(smax_mm)
    M = dnp(PI_LO * dnp(dnp(Sml * Sml) - up(Rh * Rh)))
    _, e = expneg(M)
    Aa = up(PI_HI * up(up(Dh * Dh) - dnp(Rl * Rl)))
    t1 = up(up(Aa * e) * up(up(1.0 + M) + up(0.5 * up(M * M))))
    c081 = dn(81.0 / 100.0)
    u = dnp(PI_LO * dnp(dnp(c081 * dnp(Dl * Dl)) - up(Rh * Rh)))
    _, e2 = expneg(u)
    pol = up(up(up(0.5 * up(u * u)) + up(2.0 * u)) + 3.0)
    t2 = up(up(up(200.0 / 81.0) * e2) * pol)
    return t1, t2


def user_level(R_mm, t_um, h_mm, ks_mm):
    fs = finite_sum(R_mm, t_um, h_mm, ks_mm, 4100, 3100)
    t1, t2 = user_tails(R_mm)
    Rl, Rh = enc(R_mm)
    pHl, _ = expneg(up(PI_HI * up(Rh * Rh)))
    _, pHh = expneg(dnp(PI_LO * dnp(Rl * Rl)))
    Ehi = up(fs + up(pHh * up(t1 + t2)))
    val = dn(pHl - up(0.5 * Ehi))
    b = math.floor(dn(val * 1e7))
    return dict(fs=fs, t1=t1, t2=t2, Ehi=Ehi, pHl=pHl, val=val, b=b, Ucond=up(Ehi / pHl))


def R_of_j(j):
    num = 2020 + 35 * j
    q, r = divmod(num, 40)
    if 2 * r > 40 or (2 * r == 40 and q % 2 == 1):
        q += 1
    return 20 * q


TABLE = [65528, 57742, 50919, 44930, 39663, 35020, 30917, 27286, 24676, 21823,
         19283, 17022, 15005, 13206, 11602, 10569, 9295, 8156, 7140, 6234,
         5429, 4715, 4083, 3526, 3263, 2817, 2424, 2080, 1779, 1517,
         1289, 1204, 1023, 866, 731]

if __name__ == "__main__":
    t0 = time.time()
    ex = user_level(1100, 40000, 10, 10)
    print("example t=0.04 R=1.1 h=ks=0.01: E_hi %.12e, E_hi/P_lo(H_R) = %.10f (note: U < 1.810754), value %.10f, "
          "times 0.04 = %.10f (note: > 0.00008455) [%.0fs]"
          % (ex["Ehi"], ex["Ucond"], ex["val"], dn(ex["val"] * 0.04), time.time() - t0), flush=True)
    tot = 0
    diffs = []
    for j in range(1, 36):
        t1 = time.time()
        R = R_of_j(j)
        r = user_level(R, 5000 * j, 4, 5)
        tot += r["b"]
        diffs.append(r["b"] - TABLE[j - 1])
        print("j=%2d t=%.3f R=%.2f  E_hi %.12e  b=%d  table %d  diff %+d [%.0fs]"
              % (j, j / 200, R / 1000, r["Ehi"], r["b"], TABLE[j - 1], r["b"] - TABLE[j - 1], time.time() - t1),
              flush=True)
    print("sum b_j = %d (table %d); (1e-7/200) sum = %.10f; nonzero differences: %d"
          % (tot, sum(TABLE), tot * 5e-10, sum(1 for x in diffs if x != 0)), flush=True)
