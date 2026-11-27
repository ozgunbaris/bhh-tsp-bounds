"""
Two-sided interval value of a cell of Proposition prop:cells2 with the data of cell_iv.py.

cell_iv.psi2_cell (explore/independent_checks/T2_T3) chooses the data of the proposition in mpmath interval
arithmetic at 113 bits (thresholds, strip ends, ring edges, the upper and lower bounds of the half-angles, the union
bounds U) and returns the lower end of the cell value.  This module takes the same data from the routines of
cell_iv.py and encloses the exact value of the expressions of the proposition at these data from both sides:
the free areas (Lemma lem:free), the ring areas (Lemma lem:ring), the ring-in areas (Lemma lem:ringin) with
Omega as an interval, the values of I7 between I_lo and I_hi, and the bracket of Proposition prop:scale2 with the
positive part of every strip term.  The lower end agrees with cell_iv.psi2_cell (checked in test_cell_iv.py); the
upper end is the reference that the double value of t2_core.py must not exceed.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..")))
from mpmath import iv, mpf             # noqa: E402
import cell_iv as CI                   # noqa: E402

I = CI.I
TWO_PI = CI.TWO_PI


def pos(x):
    return iv.mpf([max(mpf(0), mpf(x.a)), max(mpf(0), mpf(x.b))])


def omega_iv(p1, p2, w):
    """interval of Omega(p1, p2, w) for the numbers p1, p2, w"""
    P1, P2, W = I(p1), I(p2), I(w)
    v = 2 * P1 + 2 * P2 - pos(P1 + P2 - W)
    lo = max(mpf(v.a), mpf((2 * P1).a), mpf((2 * P2).a))
    hi = max(mpf(v.b), mpf((2 * P1).b), mpf((2 * P2).b))
    return iv.mpf([min(lo, mpf(TWO_PI.a)), min(hi, mpf(TWO_PI.b))])


def free_2s(cell, k, e, f, x, y, nring):
    """free area of Proposition prop:cells2 (v) for the radii x at v_e and y at v_f (same edges and half-angle
    bounds as cell_iv.ring_sum_lo); returns an interval"""
    rho0 = max(mpf(0), CI.dn(I(x) - I(cell.Lh[k][e])), CI.dn(I(y) - I(cell.Lh[k][f])))
    muk_lo = cell.mul[k]
    if rho0 >= muk_lo:
        return I(0)
    w = CI.dn((I(muk_lo) - I(rho0)) / nring)
    if not (w > 0):
        return I(0)
    edges = [rho0] + [CI.dn(I(rho0) + I(i) * I(w)) for i in range(1, nring + 1)]
    tot = I(0)
    for i in range(1, nring + 1):
        a, b = edges[i - 1], edges[i]
        if not (b > a):
            continue
        p1 = CI.psi_hi(a, cell.Ll[k][e], cell.Lh[k][e], x)
        p2 = CI.psi_hi(a, cell.Ll[k][f], cell.Lh[k][f], y)
        th = pos(TWO_PI - omega_iv(p1, p2, cell.omh[k]))
        tot = tot + (I(b) * I(b) - I(a) * I(a)) / 2 * th
    return pos(tot)


def ring_2s(cell, v, v1, b1, v2, b2, s, s2):
    p1 = CI.psi_hi(s, cell.Ll[v][v1], cell.Lh[v][v1], b1)
    p2 = CI.psi_hi(s, cell.Ll[v][v2], cell.Lh[v][v2], b2)
    th = pos(TWO_PI - omega_iv(p1, p2, cell.omh[v]))
    return pos((I(s2) * I(s2) - I(s) * I(s)) / 2 * th)


def ringin_2s(cell, e, f, k, s, s_prev, b, muk_lo):
    pin = CI.psi_lo(s_prev, cell.Ll[k][e], cell.Lh[k][e], muk_lo)
    pout = CI.psi_hi(s, cell.Ll[e][f], cell.Lh[e][f], b)
    P2, P1 = I(pin), I(pout)
    ang = 2 * P2 - pos(P2 + P1 - I(cell.oml[e])) - pos(P2 + P1 + I(cell.omh[e]) - TWO_PI)
    return pos((I(s_prev) ** 2 - I(s) ** 2) / 2 * pos(ang))


def i7(U, r):
    return iv.mpf([CI.I_lo(7, U, r), CI.I_hi(7, U, r)])


def psi2_cell_2s(cell, z0, z1, d=mpf(0.02), nring=192):
    """(lower end, upper end) of the cell value sum_k Psi_{Z,l,k} at the data of cell_iv.py"""
    up, dn = CI.up, CI.dn
    z0, z1 = mpf(z0), mpf(z1)
    if not (z0 > 0):
        return mpf(0), mpf(0)
    rbar = up(-I(CI.C) / (2 * I(CI.KAPPA) * I(z0)))
    K = I(CI.KAPPA)
    total = I(0)
    for k in range(3):
        e, f = cell.roles[k]
        abar = up(2 * I(z1) + I(cell.Lh[e][f]) / K)
        Af = max(cell.muh[f], up(2 * I(z1) + (1 - K) * I(cell.muh[k]) / K))
        Ae = max(cell.muh[e], up(2 * I(z1) + I(cell.Lh[k][e]) / K - I(cell.mul[k])))
        s0 = max(Ae, up(I(abar) - I(Af)))
        muk_hi, muk_lo = cell.muh[k], cell.mul[k]

        def U(xe, xf):
            r = [mpf(0)] * 3
            r[e], r[f], r[k] = xe, xf, muk_hi
            return CI.union_hi_cell(cell, r)
        val = I(0)
        L0 = free_2s(cell, k, e, f, s0, Af, nring)
        if L0.b > 0:
            val = val + L0 * i7(U(s0, Af), rbar)
        s_prev = s0
        while s_prev > Ae:
            s = max(Ae, dn(I(s_prev) - I(d)))
            b = max(up(I(abar) - I(s)), Af)
            Lj = free_2s(cell, k, e, f, s_prev, b, nring)
            Dj = ring_2s(cell, e, f, b, k, muk_hi, s, s_prev)
            Lr = ringin_2s(cell, e, f, k, s, s_prev, b, muk_lo)
            if Lj.b > 0 or Lr.b > 0:
                Uj = U(s, b)
                i1 = i7(Uj, rbar)
                term = I(0)
                if Lj.b > 0 and Dj.b > 0:
                    i2 = iv.mpf([CI.I_lo(7, up(I(Uj) + I(mpf(Dj.b))), rbar),
                                 CI.I_hi(7, dn(I(Uj) + I(mpf(Dj.a))), rbar)])
                    term = term + Lj * (i1 - i2)
                if Lr.b > 0:
                    term = term + Lr * i1
                val = val + pos(term)
            s_prev = s
        total = total + val
    return mpf(total.a), mpf(total.b)
