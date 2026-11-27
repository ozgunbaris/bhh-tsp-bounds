"""
my_classes.py  (review code)

Class data of the draft (Section "Points of a strip, classes and sub-classes", Lemma "moments") computed from the
definitions with the exact-integer interval arithmetic of qiv.py.  Nothing is imported from the reviewed files
and nothing from mpmath.

Grids 'eq' only (the grids of all runs):
    s_a = 1 - a/Ng,  q_a = -ln(s_a)/h,  p_a = 1/Ng,  t_b = b h / Ny,  pi_b = 1/Ny.
Sub-classes (m = --sub, T = --tail):
    bounded class, or last class with T = 0:  survival values s_a - (s_a - s_{a+1}) i/m, i = 0..m, omega = 1/m
    last class with T > 0:                    s_a (1 - j/T)^3, j = 0..T-1, then 0;  omega_j = (1-j/T)^3 - (1-(j+1)/T)^3
Moments of a sub-class [L, U) of the exponential law with rate h, from the antiderivatives
    E[G 1{L<=G<U}]   = (L + 1/h) S_L - (U + 1/h) S_U,
    E[G^2 1{L<=G<U}] = (L^2 + 2L/h + 2/h^2) S_L - (U^2 + 2U/h + 2/h^2) S_U,        S_x = exp(-h x),
    mu = E1/p, sigma^2 = E2/p - mu^2, p = S_L - S_U,
and also from the closed forms of Lemma "moments" (the two enclosures must overlap; both are returned).
Heights: sub-interval (b, u) has the midpoint (b m + u + 1/2) h/(Ny m) and the variance (h/(Ny m))^2 / 12.
"""
from fractions import Fraction

from qiv import Q, ln_frac


def survival_values(Ng, m, T):
    """exact survival values of the sub-class boundaries: list over a of lists of Fractions (length n_a + 1),
    and the conditional probabilities omega (Fractions)"""
    S = []
    W = []
    for a in range(Ng):
        sa = Fraction(Ng - a, Ng)
        sb = Fraction(Ng - a - 1, Ng)
        if a == Ng - 1 and T > 0:
            ss = [sa * Fraction(T - j, T) ** 3 for j in range(T)] + [Fraction(0)]
        else:
            ss = [sa - (sa - sb) * Fraction(i, m) for i in range(m + 1)]
        ww = [(ss[i] - ss[i + 1]) / (sa - sb) for i in range(len(ss) - 1)]
        assert sum(ww) == 1 and all(x > 0 for x in ww)
        S.append(ss)
        W.append(ww)
    return S, W


def gap_data(h, Ng, m, T):
    """
    returns dict with, for every gap class a and sub-class i:
      w[a][i]      Fraction, conditional probability omega_{a,i}
      mu[a][i]     Q, mean (antiderivative form)
      var[a][i]    Q, variance (antiderivative form)
      mu2, var2    Q, the closed forms of Lemma "moments"
      L[a][i]      Q, lower boundary q_{a,i}
    and p[a] = 1/Ng (Fraction).
    """
    hq = Q.flt(h)
    inv = 1 / hq
    inv2 = inv * inv
    S, W = survival_values(Ng, m, T)
    out = {'w': W, 'mu': [], 'var': [], 'mu2': [], 'var2': [], 'L': [], 'S': S, 'p': [Fraction(1, Ng)] * Ng}
    for a in range(Ng):
        ss = S[a]
        n = len(ss) - 1
        bnd = []                                      # boundaries as Q (None = infinity)
        for i in range(n + 1):
            if ss[i] == 0:
                bnd.append(None)
            else:
                bnd.append(-(ln_frac(ss[i])) / hq)
        mu, var, mu2, var2 = [], [], [], []
        for i in range(n):
            L = bnd[i]
            U = bnd[i + 1]
            SL = Q.frac(ss[i])
            p = Q.frac(ss[i] - ss[i + 1])
            A1 = (L + inv) * SL
            A2 = (L * L + 2 * L * inv + 2 * inv2) * SL
            if U is None:
                B1 = Q(0, 0)
                B2 = Q(0, 0)
            else:
                SU = Q.frac(ss[i + 1])
                B1 = (U + inv) * SU
                B2 = (U * U + 2 * U * inv + 2 * inv2) * SU
            m1 = (A1 - B1) / p
            m2 = (A2 - B2) / p
            mu.append(m1)
            var.append(m2 - m1 * m1)
            # closed forms of the lemma
            if U is None:
                mu2.append(L + inv)
                var2.append(inv2)
            else:
                d = U - L
                SU = Q.frac(ss[i + 1])
                mu2.append(L + inv - d * SU / p)
                var2.append(inv2 - d * d * SL * SU / (p * p))
        out['mu'].append(mu)
        out['var'].append(var)
        out['mu2'].append(mu2)
        out['var2'].append(var2)
        out['L'].append(bnd[:n])
    return out


def height_data(h, Ny, m):
    """returns (unit, tau2): unit = h/(Ny m) as a Fraction (exact), tau2 = unit^2/12 as a Fraction.
    The midpoint of the sub-interval (b, u) is (b m + u + 1/2) unit; pi_b = 1/Ny."""
    unit = Fraction(h) / (Ny * m)
    return unit, unit * unit / 12


def overlap(a, b):
    return not (a.hi < b.lo or b.hi < a.lo)


if __name__ == '__main__':
    import math
    import sys
    h = math.sqrt(float(sys.argv[1])) if len(sys.argv) > 1 else math.sqrt(3.0)
    g = gap_data(h, 4, 2, 3)
    for a in range(4):
        for i in range(len(g['w'][a])):
            assert overlap(g['mu'][a][i], g['mu2'][a][i]) and overlap(g['var'][a][i], g['var2'][a][i])
            print(a, i, g['w'][a][i], g['mu'][a][i], g['var'][a][i], g['mu2'][a][i].width() < 1e-80)
