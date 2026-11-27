"""
rv.py  (review code)

Independent evaluations for one case (rule, w, h, Ng, Ny, m, T):

  * kbar_iv   : enclosure of the cost bound kappa-bar of the draft (Definition "kappa") from the class data of
                my_classes.py, in the exact-integer interval arithmetic of qiv.py;
  * r_iv      : enclosure of r(s) of the draft (Section "The verified computation") for a table V, with the exact
                class probabilities 1/(Ng Ny), the choices of my_automaton.py and the state numbering of the
                paragraph "Memory layout" of the draft;
  * khat_rep  : replica in plain Python floats of the upward-rounded evaluation that the draft and the docstrings
                describe for the cost tables (every operation followed by one step to the next double), from the
                class tables of ub_classes.py;
  * rhat_rep  : replica of the upward-rounded r-hat(s).
The replicas must agree bit for bit with the engine.  The enclosures must lie below the engine values.

The reviewed modules are passed in; this module imports nothing from them.
"""
import itertools
import math
from fractions import Fraction

import numpy as np

from qiv import Q, qmin
import my_classes as mc
import my_automaton as ma

INF = math.inf


def up(x):
    return math.nextafter(x, INF)


_AUTO_CACHE = {}


def my_tables(rule, w):
    key = (rule, w)
    if key not in _AUTO_CACHE:
        if rule == 'free':
            ps, wk, wl = (4, 40, 20) if w <= 3 else (2, 10, 20)
        else:
            ps, wk, wl = (4, 60, 25) if w <= 4 else (3, 40, 30)
        _AUTO_CACHE[key] = ma.live_tables(rule, w, per_state=ps, walks=wk, walk_len=wl)
    return _AUTO_CACHE[key]


class Case:
    def __init__(self, mods, rule, w, h, Ng, Ny, m, T):
        uc, ua, ue = mods
        self.ue = ue
        self.rule, self.w, self.h, self.Ng, self.Ny, self.m, self.T = rule, w, float(h), Ng, Ny, m, T
        self.cls = uc.make_classes(self.h, Ng, Ny, 'eq', 'eq', sub=m, tail=T)
        self.A = ua.build(rule, w)
        self.pb = ue.Problem(self.A, self.cls)
        self.F = self.A['F']
        self.NC = Ny * (Ng * Ny) ** (w - 1)
        # frontier states: column f of the table V belongs to the frontier state A['states'][f]
        self.code_states = [ma.from_code_state(s) for s in self.A['states']]
        fidx = {s: k for k, s in enumerate(self.code_states)}
        tab = my_tables(rule, w)
        self.auto_ok = (set(self.code_states) == tab['live'] and tab['conflicts'] == 0 and not tab['incomplete'])
        self.choices = []
        for s in self.code_states:
            lst = []
            for (es, f2) in tab['allowed'].get(s, []):
                es2 = tuple(sorted(es, key=lambda pr: (pr[0] == 0, pr)))      # order of the additions
                lst.append((es2, fidx.get(f2, -1)))
            self.choices.append(lst)
        # class data of the review
        self.g = mc.gap_data(self.h, Ng, m, T)
        self.unit, self.tau2 = mc.height_data(self.h, Ny, m)
        self.gq = []
        for a in range(Ng):
            self.gq.append([(Q.frac(self.g['w'][a][i]), self.g['mu'][a][i], self.g['var'][a][i])
                            for i in range(len(self.g['w'][a]))])
        self._kiv = {}
        self._krep = {}
        self._xw = {}
        self._dgrp = {}
        # float copies of the class tables of the reviewed code
        c = self.cls
        self.nsg = [int(x) for x in c['nsg']]
        self.gsm = c['gsm_up'].tolist()
        self.gsv = c['gsv_up'].tolist()
        self.gsw = c['gsw_up'].tolist()
        self.dms = c['dms_up'].tolist()
        self.yvs = c['yvs_up'].tolist()
        self.wab = [[up(float(c['pg_up'][a]) * float(c['py_up'][b])) for b in range(Ny)] for a in range(Ng)]

    # ------------------------------------------------------------------ state numbering (draft, "Memory layout")
    def encode(self, g, y):
        """g[1..w-1], y[1..w]  ->  mixed radix number with the digits y_w, g_{w-1}, y_{w-1}, ..., g_1, y_1"""
        w = self.w
        c = y[w]
        for k in range(w - 1, 0, -1):
            c = c * self.Ng + g[k]
            c = c * self.Ny + y[k]
        return c

    def decode(self, c):
        w = self.w
        y = [None] * (w + 1)
        g = [None] * (w + 1)
        for k in range(1, w + 1):
            y[k] = c % self.Ny
            c //= self.Ny
            if k <= w - 1:
                g[k] = c % self.Ng
                c //= self.Ng
        assert c == 0
        return g, y

    def step(self, g, y, a, b):
        """classes gamma, eta of the present vertices and the index of the next class configuration"""
        w = self.w
        gam = [a] + [g[k] for k in range(1, w)]               # gamma_0 = a, gamma_k = g_k
        eta = [b] + [y[k] for k in range(1, w + 1)]           # eta_0 = b, eta_k = y_k
        g2 = [None, a] + [g[k] for k in range(1, w - 1)]      # (a, g_1, .., g_{w-2})
        y2 = [None, b] + [y[k] for k in range(1, w)]          # (b, y_1, .., y_{w-1})
        return gam, eta, self.encode(g2, y2)

    # ------------------------------------------------------------------ exact cost bound (enclosure)
    def _dgroups(self, yb, yb2):
        """groups of the height part: list of (multiplicity, Q enclosure of (c-c')^2 + tau^2 + tau'^2)"""
        key = (yb, yb2)
        if key not in self._dgrp:
            m = self.m
            cnt = {}
            for u in range(m):
                for v in range(m):
                    n = abs((yb * m + u) - (yb2 * m + v))
                    cnt[n] = cnt.get(n, 0) + 1
            out = []
            for n in sorted(cnt):
                d = (n * self.unit) ** 2 + 2 * self.tau2      # exact Fraction
                out.append((Q.frac(Fraction(cnt[n], m * m)), Q.frac(d)))
            self._dgrp[key] = out
        return self._dgrp[key]

    def kbar_iv(self, gaps, yb, yb2, symmetric=False):
        """enclosure of kappa-bar(gaps; yb, yb2).  symmetric=True uses that kappa-bar depends only on the multiset
        of the gap classes and on |yb - yb2| (equal height classes) to share values."""
        if symmetric:
            key = (tuple(sorted(gaps)), abs(yb - yb2))
        else:
            key = (tuple(gaps), yb, yb2)
        if key in self._kiv:
            return self._kiv[key]
        grp = self._dgroups(yb, yb2)
        tot = Q(0, 0)
        lists = [self.gq[c] for c in gaps]
        for combo in itertools.product(*lists):
            pr = combo[0][0]
            sm = combo[0][1]
            sv = combo[0][2]
            for (wc, mu, var) in combo[1:]:
                pr = pr * wc
                sm = sm + mu
                sv = sv + var
            x = sm * sm + sv
            inner = Q(0, 0)
            for (mult, d) in grp:
                inner = inner + mult * (x + d).sqrt()
            tot = tot + pr * inner
        self._kiv[key] = tot
        return tot

    def r_iv(self, V, f, c, symmetric=False):
        """enclosure of r(s) for s = (frontier f, class configuration c)"""
        g, y = self.decode(c)
        acc = Q(0, 0)
        for a in range(self.Ng):
            for b in range(self.Ny):
                gam, eta, cn = self.step(g, y, a, b)
                best = None
                for (es, f2) in self.choices[f]:
                    val = Q.flt(float(V[cn, f2]))
                    for (i, j) in es:
                        val = val + self.kbar_iv(gam[i:j], eta[i], eta[j], symmetric)
                    best = val if best is None else qmin(best, val)
                acc = acc + best
        return acc * Fraction(1, self.Ng * self.Ny) - Q.flt(float(V[c, f]))

    # ------------------------------------------------------------------ replicas of the rounded evaluation
    def khat_rep(self, gaps, yn, yf):
        """replica of one cost table entry: gaps = (gamma_i, .., gamma_{j-1}), yn = eta_i, yf = eta_j"""
        key = (tuple(gaps), yn, yf)
        if key in self._krep:
            return self._krep[key]
        m = self.m
        mm = m * m
        k = len(gaps)
        gkey = tuple(gaps)
        if gkey in self._xw:
            X, Wt = self._xw[gkey]
        else:
            X = []
            Wt = []
            rng = [range(self.nsg[c]) for c in reversed(gaps)]     # index of gap 0 runs fastest
            for rev in itertools.product(*rng):
                idx = rev[::-1]
                Ms = 0.0
                Vs = 0.0
                wt = 1.0
                for j in range(k):
                    Ms = up(Ms + self.gsm[gaps[j]][idx[j]])
                    Vs = up(Vs + self.gsv[gaps[j]][idx[j]])
                    wt = up(wt * self.gsw[gaps[j]][idx[j]])
                X.append(up(up(Ms * Ms) + Vs))
                Wt.append(wt)
            if len(self._xw) > 40:
                self._xw.clear()
            self._xw[gkey] = (X, Wt)
        D = []
        for u in range(m):
            for v in range(m):
                dy = self.dms[yn][u][yf][v]
                D.append(up(up(dy * dy) + up(self.yvs[yn][u] + self.yvs[yf][v])))
        D.sort()
        Dv = []
        Dw = []
        for z in D:
            if Dv and z == Dv[-1]:
                Dw[-1] += 1.0
            else:
                Dv.append(z)
                Dw.append(1.0)
        Dw = [up(x / mm) for x in Dw]
        acc = 0.0
        for t in range(len(X)):
            xt = X[t]
            inner = 0.0
            for z in range(len(Dv)):
                inner = up(inner + up(Dw[z] * up(math.sqrt(up(xt + Dv[z])))))
            acc = up(acc + up(Wt[t] * inner))
        self._krep[key] = acc
        return acc

    def ctab_entry(self, gaps, yn, yf):
        """the entry of the cost table of the engine for the same arguments (index formula of the docstring)"""
        k = len(gaps)
        rest = 0
        for j in range(k - 1, 0, -1):
            rest = rest * self.Ng + gaps[j]
        idx = int(self.pb.tab_base[k]) + ((rest * self.Ny + yf) * self.Ng + gaps[0]) * self.Ny + yn
        return float(self.pb.ctab[idx])

    def rhat_rep(self, V, f, c, ksrc=None):
        """replica of the upward-rounded r-hat(s); ksrc(gaps, yn, yf) gives the cost of an edge (default: the
        replica khat_rep)"""
        if ksrc is None:
            ksrc = self.khat_rep
        g, y = self.decode(c)
        s = 0.0
        for a in range(self.Ng):
            for b in range(self.Ny):
                gam, eta, cn = self.step(g, y, a, b)
                best = INF
                for (es, f2) in self.choices[f]:
                    cst = 0.0
                    first = True
                    for (i, j) in es:
                        kv = ksrc(tuple(gam[i:j]), eta[i], eta[j])
                        if first:
                            cst = kv
                            first = False
                        else:
                            cst = up(cst + kv)
                    tv = cst + float(V[cn, f2])
                    if tv < best:
                        best = tv
                s = up(s + up(self.wab[a][b] * up(best)))
        return up(s - float(V[c, f]))

    # ------------------------------------------------------------------ values of the engine, state by state
    def engine_per_state(self, V):
        """r-hat(s) of sweep_kernel in verified mode for every state: the kernel writes the rounded sum, the
        last step r = up(sum - V(s)) is repeated here.  Returns (R, rmin, rmax) with rmin, rmax as returned by
        the kernel."""
        S = np.full((self.pb.NC, self.pb.F), np.nan, dtype=np.float64)
        rmin, rmax, _ = self.pb.sweep(V, S, True, 0.0, True)
        R = np.nextafter(S - V.astype(np.float64), np.inf)
        return R, rmin, rmax

    def all_span_keys(self):
        """all arguments (gaps, yn, yf) of the cost tables that the engine builds"""
        spans = sorted(set(int(j - i) for i, j in zip(self.A['pair_i'], self.A['pair_j'])))
        for k in spans:
            for gaps in itertools.product(range(self.Ng), repeat=k):
                for yn in range(self.Ny):
                    for yf in range(self.Ny):
                        yield gaps, yn, yf
