"""
rvs.py  (review code of the spur review)

One case with spurs (rule, w, h, Ng, Ny, m, T; d, E, ke, c0, step, K).  Extends rv.Case of the earlier engine
review (exact cost bound kappa-bar in integer interval arithmetic, state numbering of the draft) by

  * the automaton with spur transitions from explicit graphs (my_spur_automaton.py);
  * the row rho(s, a) of draft_spur.tex, Section 4, computed from the state and a;
  * the spur law R_J, S_J of my_spur.py (integer interval arithmetic, own area formula);
  * rhat_rep_spur : replica in plain Python floats of the upward-rounded evaluation that the draft (Section 7,
                    "The verified pass") describes, with the doubles t0, t1, t2 of the program's table looked up
                    at the documented row index, which is computed here from (e; classes; b).  It also returns the
                    rule that the pass certifies: threshold index J and the two minimising choices for every (a, b);
  * lhs_iv        : enclosure of the left side of the certificate inequality (1.1) minus V(s) for that rule,
                    with the exact class probabilities 1/(Ng Ny), the exact cost bounds and my R_J, S_J.
The claim under review is  rhat(s) >= left side - V(s).
"""
import math
from fractions import Fraction

import numpy as np

from qiv import Q
import rv
import my_classes as mc
import my_automaton as ma
import my_spur_automaton as msa
import my_spur

INF = math.inf
up = rv.up

_TAB_CACHE = {}


def my_tables(rule, w, d):
    key = (rule, w, d)
    if key not in _TAB_CACHE:
        if rule == 'free':
            params = dict(per_state=4, walks=60, walk_len=20) if w <= 3 else dict(per_state=2, walks=10, walk_len=20)
        else:
            params = dict(per_state=6, walks=150, walk_len=30)
        _TAB_CACHE[key] = msa.tables(rule, w, d, **params)
    return _TAB_CACHE[key]


class SpurCase(rv.Case):
    def __init__(self, mods, rule, w, h, Ng, Ny, m, T, d, E, ke, c0, step, K):
        uc, ua, ue = mods
        self.ue = ue
        self.rule, self.w, self.h, self.Ng, self.Ny, self.m, self.T = rule, w, float(h), Ng, Ny, m, T
        self.d, self.E, self.ke, self.K = d, E, ke, K
        self.cls = uc.make_classes(self.h, Ng, Ny, 'eq', 'eq', sub=m, tail=T)
        self.sp = uc.make_spur(self.cls, w, d, E, ke, c0, step, K)
        self.A = ua.build(rule, w, spos=d)
        self.pb = ue.Problem(self.A, self.cls, self.sp)
        self.F = self.A['F']
        self.NC = Ny * (Ng * Ny) ** (w - 1)
        self.code_states = [ma.from_code_state(s) for s in self.A['states']]
        fidx = {s: k for k, s in enumerate(self.code_states)}
        tab = my_tables(rule, w, d)
        self.auto_ok = (set(self.code_states) == tab['live'] and tab['conflicts'] == 0 and not tab['missing'])
        self.choices = []
        self.spur_to = []
        for s in self.code_states:
            lst = []
            for (es, f2) in tab['allowed'].get(s, []):
                es2 = tuple(sorted(es, key=lambda pr: (pr[0] == 0, pr)))      # order of the additions
                lst.append((es2, fidx.get(f2, -1)))
            self.choices.append(lst)
            t = tab['spur_to'].get(s)
            self.spur_to.append(fidx.get(t, -1) if t is not None else -1)
        # the review's own order of the choices differs from the program's; the minima do not depend on it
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
        c = self.cls
        self.nsg = [int(x) for x in c['nsg']]
        self.gsm = c['gsm_up'].tolist()
        self.gsv = c['gsv_up'].tolist()
        self.gsw = c['gsw_up'].tolist()
        self.dms = c['dms_up'].tolist()
        self.yvs = c['yvs_up'].tolist()
        self.wab = [[up(float(c['pg_up'][a]) * float(c['py_up'][b])) for b in range(Ny)] for a in range(Ng)]
        # spur data
        self.law = my_spur.Law(self.h, Ng, Ny, ke, c0, step, K)
        self.stab = self.sp['tab']
        self.gamf = [float(x) for x in self.sp['gam']]
        self.c0f = float(self.sp['c0_f'])
        self.stepf = float(self.sp['step_f'])
        self.c0_fr, self.step_fr = Fraction(c0), Fraction(step)

    # ------------------------------------------------------------------ row of the draft
    def row_of(self, gam, eta):
        """(e, cs, b) of rho(s, a), or None when the designated vertex has no direction.
        gam[i] = gamma_i (gamma_0 = a), eta[i] = eta_i (eta_0 = b)."""
        d = self.d
        b = eta[d]
        dr = self.law.direction(b)
        if dr == 0:
            return None
        e = 0
        while e < self.E and self.law.direction(eta[d - (e + 1)]) != dr:
            e += 1
        cs = tuple(gam[d - 1 - p] for p in range(e + 1))
        return e, cs, b

    def level(self, dd):
        """number of thresholds below dd in floating point, as described in the draft (any value is valid);
        written from the description: the count of j in 1..K with fl(theta_j) < dd"""
        if not (dd > self.gamf[1]):
            return 0
        J = 0
        for j in range(1, self.K + 1):
            if self.gamf[j] < dd:
                J = j
        return J

    # ------------------------------------------------------------------ replica of the verified pass
    def rhat_rep_spur(self, V, f, c, want_rule=False):
        g, y = self.decode(c)
        s = 0.0
        rule = {}
        f2s = self.spur_to[f]
        for a in range(self.Ng):
            for b in range(self.Ny):
                gam, eta, cn = self.step(g, y, a, b)

                def best_of(ff):
                    best = INF
                    arg = None
                    for (es, f2) in self.choices[ff]:
                        cst = 0.0
                        first = True
                        for (i, j) in es:
                            kv = self.ctab_entry(tuple(gam[i:j]), eta[i], eta[j])
                            if first:
                                cst = kv
                                first = False
                            else:
                                cst = up(cst + kv)
                        tv = cst + float(V[cn, f2])
                        if tv < best:
                            best = tv
                            arg = (es, f2)
                    return best, arg
                A, argA = best_of(f)
                au = up(A)
                term = au
                J = 0
                argB = None
                row = self.row_of(gam, eta) if f2s >= 0 else None
                if row is not None:
                    B, argB = best_of(f2s)
                    Jc = self.level(A - B)
                    if Jc >= 1:
                        e, cs, bb = row
                        ri = my_spur.row_index(self.Ng, self.ke, self.Ny, e, cs, bb)
                        t0 = float(self.stab[ri, Jc, 0])
                        t1 = float(self.stab[ri, Jc, 1])
                        t2 = float(self.stab[ri, Jc, 2])
                        th = up(up(up(t0 * au) + up(t1 * up(B))) + t2)
                        if th < au:
                            term = th
                            J = Jc
                rule[(a, b)] = (J, argA, argB, row)
                s = up(s + up(self.wab[a][b] * term))
        r = up(s - float(V[c, f]))
        return (r, rule) if want_rule else r

    # ------------------------------------------------------------------ left side of (1.1) for a given rule
    def lhs_iv(self, V, f, c, rule):
        g, y = self.decode(c)
        acc = Q(0, 0)
        one = Q.frac(1)
        for a in range(self.Ng):
            for b in range(self.Ny):
                gam, eta, cn = self.step(g, y, a, b)
                J, argA, argB, row = rule[(a, b)]

                def val_of(arg):
                    es, f2 = arg
                    v = Q.flt(float(V[cn, f2]))
                    for (i, j) in es:
                        v = v + self.kbar_iv(gam[i:j], eta[i], eta[j])
                    return v
                A = val_of(argA)
                if J == 0:
                    acc = acc + A
                else:
                    e, cs, bb = row
                    Qc, R, S = self.law.row(cs, bb)
                    B = val_of(argB)
                    acc = acc + (one - R[J]) * A + R[J] * B + S[J]
        return acc * Fraction(1, self.Ng * self.Ny) - Q.flt(float(V[c, f]))

    def lhs_min_iv(self, V, f, c):
        """enclosure of the smallest left side over all rules (all choices and all J), minus V(s)"""
        g, y = self.decode(c)
        acc = Q(0, 0)
        one = Q.frac(1)
        f2s = self.spur_to[f]
        for a in range(self.Ng):
            for b in range(self.Ny):
                gam, eta, cn = self.step(g, y, a, b)

                def best_of(ff):
                    best = None
                    for (es, f2) in self.choices[ff]:
                        v = Q.flt(float(V[cn, f2]))
                        for (i, j) in es:
                            v = v + self.kbar_iv(gam[i:j], eta[i], eta[j])
                        best = v if best is None else rv.qmin(best, v)
                    return best
                term = best_of(f)
                row = self.row_of(gam, eta) if f2s >= 0 else None
                if row is not None:
                    A = term
                    B = best_of(f2s)
                    e, cs, bb = row
                    Qc, R, S = self.law.row(cs, bb)
                    for J in range(1, self.K + 1):
                        term = rv.qmin(term, (one - R[J]) * A + R[J] * B + S[J])
                acc = acc + term
        return acc * Fraction(1, self.Ng * self.Ny) - Q.flt(float(V[c, f]))

    # ------------------------------------------------------------------ values of the three kernels
    def kernels(self, V):
        """per state: R1 from sweep_kernel (verified), R2 from sweep_kernel_ref; and the per-low-group maxima and
        minima of masked_kernel with all states"""
        pb = self.pb
        R1, rmin, rmax = self.engine_per_state(V)
        R2 = pb.residual_ref(V, True)
        NL = pb.NL
        r1 = np.empty(NL)
        r2 = np.empty(NL)
        cnt = np.empty(NL, dtype=np.int64)
        mask = np.ones((pb.NC, pb.F), dtype=np.uint8)
        none = np.zeros((1, 1), dtype=np.uint8)
        self.ue.masked_kernel(pb.w, pb.Ng, pb.Ny, pb.F, V.astype(np.float64), pb.ctab, pb.tab_base, *pb.auto_ref,
                              mask, none, False, True, r1, r2, cnt)
        return R1, R2, rmin, rmax, r1, r2, cnt
