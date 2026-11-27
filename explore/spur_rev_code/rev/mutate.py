"""
mutate.py  (review code)

Mutation tests of the new code of upper/spur (copies in ../src).  Every mutant is one changed copy of one file in
../mut/<id>/; the other files come from ../src.  Tests:
   T  check_spur_tables.py quick      (class file)
   A  check_spur_automaton.py quick   (automaton file)
   E  check_spur_engine.py quick      (all)
   R  check_run_ub.py                 (runner)
A test detects a mutant when it ends with a failure, an exception or a timeout.
usage: python3 mutate.py <first> <last>      (indices into the list; results are appended to ../logs/mutation.tsv)
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = os.path.join(ROOT, 'src')
MUT = os.path.join(ROOT, 'mut')
LOGS = os.path.join(ROOT, 'logs')

TH = "    th = up(up(up(stab[row, J, 0] * au) + up(stab[row, J, 1] * up(B))) + stab[row, J, 2])\n"

# (id, file, old, new, occurrence, kind, note)
M = [
    # ------------------------------------------------------------------ ub_classes.py
    ('C01', 'ub_classes.py', "tab[row, J, 0] = f_up(Q)", "tab[row, J, 0] = f_dn(Q)", 0, 'rounding', 't0 rounded downward'),
    ('C02', 'ub_classes.py', "tab[row, J, 1] = f_up(R)", "tab[row, J, 1] = f_dn(R)", 0, 'rounding', 't1 rounded downward'),
    ('C03', 'ub_classes.py', "tab[row, J, 2] = f_up(S)", "tab[row, J, 2] = f_dn(S)", 0, 'rounding', 't2 rounded downward'),
    ('C04', 'ub_classes.py', "    return _widen(iv.sin(x))", "    return iv.sin(x)", 0, 'rounding', 'interval sine not widened'),
    ('C05', 'ub_classes.py', "R = one - iv_exp(-ar)", "R = one - iv.exp(-ar)", 0, 'rounding', 'exponential of the spur law not widened'),
    ('C06', 'ub_classes.py', "            c = _lo(iv.mpf(al) * (one - d) - d)\n            if c.a <= 0:\n                lo = zero\n                break\n            if c.b <= half_pi_lo.a and iv_sin(c).b <= x.a:",
     "            c = _lo(iv.mpf(al) * (one + d) + d)\n            if c.a <= 0:\n                lo = zero\n                break\n            if c.b <= half_pi_lo.a:", 0, 'rounding',
     'arcsine: lower candidate moved inward and accepted without the sine check'),
    ('C07', 'ub_classes.py', "        c = _hi(iv.mpf(ah) * (one + d) + d)\n        if c.b >= half_pi_lo.a:\n            hi = half_pi_hi                      # arcsin <= pi/2\n            break\n        if iv_sin(c).a >= x.b:",
     "        c = _hi(iv.mpf(ah) * (one - d) - d)\n        if c.b >= half_pi_lo.a:\n            hi = half_pi_hi                      # arcsin <= pi/2\n            break\n        if True:", 0, 'rounding',
     'arcsine: upper candidate moved inward and accepted without the sine check'),
    ('C08', 'ub_classes.py', "            hi = half_pi_hi                      # arcsin <= pi/2", "            hi = half_pi_lo                      # arcsin <= pi/2", 0, 'rounding',
     'arcsine: upper end pi/2 rounded downward'),
    ('C09', 'ub_classes.py', "    if (r2 - x2 * x2 - y2 * y2).a >= 0:", "    if (r2 - x2 * x2 - y1 * y1).a >= 0:", 0, 'formula', 'full rectangle decided at the wrong corner'),
    ('C10', 'ub_classes.py', "prim(ub) - prim(ua) - y1 * (ub - ua)", "prim(ub) - prim(ua) - y2 * (ub - ua)", 0, 'formula', 'area formula: y2 for y1'),
    ('C11', 'ub_classes.py', "        return (t * s + r2 * iv_asin(z)) / 2", "        return (t * s + r * iv_asin(z)) / 2", 0, 'formula', 'primitive: r for r^2'),
    ('C12', 'ub_classes.py', "    ua = clampx(iv.sqrt(iv_max(r2 - y2 * y2, zero)))\n    ub = clampx(iv.sqrt(iv_max(r2 - y1 * y1, zero)))",
     "    ua = clampx(iv.sqrt(iv_max(r2 - y1 * y1, zero)))\n    ub = clampx(iv.sqrt(iv_max(r2 - y2 * y2, zero)))", 0, 'formula', 'ua and ub exchanged'),
    ('C13', 'ub_classes.py', "            kap = 1 - (u[b] + u[b + 1]) / 2", "            kap = (u[b] + u[b + 1]) / 2", 0, 'formula', 'distance o of the up classes measured from the wrong side'),
    ('C14', 'ub_classes.py', "            b = Ny - 1 - (bidx - ke)", "            b = Ny - ke + (bidx - ke)", 0, 'index', 'order of the up classes in the row index reversed'),
    ('C15', 'ub_classes.py', "            hdat[key] = (o, dl * dl / 12)", "            hdat[key] = (o, dl * dl / 3)", 0, 'formula', 'height variance'),
    ('C16', 'ub_classes.py', "            x2 = m + q[cp]", "            x2 = m + (q[cp + 1] if cp + 1 < Ng else q[cp])", 0, 'formula', 'piece width: upper class boundary'),
    ('C17', 'ub_classes.py', "parts = [piece_areas(cs[:p], cs[p], key) for p in range(e + 1)]", "parts = [piece_areas(cs[:p + 1], cs[p], key) for p in range(e + 1)]", 0, 'index',
     'prefix of a piece includes its own gap'),
    ('C18', 'ub_classes.py', "r2 = gamI[J] * gamI[J] / 4 - v - tau2", "r2 = gamI[J] * gamI[J] / 4 - tau2", 0, 'formula', 'gap variances omitted'),
    ('C19', 'ub_classes.py', "r2 = gamI[J] * gamI[J] / 4 - v - tau2", "r2 = gamI[J] * gamI[J] / 4 - v", 0, 'formula', 'height variance omitted'),
    ('C20', 'ub_classes.py', "S = S + rho * gamI[J]", "S = S + rho * gamI[J - 1]", 0, 'index', 'S_J charges the threshold j - 1'),
    ('C21', 'ub_classes.py', "                    for pa in parts:\n", "                    for pa in parts[:1]:\n", 0, 'index', 'only the first piece enters R_J'),
    ('C22', 'ub_classes.py', "                row = (int(soff[e]) + code) * nb + bidx", "                row = (int(soff[e]) + code) * nb + (nb - 1 - bidx)", 0, 'index', 'row index: height index reversed'),
    ('C23', 'ub_classes.py', "            cs = tuple(cs[::-1])", "            cs = tuple(cs)", 0, 'index', 'row code read little-endian'),
    ('C24', 'ub_classes.py', "gamf = [c0f + j * stf for j in range(K + 1)]", "gamf = [c0f + (j - 1) * stf for j in range(K + 1)]", 0, 'index', 'thresholds shifted by one step'),
    ('C25', 'ub_classes.py', "                    Q = iv.mpf([max(Q.a, zero.a), Q.b])", "                    Q = iv.mpf([max(Q.a, zero.a), max(Q.a, zero.a)])", 0, 'rounding',
     'upper end of the enclosure of 1 - R_J replaced by its lower end'),
    ('C26', 'ub_classes.py', "                dk = (cs, key)", "                dk = (cs[:1], key)", 0, 'index', 'rows shared between different class tuples'),
    ('C27', 'ub_classes.py', "        soff[e + 1] = soff[e] + Ng ** (e + 1)", "        soff[e + 1] = soff[e] + Ng ** e", 0, 'index', 'row offsets'),
    ('C28', 'ub_classes.py', "                    rho = R - Rprev", "                    rho = R - R", 0, 'formula', 'increments of R_J set to an interval around 0'),
    ('C29', 'ub_classes.py', "            y1 = o\n            y2 = o + hI", "            y1 = o\n            y2 = o + hI / 2", 0, 'formula', 'piece height h/2'),
    ('C30', 'ub_classes.py', "                    S = S + rho * gamI[J]", "                    S = S + iv.mpf(rho.a) * gamI[J]", 0, 'rounding',
     'S_J accumulated from the lower ends of the increments'),
    # ------------------------------------------------------------------ ub_engine.py
    ('E01', 'ub_engine.py', "    au = up(A)\n    if row < 0:", "    au = A\n    if row < 0:", 0, 'rounding', 'spur_decision: A not stepped upward'),
    ('E02', 'ub_engine.py', TH, "    th = up(up(stab[row, J, 0] * au) + up(stab[row, J, 1] * up(B))) + stab[row, J, 2]\n", 0, 'rounding', 'no step after the addition of t2'),
    ('E03', 'ub_engine.py', TH, "    th = up(up(stab[row, J, 0] * au + up(stab[row, J, 1] * up(B))) + stab[row, J, 2])\n", 0, 'rounding', 'no step after t0 * A'),
    ('E04', 'ub_engine.py', TH, "    th = up(up(up(stab[row, J, 0] * au) + stab[row, J, 1] * up(B)) + stab[row, J, 2])\n", 0, 'rounding', 'no step after t1 * B'),
    ('E05', 'ub_engine.py', TH, "    th = up(up(up(stab[row, J, 0] * au) + up(stab[row, J, 1] * B)) + stab[row, J, 2])\n", 0, 'rounding', 'B not stepped upward'),
    ('E06', 'ub_engine.py', TH, "    th = up((up(stab[row, J, 0] * au) + up(stab[row, J, 1] * up(B))) + stab[row, J, 2])\n", 0, 'rounding', 'no step after the first addition'),
    ('E07', 'ub_engine.py', TH, "    th = stab[row, J, 0] * A + stab[row, J, 1] * B + stab[row, J, 2]\n", 0, 'rounding', 'no step at all in the spur term'),
    ('E08', 'ub_engine.py', TH, "    th = up(up(up(stab[row, J, 1] * au) + up(stab[row, J, 0] * up(B))) + stab[row, J, 2])\n", 0, 'index', 't0 and t1 exchanged'),
    ('E09', 'ub_engine.py', TH, "    th = up(up(up(stab[row, J - 1, 0] * au) + up(stab[row, J - 1, 1] * up(B))) + stab[row, J - 1, 2])\n", 0, 'index', 'table read at J - 1 (a valid rule, another value)'),
    ('E10', 'ub_engine.py', TH, "    th = up(up(up(stab[row, J, 0] * au) + up(stab[row, J, 1] * up(B))) + stab[row, J - 1, 2])\n", 0, 'index', 't2 read at J - 1'),
    ('E11', 'ub_engine.py', "    th = up(up(up(stab[row, J, 0] * au) + up(stab[row, J, 1] * up(B))) + stab[row, J, 2])\n    if th < au:", TH + "    if th > au:", 0, 'formula', 'maximum with the value for J = 0'),
    ('E12', 'ub_engine.py', "    au = up(A)\n    if row < 0:\n        return 0, au\n    J = spur_level(A - B, K, c0, step, gam)", "    au = up(A)\n    if row < 0:\n        return 0, au\n    J = spur_level(A - B + step, K, c0, step, gam)", 0, 'formula',
     'level one step too high (a valid rule, another value)'),
    ('E13', 'ub_engine.py', "    for i in range(e + 1):\n        k = spos - 1 - i\n", "    for i in range(e + 1):\n        k = spos - i\n", 0, 'index', 'row: gaps shifted by one position'),
    ('E14', 'ub_engine.py', "        if k == 0:\n            code = code * Ng + a\n        else:\n            code = code * Ng + gd[k]", "        if k == 0:\n            code = code * Ng + gd[1]\n        else:\n            code = code * Ng + gd[k]", 0, 'index',
     'row: class of the new gap replaced by the class of the gap before it'),
    ('E15', 'ub_engine.py', "        bidx = ke + (Ny - 1 - b)\n    return (soff[e] + code) * nb + bidx", "        bidx = ke + (b - (Ny - ke))\n    return (soff[e] + code) * nb + bidx", 0, 'index', 'row: order of the up classes reversed'),
    ('E16', 'ub_engine.py', "    return (soff[e] + code) * nb + bidx", "    return (soff[0] + code) * nb + bidx", 0, 'index', 'row: offset of the extension count dropped'),
    ('E17', 'ub_engine.py', "    while e < emax and spur_dir(yd[spos - 1 - e], Ny, ke) != dr:", "    while e < emax and spur_dir(yd[spos - 1 - e], Ny, ke) == dr:", 0, 'formula', 'extension while the direction is the same'),
    ('E18', 'ub_engine.py', "    while e < emax and spur_dir(yd[spos - 1 - e], Ny, ke) != dr:", "    while e < emax and spur_dir(yd[spos - e], Ny, ke) != dr:", 0, 'index', 'extension test shifted by one point'),
    ('E19', 'ub_engine.py', "    while e < emax and spur_dir(yd[spos - 1 - e], Ny, ke) != dr:", "    while e < emax - 1 and spur_dir(yd[spos - 1 - e], Ny, ke) != dr:", 0, 'index', 'one extension piece fewer'),
    ('E20', 'ub_engine.py', "    if b >= Ny - ke:\n        return 1", "    if b > Ny - ke:\n        return 1", 0, 'index', 'direction: one up class fewer'),
    ('E21', 'ub_engine.py', "    if b < ke:\n        return -1\n    if b >= Ny - ke:", "    if b < ke - 1:\n        return -1\n    if b >= Ny - ke:", 0, 'index', 'direction: one down class fewer'),
    ('E22', 'ub_engine.py', "                    m2 = MA[f2]\n", "                    m2 = MA[f]\n", 0, 'index', 'sweep_kernel: B read from the row of f'),
    ('E23', 'ub_engine.py', "                    rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)", "                    rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, 0, soff, nb)", 0, 'index', 'sweep_kernel: row without the new gap class'),
    ('E24', 'ub_engine.py', "                                s = up(s + up(wab[ab] * th))\n                        rr = up(s - vs)", "                                s = up(s + wab[ab] * th)\n                        rr = up(s - vs)", 0, 'rounding', 'sweep_kernel: no step after weight * term'),
    ('E25', 'ub_engine.py', "                                s = up(s + up(wab[ab] * th))\n                        rr = up(s - vs)", "                                s = s + up(wab[ab] * th)\n                        rr = up(s - vs)", 0, 'rounding', 'sweep_kernel: no step after the addition'),
    ('E26', 'ub_engine.py', "                                s = up(s + up(wab[ab] * th))\n                        rr = up(s - vs)", "                                s = up(s + up(wab[ab] * th))\n                        rr = s - vs", 0, 'rounding', 'sweep_kernel: no step after the subtraction of V(s)'),
    ('E27', 'ub_engine.py', "                            s = up(s + up(wab[a * Ny + b] * th))", "                            s = up(s + wab[a * Ny + b] * th)", 0, 'rounding', 'sweep_kernel_ref only: no step after weight * term'),
    ('E28', 'ub_engine.py', "                        J, th = spur_decision(minv[ab], MA[fs, ab], row, K, c0, step, gam, stab)", "                        J, th = spur_decision(minv[ab], MA[f, ab], row, K, c0, step, gam, stab)", 0, 'index', 'masked_kernel only: B read from the row of f'),
    ('E29', 'ub_engine.py', "                        row = rowa[ab // Ny]", "                        row = rowa[ab % Ng]", 0, 'index', 'masked_kernel only: row of the wrong gap class'),
    ('E30', 'ub_engine.py', "            if spos > 0:\n                for a in range(Ng):\n                    rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)\n            for f in range(F):\n                minv = MA[f]\n                f2 = spur_to[f]",
     "            if spos > 0 and hi == 0:\n                for a in range(Ng):\n                    rowa[a] = spur_row(spos, emax, ke, Ng, Ny, gd, yd, a, soff, nb)\n            for f in range(F):\n                minv = MA[f]\n                f2 = spur_to[f]", 0, 'index',
     'sweep_kernel: rows computed for the first high digit only'),
    ('E31', 'ub_engine.py', "    if not (np.all(np.isfinite(pb.sp[7])) and np.all(pb.sp[7] >= 0.0)):\n        raise ValueError('spur tables must be finite and >= 0')\n", "", 0, 'guard', 'guard of the spur tables removed'),
    ('E32', 'ub_engine.py', "            if int(A.get('spos', 0)) != int(spur['spos']) or spur['spos'] < 1:", "            if spur['spos'] < 1:", 0, 'guard', 'guard: automaton and tables with different designated points'),
    ('E33', 'ub_engine.py', "@njit(parallel=True, cache=True)\ndef sweep_kernel(", "@njit(parallel=True, fastmath=True, cache=True)\ndef sweep_kernel(", 0, 'flag', 'fastmath on sweep_kernel'),
    ('E34', 'ub_engine.py', "                                J, th = spur_decision(np.float64(minv[ab]), np.float64(m2[ab]), row, K, c0, step,\n                                                      gam, stab)\n                                s = up(s + up(wab[ab] * th))",
     "                                J, th = spur_decision(np.float64(m2[ab]), np.float64(minv[ab]), row, K, c0, step,\n                                                      gam, stab)\n                                s = up(s + up(wab[ab] * th))", 0, 'index', 'sweep_kernel: A and B exchanged'),
    ('E35', 'ub_engine.py', "                if f2 < 0:\n                    if verified:\n                        s = 0.0\n                        for ab in range(P):\n                            s = up(s + up(wab[ab] * up(np.float64(minv[ab]))))",
     "                if f2 < 0:\n                    if verified:\n                        s = 0.0\n                        for ab in range(P):\n                            s = up(s + up(wab[ab] * np.float64(minv[ab])))", 0, 'rounding',
     'sweep_kernel, states without spur: minimum not stepped upward'),
    ('E36', 'ub_engine.py', "            for f in range(F):\n                minv = MA[f]\n                f2 = spur_to[f]\n                vs = np.float64(V[c, f])", "            for f in range(F):\n                minv = MA[f]\n                f2 = spur_to[f]\n                vs = np.float64(V[c, f2 if f2 >= 0 else f])", 0, 'index',
     'sweep_kernel: V(s) read at the state after the spur'),
    ('E37', 'ub_engine.py', "    if th < au:\n        return J, th\n    return 0, au\n", "    if th < au:\n        return J, th\n    return 0, A\n", 0, 'rounding', 'spur_decision: unstepped A returned when the spur term is not smaller'),
    # ------------------------------------------------------------------ ub_automaton.py
    ('A01', 'ub_automaton.py', "    if spos < 1 or spos > len(state) or state[spos - 1] != I_:", "    if spos < 1 or spos > len(state) or state[spos - 1] in (C_, M_):", 0, 'formula', 'spur of an end of a secondary path allowed'),
    ('A02', 'ub_automaton.py', "    lab[spos - 1] = C_\n    return canon(lab)", "    lab[spos - 1] = I_\n    return canon(lab)", 0, 'formula', 'label after the spur stays isolated'),
    ('A03', 'ub_automaton.py', "    if spos < 1 or spos > len(state) or state[spos - 1] != I_:\n        return None\n    lab = list(state)\n    lab[spos - 1] = C_",
     "    if spos < 1 or spos > len(state) or state[len(state) - spos] != I_:\n        return None\n    lab = list(state)\n    lab[len(state) - spos] = C_", 0, 'index', 'window position counted from the oldest point'),
    ('A04', 'ub_automaton.py', "        if t is not None and t in live:\n            spur_to[f] = idx[t]", "        if t is not None:\n            spur_to[f] = idx.get(t, 0)", 0, 'guard', 'spur_to without the test that the result is live'),
    ('A05', 'ub_automaton.py', "        for t in successors(s):\n            if t in live and t not in reach2:", "        for (_, t) in raw[s]:\n            if t in live and t not in reach2:", 0, 'formula', 'final reachability without spurs'),
    ('A06', 'ub_automaton.py', "    if spos < 1 or spos > len(state) or state[spos - 1] != I_:\n        return None\n    lab = list(state)\n    lab[spos - 1] = C_",
     "    if spos < 1 or spos > len(state) or state[spos - 1] != I_:\n        return None\n    lab = list(state)\n    lab[spos - 1] = C_\n    if spos >= 2 and lab[spos - 2] == I_:\n        lab[spos - 2] = C_", 0, 'formula',
     'the spur also closes an isolated neighbour'),
    # ------------------------------------------------------------------ run_ub.py
    ('R01', 'run_ub.py', "        emax = args.emax if args.emax >= 0 else spos - 1", "        emax = args.emax if args.emax >= 0 else spos", 0, 'index', 'default emax = spos'),
    ('R02', 'run_ub.py', "        sp = ub_classes.make_spur(cls, args.w, spos, emax, args.ke, args.c0, args.step, args.K,", "        sp = ub_classes.make_spur(cls, args.w, spos, emax, 1, args.c0, args.step, args.K,", 0, 'index', 'option --ke ignored'),
    ('R03', 'run_ub.py', "        sp = ub_classes.make_spur(cls, args.w, spos, emax, args.ke, args.c0, args.step, args.K,", "        sp = ub_classes.make_spur(cls, args.w, spos, emax, args.ke, args.step, args.c0, args.K,", 0, 'index', '--c0 and --step exchanged'),
    ('R04', 'run_ub.py', "        ('g_verified', repr(g_up)),", "        ('g_verified', repr(rmax)),", 0, 'formula', 'float maximum printed as g_verified'),
    ('R05', 'run_ub.py', "        spos = args.spos if args.spos >= 1 else args.w - 1", "        spos = args.spos if args.spos >= 1 else args.w", 0, 'index', 'default spos = w'),
    ('R06', 'run_ub.py', "        A = ub_automaton.build(args.rule, args.w, spos=spos)", "        A = ub_automaton.build(args.rule, args.w, spos=args.w - 1)", 0, 'index', 'automaton built for the default designated point'),
]


def make(mid, fname, old, new, occ):
    src = open(os.path.join(SRC, fname)).read()
    n = src.count(old)
    if n == 0:
        raise SystemExit('%s: text not found' % mid)
    pos = -1
    for _ in range(occ + 1):
        pos = src.find(old, pos + 1)
    if pos < 0:
        raise SystemExit('%s: occurrence %d not found (%d matches)' % (mid, occ, n))
    out = src[:pos] + new + src[pos + len(old):]
    d = os.path.join(MUT, mid)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, fname), 'w') as fh:
        fh.write(out)
    return d, n


def run(script, d, args=(), timeout=420):
    env = dict(os.environ)
    env['NUMBA_CACHE_DIR'] = os.path.join(ROOT, 'nbcache', 'mut')
    env['NUMBA_NUM_THREADS'] = '2'
    cmd = ['nice', '-n', '15', sys.executable, os.path.join(HERE, script), d] + list(args)
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=timeout)
        code = r.returncode
        out = r.stdout + '\n' + r.stderr
    except subprocess.TimeoutExpired as ex:
        code = 124
        out = (ex.stdout or b'').decode() if isinstance(ex.stdout, bytes) else (ex.stdout or '')
        out += '\nTIMEOUT'
    return code, out, time.time() - t0


def first_fail(out):
    for line in out.splitlines():
        if 'FAIL' in line or 'EXCEPTION' in line or 'DIFFERENT' in line or 'Error' in line or 'TIMEOUT' in line:
            return line.strip()[:230]
    return ''


def main():
    lo = int(sys.argv[1])
    hi = int(sys.argv[2])
    for (mid, fname, old, new, occ, kind, note) in M[lo:hi]:
        d, n = make(mid, fname, old, new, occ)
        tests = {'ub_classes.py': [('T', 'check_spur_tables.py', ('quick',)), ('E', 'check_spur_engine.py', ('quick',))],
                 'ub_automaton.py': [('A', 'check_spur_automaton.py', ('quick',)), ('E', 'check_spur_engine.py', ('quick',))],
                 'ub_engine.py': [('E', 'check_spur_engine.py', ('quick',))],
                 'run_ub.py': [('R', 'check_run_ub.py', ())]}[fname]
        res = []
        with open(os.path.join(LOGS, 'mut_%s.log' % mid), 'w') as fh:
            fh.write('%s %s [%s] %s (matches of the text: %d)\n' % (mid, fname, kind, note, n))
            for (tag, script, args) in tests:
                code, out, sec = run(script, d, args)
                fh.write('---- %s exit %d (%.0fs)\n%s\n' % (tag, code, sec, out[-6000:]))
                res.append('%s:%s' % (tag, 'detected' if code != 0 else 'passed'))
                if code != 0:
                    res.append('[' + first_fail(out) + ']')
        line = '%s\t%s\t%s\t%s\t%s' % (mid, fname, kind, note, ' '.join(res))
        print(line, flush=True)
        with open(os.path.join(LOGS, 'mutation.tsv'), 'a') as fh:
            fh.write(line + '\n')


if __name__ == '__main__':
    main()
