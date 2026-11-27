"""
test_spur_kernel.py  (test (f) with spurs)

1. Cases with spur tables: the parallel kernel sweep_kernel against the plain reference sweep_kernel_ref
   (state by state, one thread):
     * float mode: min and max of r agree to 1e-12;
     * verified mode: the maximum and the minimum of the upward-rounded r are the same doubles;
     * the masked kernel with all states gives the same verified maximum;
   for random tables V >= 0 (float64 and float32) and for converged tables.
2. Cases without spur tables: this copy of the engine against the unchanged engine in the folder base_copy
   (the files of upper/engine): the value iteration returns the same table bit for bit and the verified pass
   returns the same double.
3. Guards: the verified pass refuses a spur table with a negative or undefined entry, and a table with
   t0 = t1 = 1 and t2 = 0 for all J (which is valid: it says that no spur is ever cheaper) reproduces the
   verified value of the case without spurs up to rounding.
"""
import importlib.util
import math
import os
import sys
import time

import numpy as np

import ub_automaton as ua
import ub_classes as uc
import ub_engine as ue

HERE = os.path.dirname(os.path.abspath(__file__))


def load_base(name):
    spec = importlib.util.spec_from_file_location('base_' + name, os.path.join(HERE, 'base_copy', name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    sys.modules['base_' + name] = mod
    spec.loader.exec_module(mod)
    return mod


def one(rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, c0, step, K, rng):
    cls = uc.make_classes(math.sqrt(h2), Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
    A = ua.build(rule, w, spos=spos)
    sp = uc.make_spur(cls, w, spos, emax, ke, c0, step, K)
    pb = ue.Problem(A, cls, sp)
    ok = True
    worst = 0.0
    tables = [('random f8', rng.uniform(0.0, 3.0, size=(pb.NC, pb.F))),
              ('random f4', rng.uniform(0.0, 3.0, size=(pb.NC, pb.F)).astype(np.float32))]
    Vc, info = ue.value_iteration(pb, dtype=np.float64, tol=1e-11, maxsweeps=300)
    tables.append(('converged f8', Vc))
    tables.append(('converged f4', Vc.astype(np.float32)))
    V32, info32 = ue.value_iteration(pb, dtype=np.float32, tol=1e-11, maxsweeps=300)
    tables.append(('iterated in f4', V32))
    for name, V in tables:
        Rf = pb.residual_ref(V, False)
        Rv = pb.residual_ref(V, True)
        rmin, rmax, _ = pb.sweep(V, V, False, 0.0, False)
        g_up, gmin_up = ue.verified_pass(pb, V)
        d1 = max(abs(rmin - Rf.min()), abs(rmax - Rf.max()))
        same = (g_up == Rv.max()) and (gmin_up == Rv.min())
        # masked kernel with all states
        NL = pb.NL
        r1 = np.empty(NL)
        r2 = np.empty(NL)
        cnt = np.empty(NL, dtype=np.int64)
        mask = np.ones((pb.NC, pb.F), dtype=np.uint8)
        none = np.zeros((1, 1), dtype=np.uint8)
        V64 = V.astype(np.float64)
        ue.masked_kernel(pb.w, pb.Ng, pb.Ny, pb.F, V64, pb.ctab, pb.tab_base, *pb.auto_ref, mask, none, False,
                         True, r1, r2, cnt)
        same_m = (float(r2.max()) == g_up) and int(cnt.sum()) == pb.nstates
        worst = max(worst, d1)
        if not (d1 < 1e-12 and same and same_m and g_up >= rmax):
            ok = False
            print('   MISMATCH', name, d1, g_up, Rv.max(), gmin_up, Rv.min(), float(r2.max()))
    return ok, worst, pb.nstates, info['sweeps']


def part2(rng):
    bc = load_base('ub_classes')
    ba = load_base('ub_automaton')
    be = load_base('ub_engine')
    allok = True
    for (rule, w, Ng, Ny, h2, sub, tail, dt) in (('late', 2, 6, 6, 3.5, 2, 16, np.float64),
                                                 ('late', 3, 4, 6, 4.25, 3, 24, np.float64),
                                                 ('early', 3, 4, 4, 3.0, 1, 0, np.float64),
                                                 ('free', 3, 3, 3, 4.0, 2, 4, np.float64),
                                                 ('late', 4, 3, 4, 4.5, 2, 8, np.float64),
                                                 ('late', 4, 3, 3, 4.5, 2, 8, np.float32),
                                                 ('late', 1, 6, 5, 3.0, 2, 8, np.float64)):
        h = math.sqrt(h2)
        c1 = uc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
        c0 = bc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=sub, tail=tail)
        A1 = ua.build(rule, w)
        A0 = ba.build(rule, w)
        p1 = ue.Problem(A1, c1)
        p0 = be.Problem(A0, c0)
        V1, i1 = ue.value_iteration(p1, dtype=dt, tol=1e-10, maxsweeps=300)
        V0, i0 = be.value_iteration(p0, dtype=dt, tol=1e-10, maxsweeps=300)
        g1, m1 = ue.verified_pass(p1, V1)
        g0, m0 = be.verified_pass(p0, V0)
        Vr = rng.uniform(0.0, 2.0, size=V1.shape)
        gr1, _ = ue.verified_pass(p1, Vr)
        gr0, _ = be.verified_pass(p0, Vr)
        ok = (A1['states'] == A0['states'] and np.array_equal(p1.ctab, p0.ctab) and np.array_equal(V1, V0)
              and g1 == g0 and m1 == m0 and gr1 == gr0 and i1['sweeps'] == i0['sweeps'])
        allok = allok and ok
        print('2. %-5s w=%d %dx%d h2=%.2f sub=%d tail=%d %s: states=%d sweeps=%d  g=%.17g  same table V, same '
              'cost tables and same verified doubles as the unchanged engine: %s'
              % (rule, w, Ng, Ny, h2, sub, tail, np.dtype(dt).name, p1.nstates, i1['sweeps'], g1, ok), flush=True)
    return allok


def part3(rng):
    ok = True
    cls = uc.make_classes(math.sqrt(4.25), 3, 4, 'eq', 'eq', sub=2, tail=8)
    A = ua.build('late', 3, spos=2)
    sp = uc.make_spur(cls, 3, 2, 1, 2, '0.2', '0.1', 20)
    pb = ue.Problem(A, cls, sp)
    V, _ = ue.value_iteration(pb, tol=1e-11)
    g, _ = ue.verified_pass(pb, V)
    for bad in (-1e-3, float('nan'), float('inf')):
        sp2 = dict(sp)
        sp2['tab'] = sp['tab'].copy()
        sp2['tab'][5, 3, 1] = bad
        pb2 = ue.Problem(A, cls, sp2)
        try:
            ue.verified_pass(pb2, V)
            ok = False
            print('3. a spur table with the entry %r was accepted' % bad)
        except ValueError:
            pass
    # neutral table: no spur ever pays
    sp3 = dict(sp)
    sp3['tab'] = np.zeros_like(sp['tab'])
    sp3['tab'][:, :, 0] = 1.0
    sp3['tab'][:, :, 1] = 1.0
    pb3 = ue.Problem(A, cls, sp3)
    A0 = ua.build('late', 3)
    pb0 = ue.Problem(A0, cls)
    V0, _ = ue.value_iteration(pb0, tol=1e-12)
    g0, _ = ue.verified_pass(pb0, V0)
    assert A['states'] == A0['states']
    g3, _ = ue.verified_pass(pb3, V0)
    ok = ok and (g3 == g0)
    print('3. guards: tables with a negative, undefined or infinite entry are refused; neutral table gives '
          'g = %.17g, case without spurs g = %.17g, equal: %s; with the real tables g = %.17g  %s'
          % (g3, g0, g3 == g0, g, 'OK' if ok else 'FAIL'))
    return ok


def main():
    rng = np.random.default_rng(2027)
    cases = [('late', 2, 4, 4, 3.0, 1, 0, 1, 0, 1, '0.2', '0.1', 20),
             ('late', 2, 5, 6, 4.0, 2, 6, 1, 0, 3, '0.1', '0.03', 80),
             ('late', 2, 5, 4, 4.0, 2, 6, 2, 1, 2, '0.1', '0.03', 80),
             ('late', 3, 3, 4, 3.5, 1, 0, 2, 1, 2, '0.2', '0.05', 40),
             ('late', 3, 4, 5, 5.0, 2, 4, 2, 0, 2, '0.2', '0.05', 40),
             ('late', 3, 4, 3, 5.0, 2, 4, 3, 2, 1, '0.2', '0.05', 40),
             ('late', 3, 3, 4, 4.25, 2, 4, 1, 0, 1, '0.2', '0.05', 40),
             ('late', 4, 3, 4, 4.5, 2, 8, 3, 2, 1, '0.3', '0.04', 64),
             ('late', 4, 3, 4, 4.5, 1, 0, 2, 1, 2, '0.3', '0.04', 64),
             ('late', 4, 2, 4, 4.5, 2, 8, 4, 3, 2, '0.3', '0.04', 64),
             ('early', 2, 4, 4, 3.0, 1, 0, 1, 0, 2, '0.2', '0.1', 20),
             ('early', 3, 4, 4, 5.0, 2, 4, 2, 1, 1, '0.2', '0.05', 40),
             ('free', 2, 4, 4, 3.5, 2, 4, 2, 1, 2, '0.2', '0.1', 20),
             ('free', 3, 3, 4, 4.0, 1, 0, 2, 1, 2, '0.2', '0.05', 40)]
    allok = True
    t0 = time.time()
    for (rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, c0, step, K) in cases:
        ok, worst, nst, sw = one(rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, c0, step, K, rng)
        allok = allok and ok
        print('1. %-5s w=%d Ng=%d Ny=%d h2=%.2f sub=%d tail=%d spos=%d emax=%d ke=%d K=%d states=%7d sweeps=%3d  '
              'max float difference %.2e  verified maximum identical (reference and masked kernel): %s'
              % (rule, w, Ng, Ny, h2, sub, tail, spos, emax, ke, K, nst, sw, worst, ok), flush=True)
    allok = part2(rng) and allok
    allok = part3(rng) and allok
    print('RESULT:', 'kernel agrees with the reference and with the unchanged engine in all cases'
          if allok else 'FAILURE', ' (%.1fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
