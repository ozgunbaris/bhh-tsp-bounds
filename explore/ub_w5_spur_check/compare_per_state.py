"""compare_per_state.py Ng Ny ke table.npy : own r(s) against the engine's float and verified r(s), state by
state, and own spur tables against the engine's upper ends.  The engine is called only for this comparison."""
import sys, math, numpy as np
sys.path.insert(0, '.')
import my_chain as mc
sys.path.insert(1, '../../upper/spur')
import ub_classes, ub_automaton, ub_engine
Ng, Ny, ke = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
h = math.sqrt(5.0)
cls = ub_classes.make_classes(h, Ng, Ny, 'eq', 'eq', sub=3, tail=12)
sp = ub_classes.make_spur(cls, 5, 2, 1, ke, '0.1', '0.01', 256)
A = ub_automaton.build('late', 5, spos=2)
pb = ub_engine.Problem(A, cls, sp)
Ve = np.load(sys.argv[4])
Rf = pb.residual_ref(Ve, False)
Ru = pb.residual_ref(Ve, True)
print('engine float r: max %.15f min %.15f ; verified max %.16f' % (Rf.max(), Rf.min(), Ru.max()))
C = mc.classes(h, Ng, Ny, 3, 12)
ch = mc.Chain(C, 5, 2, 1, ke, 0.1, 0.01, 256)
assert [tuple(s) for s in ch.states] == [tuple(s) for s in A['states']]
rm = ch.r(mc.engine_to_mine(Ve, 5, Ng, Ny, ch.F))
re = mc.engine_to_mine(Rf, 5, Ng, Ny, ch.F)
ru = mc.engine_to_mine(Ru, 5, Ng, Ny, ch.F)
print('own r: max %.15f min %.15f' % (rm.max(), rm.min()))
print('own minus engine float r over all %d states: max %.3e min %.3e' % (rm.size, (rm - re).max(), (rm - re).min()))
print('engine verified r minus own r: min %.3e max %.3e' % ((ru - rm).min(), (ru - rm).max()))
tab, tlo = sp['tab'], sp['tab_lo']
viol = 0; worst = 0.0
for key, RJ in ch.R.items():
    e = key[0]; gaps = key[1:-1]; b = key[-1]
    code = 0
    for g in gaps:
        code = code * Ng + g
    bidx = b if b < ke else ke + (Ny - 1 - b)
    row = (sp['soff'][e] + code) * sp['nb'] + bidx
    for k, own in ((0, 1 - RJ), (1, RJ), (2, ch.S[key])):
        viol += int(np.sum(tab[row, :, k] < own - 1e-14))
        worst = max(worst, float(np.max(np.abs(tab[row, :, k] - own))))
print('spur tables: %d rows; largest |engine upper end - own| %.2e; own value above engine upper end by > 1e-14: %d entries'
      % (len(ch.R), worst, viol))
