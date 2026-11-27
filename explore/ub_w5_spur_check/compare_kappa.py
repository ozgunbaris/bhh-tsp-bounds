"""compare_kappa.py Ng Ny : own kappa-bar (double, ordinary rounding) against the engine's upward-rounded
cost tables, for every span 1..5.  Layout of the engine table of span k: index
((rest * Ny + yf) * Ng + gn) * Ny + yn, gn = class of the gap next to the newer end, rest = the other k-1 gap
classes (little endian, nearest to the newer end first), yn / yf = height classes of the newer / farther end."""
import sys, math, itertools, numpy as np
sys.path.insert(0, '.')
import my_chain as mc
sys.path.insert(1, '../../upper/spur')
import ub_classes, ub_automaton, ub_engine
Ng, Ny = int(sys.argv[1]), int(sys.argv[2])
h = math.sqrt(5.0)
cls = ub_classes.make_classes(h, Ng, Ny, 'eq', 'eq', sub=3, tail=12)
A = ub_automaton.build('late', 5, spos=2)
ctab, base = ub_engine.build_cost_tables(A, cls)
C = mc.classes(h, Ng, Ny, 3, 12)
kap = mc.kappa_tables(C, 5)
for k in range(1, 6):
    if base[k] < 0:
        continue
    lo, hi = np.inf, -np.inf
    for gaps in itertools.product(range(Ng), repeat=k):
        gn = gaps[0]
        rest = 0
        mult = 1
        for g in gaps[1:]:
            rest += g * mult
            mult *= Ng
        for yn in range(Ny):
            for yf in range(Ny):
                e = ctab[base[k] + ((rest * Ny + yf) * Ng + gn) * Ny + yn]
                o = kap[k][gaps + (yn, yf)]
                rel = (e - o) / o
                lo, hi = min(lo, rel), max(hi, rel)
    print('span %d: (engine - own) / own in [%.2e, %.2e]' % (k, lo, hi))
