"""check_guard_gap.py (review code): does Problem() accept spur tables that were made for other classes?"""
import math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'src'))
import ub_classes as uc, ub_automaton as ua, ub_engine as ue
cls1 = uc.make_classes(math.sqrt(4.25), 3, 4, 'eq', 'eq', sub=1, tail=0)
A = ua.build('late', 3, spos=2)
sp1 = uc.make_spur(cls1, 3, 2, 1, 2, '0.2', '0.1', 12)
pb1 = ue.Problem(A, cls1, sp1)
V, _ = ue.value_iteration(pb1, tol=1e-11)
g1, _ = ue.verified_pass(pb1, V)
print('tables of the same classes: g_verified = %r' % g1)
for name, cls2 in (('another strip height (h^2 = 9)', uc.make_classes(3.0, 3, 4, 'eq', 'eq')),
                   ('another number of height classes (Ny = 8)', uc.make_classes(math.sqrt(4.25), 3, 8, 'eq', 'eq')),
                   ('another gap grid (pow:2)', uc.make_classes(math.sqrt(4.25), 3, 4, 'pow:2', 'eq'))):
    sp2 = uc.make_spur(cls2, 3, 2, 1, 2, '0.2', '0.1', 12)
    try:
        pb2 = ue.Problem(A, cls1, sp2)
        g2, _ = ue.verified_pass(pb2, V)
        print('spur tables made for %s: accepted, g_verified = %r' % (name, g2))
    except ValueError as ex:
        print('spur tables made for %s: refused (%s)' % (name, ex))
