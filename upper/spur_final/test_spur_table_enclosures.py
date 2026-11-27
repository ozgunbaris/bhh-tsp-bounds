"""
test_spur_table_enclosures.py  (test (i): the spur tables against enclosures at the resolution of one double)

This test applies fix (3) of the review explore/spur_rev_code/REPORT.md (finding 3).  It compares the spur tables
of ub_classes.make_spur with enclosures from code that shares no line with ub_classes.py and uses no mpmath.  This
code consists of the modules qiv.py, qx.py, my_classes.py and my_spur.py in the folder review_lib.  These modules
are byte-identical copies of the modules that the reviewer of 24 November 2026 wrote in explore/spur_rev_code/rev.
The enclosures use exact integer interval arithmetic with 320 binary digits.  They are therefore about 2^100 times
narrower than the spacing of doubles.

T1  The test evaluates ub_classes.iv_asin at 4,000 arguments and ub_classes.iv_rect_disc_area at 3,000 arguments.
    The arguments include 0 and 1, discs through a corner of the rectangle and discs that contain the rectangle.
    The review computes the angle with an arctangent series and the area by integration over the other coordinate.
    Both enclosures contain the same real number, so they must overlap.
T2  For every grid below, every checked entry tab[row, J, k] must be at or above the upper end of the review's
    enclosure.  Here k = 0, 1, 2 stands for 1 - R_J, R_J and S_J.  Every entry tab_lo[row, J, k] must be at or
    below the lower end of the enclosure.  The test counts the doubles between the smallest valid double and the
    entry, and six or more steps count as a failure.  An exact value 0 needs an entry in [0, 1e-50].
    my_spur.row_index recomputes the documented row index from (e; gap classes; height class).  The rows must cover
    the table exactly once.  The test also checks the thresholds, the entries for J = 0 and the stored class
    parameters.  The grids include those of the cluster runs bhh-ub-s4a (4 x 6) and bhh-ub-s5a (6 x 8, all 168
    rows).  They also include 60 sampled rows of the run bhh-ub-s4b (12 x 16) and the grids of the Mac runs 3 x 8
    (w = 4), 3 x 4 and 2 x 8 (w = 5).

usage: python3 test_spur_table_enclosures.py [quick|full] [seed]
The exit code is 0 when all checks pass and 1 otherwise.
"""
import itertools
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'review_lib'))
sys.path.insert(0, HERE)
import ub_classes as uc          # noqa: E402
from mpmath import iv            # noqa: E402
from qiv import Q, P             # noqa: E402
import qx                        # noqa: E402
import my_spur                   # noqa: E402

mode = sys.argv[1] if len(sys.argv) > 1 else 'full'
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 777
print('file under test:', uc.__file__)
print('independent code:', my_spur.__file__)
rnd = random.Random(seed)
allok = True
t00 = time.time()
stats = {'entries': 0, 'nonzero': 0, 'grids': 0}


def raw_frac(raw):
    sign, man, exp, bc = raw
    v = Fraction(int(man)) * (Fraction(2) ** int(exp))
    return -v if sign else v


def ends(x):
    return raw_frac(x._mpi_[0]), raw_frac(x._mpi_[1])


def overlap(x, q):
    a, b = ends(x)
    return a <= q.hi_frac() and b >= q.lo_frac(), a, b


# ------------------------------------------------------------------------------------------------ T1
iv.prec = uc.PREC
nasin = 400 if mode == 'quick' else 4000
bad = 0
maxw = Fraction(0)
for it in range(nasin):
    if it % 10 == 0:
        z = Fraction(rnd.choice([0, 1, 1, 0]))
    elif it % 10 == 1:
        z = 1 - Fraction(1, 2 ** rnd.randint(5, 180))
    elif it % 10 == 2:
        z = Fraction(1, 2 ** rnd.randint(5, 180))
    else:
        z = Fraction(rnd.randint(0, 10 ** 12), 10 ** 12)
    try:
        r = uc.iv_asin(uc.iv_frac(z))
    except Exception:
        bad += 1
        continue
    zq = Q.frac(z)
    if z == 0:
        mine = Q(0, 0)
    elif z == 1:
        mine = qx.atan2_q1(zq, Q(0, 0))
    else:
        mine = qx.atan2_q1(zq, (Q.frac(1) - zq * zq).sqrt())      # arcsin z = angle of (sqrt(1 - z^2), z)
    ok, a, b = overlap(r, mine)
    if not ok:
        bad += 1
    maxw = max(maxw, b - a)
print('T1 iv_asin: %d arguments, enclosures that do not contain the arcsine: %d, largest width %.1e'
      % (nasin, bad, float(maxw)), flush=True)
allok = allok and bad == 0

narea = 300 if mode == 'quick' else 3000
bad = 0
kinds = {'zero': 0, 'full': 0, 'partial': 0}
maxw = Fraction(0)
for it in range(narea):
    den = 10 ** 6
    x1 = Fraction(rnd.randint(0, 2 * den), den) if it % 7 else Fraction(0)
    x2 = x1 + Fraction(rnd.randint(1, 2 * den), den)
    y1 = Fraction(rnd.randint(1, 15 * den // 10), den)
    y2 = y1 + Fraction(rnd.randint(den // 2, 3 * den), den)
    k = it % 12
    if k == 0:
        r2 = x1 * x1 + y1 * y1                       # the disc touches the nearest corner
    elif k == 1:
        r2 = x2 * x2 + y2 * y2                       # the disc passes through the farthest corner
    elif k == 2:
        r2 = x1 * x1 + y2 * y2
    elif k == 3:
        r2 = x2 * x2 + y1 * y1
    elif k == 4:
        r2 = y1 * y1 + Fraction(rnd.randint(0, 3), 10 ** rnd.randint(3, 40))
    elif k == 5:
        r2 = x1 * x1 + y1 * y1 + Fraction(1, 10 ** rnd.randint(3, 50))
    else:
        lo = x1 * x1 + y1 * y1
        hi = x2 * x2 + y2 * y2
        r2 = lo + (hi - lo) * Fraction(rnd.randint(-den // 5, 6 * den // 5), den)
    try:
        r = uc.iv_rect_disc_area(uc.iv_frac(x1), uc.iv_frac(x2), uc.iv_frac(y1), uc.iv_frac(y2), uc.iv_frac(r2))
    except Exception as ex:
        bad += 1
        print('   iv_rect_disc_area raised %s: %s' % (type(ex).__name__, ex))
        continue
    mine = my_spur.area_rect_disc(Q.frac(x1), Q.frac(x2), Q.frac(y1), Q.frac(y2), Q.frac(r2))
    ok, a, b = overlap(r, mine)
    full = (x2 - x1) * (y2 - y1)
    if mine.hi_frac() <= 0:
        kinds['zero'] += 1
    elif mine.hi_frac() >= full:
        kinds['full'] += 1
    else:
        kinds['partial'] += 1
    if not ok:
        bad += 1
    maxw = max(maxw, b - a)
print('T1 iv_rect_disc_area: %d arguments (%d empty, %d full, %d partial cuts), enclosures that do not contain '
      'the area: %d, largest width %.1e' % (narea, kinds['zero'], kinds['full'], kinds['partial'], bad, float(maxw)),
      flush=True)
allok = allok and bad == 0


# ------------------------------------------------------------------------------------------------ T2
def steps_above(x, bound):
    """number of doubles d with bound <= d < x (0 if x is the smallest double >= bound); -1 if x < bound"""
    if Fraction(x) < bound:
        return -1
    n = 0
    y = x
    while n < 6:
        y2 = math.nextafter(y, -math.inf)
        if Fraction(y2) < bound:
            return n
        y = y2
        n += 1
    return n


def check_table(name, h2, Ng, Ny, w, d, E, ke, c0, step, K, maxrows):
    global allok
    t0 = time.time()
    h = math.sqrt(h2)
    cls = uc.make_classes(h, Ng, Ny, 'eq', 'eq', sub=1, tail=0)
    sp = uc.make_spur(cls, w, d, E, ke, c0, step, K)
    t_tab = time.time() - t0
    law = my_spur.Law(h, Ng, Ny, ke, c0, step, K)
    tab, tlo = sp['tab'], sp['tab_lo']
    msgs = []
    keys = []
    for e in range(E + 1):
        for cs in itertools.product(range(Ng), repeat=e + 1):
            for b in list(range(ke)) + list(range(Ny - ke, Ny)):
                keys.append((e, cs, b))
    rows = [my_spur.row_index(Ng, ke, Ny, e, cs, b) for (e, cs, b) in keys]
    if sorted(rows) != list(range(sp['nrow'])) or tab.shape != (sp['nrow'], K + 1, 3):
        msgs.append('row layout')
    th = [Fraction(c0) + j * Fraction(step) for j in range(K + 1)]
    if not (all(float(sp['gam'][j]) == float(th[j]) for j in range(K + 1)) and sp['c0_f'] == float(Fraction(c0))
            and sp['step_f'] == float(Fraction(step))):
        msgs.append('thresholds')
    if not (np.all(tab[:, 0, 0] == 1.0) and np.all(tab[:, 0, 1:] == 0.0)):
        msgs.append('entries for J = 0')
    if not (sp.get('h') == h and sp.get('Ng') == Ng and sp.get('Ny') == Ny and sp.get('ggrid') == 'eq'
            and sp.get('ygrid') == 'eq'):
        msgs.append('stored class parameters')
    sel = list(range(len(keys)))
    if len(sel) > maxrows:
        rr = random.Random(seed + Ng * 100 + Ny)
        sel = rr.sample(sel, maxrows)
    below = 0
    above_lo = 0
    nent = 0
    nnz = 0
    hist = {}
    maxR = 0.0
    for t in sel:
        e, cs, b = keys[t]
        row = rows[t]
        if not (0 <= row < tab.shape[0]):
            continue
        Qc, R, S = law.row(cs, b)
        for J in range(1, K + 1):
            for k, enc in ((0, Qc[J]), (1, R[J]), (2, S[J])):
                nent += 1
                v = float(tab[row, J, k])
                if enc.hi == 0:
                    # the exact value is 0; the program may return a positive bound of the order 2^-190
                    if not (0.0 <= v <= 1e-50):
                        below += 1
                    hist['zero'] = hist.get('zero', 0) + 1
                    continue
                nnz += 1
                st = steps_above(v, enc.hi_frac())
                if st < 0:
                    below += 1
                else:
                    hist[st] = hist.get(st, 0) + 1
                if Fraction(float(tlo[row, J, k])) > enc.lo_frac():
                    above_lo += 1
        maxR = max(maxR, float(tab[row, K, 1]))
    if below:
        msgs.append('%d entries of tab below the exact value' % below)
    if above_lo:
        msgs.append('%d entries of tab_lo above the exact value' % above_lo)
    if any(k != 'zero' and k >= 6 for k in hist):
        msgs.append('entries six or more doubles above the smallest valid double')
    ok = not msgs
    allok = allok and ok
    stats['entries'] += nent
    stats['nonzero'] += nnz
    stats['grids'] += 1
    print('T2 %-22s h2=%.2f %dx%d w=%d d=%d E=%d ke=%d c0=%s step=%s K=%d: rows %d (checked %d), entries %d, '
          'doubles above the smallest valid double: %s, largest R_K %.4f  %s  (tables %.0fs, total %.0fs)'
          % (name, h2, Ng, Ny, w, d, E, ke, c0, step, K, sp['nrow'], len(sel), nent,
             ' '.join('%s:%d' % (k, hist[k]) for k in sorted(hist, key=str)), maxR,
             'OK' if ok else 'FAIL: ' + '; '.join(msgs), t_tab, time.time() - t0), flush=True)


if mode == 'quick':
    check_table('review quick 1', 4.25, 3, 4, 3, 2, 1, 2, '0.2', '0.08', 24, 1000)
    check_table('review quick 2', 5.0, 2, 5, 3, 3, 2, 2, '0.1', '0.1', 20, 1000)
    check_table('review quick 3', 4.5, 3, 4, 2, 1, 0, 1, '0', '0.11', 18, 1000)
    check_table('large thresholds', 3.0, 3, 4, 3, 2, 1, 2, '0.5', '0.25', 24, 1000)
    check_table('Mac w=5 2x8', 5.0, 2, 8, 5, 2, 1, 2, '0.1', '0.01', 256, 1000)
else:
    # grids of the review (explore/spur_rev_code/logs/check_spur_tables_full.log)
    check_table('large thresholds', 3.0, 3, 4, 3, 2, 1, 2, '0.5', '0.25', 24, 1000)
    check_table('review', 4.25, 4, 6, 3, 3, 2, 3, '0.3', '0.2', 40, 60)
    check_table('Table 1 row', 4.25, 4, 6, 3, 2, 1, 2, '0.2', '0.01', 256, 24)
    check_table('Table 1 row', 4.8, 4, 6, 4, 3, 2, 2, '0.2', '0.01', 256, 16)
    check_table('Table 1 row', 4.25, 10, 16, 3, 2, 1, 5, '0.1', '0.01', 256, 16)
    check_table('Table 1 row', 4.25, 8, 12, 3, 2, 1, 3, '0.15', '0.01', 256, 12)
    check_table('review', 4.25, 3, 4, 3, 2, 1, 2, '0.2', '0.05', 40, 1000)
    check_table('review', 5.0, 3, 5, 3, 3, 2, 2, '0.2', '0.06', 32, 1000)
    check_table('review', 4.5, 2, 4, 4, 4, 3, 2, '0.3', '0.05', 36, 1000)
    check_table('review', 3.5, 4, 4, 2, 1, 0, 1, '0', '0.07', 30, 1000)
    check_table('review', 5.0, 3, 6, 2, 1, 0, 3, '0.1', '0.07', 30, 1000)
    check_table('review', 3.0, 5, 3, 3, 2, 1, 1, '0.05', '0.125', 24, 1000)
    # grids of the runs with spurs that the paper reports; all rows unless stated
    check_table('Mac w=4 3x8', 5.0, 3, 8, 4, 2, 1, 2, '0.2', '0.01', 256, 1000)
    check_table('bhh-ub-s4a 4x6', 5.0, 4, 6, 4, 2, 1, 2, '0.1', '0.01', 256, 1000)
    check_table('Mac w=5 3x4', 5.0, 3, 4, 5, 2, 1, 2, '0.1', '0.01', 256, 1000)
    check_table('Mac w=5 2x8', 5.0, 2, 8, 5, 2, 1, 2, '0.1', '0.01', 256, 1000)
    check_table('bhh-ub-s5a 6x8', 5.0, 6, 8, 5, 2, 1, 2, '0.1', '0.01', 256, 1000)
    check_table('bhh-ub-s4b 12x16', 5.0, 12, 16, 4, 2, 1, 5, '0.1', '0.01', 256, 60)
print('TOTAL: %d grids, %d entries checked, %d of them with a positive exact value' %
      (stats['grids'], stats['entries'], stats['nonzero']))
print('RESULT:', 'all checks passed' if allok else 'FAILURE', '(%.0fs)' % (time.time() - t00))
sys.exit(0 if allok else 1)
