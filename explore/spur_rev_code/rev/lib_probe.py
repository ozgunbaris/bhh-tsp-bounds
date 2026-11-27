"""
lib_probe.py  (review code)

Tests of the library assumptions of draft_spur.tex, (A3'), and of [U] for the exponential:
  1. mpmath iv.sqrt at 200 bits rounds outward (exact test with integers: a^2 <= x <= b^2, and the ends are the
     nearest 200-bit numbers with this property).
  2. mpmath iv.sin at 200 bits on (0, pi/2): position of the two ends relative to an enclosure of sin from my own
     series in exact-integer arithmetic (qx.sin_pt); the same for mpf_sin with directed rounding (no perturbation).
  3. mpmath iv.exp at 200 bits on [-12, 0] against qx.exp_q.
  4. mpmath iv.pi against qx.pi.
usage: python3 lib_probe.py [samples]
"""
import math
import random
import sys
from fractions import Fraction

import mpmath
from mpmath import iv
from mpmath.libmp import mpf_sin, mpf_exp, round_floor, round_ceiling

sys.path.insert(0, '.')
import qx
from qiv import Q, P

N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
PREC = 200
iv.prec = PREC
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 20261124)


def raw_frac(raw):
    sign, man, exp, bc = raw
    v = Fraction(int(man)) * (Fraction(2) ** int(exp))
    return -v if sign else v


def ulp_of(raw, prec=PREC):
    """spacing of prec-bit numbers at the magnitude of raw"""
    sign, man, exp, bc = raw
    return Fraction(2) ** (int(exp) + int(bc) - prec)


def rand_mpf(lo_e, hi_e):
    """random positive 200-bit number m * 2^e with the leading bit set, magnitude 2^lo_e .. 2^hi_e"""
    man = rnd.getrandbits(PREC - 1) | (1 << (PREC - 1))
    if rnd.random() < 0.05:
        man = (man >> 150) << 150                       # few significant bits
    e = rnd.randint(lo_e, hi_e) - PREC
    return mpmath.mpf((0, mpmath.libmp.MPZ(man), e, PREC))


# ------------------------------------------------------------------ 1. square root
bad = 0
loose = 0
old = mpmath.mp.prec
mpmath.mp.prec = PREC
for it in range(N):
    kind = it % 4
    if kind == 0:
        x = rand_mpf(-40, 6)
    elif kind == 1:
        k = rnd.getrandbits(100) | 1
        x = mpmath.mpf(k * k) * mpmath.mpf(2) ** (2 * rnd.randint(-120, -90))   # exact squares
    elif kind == 2:
        x = mpmath.mpf(rnd.randint(1, 10 ** 9)) / mpmath.mpf(2) ** rnd.randint(0, 60)
    else:
        x = rand_mpf(-400, -200)                         # tiny arguments, as in sqrt(max(r2 - t^2, 0))
    X = iv.mpf(x)
    r = iv.sqrt(X)
    xa = raw_frac(X._mpi_[0])
    a = raw_frac(r._mpi_[0])
    b = raw_frac(r._mpi_[1])
    if not (a * a <= xa <= b * b):
        bad += 1
    if a != b:
        ua = ulp_of(r._mpi_[0])
        if not ((a + ua) ** 2 > xa and (b - ua) ** 2 < xa):
            loose += 1
    else:
        if a * a != xa:
            bad += 1
mpmath.mp.prec = old
print('1. iv.sqrt at %d bits, %d arguments: not outward %d, ends not the nearest 200-bit numbers %d'
      % (PREC, N, bad, loose), flush=True)
# interval arguments (both ends used)
bad2 = 0
for it in range(N // 10):
    x = rand_mpf(-30, 4)
    y = x * (1 + mpmath.mpf(2) ** (-rnd.randint(20, 190)))
    X = iv.mpf([x, y])
    r = iv.sqrt(X)
    if not (raw_frac(r._mpi_[0]) ** 2 <= raw_frac(X._mpi_[0]) and raw_frac(r._mpi_[1]) ** 2 >= raw_frac(X._mpi_[1])):
        bad2 += 1
print('   iv.sqrt of %d proper intervals: not outward %d' % (N // 10, bad2), flush=True)

# ------------------------------------------------------------------ 2. sine
two = Fraction(2)
unit = two ** (-P)
stat = {'iv_lo_fail': 0, 'iv_hi_fail': 0, 'raw_lo_fail': 0, 'raw_hi_fail': 0, 'undecided': 0}
worst_iv = Fraction(0)          # largest relative distance of an end of iv.sin from sin
min_margin_iv = None            # smallest relative margin of iv.sin (how far outside the ends are)
worst_raw_def = Fraction(0)     # largest relative deficit of directed mpf_sin (end on the wrong side)
worst_raw = Fraction(0)
for it in range(N):
    kind = it % 5
    if kind == 0:
        x = rand_mpf(-1, 0)                               # [0.5, 1)
    elif kind == 1:
        x = rand_mpf(0, 0)                                # [1, 2): keep below pi/2
        if x > mpmath.mpf('1.5707'):
            x = x / 2
    elif kind == 2:
        x = rand_mpf(-12, -1)
    elif kind == 3:
        x = rand_mpf(-60, -12)
    else:
        x = mpmath.mpf('1.5707963267948966') - rand_mpf(-80, -3)   # near pi/2
        if x <= 0:
            x = rand_mpf(-3, 0)
    X = iv.mpf(x)
    xr = X._mpi_[0]
    xf = raw_frac(xr)
    s = qx.sin_pt(xf)
    slo = Fraction(s.lo) * unit
    shi = Fraction(s.hi) * unit
    r = iv.sin(X)
    a = raw_frac(r._mpi_[0])
    b = raw_frac(r._mpi_[1])
    if a > shi:
        stat['iv_lo_fail'] += 1
    if b < slo:
        stat['iv_hi_fail'] += 1
    if (slo < a <= shi) or (slo <= b < shi):
        stat['undecided'] += 1
    mg = min((slo - a) / shi, (b - shi) / shi)
    min_margin_iv = mg if min_margin_iv is None else min(min_margin_iv, mg)
    worst_iv = max(worst_iv, (shi - a) / slo, (b - slo) / slo)
    ra = raw_frac(mpf_sin(xr, PREC, round_floor))
    rb = raw_frac(mpf_sin(xr, PREC, round_ceiling))
    if ra > shi:
        stat['raw_lo_fail'] += 1
        worst_raw_def = max(worst_raw_def, (ra - slo) / slo)
    if rb < slo:
        stat['raw_hi_fail'] += 1
        worst_raw_def = max(worst_raw_def, (shi - rb) / slo)
    worst_raw = max(worst_raw, abs(shi - ra) / slo, abs(rb - slo) / slo)
print('2. iv.sin at %d bits, %d arguments in (0, pi/2): lower end above sin %d, upper end below sin %d, '
      'undecided %d' % (PREC, N, stat['iv_lo_fail'], stat['iv_hi_fail'], stat['undecided']))
print('   smallest relative margin of an end of iv.sin = 2^%.2f; largest relative distance of an end from sin = '
      '2^%.2f' % (math.log2(float(min_margin_iv)) if min_margin_iv > 0 else float('nan'),
                  math.log2(float(worst_iv))))
print('   mpf_sin with directed rounding (no perturbation): lower end above sin %d, upper end below sin %d, '
      'largest relative deficit 2^%.2f, largest relative distance 2^%.2f'
      % (stat['raw_lo_fail'], stat['raw_hi_fail'],
         math.log2(float(worst_raw_def)) if worst_raw_def > 0 else float('-inf'), math.log2(float(worst_raw))),
      flush=True)

# ------------------------------------------------------------------ 3. exponential
ef = {'lo': 0, 'hi': 0, 'rawlo': 0, 'rawhi': 0}
worst_def = Fraction(0)
worst_e = Fraction(0)
for it in range(N):
    x = -rand_mpf(-30, 3) if it % 2 == 0 else -rand_mpf(-3, 2)
    if x < -12:
        x = x / 4
    X = iv.mpf(x)
    xr = X._mpi_[0]
    xf = raw_frac(xr)
    q = Q((xf.numerator << P) // xf.denominator, -((-(xf.numerator << P)) // xf.denominator))
    e = qx.exp_q(q)
    elo = Fraction(e.lo) * unit
    ehi = Fraction(e.hi) * unit
    r = iv.exp(X)
    a = raw_frac(r._mpi_[0])
    b = raw_frac(r._mpi_[1])
    if a > ehi:
        ef['lo'] += 1
        worst_def = max(worst_def, (a - elo) / elo)
    if b < elo:
        ef['hi'] += 1
        worst_def = max(worst_def, (ehi - b) / elo)
    worst_e = max(worst_e, (ehi - a) / elo, (b - elo) / elo)
print('3. iv.exp at %d bits, %d arguments in [-12, 0): lower end above exp %d, upper end below exp %d, largest '
      'relative deficit 2^%.2f, largest relative distance of an end 2^%.2f'
      % (PREC, N, ef['lo'], ef['hi'], math.log2(float(worst_def)) if worst_def > 0 else float('-inf'),
         math.log2(float(worst_e))), flush=True)

# ------------------------------------------------------------------ 4. pi
p = iv.pi
pq = qx.pi()
a = raw_frac(p._mpi_[0])
b = raw_frac(p._mpi_[1])
print('4. iv.pi at %d bits: lower end <= pi: %s, upper end >= pi: %s, width / spacing = %s'
      % (PREC, a <= Fraction(pq.lo) * unit, b >= Fraction(pq.hi) * unit, (b - a) / ulp_of(p._mpi_[0])))
