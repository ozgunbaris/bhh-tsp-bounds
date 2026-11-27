"""
Second check of the sums on small grids: the exact sums of Proposition 5.3 (upper) and of the reversed corners
(lower), evaluated term by term with mpmath at 40 digits from the exact real corners, without directed rounding.

Expected: jind upper >= exact upper sum, jind lower <= exact lower sum, both within a small relative amount,
and the production value J_upper (interface only) >= exact upper sum.
usage: python3 test_small_mp.py <kexp_max>
"""
import os, sys
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'cert'))
assert os.environ.get('NUMBA_CACHE_DIR') and os.environ.get('PYTHONDONTWRITEBYTECODE') == '1'
sys.dont_write_bytecode = True
sys.path.insert(0, CERT)
from verified import J_upper
sys.path.pop(0)
import jind

mp.mp.dps = 40


def lens(S, T, R):
    if S == 0 or T == 0:
        return mp.mpf(0)
    if R >= S + T:
        return mp.mpf(0)
    if R <= abs(S - T):
        return mp.pi * min(S, T) ** 2
    x1 = (R * R + S * S - T * T) / (2 * R * S)
    x2 = (R * R + T * T - S * S) / (2 * R * T)
    h = (S + T - R) * (R + S - T) * (R - S + T) * (R + S + T)
    return S * S * mp.acos(x1) + T * T * mp.acos(x2) - mp.sqrt(h) / 2


def G(k, A12, A1, A2, n1, n2):
    tot = mp.mpf(0)
    for m in range(k):
        if n1 - m < 0 or n2 - m < 0:
            continue
        q1 = sum(A1 ** l / mp.factorial(l) for l in range(n1 - m + 1))
        q2 = sum(A2 ** l / mp.factorial(l) for l in range(n2 - m + 1))
        tot += A12 ** m / mp.factorial(m) * q1 * q2
    return mp.exp(-(A12 + A1 + A2)) * tot


def theta(k, a):
    if k == 3:
        return mp.mpf(3) / 4 * mp.erfc(mp.sqrt(mp.pi) * a) + a / 2 * mp.exp(-mp.pi * a * a)
    return mp.erfc(mp.sqrt(mp.pi) * a) / 2


def exact_sums(k, kappa, c, kexp):
    M = 3 << kexp; K = 1 << (kexp + 1)
    kap, cc = mp.mpf(kappa), mp.mpf(c)
    a = lambda r: (r - cc) / kap
    up = mp.mpf(0); lo = mp.mpf(0)
    for i in range(1, M + 1):
        r0 = mp.mpf(6) * (i - 1) / M; r1 = mp.mpf(6) * i / M
        a0, a1 = a(r0), a(r1)
        w1 = 2 * mp.pi * kap * (r1 ** 2 - r0 ** 2)
        w2 = 2 * mp.pi * ((r1 ** 3 - r0 ** 3) / 3 - cc * (r1 ** 2 - r0 ** 2) / 2)
        su = mp.mpf(0); sl = mp.mpf(0)
        for j in range(1, K + 1):
            g0 = mp.mpf(j - 1) / K; g1 = mp.mpf(j) / K
            sm, sp, tm, tp = a0 * g0, a1 * g1, a0 * (1 - g1), a1 * (1 - g0)
            gb = G(k, lens(sm, tm, r1), max(mp.pi * sm ** 2 - lens(sm, tp, r0), 0), max(mp.pi * tm ** 2 - lens(sp, tm, r0), 0),
                   k - 1 - (1 if sm > r1 else 0), k - 1 - (1 if tm > r1 else 0))
            gu = G(k, lens(sp, tp, r0), mp.pi * sp ** 2 - lens(sp, tm, r1), mp.pi * tp ** 2 - lens(sm, tp, r1),
                   k - 1 - (1 if sp > r0 else 0), k - 1 - (1 if tp > r0 else 0))
            su += gb; sl += gu
        up += w1 * theta(k, a0) + w2 * su / K
        lo += w1 * theta(k, a1) + w2 * sl / K
    return up + mp.mpf('1e-20'), lo


kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
bad = 0
for kexp in range(1, kmax + 1):
    for k, kappa, c in [(3, 0.555, -0.12), (3, 0.54, -0.08), (3, 0.5, 0.0), (2, 0.6047, -0.0764)]:
        eu, el = exact_sums(k, kappa, c, kexp)
        r = jind.run(k, kappa, c, kexp, chunks=1, progress=False)
        vp = J_upper(kappa, c, k, kexp)
        ok = mp.mpf(r['upper']) >= eu and mp.mpf(r['lower']) <= el and mp.mpf(vp) >= eu
        bad += not ok
        print(f"k={k} kappa={kappa} c={c} grid={3 << kexp}x{1 << (kexp + 1)}: exact upper {mp.nstr(eu, 20)} "
              f"jind upper excess {float((r['upper'] - eu) / eu):.2e}, exact lower {mp.nstr(el, 20)} "
              f"jind lower deficit {float((el - r['lower']) / el):.2e}, production excess {float((vp - eu) / eu):.2e}  "
              f"{'ok' if ok else 'FAIL'}", flush=True)
print("all checks passed" if bad == 0 else f"{bad} FAILURES")
sys.exit(1 if bad else 0)
