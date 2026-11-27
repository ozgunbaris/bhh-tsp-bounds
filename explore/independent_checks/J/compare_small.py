"""
Runs the production routine J_upper (cert/verified.py, called through its interface J_upper(kappa, c, k, kexp) only)
and the independent sums of jind.py on the same small grids, and compares the values.

Checks: production value >= independent lower sum (else the production value is not an upper bound of J),
and the relative difference between the production value and the independent upper sum.
usage: python3 compare_small.py <kexp_max> [<kexp_min>]
The numba cache of the production file is redirected by NUMBA_CACHE_DIR, and PYTHONDONTWRITEBYTECODE=1
keeps cert/ unchanged.
"""
import os, sys, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.normpath(os.path.join(HERE, '..', '..', '..', 'cert'))
assert os.environ.get('NUMBA_CACHE_DIR') and os.environ.get('PYTHONDONTWRITEBYTECODE') == '1'
sys.dont_write_bytecode = True
sys.path.insert(0, CERT)
from verified import J_upper            # production routine (interface only)
sys.path.pop(0)
import jind

kmax = int(sys.argv[1]); kmin = int(sys.argv[2]) if len(sys.argv) > 2 else 2
cases = [(3, 0.555, -0.12), (3, 0.54, -0.08), (3, 0.5, 0.0), (2, 0.6047, -0.0764)]
bad = 0
for kexp in range(kmin, kmax + 1):
    for k, kappa, c in cases:
        t0 = time.time()
        vp = J_upper(kappa, c, k, kexp)
        tp = time.time() - t0
        t0 = time.time()
        r = jind.run(k, kappa, c, kexp, chunks=1, progress=False)
        ti = time.time() - t0
        up, lo = r['upper'], r['lower']
        ok = vp >= lo
        bad += not ok
        rel = float((Fr(vp) - Fr(up)) / Fr(up))
        print(f"k={k} kappa={kappa} c={c} grid={r['M']}x{r['K']}: production {vp!r}  independent upper {up!r}  "
              f"lower {lo!r}  (prod-upper)/upper {rel:+.3e}  prod>=lower {ok}  times {tp:.1f}s {ti:.1f}s", flush=True)
print("all production values above the independent lower sums" if bad == 0 else f"{bad} production values BELOW the lower sums")
