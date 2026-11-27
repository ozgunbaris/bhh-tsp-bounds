"""
Regression of run_t2.py on two small grids, printed in hexadecimal so that two machines can be compared bit for bit,
with the doubles of the Mac (arm64) and the production values of the same grids (T2p_lower_u2 on the Mac,
test_coarse_sums.py; for information only).

  grid 1: h = 2^-4, level edges i * 0.05 up to 0.6 (11 cells used), d = 0.02, n_rho = 192
  grid 2: h = 2^-5, level edges i * 0.0125 up to 0.575 (45 cells used), d = 0.02, n_rho = 192

usage: python3 regress_t2.py
Prints "REGRESSION EQUAL" when both doubles equal the Mac doubles, otherwise "REGRESSION DIFFERENT" (exit code 0
in both cases; a difference needs an explanation, see the acceptance rule of the job).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import run_t2 as R                     # noqa: E402

GRIDS = [(3, 0.05, 0.575), (4, 0.0125, 0.575)]
# Mac (arm64, Python 3.13.9, numpy 2.3.5, numba 0.62.1), logs/test_coarse_sums.log, 26 November 2026
MAC = {3: "0x1.608ad80d4d644p-9", 4: "0x1.2ce92e21ab60bp-8"}
PROD = {3: "0.002689684747247789 = 0x1.608ad80d4d280p-9", 4: "0.00459153534181361 = 0x1.2ce92e21ab23dp-8"}
equal = True
for kxy, zs, zm in GRIDS:
    opts = {"levels": None, "chunk": 1000, "blocks": 256, "per_level": False, "label": f"regression kxy={kxy}",
            "expect": None, "slice": None}
    tot, v, ls, cnt, secs = R.run(0.54, -0.08, kxy, zs, zm, 0.02, 192, opts, out=lambda s: print(s, flush=True))
    same = v.hex() == MAC[kxy]
    equal = equal and same
    print(f"REGRESS kxy={kxy} zeta_step={zs}: {v.hex()} (Mac {MAC[kxy]}: {'equal' if same else 'DIFFERENT'}; "
          f"production on the Mac {PROD[kxy]})", flush=True)
print("REGRESSION EQUAL" if equal else "REGRESSION DIFFERENT", flush=True)
