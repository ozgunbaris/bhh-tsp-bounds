"""
Combines the best logged bounds for kappa = 0.555, c = -0.12 (k = 3 rule) into the final lower bound,
with outward rounding of the last operations.  Each printed decimal comes from the exact value of the double:
lower bounds are rounded downward and upper bounds upward.
"""
import re
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING
import numpy as np
dn = lambda x: np.nextafter(x, -np.inf)
up = lambda x: np.nextafter(x, np.inf)
dec_dn = lambda x, n: format(Decimal(float(x)).quantize(Decimal(1).scaleb(-n), rounding=ROUND_FLOOR), "f")
dec_up = lambda x, n: format(Decimal(float(x)).quantize(Decimal(1).scaleb(-n), rounding=ROUND_CEILING), "f")
kappa, c = 0.555, -0.12
# A log line counts only when its fields kappa=... and c=... are these doubles exactly (a text test would also
# accept, for example, c=-0.125; review of 26 November 2026).
CONSTANTS = re.compile(r"\bkappa=([-+0-9.eE]+) c=([-+0-9.eE]+)")
def same_constants(text):
    m = CONSTANTS.search(text)
    return m is not None and float(m.group(1)) == kappa and float(m.group(2)) == c
J = []; T = []; R = []
for line in open("results/verified_log.txt"):
    v = float(re.search(r"value=([0-9.eE+-]+)", line).group(1))
    if line.startswith("J_upper k=3") and same_constants(line):
        J.append(v)
    elif line.startswith("T_lower") and same_constants(line):
        T.append(v)
    elif line.startswith("Ref_lower") and same_constants(line):
        R.append(v)
main = dn(dn(dn(2.0 * kappa) * 0.9375) + c)
Jb = min(J); Tb = max(T)
B = dn(dn(main - up(0.5 * Jb)) + Tb)
print(f"2*kappa*15/16 + c >= {dec_dn(main, 12)}")
print(f"J <= {dec_up(Jb, 12)}   (best of {len(J)} runs)")
print(f"T >= {dec_dn(Tb, 12)}   (best of {len(T)} runs)")
print(f"beta >= {dec_dn(B, 10)}")
if R:
    print(f"with the equal-threshold triangle term instead: beta >= {dec_dn(dn(dn(main - up(0.5 * Jb)) + max(R)), 10)}")
