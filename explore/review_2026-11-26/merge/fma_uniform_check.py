# Does numpy's Generator.uniform(low, high) on this machine round low + (high-low)*U once (fused) or twice?
# If it rounds once, its draws differ in the last bit from a platform without fused multiply-add for some U,
# which would explain why the random-input lines of cert/regress_deg.py differ between arm64 and x86_64.
import sys, math, platform
import numpy as np
print("machine", platform.machine(), "numpy", np.__version__, "python", sys.version.split()[0])
n = 200000
for (lo, hi) in ((0.2, 1.6), (-1.0, 1.0)):
    a = np.random.default_rng(12345).uniform(lo, hi, n)
    u = np.random.default_rng(12345).random(n)
    rng_ = hi - lo
    two = np.array([lo + rng_ * float(x) for x in u])            # two roundings (Python float ops)
    fused = np.array([math.fma(rng_, float(x), lo) for x in u])  # one rounding
    print(f"uniform({lo},{hi}): equal to two-rounding formula: {int(np.sum(a == two))}/{n}; "
          f"equal to fused formula: {int(np.sum(a == fused))}/{n}; two-rounding != fused: {int(np.sum(two != fused))}")
