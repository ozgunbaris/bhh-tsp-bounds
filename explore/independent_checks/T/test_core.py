"""
Tests of the enclosures of tind_core.py against mpmath at 40 digits.
Every enclosure must contain the 40-digit value; the script also reports the largest relative width.

usage: python3 test_core.py [n_random]
"""
import sys, math, random
import mpmath as mp
import numpy as np
import tind_core as C

mp.mp.dps = 40
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = random.Random(12345)
fails = 0


def check(name, lo, hi, ref, widths):
    global fails
    ok = (mp.mpf(lo) <= ref <= mp.mpf(hi))
    if not ok:
        fails += 1
        if fails < 30:
            print("FAIL", name, lo, hi, mp.nstr(ref, 25))
    if ref != 0:
        widths.append(float((mp.mpf(hi) - mp.mpf(lo)) / abs(ref)))


def bracket_ok(name, lo, hi, v):
    assert mp.mpf(lo) <= v <= mp.mpf(hi), name


# constants
bracket_ok("pi", C.PI_LO, C.PI_HI, mp.pi)
bracket_ok("G52", C.G52_LO, C.G52_HI, mp.gamma(mp.mpf(5) / 2))
bracket_ok("G72", C.G72_LO, C.G72_HI, mp.gamma(mp.mpf(7) / 2))
bracket_ok("isq2", C.ISQ2_LO, C.ISQ2_HI, 1 / mp.sqrt(2))
bracket_ok("ln2b", C.LN2B_LO, C.LN2B_HI, mp.log(2) - mp.mpf(C.LN2A))
assert (mp.mpf(C.LN2A) * 2 ** 32) % 1 == 0
# constants of the tail bound in run_grid.py: pi^{-5/2} < 0.0572 and |D| = pi/6 - sqrt(3)/8 < 0.3072
assert mp.pi ** (-mp.mpf(5) / 2) < mp.mpf(0.0572)
assert mp.pi / 6 - mp.sqrt(3) / 8 < mp.mpf(0.3072)
print("constants bracketed")

# exp(-x)
w = []
for i in range(N):
    u = rng.random()
    x = [u * 1e-6, u, 10 * u, 100 * u, 700 * u][i % 5]
    lo, hi = C.exp_neg(x, x)
    check("exp", lo, hi, mp.exp(-mp.mpf(x)), w)
for x in (0.0, 0.75, math.log(2), 2 * math.log(2), 699.99, 700.0, 700.5, 800.0):
    lo, hi = C.exp_neg(x, x)
    check("exp", lo, hi, mp.exp(-mp.mpf(x)), [])
print(f"exp_neg: {N} inputs, max rel width {max(w):.3e}")

# atan
w = []
for i in range(N):
    u = rng.random()
    z = [u * 1e-8, u * 0.3, u, 1 + 10 * u, 10 ** (8 * u)][i % 5]
    lo, hi = C.atan_iv(z, z)
    check("atan", lo, hi, mp.atan(mp.mpf(z)), w)
print(f"atan: {N} inputs, max rel width {max(w):.3e}")

# atan2 for u >= 0
w = []
for i in range(N):
    u = rng.random() * 10 ** rng.uniform(-6, 1)
    t = rng.uniform(-1, 1) * 10 ** rng.uniform(-6, 1)
    lo, hi = C.atan2_iv(u, u, t, t)
    check("atan2", lo, hi, mp.atan2(mp.mpf(u), mp.mpf(t)), w)
print(f"atan2: {N} inputs, max rel width {max(w):.3e}")

# acos
w = []
for i in range(N):
    u = rng.random()
    x = [2 * u - 1, 1 - u * 1e-9, -1 + u * 1e-9, u * 1e-6, 1 - u * 1e-3][i % 5]
    lo, hi = C.acos_pt(x)
    check("acos", lo, hi, mp.acos(mp.mpf(x)), w)
print(f"acos: {N} inputs, max rel width {max(w):.3e}")

# Gamma(5/2, x), Gamma(7/2, x)
w5 = []
w7 = []
for i in range(N):
    u = rng.random()
    x = [u * 1e-3, 4 * u, 4 + 5 * u, 9 + 30 * u, 690 * u, 3.99 + 0.02 * u, 8.9 + 0.2 * u, 15.9 + 0.2 * u, 35.9 + 0.2 * u][i % 9]
    g5lo, g5hi, g7lo, g7hi = C.gamma_25_35(x, x)
    xm = mp.mpf(x)
    check("G52", g5lo, g5hi, mp.gammainc(mp.mpf(5) / 2, xm), w5)
    check("G72", g7lo, g7hi, mp.gammainc(mp.mpf(7) / 2, xm), w7)
print(f"Gamma(5/2,.), Gamma(7/2,.): {N} inputs, max rel widths {max(w5):.3e} {max(w7):.3e}")

# I and I7 on boxes
wi = []
for i in range(N // 4):
    U = 10 ** rng.uniform(-0.5, 2.5)
    r = [0.0, 10 ** rng.uniform(-4, 1.2)][i % 2]
    a, b, c, d = C.I52_72(U, U, r, r)
    Um = mp.mpf(U)
    x = Um * mp.mpf(r) ** 2
    I5 = Um ** (-mp.mpf(5) / 2) * mp.gammainc(mp.mpf(5) / 2, x)
    I7 = Um ** (-mp.mpf(7) / 2) * mp.gammainc(mp.mpf(7) / 2, x)
    check("I52", a, b, I5, wi)
    check("I72", c, d, I7, [])
print(f"I52, I72: {N // 4} inputs, max rel width (I52, where above 1e-290) "
      f"{max(x for x in wi if x < 1):.3e}")

print("all enclosures hold" if fails == 0 else f"{fails} FAILURES")
if fails:
    raise SystemExit(1)
