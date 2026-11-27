"""
Combines the logged bounds for given constants kappa and c into the lower bound

    beta >= 2*kappa*(15/16) + c - J/2 + T + T2

for the term min{w(e,f), w(f,q), w(e,q)} of the triples with one open vertex (coefficient ce = 2 in the threshold
A_e), with outward rounding of the last operations.

Usage: python3 final_bound_u2.py [kappa c] [--with-T3]      (default 0.5 0.0; for example 0.54 -0.08)
The constants are the floating-point numbers that the runs used, and the bound holds for these numbers.

J and T come from results/verified_log.txt.  T2 is the sum of lower bounds for disjoint ranges of zeta, computed by
verified_ext_u2.T2p_lower_u2 with ce = 2.0; the lines come from results/verified_log.txt and from
results/cluster_log.txt.  For each range of zeta the script takes the largest logged value.  It stops with an error
if the ranges overlap.

With --with-T3 the script also reads the logged values of T_3 for the high bins (T3j_lower_u) and for the low bins
(T3j_low_lower_u) of one grid.  It adds them to B2 in exact rational arithmetic on the logged doubles and prints
B3 = B2 + T_3.  Each printed decimal comes from the exact value of the double or of the rational number: lower
bounds are rounded downward and upper bounds upward.
"""
import re
import sys
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
import numpy as np
dn = lambda x: np.nextafter(x, -np.inf)
up = lambda x: np.nextafter(x, np.inf)
def dec(x, n, rounding):                                # n decimals of the exact value of a double or a Fraction
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 400, rounding
        d = Decimal(x.numerator) / Decimal(x.denominator) if isinstance(x, Fraction) else Decimal(float(x))
        return format(d.quantize(Decimal(1).scaleb(-n)), "f")
dec_dn = lambda x, n=17: dec(x, n, ROUND_FLOOR)          # printed lower bounds
dec_up = lambda x, n=17: dec(x, n, ROUND_CEILING)        # printed upper bounds
with_T3 = "--with-T3" in sys.argv[1:]
args = [a for a in sys.argv[1:] if a != "--with-T3"]
kappa, c = (float(args[0]), float(args[1])) if len(args) >= 2 else (0.5, 0.0)
tag = f"kappa={kappa!r} c={c!r}"
# A log line counts for (kappa, c) only when its fields kappa=... and c=... are these doubles exactly.  A test for
# the text of tag would also accept a line with c=-0.085 for c=-0.08 (review of 26 November 2026).
CONSTANTS = re.compile(r"\bkappa=([-+0-9.eE]+) c=([-+0-9.eE]+)")
def same_constants(text):
    m = CONSTANTS.search(text)
    return m is not None and float(m.group(1)) == kappa and float(m.group(2)) == c
J = []; T3 = []; parts = {}; T3j = {}
def val(line):
    return float(re.search(r"value=([0-9.eE+-]+)", line).group(1))
for name in ("results/verified_log.txt", "results/cluster_log.txt"):
    try:
        lines = open(name).read().splitlines()
    except FileNotFoundError:
        continue
    for line in lines:
        body = line.split(" | ")[-1]
        if not same_constants(body):
            continue
        if body.startswith("J_upper k=3"):
            J.append((val(body), body))
        elif body.startswith("T3_lower"):
            T3.append((val(body), body))
        elif body.startswith("T2p_lower_u2") and "ce=2.0" in body:
            m = re.search(r"first edge ([0-9.eE+-]+), last edge ([0-9.]+)\)", body)
            if m is None:                                   # line of an early run without the field: range starts at 0
                m2 = re.search(r"last edge ([0-9.]+)\)", body)
                rng = (0.0, float(m2.group(1)))
            else:
                rng = (float(m.group(1)), float(m.group(2)))
            if rng not in parts or val(body) > parts[rng][0]:
                parts[rng] = (val(body), body)
        elif body.startswith(("T3j_lower_u", "T3j_low_lower_u")):     # the two parts of T_3, used with --with-T3
            part = "low" if body.startswith("T3j_low_lower_u") else "high"
            grid = body.split(" ", 1)[1].split(" threads=")[0].split(" value=")[0]
            if part not in T3j.setdefault(grid, {}) or val(body) > T3j[grid][part][0]:
                T3j[grid][part] = (val(body), body)
rngs = sorted(parts)
# keep a chain of ranges that do not overlap: the ranges of the logged runs must be disjoint
chain = []
for r in rngs:
    if chain and r[0] < chain[-1][1] - 1e-12:
        if r[0] == chain[-1][0]:                           # two runs from the same start: keep the one with the larger value
            if parts[r][0] > parts[chain[-1]][0]:
                chain[-1] = r
            continue
        raise SystemExit(f"overlapping zeta ranges in the log: {chain[-1]} and {r}")
    chain.append(r)
main = dn(dn(dn(2.0 * kappa) * 0.9375) + c)          # rounded downward; exact for kappa = 0.5, c = 0
if not J or not T3 or not chain:
    raise SystemExit(f"no complete set of logged values for {tag}")
Jb = min(J); T3b = max(T3)
T2 = 0.0
for r in chain:
    T2 = dn(T2 + parts[r][0])
B = dn(dn(dn(main - up(0.5 * Jb[0])) + T3b[0]) + T2)
print(f"2*kappa*15/16 + c >= {dec_dn(main, 12)}")
print(f"J  <= {dec_up(Jb[0], 12)}   [{Jb[1]}]")
print(f"T  >= {dec_dn(T3b[0], 12)}   [{T3b[1]}]")
for r in chain:
    print(f"T2 part, zeta in [{r[0]}, {r[1]}] >= {dec_dn(parts[r][0])}   [{parts[r][1]}]")
print(f"T2 >= {dec_dn(T2)}")
print(f"beta >= {dec_dn(B)}")
print(f"beta >= {dec_dn(B, 10)}")
if with_T3:
    grids = [g for g in T3j if len(T3j[g]) == 2]
    if not grids:
        raise SystemExit(f"no logged pair of T_3 values (high and low bins of one grid) for {tag}")
    g = max(grids, key=lambda g: Fraction(T3j[g]["high"][0]) + Fraction(T3j[g]["low"][0]))
    high, low = T3j[g]["high"], T3j[g]["low"]
    B2x = (Fraction(15, 8) * Fraction(kappa) + Fraction(c) - Fraction(Jb[0]) / 2 + Fraction(T3b[0])
           + sum(Fraction(parts[r][0]) for r in chain))
    B3x = B2x + Fraction(high[0]) + Fraction(low[0])
    print(f"T_3, high bins >= {dec_dn(high[0])}   [{high[1]}]")
    print(f"T_3, low bins  >= {dec_dn(low[0])}   [{low[1]}]")
    print(f"B2 in exact rational arithmetic on the logged doubles >= {dec_dn(B2x)}")
    print(f"beta >= B3 = B2 + T_3 in exact rational arithmetic on the logged doubles >= {dec_dn(B3x)}")
