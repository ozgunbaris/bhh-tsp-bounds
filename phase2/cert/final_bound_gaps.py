"""
Prints the bound B4 = B3 + (1/2) E°[A(o)] of Theorem thm:B4 of paper/bhh_bounds.tex from the logged values.

B3 is the last number printed by 'python3 final_bound_u2.py 0.54 -0.08 --with-T3', a decimal that final_bound_u2.py
rounds downward from the exact rational sum of the logged doubles.  (1/2) E°[A(o)] is the double that the RESULT
line of results/gaps_log.txt gives in hexadecimal ('total = 0x...').  The script adds these two numbers in exact
rational arithmetic and prints the sum rounded downward, so the printed number is a lower bound for B4.

The RESULT line records neither kappa nor c.  It names the run log and its sha256, so the script checks that log's
sha256 and stops unless the log states kappa = 0.54, c = -0.08, the constants of B3 (review of 26 November 2026).

Usage: python3 final_bound_gaps.py        (in the folder cert)
"""
import hashlib
import os
import re
import subprocess
import sys
from decimal import Decimal, localcontext, ROUND_FLOOR
from fractions import Fraction

KAPPA, C = 0.54, -0.08                                  # the constants of B3 and of the gap term


def dec_dn(x, n):                                       # n decimals of a Fraction, rounded downward
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 400, ROUND_FLOOR
        return format((Decimal(x.numerator) / Decimal(x.denominator)).quantize(Decimal(1).scaleb(-n)), "f")


out = subprocess.run([sys.executable, "final_bound_u2.py", repr(KAPPA), repr(C), "--with-T3"],
                     capture_output=True, text=True, check=True).stdout.strip().splitlines()
m = re.fullmatch(r"beta >= B3 = B2 \+ T_3 in exact rational arithmetic on the logged doubles >= ([0-9]+\.[0-9]+)",
                 out[-1])
if m is None:
    raise SystemExit("unexpected last line of final_bound_u2.py: " + out[-1])
B3 = Fraction(m.group(1))
lines = [ln for ln in open("results/gaps_log.txt").read().splitlines() if " | RESULT " in ln]
if len(lines) != 1:
    raise SystemExit(f"results/gaps_log.txt must contain exactly one RESULT line, found {len(lines)}")
lg = re.search(r"; log (\S+) sha256 ([0-9a-f]{64})", lines[0])
if lg is None:
    raise SystemExit("the RESULT line of results/gaps_log.txt names no run log with its sha256")
data = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", lg.group(1)), "rb").read()
if hashlib.sha256(data).hexdigest() != lg.group(2):
    raise SystemExit(f"the run log {lg.group(1)} does not have the sha256 that results/gaps_log.txt records")
kc = re.search(r"kappa = ([-+0-9.eE]+), c = ([-+0-9.eE]+)", data.decode())
if kc is None or float(kc.group(1)) != KAPPA or float(kc.group(2)) != C:
    raise SystemExit(f"the run log {lg.group(1)} does not state kappa = {KAPPA!r}, c = {C!r}")
h = re.search(r"; total = (0x[0-9a-f]\.[0-9a-f]+p[+-][0-9]+);", lines[0])
if h is None:
    raise SystemExit("no hexadecimal total in results/gaps_log.txt")
A = Fraction(float.fromhex(h.group(1)))
print(f"B3 >= {m.group(1)}   [final_bound_u2.py 0.54 -0.08 --with-T3]")
print(f"(1/2) E°[A(o)] >= {dec_dn(A, 19)} = {h.group(1)}   [results/gaps_log.txt]")
print(f"beta >= B4 = B3 + (1/2) E°[A(o)] in exact rational arithmetic >= {dec_dn(B3 + A, 17)}")
