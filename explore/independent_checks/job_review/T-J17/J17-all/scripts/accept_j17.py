"""Acceptance test of the log of job bhh-j-indep17 (jind.py at kexp 17 on mlds-deepdish2) against the production value V.

Usage: python3 -I -B accept_j17.py JIND_STDOUT V [--kexp 17] [--expect-gap 5.418e-11]
  V is the repr of the production double from the line
  "J_upper k=3 kappa=0.54 c=-0.08 grid=393216x262144 value=V" of job bhh-c08-j17.
  The paper value is Jval = V rounded up to ten decimals (smallest multiple of 1e-10 that is >= V).

Required (all comparisons in exact rational arithmetic on the printed doubles):
  R1  header: machine x86_64, reserved cores 6, archive b5174f29..., numpy 2.3.5, numba 0.62.1; jind prints threads=6;
      both commands end with "=== exit code 0"; the last line ends with "failed commands: 0"
  R2  the exponent-10 line and its two exact decimal lines equal those of bhh-j-indep on deepdish5 (= the Mac) except
      for the timing fields
  R3  the main line has grid=393216x262144, the progress reached rows 393216/393216, the printed repr and hex of
      upper and lower denote the same doubles, upper is the smallest double >= the exact decimal upper sum and lower
      the largest double <= the exact decimal lower sum
  R4  U <= Jval
  R5  L <= U and L <= V
Information (a value outside the band needs an explanation, it is not a failure):
  I1  V - U, expected 5.418e-11 (fit of the gap at kexp 10, 11, 12, 16), band +-1e-12 (the fit on 10, 11, 12 alone
      predicted the kexp-16 gap within 8.1e-14)
  I2  U - L, expected about 8.88e-5 (half of 1.7762e-4 at kexp 16)
"""
import math, re, sys
from decimal import Decimal
from fractions import Fraction as F

args = sys.argv[1:]
log_path, v_text = args[0], args[1]
kexp = 17; expect_gap = 5.418e-11
i = 2
while i < len(args):
    if args[i] == "--kexp":
        kexp = int(args[i + 1]); i += 2
    elif args[i] == "--expect-gap":
        expect_gap = float(args[i + 1]); i += 2
    else:
        raise SystemExit("unknown option " + args[i])
M, K = 3 << kexp, 1 << (kexp + 1)
txt = open(log_path).read()
lines = txt.rstrip("\n").split("\n")
fail = []


def need(cond, what):
    print(("  ok    " if cond else "  FAIL  ") + what)
    if not cond:
        fail.append(what)


print("R1 header and exit codes")
need(re.search(r"^machine x86_64, python 3\.12\.\d+, reserved cores 6$", txt, re.M) is not None, "machine x86_64, reserved cores 6")
need("source archive sha256 b5174f29f622f0ae4fa7c687c697e381f45ae2fd4c52c827733edf1f08a672b1\n" in txt, "archive sha256 b5174f29...")
need(re.search(r"^numpy 2\.3\.5, numba 0\.62\.1, llvmlite ", txt, re.M) is not None, "numpy 2.3.5, numba 0.62.1")
cmds = re.findall(r"^=== command: (.*) \| start ", txt, re.M)
need(cmds == ["../explore/independent_checks/J/jind.py 3 0.54 -0.08 10 --chunks 1",
              "../explore/independent_checks/J/jind.py 3 0.54 -0.08 %d --chunks %d" % (kexp, 128 if kexp == 17 else 64)],
     "the two commands of the job file")
need(re.findall(r"^=== exit code (\d+) after", txt, re.M) == ["0", "0"], "both commands exit with code 0")
need(lines[-1].startswith("bootstrap end ") and lines[-1].endswith(", failed commands: 0"), "last line: failed commands: 0")
heads = re.findall(r"^jind\.py k=3 kappa=0\.54 c=-0\.08 kexp=(\d+) threads=(\d+) numpy 2\.3\.5 numba 0\.62\.1", txt, re.M)
need(heads == [("10", "6"), (str(kexp), "6")], "jind headers kexp=10 and kexp=%d with threads=6" % kexp)

print("R2 exponent-10 line equals the deepdish5 and Mac line")
REF10 = ("Jind k=3 kappa=0.54 c=-0.08 grid=3072x2048 upper=0.5933641415303353 (0x1.2fcd6cbcfbdb1p-1) "
         "lower=0.5819970019698799 (0x1.29fb82d3a94f2p-1) theta_up=0.11951507676176332 g_up=0.47384906476857197 "
         "theta_lo=0.11795363194638592 g_lo=0.464043370023494 undecided_indicators_upper=6 lower=2")
REF10_DU = "exact decimal upper sum 0.593364141530335315097957758689069534482941549934538261546758"
REF10_DL = "exact decimal lower sum 0.581997001969879927620889031895486235912024338188810538277204"
res_lines = [i for i, l in enumerate(lines) if l.startswith("Jind k=3 ")]
need(len(res_lines) == 2, "two result lines")
if len(res_lines) == 2:
    l10 = lines[res_lines[0]]
    need(l10.split(" seconds_rows=")[0] == REF10, "exponent-10 fields equal the reference")
    need(lines[res_lines[0] + 1] == REF10_DU and lines[res_lines[0] + 2] == REF10_DL, "exponent-10 exact decimal sums equal the reference")

    print("R3 main line")
    lm = lines[res_lines[1]]
    need(" grid=%dx%d " % (M, K) in lm, "grid=%dx%d" % (M, K))
    need(("  rows %d/%d  elapsed" % (M, M)) in txt, "progress reached rows %d/%d" % (M, M))
    m = re.search(r" upper=(\S+) \((\S+)\) lower=(\S+) \((\S+)\) ", lm)
    U, L = float(m.group(1)), float(m.group(3))
    need(U == float.fromhex(m.group(2)) and L == float.fromhex(m.group(4)), "repr and hex agree")
    du = lines[res_lines[1] + 1]; dl = lines[res_lines[1] + 2]
    need(du.startswith("exact decimal upper sum ") and dl.startswith("exact decimal lower sum "), "exact decimal lines follow")
    DU = F(Decimal(du.split()[-1])); DL = F(Decimal(dl.split()[-1]))
    need(F(U) >= DU and F(math.nextafter(U, -math.inf)) < DU, "U is the smallest double >= the exact decimal upper sum")
    need(F(L) <= DL and F(math.nextafter(L, math.inf)) > DL, "L is the largest double <= the exact decimal lower sum")

    print("R4, R5 against the production value")
    V = float(v_text)
    need(repr(V) == v_text, "V given as the repr of a double")
    Jval = F(math.ceil(F(V) * 10 ** 10), 10 ** 10)
    print("  V = %r (%s), Jval = %s" % (V, V.hex(), "0.%010d" % (Jval * 10 ** 10)))
    print("  U = %r (%s), L = %r (%s)" % (U, U.hex(), L, L.hex()))
    need(F(U) <= Jval, "R4 U <= Jval (margin Jval - U = %.4e)" % float(Jval - F(U)))
    need(F(L) <= F(U), "R5 L <= U")
    need(F(L) <= F(V), "R5 L <= V")
    gap = float(F(V) - F(U))
    print("  I1 V - U = %.4e, expected %.4e, %s" % (gap, expect_gap,
          "inside the band +-1e-12" if abs(gap - expect_gap) <= 1e-12 else "OUTSIDE the band +-1e-12: explain"))
    print("  I2 U - L = %.4e" % float(F(U) - F(L)))
    if kexp == 17:
        # the exponent-17 cells are halves of the exponent-16 cells in both directions, so the sums should tighten
        U16, L16 = 0.5877231542406642, 0.5875455390019468
        print("  I3 U < U16 = %r: %s (U16 - U = %.4e); L > L16 = %r: %s (L - L16 = %.4e)"
              % (U16, U < U16, float(F(U16) - F(U)), L16, L > L16, float(F(L) - F(L16))))
        print("  I4 predicted from earlier grids: U about 0.58767873, L about 0.58758996, U - L about 8.88e-5")

print("ACCEPTANCE PASS" if not fail else "ACCEPTANCE FAIL: " + "; ".join(fail))
sys.exit(0 if not fail else 3)
