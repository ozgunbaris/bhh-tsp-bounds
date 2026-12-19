"""
Prints the phase-2 lower bound
    beta >= B = B3 + G + Cbar + W_C
(formula of mft/design/DESIGN_MFT.md, line 73: 15 kappa/8 + c - J/2 + T + T2 + T3 + G_gap + E°[C(o)] + W_C) from the
saved logs, for kappa = 0.54 and c = -0.08, and stops unless every check passes.

  B3    the published terms 15 kappa/8 + c - J/2 + T + T2 + T3: the line 'B3 >= ...' that the published
        cert/final_bound_gaps.py prints (a decimal rounded downward from the exact rational sum of its logs).
  G     gap term (1/2) E°[A(o)] with the overlap correction: the line 'FINAL corrected: gap term >= ... (d)' of the
        saved stdout of job bhh-gap2-full.  The double d is read exactly (Fraction(float(d))), because the program
        rounds the exact sum down once to that double.  Required in the same log: 'errors: 0' after the line and
        'failed commands: 0'; required in the poller's check file: 'check-log verdict: OK, 0 failed checks'.
  Cbar  claim term E°[C(o)]: recomputed here by mft/impl/claim/sum_claim.py from the ten saved G4 logs.  Required:
        'failed commands: 0' in every log, 'the ranges cover all 6528 first squares', and the line
        'LOWER BOUND of E°[C(o)] ...: x' (x a decimal rounded downward from the exact rational sum).
  W_C   group term: recomputed here by mft/impl/group/audit/postrun_check.py from the saved stdout of bhh-g4c-full
        (audited manifest, production grid, complete cell count); required: exit code 0, a line starting 'OK:', and
        'failed commands: 0' in the log.  Value: the decimal after 'lower bound' (rounded downward).
The script prints the SHA-256 of every input log, adds the four lower bounds in exact rational arithmetic and prints
the sum rounded downward to 17, 7 and 4 decimals.

Usage (any folder): python3 assemble/final_bound_phase2.py
"""
import hashlib
import os
import re
import subprocess
import sys
from decimal import Decimal, localcontext, ROUND_FLOOR
from fractions import Fraction

P2 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(P2, *a)

GAP_LOG = P("gap2", "cluster", "results", "bhh-gap2-full_e166a7b9_stdout.txt")
GAP_CHECK = P("gap2", "cluster", "results", "bhh-gap2-full_e166a7b9_check.txt")
WC_LOG = P("mft", "impl", "group", "results_cluster", "bhh-g4c-full_42e711f4_stdout.txt")
G4 = P("mft", "impl", "claim", "results_g4")
CLAIM_LOGS = [os.path.join(G4, f) for f in (
    "bhh-mft-g4-w1_f2fe2ba7_stdout.txt", "bhh-mft-g4-w2_a7149265_stdout.txt", "bhh-mft-g4-w3_127ac1f3_stdout.txt",
    "bhh-mft-g4-d2a_231acef1_final_stdout.txt", "bhh-mft-g4-d4a_bfaacf4e_stdout.txt",
    "bhh-mft-g4-p1_263de41c_stdout.txt", "bhh-mft-g4-p2_a1c9c82f_stdout.txt", "bhh-mft-g4-p3_251a3d2c_stdout.txt",
    "bhh-mft-g4-p4_af065bd6_stdout.txt", "bhh-mft-g4-p5_dba66dab_stdout.txt")]


def stop(msg):
    raise SystemExit("final_bound_phase2.py: " + msg)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def dec_dn(x, n):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 400, ROUND_FLOOR
        return format((Decimal(x.numerator) / Decimal(x.denominator)).quantize(Decimal(1).scaleb(-n)), "f")


def run(args, cwd):
    r = subprocess.run([sys.executable] + args, cwd=cwd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


for f in [GAP_LOG, GAP_CHECK, WC_LOG] + CLAIM_LOGS:
    if not os.path.isfile(f):
        stop("missing input " + f)
    print("input %s sha256 %s" % (os.path.relpath(f, P2), sha(f) if f != GAP_CHECK else "(check file)"))

# ---- B3 (published terms)
rc, out = run(["final_bound_gaps.py"], P("cert"))
m = re.search(r"^B3 >= ([0-9]+\.[0-9]+)", out, re.M)
if rc != 0 or m is None:
    stop("cert/final_bound_gaps.py did not print 'B3 >= ...' (exit %d)" % rc)
B3 = Fraction(m.group(1))
print("B3 >= %s   [cert/final_bound_gaps.py]" % m.group(1))

# ---- G (gap term with overlap correction)
txt = open(GAP_LOG, encoding="utf-8", errors="replace").read()
m = re.search(r"^FINAL corrected: gap term >= \S+ \(([0-9.eE+-]+)\)", txt, re.M)
if m is None:
    stop("no 'FINAL corrected' line in the gap log")
after = txt[m.end():]
if not re.search(r"^errors: 0\s*$", after, re.M):
    stop("no 'errors: 0' after the FINAL corrected line")
if not re.search(r"failed commands: 0\s*$", txt.rstrip(), re.M):
    stop("the gap job did not end with 'failed commands: 0'")
if "check-log verdict: OK, 0 failed checks" not in open(GAP_CHECK, encoding="utf-8", errors="replace").read():
    stop("the poller's check file of the gap job lacks 'check-log verdict: OK, 0 failed checks'")
G = Fraction(float(m.group(1)))          # the double that the program rounded down to, exactly
print("G >= %s (exact double %s)   [bhh-gap2-full, audited + overlap correction]" % (m.group(1), float(G).hex()))

# ---- Cbar (claim term)
for f in CLAIM_LOGS:
    if not re.search(r"failed commands: 0\s*$", open(f, encoding="utf-8", errors="replace").read().rstrip(), re.M):
        stop("%s did not end with 'failed commands: 0'" % os.path.basename(f))
rc, out = run(["-I", "sum_claim.py", "1", "0.54", "-0.08", "6", "0.005", "0.005", "1"] + CLAIM_LOGS,
              P("mft", "impl", "claim"))
if rc not in (0, 4) or "the ranges cover all 6528 first squares" not in out:
    stop("sum_claim.py: ranges do not cover all 6528 first squares (exit %d)" % rc)
m = re.search(r"LOWER BOUND of E°\[C\(o\)\] .*?: ([0-9]+\.[0-9]+(?:e-?[0-9]+)?)\s*$", out, re.M)
if m is None:
    stop("sum_claim.py printed no LOWER BOUND line")
Cbar = Fraction(m.group(1))
print("Cbar >= %s   [sum_claim.py over the ten G4 logs, all 6528 first squares]" % m.group(1))

# ---- W_C (group term)
if not re.search(r"failed commands: 0\s*$", open(WC_LOG, encoding="utf-8", errors="replace").read().rstrip(), re.M):
    stop("the W_C job did not end with 'failed commands: 0'")
rc, out = run(["-I", P("mft", "impl", "group", "audit", "postrun_check.py"), WC_LOG], P("mft", "impl", "group"))
m = re.search(r"^OK: .*lower bound ([0-9]+\.[0-9]+)", out, re.M)
if rc != 0 or m is None:
    stop("postrun_check.py did not print OK (exit %d)" % rc)
WC = Fraction(m.group(1))
print("W_C >= %s   [postrun_check.py: complete cell sum, audited code, production grid]" % m.group(1))

# ---- sum
B = B3 + G + Cbar + WC
print("beta >= B = B3 + G + Cbar + W_C in exact rational arithmetic >= %s" % dec_dn(B, 17))
print("rounded downward: B >= %s and B >= %s" % (dec_dn(B, 7), dec_dn(B, 4)))
