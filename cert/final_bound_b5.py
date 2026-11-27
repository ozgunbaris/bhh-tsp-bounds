"""
Prints the bound B5 = B4 + Mbar + W of Theorem thm:B5 of paper/bhh_bounds.tex from the logged values, for the
doubles nearest to kappa = 0.54 and c = -0.08.

B4 is the last number printed by 'python3 final_bound_gaps.py', a decimal that final_bound_gaps.py rounds downward
from the exact rational sum of the logged doubles.  Mbar and W come from results/merge_terms_log.txt.  This file
holds lines of the saved logs bhh-deg-c08_610d9370_stdout.txt and bhh-g4j-c08_fecbb961_stdout.txt of the folder
cluster/results, each line after the header of its job, as in results/cluster_log.txt.  A line counts only when its
fields kappa=... and c=... are these doubles exactly (function same_constants, as in final_bound_u2.py).

Mbar: each line 'M_lower ...' of run_deg.py is a lower bound for the part of the cell sum of Mbar that belongs to
one range of first squares.  The script stops unless these lines come from one job, have one grid and one code
field, report as many completed first squares as their ranges hold, and have ranges that cover the list of first
squares once.  The code field must equal the SHA-256 values of verified_deg.py, verified.py, verified_ext.py and
verified_union.py in this folder.  The script adds the values in the order of the ranges with a step to the next
double below after every addition, as sum_ranges_deg.py does.  It stops unless this sum lies below the exact sum
of the logged doubles and equals the sum that sum_ranges_deg.py printed in the same job, with the same constants,
grid, number of ranges, number of squares and code field.  This sum is the lower bound of Mbar.

W: each line 'W_lower ...' of run_g4j.py is a lower bound of W on one grid.  Its field value_hex gives the double
exactly and must equal the field value.  The script takes the largest of these lower bounds.

The script adds B4, Mbar and W in exact rational arithmetic and prints the sum rounded downward to 17 decimals.
The last line gives B5 rounded downward to 7 and to 4 decimals, and Mbar and W rounded downward to 10 decimals.

Usage: python3 final_bound_b5.py        (in the folder cert; final_bound_gaps.py runs in the folder of this script)
"""
import hashlib
import math
import os
import re
import subprocess
import sys
from decimal import Decimal, localcontext, ROUND_FLOOR
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
KAPPA, C = 0.54, -0.08                                  # the constants of B4, Mbar and W
LOG = os.path.join(HERE, "results", "merge_terms_log.txt")
CODE_FILES = ("verified_deg.py", "verified.py", "verified_ext.py", "verified_union.py")
NEG_LIMIT = -1e-300               # as in sum_ranges_deg.py: a range without positive cells gives a value just below 0
CONSTANTS = re.compile(r"\bkappa=([-+0-9.eE]+) c=([-+0-9.eE]+)")
PAT_M = re.compile(r"M_lower kappa=(\S+) c=(\S+) h=2\^-(\d+) zeta_cells=(\d+) \(step (\S+), last edge (\S+)\) "
                   r"tstep=(\S+) first_squares=(\d+)\.\.(\d+) of (\d+) threads=\d+ value=(\S+) events=(\d+) "
                   r"positive=(\d+) seconds=(\d+) cpu_seconds=(\d+) compile_seconds=(\d+) completed=(\d+) code=(\S+)")
PAT_W = re.compile(r"W_lower kappa=(\S+) c=(\S+) (h=1/\d+ q=\d+ s=\d+ (?:size_intervals=\d+ \(first edge \S+, "
                   r"ratio \S+, last edge \S+\)|size=closed_form)) threads=\d+ coarse_cells=\d+ positive=\d+ "
                   r"fine_cells=\d+ volume=\S+ union_cases=\[[0-9, ]*\] value=(\S+) value_hex=(\S+) "
                   r"value_quote=\S+ seconds=\S+ cpu_seconds=\S+ compile_seconds=\d+")
PAT_SUM_HEAD = re.compile(r"kappa=(\S+) c=(\S+) h=2\^-(\d+) step=(\S+) tstep=(\S+): (\d+) ranges, "
                          r"level cells (\d+) up to (\S+)")
PAT_SUM = re.compile(r"sum, rounded downward: (\S+)   events (\d+)   cpu_seconds (\d+)")
PAT_COVER = re.compile(r"the ranges cover all (\d+) first squares")
PAT_CODE = re.compile(r"code of the lines: (\S+)")
PAT_B4 = re.compile(r"beta >= B4 = B3 \+ \(1/2\) E°\[A\(o\)\] in exact rational arithmetic >= ([0-9]+\.[0-9]+)")


def stop(msg):
    raise SystemExit("final_bound_b5.py: " + msg)


def same_constants(text):
    m = CONSTANTS.search(text)
    return m is not None and float(m.group(1)) == KAPPA and float(m.group(2)) == C


def dec_dn(x, n):                                       # n decimals of a Fraction, rounded downward
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 400, ROUND_FLOOR
        return format((Decimal(x.numerator) / Decimal(x.denominator)).quantize(Decimal(1).scaleb(-n)), "f")


# ---- the lines of results/merge_terms_log.txt
mrows, wrows, other = [], [], []
for no, line in enumerate(open(LOG, encoding="utf-8").read().splitlines(), 1):
    if not line.strip():
        continue
    head, sep, body = line.partition(" | ")
    if not sep or not head.startswith("job="):
        stop(f"line {no} of results/merge_terms_log.txt has no job header")
    if body.startswith("M_lower "):
        m = PAT_M.fullmatch(body)
        if m is None:
            stop(f"line {no} of results/merge_terms_log.txt begins with M_lower but lacks the format of run_deg.py")
        if same_constants(body):
            mrows.append((no, head, m))
    elif body.startswith("W_lower "):
        m = PAT_W.fullmatch(body)
        if m is None:
            stop(f"line {no} of results/merge_terms_log.txt begins with W_lower but lacks the format of run_g4j.py")
        if same_constants(body):
            wrows.append((no, head, m))
    else:
        other.append((head, body))

# ---- Mbar
if not mrows:
    stop(f"no line M_lower with kappa={KAPPA!r} c={C!r}")
heads = {h for _, h, _ in mrows}
if len(heads) != 1:
    stop(f"the lines M_lower with kappa={KAPPA!r} c={C!r} come from {len(heads)} jobs")
mhead = heads.pop()
grids = {(int(m[3]), int(m[4]), float(m[5]), float(m[6]), float(m[7]), int(m[10])) for _, _, m in mrows}
if len(grids) != 1:
    stop(f"the lines M_lower with kappa={KAPPA!r} c={C!r} have {len(grids)} different grids")
k, ncells, zstep, zlast, tstep, nsq = grids.pop()
codes = {m[18] for _, _, m in mrows}
if len(codes) != 1:
    stop(f"the lines M_lower carry {len(codes)} different code fields")
code = codes.pop()
local = ",".join(f + ":" + hashlib.sha256(open(os.path.join(HERE, f), "rb").read()).hexdigest() for f in CODE_FILES)
if code != local:
    stop(f"the code field of the lines M_lower differs from the files of this folder:\n  lines: {code}\n  files: {local}")
ranges = []
for no, _, m in mrows:
    a, b, v, done = int(m[8]), int(m[9]), float(m[11]), int(m[17])
    if not 0 <= a <= b < nsq:
        stop(f"line {no}: the range {a}..{b} does not lie in the list of {nsq} first squares")
    if done != b - a + 1:
        stop(f"line {no}: {done} completed first squares in the range {a}..{b}")
    if not (math.isfinite(v) and v >= NEG_LIMIT):
        stop(f"line {no}: the value {m[11]} is not a finite number >= {NEG_LIMIT!r}")
    ranges.append((a, b, v, int(m[12]), int(m[15])))
ranges.sort()
pos = 0
for a, b, _, _, _ in ranges:
    if a != pos:
        stop(f"the ranges of first squares {'overlap' if a < pos else 'leave a gap'} at square {min(a, pos)}")
    pos = b + 1
if pos != nsq:
    stop(f"the ranges of first squares end at square {pos - 1}, not at the last square {nsq - 1}")
s = 0.0
for r in ranges:
    s = math.nextafter(s + r[2], -math.inf)
exact = sum((Fraction(r[2]) for r in ranges), Fraction(0))
if not Fraction(s) <= exact:
    stop("the rounded sum of the values M_lower exceeds their exact sum")
summary = [body for h, body in other if h == mhead]


def one(pat):
    hits = [pat.fullmatch(b) for b in summary if pat.fullmatch(b)]
    if len(hits) != 1:
        stop(f"the job of the lines M_lower has {len(hits)} lines of the form {pat.pattern!r} in results/merge_terms_log.txt")
    return hits[0]


sh, ss, sc, sk = one(PAT_SUM_HEAD), one(PAT_SUM), one(PAT_COVER), one(PAT_CODE)
if not (same_constants(sh[0]) and int(sh[3]) == k and float(sh[4]) == zstep and float(sh[5]) == tstep
        and int(sh[6]) == len(ranges) and int(sh[7]) == ncells and float(sh[8]) == zlast):
    stop("the summary of sum_ranges_deg.py does not describe the lines M_lower: " + sh[0])
if float(ss[1]) != s or int(ss[2]) != sum(r[3] for r in ranges) or int(ss[3]) != sum(r[4] for r in ranges):
    stop(f"the summary line '{ss[0]}' of sum_ranges_deg.py differs from the sum of the lines M_lower, {s!r}")
if int(sc[1]) != nsq or sk[1] != code:
    stop("the summary of sum_ranges_deg.py names another number of squares or another code field")
Mbar = Fraction(s)

# ---- W
if not wrows:
    stop(f"no line W_lower with kappa={KAPPA!r} c={C!r}")
wvals = []
for no, h, m in wrows:
    v, vh = float(m[4]), float.fromhex(m[5])
    if not (math.isfinite(vh) and v == vh):
        stop(f"line {no}: the fields value={m[4]} and value_hex={m[5]} differ")
    wvals.append((Fraction(vh), m[3], h.split()[0][len("job="):], m[5]))
best = max(wvals, key=lambda t: t[0])
W = best[0]

# ---- B4 from final_bound_gaps.py
flags = [f for f, on in (("-I", sys.flags.isolated), ("-B", sys.flags.dont_write_bytecode)) if on]
r = subprocess.run([sys.executable, "-X", "utf8", *flags, "final_bound_gaps.py"], cwd=HERE, capture_output=True)
if r.returncode != 0:
    stop(f"final_bound_gaps.py ended with exit code {r.returncode}:\n" + r.stderr.decode("utf-8", "replace"))
out = r.stdout.decode("utf-8").strip().splitlines()
m4 = PAT_B4.fullmatch(out[-1]) if out else None
if m4 is None:
    stop("unexpected last line of final_bound_gaps.py: " + (out[-1] if out else "(no output)"))
B4 = Fraction(m4.group(1))

B5 = B4 + Mbar + W
mjob = mhead.split()[0][len("job="):]
print(f"B4 >= {m4.group(1)}   [final_bound_gaps.py]")
print(f"Mbar: {len(ranges)} lines M_lower kappa={KAPPA!r} c={C!r} h=2^-{k} zeta_cells={ncells} (step {zstep!r}, last "
      f"edge {zlast!r}) tstep={tstep!r} of job {mjob}; their ranges cover the {nsq} first squares 0..{nsq - 1} once, "
      f"and their code field equals the SHA-256 values of {', '.join(CODE_FILES)} in this folder")
print(f"Mbar >= {dec_dn(Mbar, 19)} = {s.hex()}   [the {len(ranges)} values added with a step to the next double below "
      f"after each addition, equal to the sum printed by sum_ranges_deg.py; exact sum of the {len(ranges)} doubles "
      f"{dec_dn(exact, 22)}]")
for v, grid, job, hx in wvals:
    print(f"W_lower {grid} [job {job}]: W >= {dec_dn(v, 19)} = {hx}")
print(f"W >= {dec_dn(W, 19)} = {best[3]}   [the largest of {len(wvals)} lines W_lower kappa={KAPPA!r} c={C!r}: "
      f"{best[1]}]")
print(f"beta >= B5 = B4 + Mbar + W in exact rational arithmetic >= {dec_dn(B5, 17)}")
print(f"rounded downward: B5 >= {dec_dn(B5, 7)} and B5 >= {dec_dn(B5, 4)}; Mbar >= {dec_dn(Mbar, 10)} and "
      f"W >= {dec_dn(W, 10)}")
