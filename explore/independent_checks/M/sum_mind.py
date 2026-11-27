"""
Adds the RESULT lines of run_mind.py for disjoint ranges of first squares.

  python3 sum_mind.py <kappa> <c> <k> <zeta_step> <tstep> [<log file> ...]

Reads the named files (default: results/mind_log.txt next to this file); a file may be a log of run_mind.py or the
saved standard output of a cluster job.  It takes the RESULT lines with these constants, the side 2^-k, the level
step and the bin step (for c = 0 the bin step is not compared); identical lines count once.  Checks (each failure
stops with exit code 1): every line has failures=0; all lines carry the same code field; all lines have the same
number of squares and level cells; the ranges are pairwise disjoint and lie in the list.  The sum of the values
value_exact_down (each a 25-digit decimal rounded down from the exact rational value of its range) is formed in
exact rational arithmetic, so the printed total is a lower bound of the exact sum.  When the ranges cover all first
squares the total is a lower bound of Mbar and the exit code is 0; when they leave a gap it is still a lower bound
(every first square adds a nonnegative amount) and the exit code is 4.

Output: one line per range ("RANGE a..b value=D events=E positive=P seconds=W"), then
"SUM kappa=.. c=.. h=2^-k ranges=R covered=C of n total_exact_down=T total_double_down=H (=X) events=E positive=P"
with T the exact total rounded down to 25 significant decimals and H the largest double <= the exact total.
"""
import os
import re
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

PAT = re.compile(r"RESULT label=(\S+) kappa=(\S+) c=(\S+) h=2\^-(\d+) zeta_cells=(\d+) \(step (\S+), last edge (\S+)\) "
                 r"tstep=(\S+) first_squares=(\d+)\.\.(\d+) of (\d+) value_exact_down=(\S+) "
                 r"value_double_down=(\S+) \(=(\S+)\) events=(\d+) positive=(\d+) failures=(\d+) pairs=(\d+) "
                 r"seconds=(\d+) cpu_seconds=(\d+) compile_seconds=(\d+) threads=(\d+) code=(\S+)\s*$")


def floor_double(F):
    import numpy as np
    x = float(F)
    while Fraction(x) > F:
        x = float(np.nextafter(x, -np.inf))
    while Fraction(float(np.nextafter(x, np.inf))) <= F:
        x = float(np.nextafter(x, np.inf))
    return x


def decimal_down(F, digits=25):
    if F <= 0:
        return "0"
    e = 0
    while F * Fraction(10) ** (-e) >= 1:
        e += 1
    while F * Fraction(10) ** (-e) < Fraction(1, 10):
        e -= 1
    q = F * Fraction(10) ** (digits - e)
    m = q.numerator // q.denominator
    s = str(m).rjust(digits, "0")
    return "0." + "0" * (-e) + s if e <= 0 else s[:e] + "." + s[e:]


def parse(files, kappa, c, k, zs, ts):
    lines = {}
    for fn in files:
        for raw in open(fn):
            i = raw.find("RESULT label=")
            if i < 0:
                continue
            m = PAT.match(raw[i:].strip())
            if not m:
                continue
            g = m.groups()
            if (float(g[1]) != kappa or float(g[2]) != c or int(g[3]) != k or float(g[5]) != zs
                    or (c < 0 and float(g[7]) != ts)):
                continue
            key = raw[i:].strip()
            lines[key] = g
    return list(lines.values())


def main(argv):
    if len(argv) < 5:
        print(__doc__)
        return 2
    kappa, c, k, zs, ts = float(argv[0]), float(argv[1]), int(argv[2]), float(argv[3]), float(argv[4])
    files = argv[5:] or [os.path.join(HERE, "results", "mind_log.txt")]
    rows = parse(files, kappa, c, k, zs, ts)
    if not rows:
        print("sum_mind.py: no RESULT line with these constants")
        return 1
    codes = {g[22] for g in rows}
    if len(codes) != 1:
        print("sum_mind.py: the lines carry different code fields: " + " | ".join(sorted(codes)))
        return 1
    ns = {int(g[10]) for g in rows}
    zc = {int(g[4]) for g in rows}
    if len(ns) != 1 or len(zc) != 1:
        print("sum_mind.py: the lines have different square lists or level cells")
        return 1
    n = ns.pop()
    for g in rows:
        if int(g[16]) != 0:
            print(f"sum_mind.py: range {g[8]}..{g[9]} reports failures={g[16]}")
            return 1
    rows.sort(key=lambda g: int(g[8]))
    covered = 0
    last = -1
    tot = Fraction(0)
    ev = 0
    po = 0
    for g in rows:
        a, b = int(g[8]), int(g[9])
        if a <= last or b >= n or a > b:
            print(f"sum_mind.py: range {a}..{b} overlaps another range or leaves the list of {n} squares")
            return 1
        last = b
        covered += b - a + 1
        tot += Fraction(g[11])
        ev += int(g[14])
        po += int(g[15])
        print(f"RANGE {a}..{b} value={g[11]} events={g[14]} positive={g[15]} seconds={g[18]}")
    H = floor_double(tot)
    print(f"SUM kappa={kappa!r} c={c!r} h=2^-{k} ranges={len(rows)} covered={covered} of {n} "
          f"total_exact_down={decimal_down(tot)} total_double_down={H.hex()} (={H!r}) events={ev} positive={po}")
    if covered < n:
        print(f"sum_mind.py: the ranges leave {n - covered} first squares out; the total is still a lower bound")
        return 4
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
