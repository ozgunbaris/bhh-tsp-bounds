"""
Adds the values of runs of run_claim.py on disjoint ranges of first squares and prints a lower bound of E°[C(o)].

  python3 sum_claim.py <mode> <kappa> <c> <k> <zeta_step> <tstep> <b0> [expect_code=<code field>] [--partial] [<log> ...]

The script reads the named files (default: results/claim_log.txt, or claim_log.txt when the folder results does not
exist); a file may be a log of run_claim.py or the saved standard output of a cluster job (lines may carry a prefix
before "claim_lower mode=", as the job prints them).  It takes the lines of run_claim.py with this mode, these constants,
the side 2^-k, the level step, the bin step and b0; identical lines count once.

Checks; each failure stops the script with a message and exit code 1 (no value is printed):
  - every value is a finite double >= -1e-300 (a range without a positive cell gives a negative subnormal such as
    -5e-324 through the downward rounding of claim_lower; such a value is added as it is, with a note);
  - every line reports as many completed first squares as its range holds;
  - all lines carry the same SHA-256 values of the five code files, and these equal the values of the files of this
    folder or the field given by expect_code=;
  - all lines have the same list of squares and the same level cells;
  - the ranges of first squares are pairwise disjoint and lie in the list.
The sum is formed in exact rational arithmetic (fractions.Fraction) from the logged doubles and rounded downward to a
double; the script checks that the double does not exceed the exact sum.  When the ranges cover all first squares, the
printed value is a lower bound of E°[C(o)] for the claim of the mode and the exit code is 0.  When they leave a gap,
the script prints no final value and exits with code 4; with --partial it prints the sum of the covered ranges, which is
still a lower bound (every first square adds a nonnegative amount), labelled PARTIAL, and exits with code 4.
"""
import sys, os, re, math, hashlib
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CODE_FILES = ("verified_claim.py", "verified_deg.py", "verified.py", "verified_ext.py", "verified_union.py")
NEG_LIMIT = -1e-300
PAT = re.compile(r'claim_lower mode=(\d) kappa=(\S+) c=(\S+) h=2\^-(\d+) zeta_cells=(\d+) \(step (\S+), last edge (\S+)\) '
                 r'tstep=(\S+) b0=(\d+) first_squares=(\d+)\.\.(\d+) of (\d+) threads=\d+ value=(\S+) events=(\d+) '
                 r'positive=(\d+) boxes=(\d+) positive_boxes=(\d+) seconds=(\d+) cpu_seconds=(\d+) '
                 r'compile_seconds=(\d+) completed=(\d+) code=(\S+)\s*$')


def local_code():
    parts = []
    for f in CODE_FILES:
        p = os.path.join(HERE, f)
        if not os.path.isfile(p):
            return None
        with open(p, 'rb') as fh:
            parts.append(f + ':' + hashlib.sha256(fh.read()).hexdigest())
    return ','.join(parts)


def round_down(q):
    """the largest double <= the rational q"""
    d = float(q)
    while Fraction(d) > q:
        d = math.nextafter(d, -math.inf)
    return d


def main(argv):
    if len(argv) < 7:
        print(__doc__)
        return 2
    try:
        mode = int(argv[0]); kappa = float(argv[1]); c = float(argv[2]); k = int(argv[3]); zs = float(argv[4])
        ts = float(argv[5]); b0 = int(argv[6])
    except ValueError:
        sys.exit('an argument is not a number')
    expect = None
    partial = False
    files = []
    for a in argv[7:]:
        if a.startswith('expect_code='):
            expect = a[len('expect_code='):]
            if not expect:
                sys.exit('expect_code= needs the code field of a line of run_claim.py')
        elif a == '--partial':
            partial = True
        else:
            files.append(a)
    if not files:
        d = os.path.join(HERE, 'results')
        files = [os.path.join(d, 'claim_log.txt') if os.path.isdir(d) else os.path.join(HERE, 'claim_log.txt')]
    rows = set()
    for fn in files:
        try:
            fh = open(fn)
        except OSError as e:
            sys.exit('cannot read %s: %s' % (fn, e))
        with fh:
            for line in fh:
                i = line.find('claim_lower mode=')
                if i < 0:
                    continue
                m = PAT.match(line[i:])
                if not m:
                    sys.exit('a line that contains "claim_lower mode=" does not have the format of run_claim.py:\n  %s'
                             % line.strip()[:300])
                if (int(m.group(1)) != mode or float(m.group(2)) != kappa or float(m.group(3)) != c
                        or int(m.group(4)) != k or float(m.group(6)) != zs or int(m.group(9)) != b0):
                    continue
                if c < 0.0 and float(m.group(8)) != ts:
                    continue
                # first, last, number of squares, level cells, last edge, value text, events, boxes, cpu, completed, code
                rows.add((int(m.group(10)), int(m.group(11)), int(m.group(12)), int(m.group(5)), float(m.group(7)),
                          m.group(13), int(m.group(14)), int(m.group(16)), int(m.group(19)), int(m.group(21)),
                          m.group(22)))
    if not rows:
        sys.exit('no line of the logs matches')
    rows = sorted(rows)
    tiny = []
    for r in rows:
        try:
            v = float(r[5])
        except ValueError:
            sys.exit('first squares %d..%d: the value %s is not a number' % (r[0], r[1], r[5]))
        if not (math.isfinite(v) and v >= NEG_LIMIT):
            sys.exit('first squares %d..%d: the value %s is not a finite number >= %r' % (r[0], r[1], r[5], NEG_LIMIT))
        if v < 0.0:
            tiny.append(r)
        if not (0 <= r[0] <= r[1] < r[2]):
            sys.exit('first squares %d..%d: the range does not lie in the list of %d squares' % (r[0], r[1], r[2]))
        if r[9] != r[1] - r[0] + 1:
            sys.exit('first squares %d..%d: %d completed first squares instead of %d' % (r[0], r[1], r[9], r[1] - r[0] + 1))
    codes = sorted(set(r[10] for r in rows))
    if len(codes) != 1:
        sys.exit('the lines carry %d different sets of SHA-256 values of the code:\n  %s' % (len(codes), '\n  '.join(codes)))
    if expect is not None:
        ref, where = expect, 'the code field given by expect_code='
    else:
        ref, where = local_code(), 'the SHA-256 values of the code files in ' + HERE
        if ref is None:
            sys.exit('a code file of %s is missing; give the expected code field with expect_code=' % HERE)
    if codes[0] != ref:
        sys.exit('the code field of the lines differs from %s:\n  lines:     %s\n  reference: %s' % (where, codes[0], ref))
    ncell = rows[0][2]
    if any(r[2] != ncell or r[3] != rows[0][3] or r[4] != rows[0][4] for r in rows):
        sys.exit('the lines do not have the same list of squares or the same level cells')
    pos = 0
    gap = False
    for r in rows:
        if r[0] < pos:
            sys.exit('ranges overlap at first square %d' % r[0])
        if r[0] > pos:
            gap = True
        pos = r[1] + 1
    if pos != ncell:
        gap = True
    exact = sum((Fraction(float(r[5])) for r in rows), Fraction(0))
    s = round_down(exact)
    if not (Fraction(s) <= exact):
        sys.exit('internal error: the rounded sum exceeds the exact sum')
    names = {0: 'M (phase-1 rule)', 1: 'Mfc.5t', 2: 'Mft'}
    print('mode=%d (%s) kappa=%r c=%r h=2^-%d step=%r tstep=%r b0=%d: %d ranges, level cells %d up to %r'
          % (mode, names[mode], kappa, c, k, zs, ts, b0, len(rows), rows[0][3], rows[0][4]))
    for r in rows:
        print('   first squares %d..%d  value=%s  events=%d  boxes=%d  cpu_seconds=%d' % (r[0], r[1], r[5], r[6], r[7], r[8]))
    for r in tiny:
        print('note: first squares %d..%d: the value %s is negative and at least %r (downward rounding of a sum without '
              'positive cells); it is added as it is' % (r[0], r[1], r[5], NEG_LIMIT))
    print('code of the lines: %s (equals %s)' % (codes[0], where))
    print('events %d  boxes %d  cpu_seconds %d' % (sum(r[6] for r in rows), sum(r[7] for r in rows), sum(r[8] for r in rows)))
    if not gap:
        print('the ranges cover all %d first squares' % ncell)
        print('LOWER BOUND of E°[C(o)] (exact rational sum of the logged doubles, rounded downward): %r' % s)
        return 0
    covered = sum(r[1] - r[0] + 1 for r in rows)
    print('the ranges cover %d of the %d first squares' % (covered, ncell))
    if partial:
        print('PARTIAL lower bound (sum of the covered ranges, rounded downward): %r' % s)
    else:
        print('no final value: the ranges leave a gap (use --partial for the sum of the covered ranges)')
    return 4


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
