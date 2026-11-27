"""
Adds the values of runs of run_deg.py on disjoint ranges of first squares.

  python3 sum_ranges_deg.py <kappa> <c> <k> <zeta_step> <tstep> [expect_code=<code field>] [<log file> ...]

The script reads the named files (default: results/deg_log.txt in this folder, or deg_log.txt in this folder when
the folder results does not exist).  A file may be the log of run_deg.py or the saved standard output of a cluster
job.  The script takes the lines of run_deg.py with these constants, the side 2^-k, the level step and the bin step
(for c = 0 the bin step of the line is ignored); identical lines count once.  Lines that begin with "M_lower kappa="
but do not match the format of cert/run_deg.py (for example the lines of explore/deg_impl/run_deg.py, which lack the
fields completed= and code=) are ignored and counted in a note.

Checks; each failure stops the script with a message and exit code 1:
  - every value is a finite double >= -1e-300 (correction F3 of explore/deg_rev_code/REPORT.md).  M_lower adds the
    parts of its range with a step to the next double below after every addition, so a range without a positive
    cell gives a negative subnormal value such as -5e-324 or -1e-323.  Such a value is a valid lower bound; it is
    added as it is and listed in a note.  A value below -1e-300 cannot arise in this way and stops the script;
  - every line reports as many completed first squares as its range holds (correction F1);
  - all lines carry the same SHA-256 values of verified_deg.py and of the cert files it imports (correction F3);
  - these values equal the reference: the SHA-256 values of the code files in this folder, or the code field given
    by expect_code=<code field> (the text after "code=" in a line of run_deg.py);
  - all lines have the same list of squares and the same level cells;
  - the ranges of first squares are pairwise disjoint and lie in the list.
The script adds the values with a step to the next double below after every addition, so the printed sum is a lower
bound of the exact sum of the logged doubles; it checks this inequality in rational arithmetic.  When the ranges
cover all first squares, the sum is a lower bound of Mbar and the exit code is 0.  When they leave a gap, the sum is
still a lower bound of Mbar (every first square adds a nonnegative amount), and the script prints it with a note and
exits with code 4.

Production copy of explore/deg_impl/sum_ranges.py with the correction F3; the summation is unchanged.
"""
import sys, os, re, math, hashlib
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CODE_FILES = ("verified_deg.py", "verified.py", "verified_ext.py", "verified_union.py")
NEG_LIMIT = -1e-300       # smallest value accepted; see the docstring
PAT = re.compile(r'M_lower kappa=(\S+) c=(\S+) h=2\^-(\d+) zeta_cells=(\d+) \(step (\S+), last edge (\S+)\) tstep=(\S+) '
                 r'first_squares=(\d+)\.\.(\d+) of (\d+) threads=\d+ value=(\S+) events=(\d+) positive=(\d+) '
                 r'seconds=(\d+) cpu_seconds=(\d+) compile_seconds=(\d+) completed=(\d+) code=(\S+)\s*$')


def local_code():
    """The code field that run_deg.py would write for the files of this folder (None if a file is missing)."""
    parts = []
    for f in CODE_FILES:
        p = os.path.join(HERE, f)
        if not os.path.isfile(p):
            return None
        with open(p, 'rb') as fh:
            parts.append(f + ':' + hashlib.sha256(fh.read()).hexdigest())
    return ','.join(parts)


def main(argv):
    if len(argv) < 5:
        sys.exit('usage: python3 sum_ranges_deg.py <kappa> <c> <k> <zeta_step> <tstep> [expect_code=<code field>] [<log file> ...]')
    try:
        kappa = float(argv[0]); c = float(argv[1]); k = int(argv[2]); zs = float(argv[3]); ts = float(argv[4])
    except ValueError:
        sys.exit('an argument is not a number')
    expect = None
    files = []
    for a in argv[5:]:
        if a.startswith('expect_code='):
            expect = a[len('expect_code='):]
            if not expect:
                sys.exit('expect_code= needs the code field of a line of run_deg.py')
        else:
            files.append(a)
    if not files:
        d = os.path.join(HERE, 'results')
        files = [os.path.join(d, 'deg_log.txt') if os.path.isdir(d) else os.path.join(HERE, 'deg_log.txt')]
    rows = set()
    other = 0
    for fn in files:
        try:
            fh = open(fn)
        except OSError as e:
            sys.exit('cannot read %s: %s' % (fn, e))
        with fh:
            for line in fh:
                m = PAT.match(line)
                if not m:
                    if line.startswith('M_lower kappa=') and ' h=2^-' in line:
                        other += 1
                    continue
                if float(m.group(1)) != kappa or float(m.group(2)) != c or int(m.group(3)) != k or float(m.group(5)) != zs:
                    continue
                if c < 0.0 and float(m.group(7)) != ts:
                    continue
                # (first, last, number of squares, level cells, last edge, value as written, events, cpu seconds,
                #  completed squares, code field)
                rows.add((int(m.group(8)), int(m.group(9)), int(m.group(10)), int(m.group(4)), float(m.group(6)),
                          m.group(11), int(m.group(12)), int(m.group(15)), int(m.group(17)), m.group(18)))
    if other:
        print('note: %d line(s) that begin with "M_lower kappa=" but do not match the format of cert/run_deg.py '
              'were ignored' % other)
    if not rows:
        sys.exit('no line of the log matches')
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
        if r[8] != r[1] - r[0] + 1:
            sys.exit('first squares %d..%d: %d completed first squares instead of %d' % (r[0], r[1], r[8], r[1] - r[0] + 1))
    codes = sorted(set(r[9] for r in rows))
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
    s = 0.0
    for r in rows:
        s = math.nextafter(s + float(r[5]), -math.inf)
    exact = sum((Fraction(float(r[5])) for r in rows), Fraction(0))
    if not (Fraction(s) <= exact):
        sys.exit('the rounded sum %r exceeds the exact sum of the logged doubles' % s)
    print('kappa=%r c=%r h=2^-%d step=%r tstep=%r: %d ranges, level cells %d up to %r' % (kappa, c, k, zs, ts, len(rows), rows[0][3], rows[0][4]))
    for r in rows:
        print('   first squares %d..%d  value=%s  events=%d  cpu_seconds=%d' % (r[0], r[1], r[5], r[6], r[7]))
    for r in tiny:
        print('note: first squares %d..%d: the value %s is negative and at least %r; it comes from the downward rounding '
              'of a sum without positive cells and is added as it is' % (r[0], r[1], r[5], NEG_LIMIT))
    print('sum, rounded downward: %r   events %d   cpu_seconds %d' % (s, sum(r[6] for r in rows), sum(r[7] for r in rows)))
    print('the rounded sum lies below the exact sum of the logged doubles (rational arithmetic, %.17g)' % float(exact))
    print('code of the lines: %s' % codes[0])
    print('the code field of the lines equals %s' % where)
    if not gap:
        print('the ranges cover all %d first squares' % ncell)
        return 0
    print('NOTE: the ranges do not cover all %d first squares; the sum is a lower bound of a part' % ncell)
    return 4


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
