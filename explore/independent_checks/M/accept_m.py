"""
Acceptance check of the cluster job bhh-indep-m (independent M program) against production job bhh-deg-c08.

  python3 accept_m.py <job file> <stdout of bhh-indep-m> <production log> [<production log> ...]
                      [--limit L] [--regress-digest D]

The production logs are the saved standard output of bhh-deg-c08 (or the snapshot
production_log_bhh-deg-c08_snapshot_2026-11-26T1336Z.txt together with a later log); every line
"M_lower kappa=0.54 c=-0.08 h=2^-6 zeta_cells=60 (step 0.005, last edge 0.3) tstep=0.005 first_squares=A..B of 6528
threads=.. value=V events=E positive=P ..." is a production range value.

Rules (all required; the script prints one line per rule and then "ACCEPTANCE PASS" or "ACCEPTANCE FAIL: ..."):
  R1  header: "source archive sha256 X" with X the digest in the first line of the job file, "reserved cores N"
      with N the cores of the job file, numpy 2.3.5, numba 0.62.1; 18 commands, each ending with "=== exit code 0";
      the last line ends with "failed commands: 0".
  R2  regress_mind.py prints "digest D" with D the Mac digest (default below) and "REGRESSION EQUAL".
  R3  exactly 16 RESULT lines, labels r1..r16, each with the grid text "kappa=0.54 c=-0.08 h=2^-6 zeta_cells=60
      (step 0.005, last edge 0.3) tstep=0.005", the production range first_squares=A..B of 6528 of its label,
      failures=0, and one common code field whose sha256 values equal those of the archive members mind_core.py,
      run_mind.py, tind_core.py and t2_core.py.
  R4  for every range: the independent event count equals production's event count of the same range.  The two
      programs' radii differ by up to 547 units in the last place (review MW-fast, 20,000 cells), so a decision
      within that distance of a tie can differ without an error in either program; this was not observed in
      25 test grids (all event counts equal).  On a failure the script prints the difference of every range; a
      difference of a few events needs a comparison of the cells of the affected first squares (radii, count
      limits and the near-tie margin of the cells whose usability differs) before the run is rejected or used:
      diagnose_m.py <grid> <ia0> <ia1> --prod finds the first squares with different counts and lists their cells
      within 1e-12 of a change of usability, with production's status for each.
  R5  for every range: Fraction(D) >= Fraction(P), with D the decimal value_exact_down of the RESULT line (a lower
      bound of the exact independent value) and P the production double (repr); a failure needs a cell-level
      explanation before the values are used.
  R6  for every range: (D - P)/P <= L in exact rational arithmetic (upper-side limit, default L below).
      L = 3e-6 is a calibration margin, not a bound derived from rounding: for c < 0 the two programs enclose the
      size integrals G_n by different methods (production's enclosure is looser, as its g_bounds docstring
      documents), so their difference does not follow from rounding alone.  The largest excess observed was
      9.7e-7 (25 test grids and ranges), and 3.5e-8 to 6.2e-7 on the 9 of 12 tested ranges of the production grid
      that have a positive value; L is 3.1 times the largest.  For comparison, the rounding of the independent sums alone moves a range value by at
      most 2 (205 bins + 60 levels + 4) x 2^-52 = 1.2e-13 relative (test_sum_ref.py, rule G3).  35 of the 42
      mutants of the review failed R4, R5 or R6 on the regression sums; the other 7 change one enclosure or one
      rounding direction by about its width (job_review/MW-fast/M/logs/mutants.tsv).  A failure of R6 does not
      show that either value is wrong; like R5 it needs a cell-level explanation before the values are used.
  R7  the SUM line of sum_mind.py: ranges=16 covered=6528 of 6528, total_exact_down T with T equal to the 25-digit
      rounding down of the exact sum of the 16 values D, T >= sum of the 16 production values, and
      (T - sum P)/(sum P) <= L.
For information only: positive counts (the independent program counts more positive cells, because its bounds of
the size integrals are tighter), seconds per range, and the excess per range.
"""
import base64
import hashlib
import io
import json
import re
import sys
import tarfile
from fractions import Fraction

LIMIT = Fraction(3, 10 ** 6)
MAC_DIGEST = "03bb7518468ef97835624d4bfb460be4afc8aeac0b48aa135a6f0b6f6f1a0e4f"
CUTS = [0, 230, 529, 877, 1166, 1499, 1750, 2031, 2316, 2629, 2948, 3297, 3690, 4065, 4561, 5223, 6528]
GRID = "kappa=0.54 c=-0.08 h=2^-6 zeta_cells=60 (step 0.005, last edge 0.3) tstep=0.005"
RES = re.compile(r"RESULT label=(\S+) (kappa=\S+ c=\S+ h=2\^-\d+ zeta_cells=\d+ \(step \S+, last edge \S+\) tstep=\S+) "
                 r"first_squares=(\d+)\.\.(\d+) of (\d+) value_exact_down=(\S+) value_double_down=(\S+) \(=(\S+)\) "
                 r"events=(\d+) positive=(\d+) failures=(\d+) pairs=(\d+) seconds=(\d+) cpu_seconds=(\d+) "
                 r"compile_seconds=(\d+) threads=(\d+) code=(\S+)\s*$")
PROD = re.compile(r"M_lower (kappa=0\.54 c=-0\.08 h=2\^-6 zeta_cells=60 \(step 0\.005, last edge 0\.3\) tstep=0\.005) "
                  r"first_squares=(\d+)\.\.(\d+) of 6528 threads=\d+ value=(\S+) events=(\d+) positive=(\d+) ")
SUM = re.compile(r"SUM kappa=0\.54 c=-0\.08 h=2\^-6 ranges=(\d+) covered=(\d+) of (\d+) total_exact_down=(\S+) ")


def decimal_down(F, digits=25):
    e = 0
    while F * Fraction(10) ** (-e) >= 1:
        e += 1
    while F * Fraction(10) ** (-e) < Fraction(1, 10):
        e -= 1
    q = F * Fraction(10) ** (digits - e)
    m = q.numerator // q.denominator
    s = str(m).rjust(digits, "0")
    return "0." + "0" * (-e) + s if e <= 0 else s[:e] + "." + s[e:]


def block(text, dest):
    i = text.index(f'destination = "{dest}"')
    j = text.index("<<EOF", i) + len("<<EOF")
    k = text.index("\nEOF", j)
    return text[j:k]


def main(argv):
    limit = LIMIT
    digest = MAC_DIGEST
    args = []
    i = 0
    while i < len(argv):
        if argv[i] == "--limit":
            limit = Fraction(argv[i + 1])
            i += 2
        elif argv[i] == "--regress-digest":
            digest = argv[i + 1]
            i += 2
        else:
            args.append(argv[i])
            i += 1
    jobf, out, prods = args[0], args[1], args[2:]
    fails = []

    def rule(name, ok, text):
        print(f"{name} {'pass' if ok else 'FAIL'}: {text}")
        if not ok:
            fails.append(name)
    jtext = open(jobf).read()
    jdig = jtext.splitlines()[0].split()[-1]
    cores = int(re.search(r"\n\s+cores\s+=\s+(\d+)", jtext).group(1))
    ncmd = len(json.loads(block(jtext, "local/commands.json")))
    raw = base64.b64decode("".join(block(jtext, "local/src.b64").split()))
    member_sha = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for m in tar.getmembers():
            member_sha[m.name.split("/")[-1]] = hashlib.sha256(tar.extractfile(m).read()).hexdigest()
    lines = open(out).read().splitlines()
    text = "\n".join(lines)
    exits = re.findall(r"=== exit code (-?\d+)", text)
    ok1 = (f"source archive sha256 {jdig}" in text and f"reserved cores {cores}" in text
           and "numpy 2.3.5, numba 0.62.1" in text and len(exits) == ncmd and all(e == "0" for e in exits)
           and lines and lines[-1].rstrip().endswith("failed commands: 0"))
    rule("R1", ok1, f"archive {jdig[:16]}..., cores {cores}, {len(exits)} of {ncmd} commands ended, exit codes "
         f"{sorted(set(exits))}")
    dg = re.findall(r"^digest (\S+)", text, re.M)
    rule("R2", dg == [digest] and "REGRESSION EQUAL" in text, f"digest {dg} (expected {digest[:16]}...)")
    res = {}
    for ln in lines:
        m = RES.match(ln.strip())
        if m:
            res[m.group(1)] = m.groups()
    ok3 = len(res) == 16
    codes = set()
    for r in range(16):
        g = res.get(f"r{r + 1}")
        if g is None:
            ok3 = False
            continue
        a, b = CUTS[r], CUTS[r + 1] - 1
        ok3 &= g[1] == GRID and int(g[2]) == a and int(g[3]) == b and g[4] == "6528" and g[10] == "0"
        codes.add(g[16])
    code_ok = False
    if len(codes) == 1:
        fields = dict(x.split(":") for x in codes.pop().split(","))
        code_ok = all(member_sha.get(f) == h for f, h in fields.items()) and len(fields) == 4
    rule("R3", ok3 and code_ok, f"{len(res)} RESULT lines; grid, ranges and failures {'as required' if ok3 else 'WRONG'}; "
         f"code field {'equals the archive' if code_ok else 'DIFFERS FROM THE ARCHIVE OR IS NOT UNIQUE'}")
    prod = {}
    for fn in prods:
        for ln in open(fn):
            j = ln.find("M_lower kappa=0.54")
            if j < 0:
                continue
            m = PROD.match(ln[j:].strip())
            if m:
                prod[(int(m.group(2)), int(m.group(3)))] = (m.group(4), int(m.group(5)), int(m.group(6)))
    ok4 = ok5 = ok6 = True
    sumP = Fraction(0)
    sumD = Fraction(0)
    nprod = 0
    for r in range(16):
        a, b = CUTS[r], CUTS[r + 1] - 1
        g = res.get(f"r{r + 1}")
        p = prod.get((a, b))
        if g is None or p is None:
            print(f"  range r{r + 1} {a}..{b}: {'no independent line' if g is None else ''} "
                  f"{'no production line' if p is None else ''}")
            ok4 = ok5 = ok6 = False
            continue
        nprod += 1
        D = Fraction(g[5])
        P = Fraction(float(p[0]))
        sumP += P
        sumD += D
        ev_ok = int(g[8]) == p[1]
        ge = D >= P
        ex = (D - P) / P
        lim_ok = ex <= limit
        ok4 &= ev_ok
        ok5 &= ge
        ok6 &= lim_ok
        print(f"  r{r + 1} {a}..{b}: indep {g[5]} prod {p[0]} excess {float(ex):.3e} events {g[8]}/{p[1]} "
              f"{'equal' if ev_ok else 'DIFFERENT'} positive {g[9]}/{p[2]} seconds {g[12]}")
    diffs = []
    for r in range(16):
        a, b = CUTS[r], CUTS[r + 1] - 1
        g = res.get(f"r{r + 1}")
        p = prod.get((a, b))
        if g is not None and p is not None and int(g[8]) != p[1]:
            diffs.append(f"r{r + 1} {int(g[8]) - p[1]:+d}")
    rule("R4", ok4 and nprod == 16, f"event counts equal in {nprod if ok4 else 'not all'} of 16 ranges" +
         (f"; independent minus production: {', '.join(diffs)}; compare the cells of the first squares of these "
          f"ranges with diagnose_m.py before rejecting or using the run (near ties, see the docstring)"
          if diffs else ""))
    rule("R5", ok5 and nprod == 16, "independent value >= production value in every range (exact)")
    rule("R6", ok6 and nprod == 16, f"(indep - prod)/prod <= {float(limit):.1e} in every range (exact)")
    sm = None
    for ln in lines:
        m = SUM.match(ln.strip())
        if m:
            sm = m.groups()
    ok7 = False
    if sm is not None and nprod == 16:
        T = Fraction(sm[3])
        ok7 = (sm[0] == "16" and sm[1] == "6528" and sm[2] == "6528" and sm[3] == decimal_down(sumD)
               and T >= sumP and (T - sumP) / sumP <= limit)
        print(f"  total indep {sm[3]} prod sum {decimal_down(sumP)} excess {float((T - sumP) / sumP):.3e}")
    rule("R7", ok7, f"SUM line {'consistent' if ok7 else 'missing or inconsistent'}")
    if fails:
        print("ACCEPTANCE FAIL: " + ", ".join(fails))
        return 3
    print("ACCEPTANCE PASS: R1 to R7")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
