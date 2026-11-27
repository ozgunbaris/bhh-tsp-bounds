"""
Tests accept_m.py on synthetic job output, without the cluster.

The script builds a job standard output in the format of the bootstrap of cert/cluster/make_job.py and of
run_mind.py / sum_mind.py, with range values equal to the production values times (1 + 2e-7) rounded down to 25
digits and the production event counts, and a production log that adds made-up lines for the four ranges that were
not finished at the time of the snapshot.  Expected: case "pass" passes; case "below" (one range 1e-9 below
production) fails R5; case "events" (one event count changed) fails R4, and its R4 line names the range and the
difference ("r8 +1"); case "excess" (one range 1e-5 above) fails R6
(the total stays within the limits of R7 in both cases, because the other 15 ranges are 2e-7 above production).  Prints one line per case and "ALL PASS" when every case gives the expected rules.

usage: python3 test_accept.py <job file> <scratch directory>
"""
import io
import os
import re
import subprocess
import sys
from contextlib import redirect_stdout
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import accept_m as A  # noqa: E402

SNAP = os.path.join(HERE, "production_log_bhh-deg-c08_snapshot_2026-11-26T1336Z.txt")
GRID = A.GRID


def fake_prod(tmp):
    """the snapshot plus made-up production lines for the ranges 13..16 (test input only)"""
    text = open(SNAP).read()
    extra = []
    for r, (v, e) in zip(range(12, 16), [(9.1e-05, 1100000000), (9.2e-05, 1240000000), (9.3e-05, 1200000000),
                                          (9.4e-05, 950000000)]):
        a, b = A.CUTS[r], A.CUTS[r + 1] - 1
        extra.append(f"M_lower {GRID} first_squares={a}..{b} of 6528 threads=8 value={v!r} events={e} "
                     f"positive={e // 2} seconds=1 cpu_seconds=1 compile_seconds=1 completed={b - a + 1} code=x")
    p = os.path.join(tmp, "prod_fake.txt")
    with open(p, "w") as f:
        f.write(text + "\n".join(extra) + "\n")
    return p


def fake_job(tmp, jobf, prodf, mode):
    jtext = open(jobf).read()
    dig = jtext.splitlines()[0].split()[-1]
    prod = {}
    for ln in open(prodf):
        m = A.PROD.match(ln[ln.find("M_lower"):].strip()) if "M_lower kappa=0.54" in ln else None
        if m:
            prod[(int(m.group(2)), int(m.group(3)))] = (m.group(4), int(m.group(5)))
    import base64, hashlib, tarfile
    raw = base64.b64decode("".join(A.block(jtext, "local/src.b64").split()))
    sha = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for m in tar.getmembers():
            sha[m.name.split("/")[-1]] = hashlib.sha256(tar.extractfile(m).read()).hexdigest()
    code = ",".join(f"{f}:{sha[f]}" for f in ("mind_core.py", "run_mind.py", "tind_core.py", "t2_core.py"))
    out = ["bootstrap start 2026-11-27T06:00:00Z", "machine x86_64, python 3.12.16, reserved cores 32",
           f"source archive sha256 {dig}", "numpy 2.3.5, numba 0.62.1, llvmlite 0.45.1", "",
           "=== command: regress | start x", f"digest {A.MAC_DIGEST}", "REGRESSION EQUAL", "=== exit code 0 after 1 s | end x"]
    tot = Fraction(0)
    for r in range(16):
        a, b = A.CUTS[r], A.CUTS[r + 1] - 1
        P, E = prod[(a, b)]
        D = Fraction(float(P)) * (1 + Fraction(2, 10 ** 7))
        if mode == "below" and r == 3:
            D = Fraction(float(P)) * (1 - Fraction(1, 10 ** 9))
        if mode == "excess" and r == 5:
            D = Fraction(float(P)) * (1 + Fraction(1, 10 ** 5))
        if mode == "events" and r == 7:
            E += 1
        Ds = A.decimal_down(D)
        tot += Fraction(Ds)
        out += [f"=== command: run r{r + 1} | start x",
                f"RESULT label=r{r + 1} {GRID} first_squares={a}..{b} of 6528 value_exact_down={Ds} "
                f"value_double_down=0x1p-20 (=1e-06) events={E} positive={E // 2} failures=0 pairs=1 seconds=1 "
                f"cpu_seconds=1 compile_seconds=1 threads=32 code={code}", "=== exit code 0 after 1 s | end x"]
    out += ["=== command: sum | start x",
            f"SUM kappa=0.54 c=-0.08 h=2^-6 ranges=16 covered=6528 of 6528 total_exact_down={A.decimal_down(tot)} "
            f"total_double_down=0x1p-10 (=0.001) events=1 positive=1", "=== exit code 0 after 1 s | end x", "",
            "bootstrap end 2026-11-27T09:00:00Z, failed commands: 0"]
    p = os.path.join(tmp, f"job_{mode}.txt")
    with open(p, "w") as f:
        f.write("\n".join(out) + "\n")
    return p


def main(argv):
    jobf, tmp = argv[0], argv[1]
    os.makedirs(tmp, exist_ok=True)
    prodf = fake_prod(tmp)
    expect = {"pass": set(), "below": {"R5"}, "events": {"R4"}, "excess": {"R6"}}
    ok = True
    for mode, want in expect.items():
        jf = fake_job(tmp, jobf, prodf, mode)
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = A.main([jobf, jf, prodf])
        got = set(re.findall(r"^(R\d) FAIL", buf.getvalue(), re.M))
        good = got == want and ((rc == 0) == (not want))
        if mode == "events":
            # the R4 line names the range and the difference (near-tie procedure of accept_m.py)
            good &= "independent minus production: r8 +1;" in buf.getvalue()
        ok &= good
        print(f"case {mode}: failed rules {sorted(got)} (expected {sorted(want)}), exit code {rc}: "
              f"{'as expected' if good else 'UNEXPECTED'}")
    print("ALL PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
