"""
Test of accept_w.py: every value comparison with production must be two-sided (|W_indep - W_prod| <= 2e-7 W_prod).

Job logs are assembled in the format of the cluster bootstrap (header, "=== command: ... | start", "=== exit code 0
after ... s", "bootstrap end ..., failed commands: 0") from these parts:
  G2 cases: the production line of grid 2 from the production snapshot, the Mac output of regress_w.py
            (logs/regress_w_mac.log) and a main line "W_indep ..." with the counters of grid 2 and a chosen exact value;
  E cases:  real outputs of the program on the grid kappa=0.54 c=-0.08 n=10 q=2 s=2 (0.12, 2.0, 1.03), unmodified
            (logs/regress_w_mac.log, logs/acceptcheck/base_n10.out) and with the mutant m37 of the review, which drops
            the orbit factor (logs/acceptcheck/m37_regress.out, logs/acceptcheck/m37_n10.out; mutcheck/make_mutants.py),
            against a production line written from the production double and counters of that grid in
            logs/prod_small.jsonl (production V4_core through its interface).
Each case has an expected verdict of accept_w.py; the test passes when every verdict is as expected.  With --old
PATH the verdicts of another accept_w.py (for example the previous one-sided version, sha256 76fd2a5187e3f44e...) are
printed for comparison; they do not enter the result.  The assembled logs are written to logs/acceptcheck/.
usage: python3 -I -B test_accept_w.py [--old PATH]
"""
import contextlib
import io
import json
import math
import os
import subprocess
import sys
from decimal import Decimal, getcontext, ROUND_FLOOR
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import accept_w                                     # noqa: E402

LOGS = os.path.join(HERE, "logs")
OUT = os.path.join(LOGS, "acceptcheck")
PROD_SNAPSHOT = os.path.join(HERE, "production_log_bhh-g4j-c08_snapshot_2026-11-26T1336Z.txt")
ARCHIVE = "743e8fe9d298fd9086337315ca02793581636de948290c6327045afbeb8a1ba4"
WDIR = "../explore/independent_checks/W"


def dec_down(F, digits=30):
    ctx = getcontext().copy()
    ctx.prec = digits
    ctx.rounding = ROUND_FLOOR
    return str(ctx.divide(Decimal(F.numerator), Decimal(F.denominator)))


def double_down(F):
    x = float(F)
    if Fraction(x) > F:
        x = math.nextafter(x, -math.inf)
    return x


def job_log(cores, blocks):
    out = ["bootstrap start 2026-11-27T10:00:00Z", f"machine x86_64, python 3.12.16, reserved cores {cores}",
           f"source archive sha256 {ARCHIVE}", "numpy 2.3.5, numba 0.62.1, llvmlite 0.45.1", ""]
    for cmd, lines in blocks:
        out.append(f"=== command: {cmd} | start 2026-11-27T10:00:00Z")
        out += lines
        out.append("=== exit code 0 after 1 s | end 2026-11-27T10:00:01Z")
        out.append("")
    out.append("disk at end: free 500.0 GB")
    out.append("bootstrap end 2026-11-27T10:00:01Z, failed commands: 0")
    return "\n".join(out) + "\n"


def lines_of(path):
    return open(path).read().splitlines()


def main_line_grid2(F):
    d = double_down(Fraction(Decimal(dec_down(F))))
    return ("W_indep kappa=0.54 c=-0.08 h=1/100 q=4 s=2 size_intervals=232 (first edge 0.08, ratio 1.015, last edge "
            "2.530532) threads=32 squares=12484 rows=3121 units=132206 coarse_cells=17520637 positive=17493392 "
            "fine_cells=4333191587 volume=1.345988 volume_count=551316809108 union_cases=[0, 4, 1004225, 9225, 4252458, 0] "
            f"value_decimal_down={dec_down(F)} value_double_down={d!r} value_hex={d.hex()} seconds=4000.0 "
            "cpu_seconds=120000.0 compile_seconds=20 label=grid2")


def run_new(args):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = accept_w.main(args)
    return code, buf.getvalue()


def run_old(path, args):
    r = subprocess.run([sys.executable, "-I", "-B", path] + args, capture_output=True, text=True)
    return r.returncode, r.stdout


def main(argv):
    old = argv[argv.index("--old") + 1] if "--old" in argv else None
    os.makedirs(OUT, exist_ok=True)
    reg_mac = lines_of(os.path.join(LOGS, "regress_w_mac.log"))
    reg_m37 = lines_of(os.path.join(OUT, "m37_regress.out"))
    count2 = ["W_indep_counts kappa=0.54 c=-0.08 h=1/100 q=4 s=2 squares=12484 rows=3121 coarse_cells=17520637 "
              "fine_cells=4333191587 volume=1.345988 volume_count=551316809108 seconds=40.0 cpu_seconds=40.0"]
    prog2 = ["PROGRESS chunk 40/40 units 3305 coarse_cells 17520637 positive 17493392 fine_cells 4333191587 elapsed 4000 s"]
    pline2 = [l for l in lines_of(PROD_SNAPSHOT) if l.startswith("W_lower") and "h=1/100 q=4 s=2 size_intervals=232" in l]
    assert len(pline2) == 1
    V2 = Fraction(float.fromhex(accept_w.field(pline2[0], "value_hex")))
    cmd_reg = f"{WDIR}/regress_w.py"
    cmd_cnt2 = f"{WDIR}/run_w.py 0.54 -0.08 100 4 2 0.08 2.5 1.015 --count-only"
    cmd_main2 = f"{WDIR}/run_w.py 0.54 -0.08 100 4 2 0.08 2.5 1.015 --chunks 40 --expect-prod 0x1.fad1be92ad000p-13 --limit 2e-7 --label grid2"
    args2 = [PROD_SNAPSHOT, "100", "4", "2", "0.08", "2.5", "1.015", "--archive", ARCHIVE, "--cores", "32"]
    cases = []
    for name, factor, reg, expect, why in (
            ("G2_rel_plus_5.7e-11", Fraction(1) + Fraction(5668, 10 ** 14), reg_mac, 0, "largest excess seen on small grids"),
            ("G2_rel_minus_0.8457", Fraction(1543, 10000), reg_mac, 3, "value of the mutant m37 relative to production"),
            ("G2_rel_plus_3e-7", Fraction(1) + Fraction(3, 10 ** 7), reg_mac, 3, "above the upper limit"),
            ("G2_rel_minus_3e-7", Fraction(1) - Fraction(3, 10 ** 7), reg_mac, 3, "below the lower limit"),
            ("G2_rel_minus_1e-7", Fraction(1) - Fraction(1, 10 ** 7), reg_mac, 0, "inside the lower limit"),
            ("G2_regression_of_m37", Fraction(1) + Fraction(5668, 10 ** 14), reg_m37, 3,
             "regression lines of m37 (85 percent low, counters equal)"),
            ("G2_regression_line_missing", Fraction(1) + Fraction(5668, 10 ** 14), reg_mac[1:], 3,
             "seven of the eight regression lines"),
    ):
        text = job_log(32, [(cmd_reg, reg), (cmd_cnt2, count2), (cmd_main2, prog2 + [main_line_grid2(V2 * factor)])])
        path = os.path.join(OUT, name + ".txt")
        open(path, "w").write(text)
        cases.append((name, why, [path] + args2, expect))
    # end-to-end cases on n = 10, q = 2, s = 2 with real program output
    rec = [json.loads(l) for l in open(os.path.join(LOGS, "prod_small.jsonl"))
           if json.loads(l)["spec"] == "0.54,-0.08,10,2,2,0.12,2.0,1.03"]
    assert len(rec) == 1
    rec = rec[0]
    info = rec["info"]
    pv = float.fromhex(rec["value_hex"])
    prod10 = os.path.join(OUT, "prod_n10.txt")
    open(prod10, "w").write(
        "W_lower kappa=0.54 c=-0.08 h=1/10 q=2 s=2 size_intervals=96 (first edge 0.12, ratio 1.03, last edge 2.049061) "
        f"threads=4 coarse_cells={info[0]} positive={info[1]} fine_cells={info[2]} volume={info[3] / 40 ** 4:.6f} "
        f"union_cases={info[4:]} value={pv!r} value_hex={pv.hex()} seconds={rec['seconds']}\n")
    cmd10 = f"{WDIR}/run_w.py 0.54 -0.08 10 2 2 0.12 2.0 1.03 --chunks 3 --expect-prod 0x1.4e15cdd954209p-14 --limit 2e-7 --label small"
    args10 = [prod10, "10", "2", "2", "0.12", "2.0", "1.03", "--archive", ARCHIVE, "--cores", "4"]
    for name, reg, mainf, expect, why in (
            ("E_unmodified_n10", reg_mac, "base_n10.out", 0, "real output of the program"),
            ("E_m37_n10", reg_m37, "m37_n10.out", 3, "real output of the mutant m37"),
            ("E_m37_main_only_n10", reg_mac, "m37_n10.out", 3, "regression of the program, main run of m37"),
    ):
        text = job_log(4, [(cmd_reg, reg), (cmd10, lines_of(os.path.join(OUT, mainf)))])
        path = os.path.join(OUT, name + ".txt")
        open(path, "w").write(text)
        cases.append((name, why, [path] + args10, expect))

    fails = 0
    for name, why, args, expect in cases:
        code, out = run_new(args)
        rl = {l.split(":")[0]: ("PASS" if ": PASS" in l else "FAIL") for l in out.splitlines() if l.startswith("R")}
        verdict = "PASS" if code == 0 else "FAIL"
        ok = code == expect
        fails += 0 if ok else 1
        r5 = [l for l in out.splitlines() if l.startswith("R5")]
        rel = r5[0].split(" relative ")[1].split(",")[0] if r5 else "-"
        line = (f"{name:28s} ({why}): new accept_w.py {verdict} (exit {code}; "
                f"{' '.join(k.split()[0] + '=' + v for k, v in rl.items())}; R5 relative {rel})")
        line += "" if ok else f" UNEXPECTED, expected exit {expect}"
        if old:
            ocode, oout = run_old(old, args)
            line += f"; old accept_w.py {'PASS' if ocode == 0 else 'FAIL'} (exit {ocode})"
        print(line, flush=True)
        if name in ("E_m37_n10", "G2_rel_minus_0.8457"):
            for l in out.splitlines():
                if l.startswith(("R2", "R5")):
                    print("    " + l[:400])
    print(f"cases {len(cases)}, unexpected verdicts {fails}")
    print("PASS" if fails == 0 else "FAIL")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
