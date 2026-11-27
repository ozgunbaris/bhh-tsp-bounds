"""
Test of the acceptance check combine_t3.py on the final grid: writes pairs of JSON files in the format of
run_t3.py --out with chosen exact sums, runs combine_t3.py on each pair as command 5 of the job does (here
python3 -I -B combine_t3.py high.json low.json) and compares the exit code and the result of each printed comparison
with the expected ones.

  python3 test_combine.py <directory for the JSON files (created, must not exist)>

Prints one line per case and "TEST PASS" (exit code 0) when every case gives the expected result, otherwise
"TEST FAIL" (exit code 1).
"""
import os
import sys
import json
import subprocess
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
COMBINE = os.path.join(HERE, "combine_t3.py")
PROD = {"high": Fraction(0.0014088452811669492), "low": Fraction(4.5469731517664424e-05)}
PAPER = {"high": Fraction("0.00140884528"), "low": Fraction("0.00004546973")}
LIM = Fraction(1, 10 ** 8)
TINY = Fraction(1, 2 ** 200)
FINAL = {"kappa": 0.54, "c": -0.08, "kxy": 8, "zeta_step": 0.00125, "cells": [1, 399], "dstep": 0.04, "dbin": 0.005,
         "squares": 80142}

# name, high value, low value, grid changes for (high, low), expected exit code,
# expected results (True/False) of the five comparison lines: high paper, high excess, low paper, low excess, total
CASES = [
    ("production doubles", PROD["high"], PROD["low"], None, 0, [True, True, True, True, True]),
    ("production times the sample excesses 1 + 2.4532e-12 and 1 + 5.3510e-12",
     PROD["high"] * (1 + Fraction("2.4532e-12")), PROD["low"] * (1 + Fraction("5.3510e-12")), None, 0,
     [True, True, True, True, True]),
    ("paper values TjHigh and TjLow (below production)", PAPER["high"], PAPER["low"], None, 0,
     [True, True, True, True, True]),
    ("high at the limit, production (1 + 1e-8)", PROD["high"] * (1 + LIM), PROD["low"], None, 0,
     [True, True, True, True, True]),
    ("high just above the limit, production (1 + 1e-8) + 2^-200", PROD["high"] * (1 + LIM) + TINY, PROD["low"], None, 3,
     [True, False, True, True, True]),
    ("low at production (1 + 2e-8)", PROD["high"], PROD["low"] * (1 + 2 * LIM), None, 3,
     [True, True, True, False, True]),
    ("both parts 512 times production (weight h instead of h^2, mutant T34)", 512 * PROD["high"], 512 * PROD["low"],
     None, 3, [True, False, True, False, True]),
    ("high = TjHigh - 2^-200", PAPER["high"] - TINY, PROD["low"], None, 3, [False, True, True, True, True]),
    ("low = TjLow - 2^-200", PROD["high"], PAPER["low"] - TINY, None, 3, [True, True, False, True, True]),
    ("high file from the grid h = 2^-5 (kxy 4, 292 squares)", PROD["high"], PROD["low"],
     ({"kxy": 4, "squares": 292}, None), 3, [True, True, True, True, True]),
    ("low file with dbin 0.01", PROD["high"], PROD["low"], (None, {"dbin": 0.01}), 3, [True, True, True, True, True]),
    ("files given in the wrong order", PROD["high"], PROD["low"], "swap", 3, None),
]


def write(path, part, value, change):
    d = dict(FINAL)
    if change:
        d.update(change)
    d.update({"part": part, "numerator": str(value.numerator), "denominator": str(value.denominator),
              "decimal_floor": "", "double_floor_hex": ""})
    with open(path, "w") as fo:
        json.dump(d, fo)


def main():
    out = sys.argv[1]
    os.makedirs(out)
    allok = True
    for n, (name, vh, vl, change, code, results) in enumerate(CASES, 1):
        ph = os.path.join(out, f"case{n:02d}_high.json")
        pl = os.path.join(out, f"case{n:02d}_low.json")
        ch, cl = (change if isinstance(change, tuple) else (None, None))
        write(ph, "high", vh, ch)
        write(pl, "low", vl, cl)
        args = [pl, ph] if change == "swap" else [ph, pl]
        r = subprocess.run([sys.executable, "-I", "-B", COMBINE] + args, capture_output=True, text=True)
        lines = r.stdout.splitlines()
        got = [ln.split(" : ")[1].split(" ")[0] == "True" for ln in lines if " : " in ln]
        last = lines[-1] if lines else ""
        want_last = "ACCEPTANCE PASS" if code == 0 else "ACCEPTANCE FAIL"
        ok = r.returncode == code and last == want_last and r.stderr == ""
        if results is not None:
            ok = ok and got == results
        allok = allok and ok
        print(f"case {n:2d} {name}: exit {r.returncode} (expected {code}), comparisons {got} (expected {results}), "
              f"last line '{last}': {'ok' if ok else 'WRONG'}", flush=True)
        if n in (2, 7):
            for ln in lines:
                print("    " + ln, flush=True)
        if not ok:
            print(r.stdout + r.stderr, flush=True)
    print("TEST PASS" if allok else "TEST FAIL", flush=True)
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
