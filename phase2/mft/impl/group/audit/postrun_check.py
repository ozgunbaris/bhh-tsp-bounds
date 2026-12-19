"""
Post-run check of the group-term job (task C4, 7 December 2026); fix of findings F1 to F3 of audit/README.md that
leaves the hashed code of mft/impl/group and the job files unchanged.

It reads a saved stdout of bhh_g4c_full*.nomad (or any files with W_C_lower lines), drops the W_C_SAMPLE lines of the
node checks (commands 3 and 4 of the job), recomputes the bound with the unchanged sum_g4c.check_and_sum, and in
addition requires
  - the manifest of every line to equal the audited code (default bd22bc30..., the manifest of the code audited by
    task C4 and of the archive d4e93f4b... of the five job files),
  - kappa = 0.54, c = -0.08, h = 1/200, q = 2, s = 2 and the size grid of the production run,
  - the coarse and fine cells summed over the lines to equal those of the phase-1 W run bhh-g4j-c08 on the same grid
    (274,441,887 and 4,332,198,844, read: cert/cluster/results/bhh-g4j-c08_fecbb961_stdout.txt), which shows that the
    cell sum is complete (the enumeration of cells does not depend on the claim rule).
It prints OK and the FINAL value only if every check passes.

usage: python3 postrun_check.py [--ratio 1.015|1.0075] [--expect-manifest HEX] [--expect-cells COARSE FINE]
                                [--grid KAPPA C N Q S] <stdout file> [...]
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import sum_g4c  # noqa: E402  (no numba import)

MANIFEST = "bd22bc30ac98e2e01e3de86c91f7791b785435cd149c09e8edef4e459c23ee53"
CELLS = (274441887, 4332198844)
GRID = ("0.54", "-0.08", "200", "2", "2")
SIZES = {"1.015": "size_intervals=232 (first edge 0.08, ratio 1.015, last edge 2.530532)",
         "1.0075": None}


def main(argv):
    ratio = "1.015"; man = MANIFEST; cells = CELLS; grid = GRID; files = []
    k = 0
    while k < len(argv):
        a = argv[k]
        if a == "--ratio":
            ratio = argv[k + 1]; k += 2
        elif a == "--expect-manifest":
            man = argv[k + 1]; k += 2
        elif a == "--expect-cells":
            cells = (int(argv[k + 1]), int(argv[k + 2])); k += 3
        elif a == "--grid":
            grid = tuple(argv[k + 1:k + 6]); k += 6
        else:
            files.append(a); k += 1
    lines = []
    nsample = 0
    for f in files:
        for ln in open(f):
            if ln.startswith("W_C_SAMPLE"):
                nsample += 1
            elif ln.startswith("W_C_lower"):
                lines.append(ln.strip())
    bad = []
    if not lines:
        bad.append("no W_C_lower line")
    coarse = 0; fine = 0
    for ln in lines:
        d = sum_g4c.parse_line(ln)
        if d["manifest"] != man:
            bad.append(f"manifest {d['manifest']} is not the audited {man}")
        if (d["kappa"], d["c"], d["h"], d["q"], d["s"]) != (grid[0], grid[1], "1/" + grid[2], grid[3], grid[4]):
            bad.append(f"grid {(d['kappa'], d['c'], d['h'], d['q'], d['s'])} is not {grid}")
        want = SIZES.get(ratio)
        if want is not None and d["size"] != want:
            bad.append(f"size grid '{d['size']}' is not '{want}'")
        if want is None and f"ratio {ratio}," not in (d["size"] or ""):
            bad.append(f"size grid '{d['size']}' does not have the ratio {ratio}")
        coarse += int(re.search(r" coarse_cells=(\d+)", ln).group(1))
        fine += int(re.search(r" fine_cells=(\d+)", ln).group(1))
    if lines and (coarse, fine) != cells:
        bad.append(f"cells summed over the lines {coarse}, {fine} differ from {cells[0]}, {cells[1]}")
    out = []
    r = sum_g4c.check_and_sum(lines, partial=False, rule="mfc5t", out=out.append) if lines else None
    for t in out:
        print(t)
    print(f"lines {len(lines)}, sample lines dropped {nsample}, coarse cells {coarse}, fine cells {fine}")
    if r is None or r[0] != "final":
        bad.append("sum_g4c gave no FINAL value")
    if bad:
        for b in dict.fromkeys(bad):
            print("NOT OK: " + b)
        return 1
    print(f"OK: complete cell sum, audited code, production grid; lower bound {sum_g4c.floor_decimal(r[1])}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
