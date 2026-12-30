# Bounds 0.6656 <= beta <= 0.8356 for the Euclidean TSP constant: Lean 4 proof, programs and record

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24704779.svg)](https://doi.org/10.5281/zenodo.24704779)

Authors: Özgün Barış Kır ([@ozgunbaris](https://github.com/ozgunbaris)) and Bora Çetin ([@bcet78](https://github.com/bcet78)).

To cite this work, cite the paper whose bounds you use, or use the box "Cite this repository" of GitHub (it gives the
first entry below). The Zenodo DOI 10.5281/zenodo.24704779 covers all versions of the repository.

```bibtex
@misc{KirCetin2026b,
  author       = {K{\i}r, {\"O}zg{\"u}n Bar{\i}{\c{s}} and {\c{C}}etin, Bora},
  title        = {Local dual solutions and finite-state certificates for the {E}uclidean traveling salesman constant},
  year         = {2026},
  month        = dec,
  note         = {Preprint, 18 December 2026, with a supplement. Bounds $0.66905 \le \beta \le 0.83034$ and $\beta \le 0.83265$ (Lean 4).
                  Release v2.0, folder \texttt{phase2}, of \url{https://github.com/ozgunbaris/bhh-tsp-bounds}},
  doi          = {10.5281/zenodo.25401552}
}

@misc{KirCetin2026,
  author       = {K{\i}r, {\"O}zg{\"u}n Bar{\i}{\c{s}} and {\c{C}}etin, Bora},
  title        = {Bounds $0.6656 \le \beta \le 0.8356$ for the {E}uclidean traveling salesman constant},
  year         = {2026},
  month        = nov,
  note         = {Preprint, 28 November 2026, revised 30 November 2026; Lean 4 proof of both bounds in release v1.4.
                  \url{https://github.com/ozgunbaris/bhh-tsp-bounds}},
  doi          = {10.5281/zenodo.25054310}
}
```

**Announcement (29 December 2026).** The folder `announcement` holds a one-page note with new bounds:
0.6791579 ≤ β ≤ 0.8165241 in the plane, 0.6739688 ≤ β₃ ≤ 0.8652282, 0.7047711 ≤ β₄ ≤ 0.9512954 and
0.7349913 ≤ β₅ ≤ 1.0243355 for dimensions 3 to 5, and bounds for every dimension. The proofs are in three
manuscripts that are not public yet, and neither are the programs, so these bounds cannot be checked with the files
of this repository.
The file `announcement/FINGERPRINTS.txt` lists the SHA-256 fingerprints of the manuscripts and of
the archives with programs, tables up to 20 MB and logs as they were on this date. The note has been reviewed by the authors; the proofs have not
been peer reviewed. All other folders are unchanged.

**Lean proofs of 0.6682 ≤ β ≤ 0.83034 (29 December 2026).** The folder `lean_phase2` holds Lean 4 proofs of
these two bounds. The upper bound is the one of release v2.0; the Lean proof of the lower bound covers 0.6682, slightly less
than the 0.66905 of that release. The large finite computations run as compiled code. `lean_phase2/README.md` explains
what Lean trusts and how the proofs were checked. The code has not been peer reviewed.

**Phase 2 (18 December 2026).** The folder `phase2` holds the paper "Local dual solutions and finite-state
certificates for the Euclidean traveling salesman constant" and its supplement (PDF only), with the programs, job
files and logs behind β ≥ 0.66905929834486733 and β ≤ 0.8303360210786971 (verified computations with directed
rounding). Lean 4 checks β ≤ 0.83265 (`TSPMain2.bhh_upper_bound_083265`, cluster build
of 17 to 18 December 2026, folder `phase2/upper/u2/lean2`; axioms `propext`, `Classical.choice`, `Quot.sound` and one
`native_decide` shard axiom). Since 29 December 2026 Lean 4 also
checks β ≤ 0.83034 and β ≥ 0.6682 (folder `lean_phase2`); 0.66905 itself has no Lean proof. The new paper has been
reviewed by the authors but has not been peer reviewed; we share it now so that the latest bounds are available to
the community, and we are responsible for any mistakes. `phase2/README.md` lists the files and the one-second check
`python3 phase2/assemble/final_bound_phase2.py`. The folders `paper`, `cert`, `lean` and the other folders of v1.4
are unchanged.

**Both bounds are proved in Lean 4 (10 December 2026).** The folder `lean` holds a Lean 4.36.0 / Mathlib v4.36.0
proof of

```
TSPMain.bhh_lower_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : 6656 / 10 ^ 4 ≤ β
TSPMain.bhh_upper_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 8356 / 10 ^ 4
```

where `IsBHHConstant`, `expectedTourLength` and `tourLength` are copied from `BHHBounds/Defs.lean` of D. O'Keefe's
repository https://github.com/devinokeefe/travelling-salesman-constant-bounds (commit `a05881d`); the copy differs
only in its header comment and two style-lint options. `#print axioms` gives
`propext`, `Classical.choice`, `Quot.sound` and the `native_decide` axioms of the certificate shards (2,474 for the
lower bound, one for the upper bound); these finite calculations run as compiled code, so they rest on the Lean
compiler and runtime and are not kernel-checked, as in O'Keefe's formalized bounds. Every other step uses only the
three standard axioms. Both proofs were built and audited on a Linux cluster (upper bound on 5 December, lower bound
on 10 December 2026); the audit files fix the statements and the exact axiom lists. Build commands, costs and the
details of the check are in `lean/README.md`. The paper and the supplement in `paper` are the texts of 30 November
2026 and still describe the Lean check as in progress; they will be revised.

**Status (30 November 2026).** This preprint has not been peer reviewed or fully reviewed by the authors. We
developed the proofs over many iterations, directing frontier AI models and checking their output at every step. We
have checked the proofs and the computations to the extent described in Section 10 of the paper and in the
supplement; since 10 December 2026 both bounds are also proved in Lean 4 (see above). Note that we are still
in the process of verifying the proofs line by line, but we reckon this will take some time. We do not expect
community members to prove or disprove our statements. However, we believe that some of our interventions, based on
O'Keefe (2026), would provide insights for further developments. The text is repetitive in some sections, but it
provides the full development of our bounds over time. A shorter version that explains the ideas behind the results
and the Lean proof will be added to this repository, once we are done. The results are posted now so that others can
make use of them. Please feel free to contact us if you have any corrections or if you would like to discuss.

**Earlier bounds.** After the draft of 28 November 2026, D. O'Keefe posted 0.665 <= beta <= 0.844356219167
(release `bhh-2026-11-23` of https://github.com/devinokeefe/travelling-salesman-constant-bounds, created
29 November 2026; pull request 472 of https://github.com/teorth/optimizationproblems), obtained independently of
this work. The bounds of this paper, 0.6656 <= beta <= 0.8356, improve on both. The paper of 30 November 2026 cites
these bounds; the programs and logs are unchanged since the tag `v1.0`.

**Changes in the revision of 30 November 2026.** The comparison with earlier work now includes the bounds that
O'Keefe and W. Kirschenman posted on 27 and 29 November 2026, Steinerberger's bound 0.92117 - (9/16)e-6 and
O'Keefe's October bound 0.8618. Proposition 8.30 now defines its probability p with the condition
d_3(x_j) <= sigma-bar_j D: the earlier wording replaced >= by > at a step where a fixed point can lie at exactly
that distance, so the identity for p failed for a set of parameters of measure zero; the integral for M-bar and
all computed values are unchanged. Appendix A now bounds the rounding error of the sum in the strip bound for
unions of three disks (relative error below 1.2e-13, which the existing factor 1 + 1e-12 covers). No computed
value and no program changed.

This repository holds the programs, logs and cluster job files behind the verified numbers of the paper
"Bounds 0.6656 ≤ β ≤ 0.8356 for the Euclidean traveling salesman constant" (draft of 28 November 2026, revised
30 November 2026) and of
its computational supplement, "Computational record for Bounds 0.6656 ≤ β ≤ 0.8356 for the Euclidean traveling
salesman constant", together with the LaTeX sources of both texts in `paper`.
Both texts cite this repository at the tag `v1.0`, and Section S8 (Files of the archive) of the supplement lists
the files of the record.

The lower bound 0.6656 is B_5 ≥ 0.66562728386664149, which `cert/final_bound_b5.py` computes in exact rational
arithmetic from the logged values.
For the upper bound 0.8356, `paper/round_ub/make_table_ub.py` rounds g = 0.8355995493792606 of the cluster job
`bhh-ub-s5a` upward to 0.8355996.
Both scripts read committed logs only and finish in less than a second:

```sh
(cd cert && python3 final_bound_b5.py)           # ... >= 0.66562728386664149, then
                                                 # rounded downward: B5 >= 0.6656272 and B5 >= 0.6656; ...
(cd paper/round_ub && python3 make_table_ub.py)  # 13 rows; the last has 0.8355996 and g_verified=0.8355995493792606
```

Paths in this README, in the paper and in the supplement start at the top folder of the repository.
A job is a run on the authors' computing cluster, and a second program is a program written separately from the
statements of the paper that recomputes a verified number.
The programs are under the MIT license (file `LICENSE`); the texts in `paper` are not covered by the MIT license, and their authors keep the copyright.

## Folders

The folders keep the names and relative paths of the project folder in which the computations ran, because code,
logs, job archives and both texts name files by these paths.
Three examples: the second programs reach `cert` as `../../../cert`; `cert/results/gaps_log.txt` names the run log
`explore/Ao_term/impl/logs/run_h16_k16_w256_sched_r2.log` with its SHA-256, which `cert/final_bound_gaps.py`
checks; the archives of the second-program jobs name their members `../explore/independent_checks/...` relative to
`cert`.
Every file outside `tools`, `lean`, `phase2` and the four top-level files is a byte-for-byte copy of the project file at the same
path, except the 17 files of section "Local paths", so the SHA-256 hashes that logs, job files and the two texts
cite hold here.

| Folder | Content |
|---|---|
| `cert` | routines, runners, regression scripts, tests and assembly scripts of the lower bound |
| `cert/results` | logged values that the assembly scripts read, and reference outputs of the regression scripts |
| `cert/cluster` | ten job files of the lower-bound runs, each with its program archive; `make_job.py`, which writes job files; saved job outputs in `results` |
| `cert/cluster/review_j17/review/dryrun` | `dryrun_stdout.txt`, the output of a dry run on the Mac of the first two commands of the job `bhh-c08-j17` |
| `upper/engine` | upper-bound program without spurs, its six tests, `make_table.py` and logs |
| `upper/spur` | program with spurs of the runs with spurs, among them the run of g; eleven tests and their logs |
| `upper/spur_final` | the four program files of `upper/spur` with one added input check, thirteen tests, `review_lib` and the logs of these tests |
| `upper/cluster` | eleven job files and saved outputs of the upper-bound runs; `make_job_ub.py` |
| `explore/independent_checks` | second programs `J`, `T`, `T2_T3`, `gap_term`, `M`, `W` and `upper_bound` with their tests, job files and outputs; `SUBMITTED_JOBS.md` (acceptance rules and results of the jobs); `record` (`RESULTS.md`, state of 26 November 2026); `job_review/T-J17/J17-all/scripts/accept_j17.py` |
| `explore/Ao_term/impl` | folder of the logged run of (1/2)E°[A(o)], whose log `cert/results/gaps_log.txt` names with its SHA-256; `aouser.py` (bound with one empty disk); `test_sim.py` |
| `explore/j2_impl` | tests `test_u3_enclosures.py`, `test_u3_areas.py`, `test_u3_cell.py` of the routines for T_3 with their logs, and the copies they import in `cert_copy` |
| `explore/deg_impl` | tests, simulation and quadrature of Mbar: `test_tours.py`, `test_cells_mp.py`, `test_elementary.py`, `test_cell_domination.py`, `sim_M.py`, `quad_M.py` |
| `explore/deg_final_fix` | outputs of `cert/test_deg_union.py`, `test_deg_sum.py` and `test_deg_fixes.py` for the present files of `cert`, and `sha256_final.txt` with the SHA-256 hashes of these files |
| `explore/deg_rev_proof` | second checks of the tour inequality with degree terms and of P(E') ≤ p |
| `explore/deg_rev_code` | the 40 single changes of `verified_deg.py` (errors inserted on purpose to see whether a test detects them): `rev_mutate.py`, checks `rev_*.py`, results `mutation_results.jsonl` and `mut_run_1.log` to `mut_run_5.log` |
| `explore/g4j_final_review` | `indep_cells.py` (cell bounds of `V4_core` with 50 digits) and its log; the 13 single changes of `cert/verified_g4j.py`: `make_mutants.py`, the driver `run_mutants.sh` and its output `mutation_runs.log` |
| `explore/joint_lemma/prover_B` | `quad_W.py`, Monte Carlo quadrature of the shape integral of W |
| `explore/review_2026-11-26/merge` | `joint_all_terms_bf.py` (check of the inequality for B_5 on all tours); `regress_deg_inputs.py` (digest of `regress_deg.py` on x86-64) |
| `explore/review_tour/followup_1/logs` | logs of the runs with w = 4 on the grid 6 × 8, among them the copy of the program compiled without `fastmath` |
| `explore/review_tour/lower-computations` | outputs of reruns on 24 November 2026 of `test_verified.py`, `test_triangle_term.py`, `test_union.py`, `test_ext.py` and `test_ext_u2.py` of `cert` with the present files |
| `explore/spur_rev_code` | the 79 single changes of the program with spurs: `rev/mutate.py`, `logs/mutation.tsv`, `logs/mutation_summary.txt`; `rev/lib_probe.py` (enclosure of π) |
| `explore/ub_w5_spur_check` | checks of the automaton with spurs, of r(s) and of the spur tables for w = 5 |
| `explore/ub_lab_other` | `c2_repo_grid.py`, a reimplementation of the dynamic programme behind the formalized upper bound 0.8549326 (reference [OK] of the paper), with the modules it imports, its queue script `run_c2.sh` and the logs of its two runs; `FILES.txt` lists the other files of the project folder, which the repository leaves out |
| `explore/ub_sources_check` | `source_checks_log.txt`, the record of the files read on 23 November 2026 from the repository behind the upper bound 0.8549326 |
| `paper` | `bhh_bounds.tex` (the paper, 83 pages) and `bhh_supplement.tex` (the supplement, 36 pages); each builds alone with three runs of `pdflatex` next to `bhh_values.tex`, which both read, and their references to each other are printed as text |
| `explore/mpfr_checks_2026-11-27` | comparisons of the enclosures of the lower bound and of the class data and spur tables of the upper bound with MPFR (Section 10 of the paper); `report.md` describes the method and results, `skeptic.md` a second review; in 12 of its files `<scratch>` and `<project>` replace local folder paths |
| `paper/round_ub` | `make_table_ub.py`, which prints the table of g from the logs |
| `paper/review_fix/code` | reruns on 24 November 2026 of `test_u3_areas.py` and `test_u3_cell.py` of `explore/j2_impl` with the final routine file of `cert` (Section S3.6 of the supplement): the copies in `t2_tests`, the script `t2_run_tests.sh` and its logs `t2_test_u3_*.log`; `t2_archive_check.out` compares the archive of `cert/cluster/bhh_t3_c08.nomad` with `cert` |
| `tools` | `check_archives.py`, which checks the program archives of the 29 job files |
| `lean` | the Lean 4 proof of both bounds (`TSPMain.bhh_lower_bound`, `TSPMain.bhh_upper_bound`), with its own `README.md`, the shard theorems of the certificate checks and the two audit files |
| `phase2` | the bounds β ≥ 0.66905929834486733 and β ≤ 0.8303360210786971 (verified computations) and β ≤ 0.83265 (Lean 4) of phase 2: the paper and its supplement as PDF files, the assembly script, the programs, job files and saved outputs of the new gap, overlap, claim and group terms, the upper-bound engine U2 with its Lean library `upper/u2/lean2`, and the lookahead engine; `phase2/README.md` lists the files |

The folder names `explore`, `review_*` and `*_rev_*` come from the project; the paper and the supplement cite these
folders by these names.

## Software

| Machine | Python | NumPy | Numba (llvmlite) | mpmath | SciPy | gmpy2 |
|---|---|---|---|---|---|---|
| Mac (Apple M5, macOS) | 3.13.9 | 2.3.5 | 0.62.1 (0.45.1) | 1.3.0 | 1.16.3 (installed version; no log records it) | 2.2.1 (installed version; no log records it) |
| cluster jobs (image `python:3.12-slim`, Linux x86-64) | 3.12.16, or 3.12.14 on some hosts | 2.3.5 | 0.62.1 (0.45.1) | 1.3.0 in the upper-bound jobs | not installed | not installed |

- Install with Python 3.12 or 3.13: `python3 -m venv .venv`, then `.venv/bin/pip install -r requirements.txt`.
  The jobs installed `numpy==2.3.5 numba==0.62.1` and, in the upper-bound jobs and the check job, `mpmath==1.3.0`.
  `requirements.txt` adds SciPy, which 18 files of tests, simulations, quadratures and cross-checks import (among
  them `cert/certificate.py`, which four cited tests of `cert` import); no production routine, runner or
  second-program runner imports it.
- The commands use plain `python3`, as the paper does.
  Under `python3 -I` Python leaves the folder of the script off `sys.path`, so a script that imports a module of its
  own folder stops at that import unless it puts that folder on `sys.path` itself.
  Of the 333 Python files of the record, 218 contain an `import` or `from ... import` statement that names a `.py`
  file of their own folder (static count with the module `ast`; 207 of them at the top level of the file).
  `python3 -B -E -s` keeps the folder of the script on `sys.path`, writes no bytecode and ignores the `PYTHON*`
  variables and the user site folder.
- `NUMBA_NUM_THREADS` sets the number of threads.
  The lower-bound routines add their row sums in a fixed order after the parallel loops, so their doubles do not
  depend on it.
  The value iteration of the upper bound compiles `wsum` with `fastmath`, so other machines can give other last
  digits of g, and each such value is a bound for the table V of its own run.
- Nine scripts of `cert` (`regress_deg.py`, `regress_u3.py`, `regress_g4j.py`, `run_deg.py`, `run_g4j.py`,
  `run_ext_u3.py`, `test_deg_fixes.py`, `test_deg_sum.py`, `test_deg_union.py`) stop when `NUMBA_CACHE_DIR` is set,
  so their Numba caches land in `cert/__pycache__`, which most of them clean before they import the routines.
  The other scripts accept the variable, and the files of `T2_T3` write `numba_cache/` next to themselves when it
  is unset; `.gitignore` lists both folders.
- Scripts write into folders `logs` and `results` in or below their own folder and into `cert/results`, so run
  checks and reruns in a second clone (`git clone <repository> bhh-check`).
  `git status` lists the changed files, and `git checkout -- <path>` restores the record.
  Three of these files are inputs of other checks: `cert/results/verified_log.txt` (read by `final_bound.py` and
  `final_bound_u2.py`, to which each run of `run_verified.py`, `run_T.py` and `run_ext*.py` appends a line),
  `upper/engine/logs/run_ub.log` (read by `make_table.py` and `make_table_ub.py`, to which `run_ub.py` of
  `upper/engine` appends unless `--log` names another file) and `cert/results/levels_coarse_cert.npy` (read by
  `gap_term/compare.py`, rewritten by `run_ao.py` with the tag `coarse_cert`).
- `cert/aoverified.py` first looks for `verified.py` in `../../../cert` relative to its own folder, which for the copy
  in `cert` is the folder `cert` inside the folder two levels above the top folder of the clone, and imports it from
  there when it exists; otherwise it takes the working folder, so run `run_ao.py` in `cert`.
- `sum_ranges_deg.py` and `regress_deg.py` print the absolute path of the folder `cert` of the clone.
- Saved tables and logs of checks belong in a scratch folder outside the clone: `TMP=$(mktemp -d)`.

## Verified numbers

Each row names the run that gave the number, the committed log that holds the logged double, the second program
with its value and the script or rule that compares the two; an empty last cell means that no script compares them.
Paths of the second programs are relative to `explore/independent_checks`, section "Full reruns" gives the
commands, and the table of logged doubles in Section S7 (Second programs) of the supplement lists the values of both
programs.

| Number | Value in the paper | Run | Logged value | Second program and its value | Comparison |
|---|---|---|---|---|---|
| J, first version (κ = 0.555, c = -0.12) | ≤ 0.5615710289 | Mac, `cert/run_verified.py` | `cert/results/verified_log.txt` | `J/jind.py` on the Mac, upper sum 0.5615710288309008 (`J/logs/jind_log.txt`) | |
| T, first version | ≥ 0.0161394929 | Mac, `cert/run_T.py` | `cert/results/verified_log.txt` | program for T, 0.0162066835 (`T/logs/section7_paper.log`); the strip bound of the routine `T_lower` explains the difference of 0.42 percent | |
| J_2 (κ = 0.6047, c = -0.0764) | ≤ 0.3728674834 | Mac, `cert/run_verified.py` | line 3 of `cert/results/verified_log.txt` | `J/jind.py` on the Mac, upper sum 0.3728674833161835 (`J/logs/jind_log.txt`) | |
| J | ≤ 0.5876787417 | job `bhh-c08-j17` | `cert/cluster/results/bhh-c08-j17_ebbde33d_stdout.txt`; `cert/results/cluster_log.txt` | job `bhh-j-indep17`, 0.587678741595299 | `job_review/T-J17/J17-all/scripts/accept_j17.py` |
| T | ≥ 0.0176846692 | job `bhh-c08-t-finer` | `cert/cluster/results/bhh-c08-t-finer_bcc4ea2c_stdout.txt`; `cluster_log.txt` | job `bhh-indep-t`, 0.017684669298555063 | rules 1 to 5 of `SUBMITTED_JOBS.md`, checked by hand |
| T_2 | ≥ 0.0059144067 | job `bhh-c08-fine` | `cert/cluster/results/bhh-c08-fine_76394773_stdout.txt`; `cluster_log.txt` | job `bhh-indep-t2`, 0.005914406741469887 | `ACCEPTANCE PASS` in the job log; rule 6 of `SUBMITTED_JOBS.md`, checked by hand |
| T_3, high and low bins | ≥ 0.00140884528 and ≥ 0.00004546973 | job `bhh-t3-c08` | `cert/cluster/results/bhh-t3-c08_da727bb3_stdout.txt`; `cluster_log.txt` | job `bhh-indep-t3`, 0.0014088452811798797 and 0.0000454697315183957 | `ACCEPTANCE PASS` in the job log |
| (1/2)E°[A(o)] | ≥ 0.0005335768 | Mac, `explore/Ao_term/impl/run_ao.py` (the folder holds the same routine files as `cert`) | `explore/Ao_term/impl/logs/run_h16_k16_w256_sched_r2.log`; `cert/results/gaps_log.txt` | `gap_term/run_gap.py` on the Mac, 0.0005335768218190691 (`gap_term/logs/run_final.log`) | `gap_term/compare.py`, outputs `gap_term/logs/compare_*.txt` |
| Mbar | ≥ 0.0011358506 | job `bhh-deg-c08` | `cert/cluster/results/bhh-deg-c08_610d9370_stdout.txt`; `cert/results/merge_terms_log.txt` | job `bhh-indep-m`, 0.0011358507830755086 | `M/accept_m.py` |
| W | ≥ 0.0002438361 | job `bhh-g4j-c08` | `cert/cluster/results/bhh-g4j-c08_fecbb961_stdout.txt`; `merge_terms_log.txt` | job `bhh-indep-w3`, 0.00024383616965395916 | `W/accept_w.py` |
| B_2, B_3, B_4, B_5 | ≥ 0.6622597, 0.6637140, 0.6642475, 0.6656272 | `cert/final_bound_u2.py` (with `--with-T3` for B_3), `final_bound_gaps.py`, `final_bound_b5.py` | the four logs of `cert/results` and the run log that `gaps_log.txt` names | `record/recombine.py` recombines the state of 26 November 2026 (B_4 ≥ 0.664225390737 with the earlier J) | |
| g, upper bound | ≤ 0.8355996 | job `bhh-ub-s5a` with the files of `upper/spur` | `upper/cluster/results/bhh-ub-s5a_b9c7b4c2_stdout.txt` | job `bhh-ub-s5-check`: the same run with the files of `upper/spur_final`, then `upper_bound/ub_check.py`, 0.8355995493705973 | `ACCEPTANCE PASS` in the job log; `make_table_ub.py` rounds g upward |
| other values of g (table of g in the paper) | | jobs `bhh-ub-w4c`, `-w5a`, `-w5c` (`upper/engine`), `-s4a`, `-s4b` (`upper/spur`); two Mac rows | `upper/cluster/results`; `upper/engine/logs/run_ub.log`; `upper/spur/logs/values.log` | `upper_bound/logs/check_runs.log` for nine smaller grids | `upper/engine/make_table.py --tex`, `make_table_ub.py` |

- The saved logs of each job (`<job>_<allocation>_stdout.txt`, `_stderr.txt`, `_status.txt`) are in the folder
  `results` next to its job file.
- The job file `upper/cluster/bhh_ub_s5b.nomad` (archive 9528e907, the four files of `upper/spur_final`) never ran;
  its four files ran in the check job `bhh-ub-s5-check`.
- The saved output `upper/cluster/results/bhh-ub-s4a_da6fa1f4_stdout.txt` holds only the error message of the
  cluster, which no longer returned the output of `bhh-ub-s4a`, so its row comes from the copy
  `bhh-ub-s4a_da6fa1f4_stdout_partial_2259.txt` in the same folder, taken while the job ran.

## Checks that take seconds to minutes

The commands below reproduce the logged values and acceptance results from the committed files.
Each comment gives the expected output and the time of a run in a clone on the Mac with `NUMBA_NUM_THREADS=2`,
compilation included.

```sh
# top folder: archives of the 29 job files (below 1 s)
python3 tools/check_archives.py
# one line per job file, then: 29 job files; 0 differences between archives, header hashes and saved logs;
# 8 archive members without an identical repository file (two earlier files in the archive of bhh_regress.nomad,
# whose regress_u.py lines are the only ones the paper uses, and three files of an unreviewed engine snapshot in
# the archive of bhh-ub-w4a and bhh-ub-w4b, which give no number of the paper)

# cert: sums of the logged values (below 1 s each)
cd cert
python3 final_bound.py                           # beta >= 0.6559789785 (bound of an earlier draft at kappa = 0.555, c = -0.12; the final paper does not state it)
python3 final_bound_u2.py 0.54 -0.08             # beta >= 0.66225970521464161
python3 final_bound_u2.py 0.54 -0.08 --with-T3   # ... >= 0.66371402022732700
python3 final_bound_gaps.py                      # ... >= 0.66424759704695966
python3 final_bound_b5.py                        # ... >= 0.66562728386664149; rounded downward: B5 >= 0.6656272 ...
python3 sum_ranges_deg.py 0.54 -0.08 6 0.005 0.005 cluster/results/bhh-deg-c08_610d9370_stdout.txt
                                                 # sum, rounded downward: 0.0011358506500696653 ...;
                                                 # the ranges cover all 6528 first squares
cd ..

# tables of g from the logs (below 1 s each)
(cd upper/engine && python3 make_table.py --tex)     # six rows; the row 12 x 16 has 0.8457829
(cd paper/round_ub && python3 make_table_ub.py)      # 13 rows; the last has 0.8355996 and g_verified=0.8355995493792606
```

Acceptance of the second-program jobs from their saved logs, in the top folder (below 1 s each):

```sh
python3 explore/independent_checks/job_review/T-J17/J17-all/scripts/accept_j17.py \
    explore/independent_checks/J/cluster/results/bhh-j-indep17_166c27c6_stdout.txt 0.5876787416494741
                                                 # ACCEPTANCE PASS
python3 explore/independent_checks/W/accept_w.py \
    explore/independent_checks/W/cluster/results/bhh-indep-w3_a0475dc8_stdout.txt \
    cert/cluster/results/bhh-g4j-c08_fecbb961_stdout.txt 200 2 2 0.08 2.5 1.015 \
    --archive 743e8fe9d298fd9086337315ca02793581636de948290c6327045afbeb8a1ba4 --cores 14
                                                 # ACCEPTANCE PASS
python3 explore/independent_checks/M/accept_m.py explore/independent_checks/M/cluster/bhh_indep_m.nomad \
    explore/independent_checks/M/cluster/results/bhh-indep-m_fa2c3835_stdout.txt \
    cert/cluster/results/bhh-deg-c08_610d9370_stdout.txt
                                                 # R3 pass to R7 pass, then ACCEPTANCE FAIL: R1, R2 (exit code 3)
grep -h "^ACCEPTANCE" \
    explore/independent_checks/T2_T3/fast/t2/cluster/results/bhh-indep-t2_4ee8660d_stdout.txt \
    explore/independent_checks/T2_T3/fast/t3/results/bhh-indep-t3_5e431b73_stdout.txt \
    explore/independent_checks/upper_bound/results/bhh-ub-s5-check_d3c8e8ef_stdout.txt
                                                 # six lines that start with ACCEPTANCE PASS
```

Rules R1 and R2 of `accept_m.py` fail because the regression command `regress_mind.py` of the job exited with code 1
after its digest on the node (7445a39c...) differed from the Mac digest (03bb7518...).
Seven of its twelve union lines differ, since NumPy computes their random radii with one fused multiply-add on the
Mac and with two roundings on the node.
`SUBMITTED_JOBS.md` (entries of 27 November 2026, 05:55 and 09:50 UTC) gives this explanation, the same as for the
digest of `regress_deg.py` in the production job, and rules R3 to R7 pass for all 16 ranges.

Regression scripts, in `cert`:

```sh
python3 regress_u.py  | diff - results/regress_u_mac.out   # no output (50 s)
python3 regress_u2.py | diff - results/regress_u2.out      # no output (17 s)
python3 regress_u3.py | diff - results/regress_u3.out      # no output (30 s)
python3 regress_g4j.py                                     # lines (1) to (3) end with "yes" (12 s)
python3 regress_deg.py                                     # digest 8d2df7b82c5d772ae5178838138b914fc71d8f0be0a5460b8295a6ed96b1eaa2 (17 s)
```

On x86-64, `regress_deg.py` prints another digest, because five of its union lines change: the Mac computes the radii
0.2 + 1.4u of the disks with one fused multiply-add (Section S5 of the supplement).

Tests whose outputs the supplement names, in `cert`:

```sh
R=../explore/review_tour/lower-computations
python3 test_verified.py      | diff - $R/test_verified_rerun.out        # no output (4 s)
python3 test_triangle_term.py | diff - $R/test_triangle_term_rerun.out   # no output (9 s)
python3 test_union.py         | diff - $R/test_union_rerun.out           # no output (8 s)
python3 test_ext.py           | diff - $R/test_ext_rerun.out             # no output (7 s)
python3 test_ext_u2.py        | diff - $R/test_ext_u2_rerun.out          # no output (6 s); equal to results/test_ext_u2.out
python3 test_deg_union.py     | diff - ../explore/deg_final_fix/test_deg_union.out   # no output (14 s)
python3 test_deg_sum.py
    # the lines of ../explore/deg_final_fix/test_deg_sum_full.out with other times, ending with RESULT: PASS
    # (257 s; the file records 931 s)
python3 test_deg_fixes.py     | diff - ../explore/deg_final_fix/test_deg_fixes.out
    # only line 54 differs, because it prints the absolute path of the folder cert (31 s)
```

Second programs, each line from the top folder:

```sh
(cd explore/independent_checks/J &&
    NUMBA_CACHE_DIR=$TMP/numba PYTHONDONTWRITEBYTECODE=1 python3 compare_small.py 10 10)
    # the four value lines of explore/independent_checks/record/logs/rerun_J_compare_small_kexp10.log,
    # with other times (45 to 80 s; the script requires both variables)
(cd explore/independent_checks/T && python3 regress_tind.py)               # last line: consistent (14 s)
(cd explore/independent_checks/gap_term &&
    python3 compare.py coarse ../../../cert/results/levels_coarse_cert.npy 6 | diff - logs/compare_coarse.txt)
                                                                           # no output (1 s)
(cd explore/independent_checks/record &&
    NUMBA_CACHE_DIR=$TMP/numba PYTHONDONTWRITEBYTECODE=1 python3 rerun_gap.py 6 1/128 128 6 coarse)
    # RESULT coarse: lower bound (paper rule) 0.0003861445150222726 ... (32 s; the script requires both variables
    # and rewrites the files of record/rerun_gap)
(cd explore/independent_checks/record && python3 recombine.py | diff - logs/recombine.log)
                                                                           # no output (below 1 s)
(cd explore/Ao_term/impl && python3 aouser.py)
    # last line: (1e-7/200) sum = 0.0002763810; nonzero differences: 0 (36 s)
```

First commands of the jobs of the second programs for T_2, T_3, Mbar, W and J, in `cert` as the jobs ran them:

```sh
python3 ../explore/independent_checks/T2_T3/fast/t2/regress_t2.py
    # explore/independent_checks/T2_T3/fast/t2/logs/regress_t2_mac.log with other seconds; its REGRESS lines and
    # REGRESSION EQUAL are lines 11, 16 and 17 of the job log bhh-indep-t2_4ee8660d_stdout.txt (6 s)
python3 ../explore/independent_checks/T2_T3/fast/t3/run_t3.py high 0.54 -0.08 3 0.05 0.5 0.04 0.005 --label selftest
python3 ../explore/independent_checks/T2_T3/fast/t3/run_t3.py low 0.54 -0.08 3 0.05 0.5 0.04 0.005 --label selftest
    # RESULT lines with the doubles 0x1.e04a8ed3ff808p-12 and 0x1.e7a40bc9e3bedp-20, equal to lines 9 and 15 of the
    # job log bhh-indep-t3_5e431b73_stdout.txt except the fields seconds and threads (6 s for both)
python3 ../explore/independent_checks/M/regress_mind.py \
    expect=03bb7518468ef97835624d4bfb460be4afc8aeac0b48aa135a6f0b6f6f1a0e4f
    # explore/independent_checks/M/logs/regress_mind_mac_2threads.log with other seconds, then
    # REGRESSION EQUAL (20 s); the job printed the node digest 7445a39c... (see above)
python3 ../explore/independent_checks/W/regress_w.py | diff - ../explore/independent_checks/W/logs/regress_w_mac.log
    # no output; the same ten lines are lines 7 to 16 of the job log bhh-indep-w3_a0475dc8_stdout.txt (8 s)
python3 ../explore/independent_checks/J/jind.py 3 0.54 -0.08 10 --chunks 1
    # explore/independent_checks/J/logs/jobcheck_kexp10_mac.out with other seconds; its doubles upper= and lower=
    # equal those of line 9 of the job log bhh-j-indep17_166c27c6_stdout.txt (6 s)
```

Upper bound, the smoke grid 2 × 4 of the check job, from the top folder (14 s):

```sh
(cd upper/spur_final && python3 run_ub.py --rule late --w 5 --h2 5 --Ng 2 --Ny 4 --sub 3 --tail 12 --spur \
    --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 --dtype f8 \
    --saveV $TMP/V_smoke.npy --log $TMP/ub_log.txt --tag smoke-w5-2x4)
                                                 # g_verified=0.8641623202710315
(cd explore/independent_checks/upper_bound && python3 ub_check.py --V $TMP/V_smoke.npy --rule late --w 5 \
    --h2 5 --Ng 2 --Ny 4 --sub 3 --tail 12 --spur --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 --lower \
    --engine-log $TMP/ub_log.txt --log $TMP/check_log.txt --tag smoke-w5-2x4)
                                                 # g_check=0.864162320271027 on the Mac, ACCEPTANCE PASS
```

The job on `mlds-deepdish2` printed `g_check=0.8641623202710261` for its own table (line 45 of
`upper_bound/results/bhh-ub-s5-check_d3c8e8ef_stdout.txt`), because the table V of the smoke grid differs in the
last bits between the two machines.

Short reruns of logged doubles, in `cert` (they change committed files, see section "Software"):

```sh
python3 run_ao.py 64 64 256 256 256 1/128 128 64 coarse_cert
    # RESULT coarse_cert: (1/2) E°[A_o] >= 0.0003861445146136201 (67 s); rewrites results/levels_coarse_cert.npy,
    # whose column of seconds changes
NUMBA_NUM_THREADS=4 python3 run_verified.py J 2 0.6047 -0.0764 13
    # appends a line with value=0.37286748331875574 to results/verified_log.txt (341 s with four threads;
    # 183 s in the logged run on the Mac)
```

## Setup steps for checks that read copies

Some tests and single-change checks read decoded job archives, copies of program files or saved tables that the
repository leaves out; each step below recreates them, so the script runs unchanged.
`.gitignore` lists every folder that steps 1 to 5 create, and `tools/check_archives.py` skips these folders.

1. `explore/independent_checks/T2_T3/prod_cells.py` puts `prod_t3/` on `sys.path`, and 13 tests, audits and
   comparisons of `T2_T3` import it (`audit.py`, `coarse_T2.py`, `compare_cells.py`, `test_prod_interface.py`;
   in `fast/t2`: `test_coarse_sums.py`, `test_counts.py`, `test_prod_cells.py`; in `fast/t3`: `coarse_iv_t3.py`,
   `speed_t3.py`, `test_cell_iv.py`, `test_coarse.py`, `test_prod_cells.py`, `test_prod_sum.py`).
   Run `python3 extract_archives.py` in `explore/independent_checks/T2_T3`: it decodes the archives of
   `cert/cluster/bhh_c08_fine.nomad` and `bhh_t3_c08.nomad`, checks them against the hashes in
   `cert/results/cluster_log.txt`, writes `prod_t2/` and `prod_t3/` and prints "identical to cert/..." for all 23
   files.
2. `explore/review_2026-11-26/merge/regress_deg_inputs.py` imports `decoded/bhh_deg_c08_8c/verified_deg.py`.
   In the top folder, run
   `python3 tools/check_archives.py --extract cert/cluster/bhh_deg_c08_8c.nomad explore/review_2026-11-26/merge/decoded/bhh_deg_c08_8c`;
   then `python3 regress_deg_inputs.py` in `explore/review_2026-11-26/merge` prints the content of
   `logs/regress_deg_inputs.out` byte for byte (7 s).
3. `explore/deg_rev_code/rev_mutate.py` makes its changed copies from `orig_copy/`: copy the folder
   `explore/deg_impl` with all its files to `explore/deg_rev_code/orig_copy`, and in the clone set the interpreter
   path `PY` of line 11, which names `/opt/anaconda3/bin/python3`, to the local `python3`.
   `python3 rev_mutate.py list` prints the reference entry 0 and the 40 changes 1 to 40, and `python3 rev_mutate.py <first> <last>` runs them, appending
   to `mutation_results.jsonl`; `git checkout -- explore/deg_rev_code/rev_mutate.py` restores the line.
4. `explore/g4j_final_review/make_mutants.py` makes its 13 changed copies from `work/`: copy `verified.py`,
   `verified_ext.py`, `verified_union.py`, `verified_g4.py`, `verified_g4j.py`, `regress_g4j.py` and `run_g4j.py`
   of `cert` to `explore/g4j_final_review/work`, then run `python3 make_mutants.py` in that folder, which writes
   `mutants/<name>`.
   For `work` and each `mutants/<name>`, the driver `run_mutants.sh` ran `python3 indep_cells.py <folder> 300 7 stop`
   and `python3 <folder>/regress_g4j.py`, and `mutation_runs.log` holds their results.
   The driver names `<project>` in line 3 (section "Local paths"), so it runs only after that line names the clone,
   and it also ran `explore/g4j_final/test_cells_g4j.py`, which the repository leaves out.
   The logged copies in `work` differ from `cert/verified_g4j.py` and `cert/regress_g4j.py` in two docstrings, so
   the new copies differ from the logged ones in these docstrings only.
   For `cert` itself, the cited test is `python3 indep_cells.py ../../cert 2000 101` (95 s, log
   `indep_2000_seed101.log`).
5. `explore/spur_rev_code/rev/*.py` import `../src` (a copy of `upper/spur`) and `../base` (a copy of
   `upper/engine`): copy `ub_classes.py`, `ub_automaton.py`, `ub_engine.py` and `run_ub.py` of `upper/spur` to
   `explore/spur_rev_code/src` and those of `upper/engine` to `explore/spur_rev_code/base`.
   `logs/sha256.txt` lists the hashes that these copies had, and they equal the present files.
   `python3 rev/mutate.py <first> <last>` appends to `logs/mutation.tsv` and writes `logs/mut_<id>.log`;
   `logs/mutation.tsv` and `logs/mutation_summary.txt` hold the result of each of the 79 changes.
6. `explore/ub_w5_spur_check/compare_per_state.py`, `compare_chain.py` and `sim_rule.py` read saved tables V.
   Recreate them in `upper/spur` with the options of the log lines in `logs/engine_2x4_ke1.out`, `engine_2x4_ke2.out`
   and `engine_3x4_ke1.out` and with `--tol 1e-11`, for example
   `python3 run_ub.py --rule late --w 5 --h2 5 --Ng 2 --Ny 4 --sub 3 --tail 12 --spur --spos 2 --emax 1 --ke 1 --c0 0.1 --step 0.01 --K 256 --dtype f8 --tol 1e-11 --saveV $TMP/V_2x4_ke1.npy --log $TMP/ub_log.txt --tag w5-2x4-ke1`,
   and pass the file names to the three scripts, for example `python3 compare_per_state.py 2 4 1 $TMP/V_2x4_ke1.npy`.
   The log lines record no tolerance; with `--tol 1e-11` the three runs reproduce the logged `sweeps=34` and
   `g_verified` bit for bit (3 to 12 s each), whereas the default 1e-10 stops after 32 sweeps on the grid 2 × 4 with
   `--ke 1` and gives another table.
   On the three tables, `compare_per_state.py` prints `logs/compare_per_state_2x4_ke1.log`,
   `compare_per_state_2x4_ke2.log` and `compare_per_state_3x4_ke1.log` byte for byte; with other times,
   `compare_chain.py 2 4 1 $TMP/V_2x4_ke1.npy 0.8641579443933064` prints `logs/compare_2x4_ke1.log`, and
   `sim_rule.py 2 4 1 $TMP/V_2x4_ke1.npy 0.8641579443933064 1200000 1` prints the lines of `logs/sim_rule.log` under
   the heading "== grid 2x4 ke 1 seed 1".
   `check_automaton_w5.py` and `check_optimality_w5.py` take the program folder as their first argument:
   `../../upper/spur`.
7. `explore/independent_checks/T/audit_combine.py` reads `logs/<tag>.npz`, which `audit.py` writes.
   In `explore/independent_checks/T`, run `python3 audit.py --n 25000 --strat 5000 --seed <s> --tag audit_s<s>` for
   the seeds 1 to 4 (the counts and seeds that `logs/audit_s1.log` to `audit_s4.log` record; the logs give no tag),
   then `python3 audit_combine.py audit_s1 audit_s2 audit_s3 audit_s4`; `logs/audit_combined.log` holds the logged
   combined result.
8. `explore/independent_checks/T2_T3/fast/t3/combine_t3.py` read `results/t3_high.json` and `results/t3_low.json`,
   which existed only inside the job container: rerun `run_t3.py high` and `low` with `--out` (commands in section
   "Full reruns"); the job log holds the output of `combine_t3.py`.

## Full reruns

The runs below took minutes to days on the machines of Section S5 (Machines and software) of the supplement: Mac
(Apple M5), node (host `mlds-deepdish5`, AMD Ryzen Threadripper 7960X), deepdish2 (`mlds-deepdish2`, Intel Core
i7-6850K) and deepdish4 (`mlds-deepdish4`, x86-64).
Each job file lists its commands in the template `local/commands.json` and its program files in the archive, and
`python3 tools/check_archives.py --members` lists for every member the repository files with the same SHA-256.
Except for the eight members of its summary line, every member equals the file of the same name in the folder where
the job ran its commands: `cert` for the jobs of `cert/cluster` and of the second programs, `upper/engine`,
`upper/spur` or `upper/spur_final` for the upper-bound jobs, and `upper/spur_final` with
`explore/independent_checks/upper_bound` for the check job.
`pip install numpy==2.3.5 numba==0.62.1 mpmath==1.3.0` in the image `python:3.12-slim` gives the software of the
jobs (the lower-bound jobs installed no mpmath), and the job bootstrap set `NUMBA_NUM_THREADS` to the reserved
cores.
Submitting a job file needs access to the authors' cluster, which the repository does not provide;
`cert/cluster/make_job.py` and `upper/cluster/make_job_ub.py` only write job files.

Production runs:

| Number | Folder: command | Machine, threads | Memory reserved | Wall time |
|---|---|---|---|---|
| J, first version | `cert`: `python3 run_verified.py J 3 0.555 -0.12 14` | Mac, 10 | | 845 s |
| T, first version | `cert`: `python3 run_T.py 0.555 -0.12 6 0.003 1.004 6.0 0.01 1000` | Mac, 10 | | 710 s |
| J_2 | `cert`: `python3 run_verified.py J 2 0.6047 -0.0764 13` | Mac (the log records no thread count) | | 183 s |
| J | `cert`: `python3 run_ext.py J 0.54 -0.08 17` | node, 16 | 2,048 MB | 48,462 s |
| T | `cert`: `python3 run_ext_u.py T3 0.54 -0.08 8 7 1.0 0.00075 1.001 5.5 0.00125 1000` | node, 32 | 8,192 MB | 52,434 s |
| T_2 | `cert`: `python3 run_ext_u2.py 2 0.54 -0.08 9 0.000625 0.575 0.02 1000 192` | node, 32 | 12,288 MB | 13,959 s |
| T_3 | `cert`: `python3 run_ext_u3.py 0.54 -0.08 8 0.00125 0.5 0.04 0.005 1000 48 umode=2 part=high`, then the same with `part=low` | node, 32 | 8,192 MB | 4,917 s and 2,257 s |
| (1/2)E°[A(o)] | `explore/Ao_term/impl` or `cert`: `python3 run_ao.py 16 16 256 256 256 1/32:1/1024,1/8:1/512,1:1/256 304 32 mac_h16_r2` | Mac, 2 | | 3,647 s |
| Mbar | `cert`: `python3 regress_deg.py`; `python3 run_deg.py 0.54 -0.08 6 0.005 0.3 0.005 <first> <last>` for the 16 ranges between the cuts 0, 230, 529, 877, 1166, 1499, 1750, 2031, 2316, 2629, 2948, 3297, 3690, 4065, 4561, 5223 and 6528; `python3 sum_ranges_deg.py 0.54 -0.08 6 0.005 0.005 <saved output>` | node, 8 | 2,048 MB | 151,041 s for the 16 ranges |
| W | `cert`: `python3 regress_g4j.py`; `python3 run_g4j.py 0.54 -0.08 200 2 2 0.08 2.5 1.015 nolog` | node, 6 | 2,048 MB | 73,867 s |
| B_2 to B_5 | `cert`: the four assembly commands of section "Checks that take seconds to minutes" | any | | below 1 s |
| g | `upper/spur`: `python3 run_ub.py --rule late --w 5 --h2 5 --Ng 6 --Ny 8 --sub 3 --tail 12 --spur --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 --dtype f4 --tol 1e-8 --maxseconds 60000` | deepdish2, 6 | 73,728 MB (a rerun needs more than 54 GB) | 12,092 s |
| g, w = 4, grid 12 × 16 | `upper/engine`: `python3 run_ub.py --rule late --w 4 --sub 3 --dtype f4 --tol 1e-8 --maxseconds 90000 --h2 5 --Ng 12 --Ny 16` | node, 8 | 49,152 MB (a rerun needs more than 37 GB) | 2,153 s |
| other rows of the table of g | the commands in `upper/cluster/bhh_ub_w4c.nomad`, `bhh_ub_w5a.nomad`, `bhh_ub_w5c.nomad`, `bhh_ub_s4a.nomad` and `bhh_ub_s4b.nomad`; the Mac rows from the options in `upper/engine/logs/run_ub.log` and `upper/spur/logs/values.log` | node 8, deepdish2 6, deepdish4 5, Mac 3 | 26,624 to 69,632 MB | below 1 s to 20,153 s |

The job `bhh-c08-j17` first ran `run_ext.py J 0.54 -0.08 10`, the test grid of 3,072 × 2,048 cells, and the job
`bhh-g4j-c08` ran two coarser grids of `run_g4j.py` before the final one; the job files list these commands.

Second programs; the jobs ran these commands in `cert`:

| Number | Command | Machine, threads | Memory reserved | Wall time |
|---|---|---|---|---|
| J | `python3 ../explore/independent_checks/J/jind.py 3 0.54 -0.08 17 --chunks 128` | deepdish2, 6 | 2,048 MB | 39,251 s |
| T | `python3 ../explore/independent_checks/T/run_grid.py 0.54 -0.08 8 7 1.0 0.00075 1.001 5.5 0.00125 --mode paper --chunks 40 --label final` | node, 16 | 2,048 MB | 57,447 s |
| T_2 | `python3 ../explore/independent_checks/T2_T3/fast/t2/run_t2.py 0.54 -0.08 9 0.000625 0.575 0.02 192 --chunk-levels 23 --per-level --label final --expect 0.0059144067` | node, 16 | 4,096 MB | 8,129 s |
| T_3 | after the self-tests `run_t3.py high 0.54 -0.08 3 0.05 0.5 0.04 0.005 --label selftest` and the same with `low`: `python3 ../explore/independent_checks/T2_T3/fast/t3/run_t3.py high 0.54 -0.08 8 0.00125 0.5 0.04 0.005 --chunks 40 --label final --expect 0.00140884528 --out results/t3_high.json`, the same with `low`, `--expect 0.00004546973` and `--out results/t3_low.json`, then `combine_t3.py results/t3_high.json results/t3_low.json`; a run in `cert` writes `cert/results/t3_high.json` and `cert/results/t3_low.json` | node, 16 | 2,048 MB | 5,172 s and 2,396 s |
| Mbar | `regress_mind.py`, then `run_mind.py 0.54 -0.08 6 0.005 0.3 0.005 <first> <last> --label r<i> --parts 10` for the 16 ranges, then `sum_mind.py 0.54 -0.08 6 0.005 0.005` (all in `../explore/independent_checks/M/`) | node, 32 | 2,048 MB | 26,120 s, the sum of the fields `seconds=` of the 16 result lines |
| W | `regress_w.py`; `run_w.py 0.54 -0.08 200 2 2 0.08 2.5 1.015 --count-only`; `run_w.py 0.54 -0.08 200 2 2 0.08 2.5 1.015 --chunks 40 --label grid3` (in `../explore/independent_checks/W/`) | node, 14 | 2,048 MB | 13,147 s for the last command |
| gap term | in `explore/independent_checks/gap_term`, not in `cert`: `python3 run_gap.py 8 1/32:1/1024,1/8:1/512,1:1/256 304 7 final`, `python3 run_gap.py 7 1/32:1/1024,1/8:1/512,1:1/256 304 7 mid` and `python3 run_gap.py 6 1/128 128 6 coarse`; each rewrites `logs/run_<tag>.log` and `results/*_<tag>.*` of that folder | Mac, 2 | | 1,518 s, 302 s and 20 s |
| g | in `upper/spur_final`: the command of `bhh-ub-s5a` with `--saveV <file>`; in `explore/independent_checks/upper_bound`: `python3 ub_check.py --V <file> --rule late --w 5 --h2 5 --Ng 6 --Ny 8 --sub 3 --tail 12 --spur --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 --lower --engine-log <log of the run> --bound 0.8355996 --expect-g 0.8355995493792606` (the job ran these as `run_ub.py` and `check/ub_check.py` in one folder, `bhh_ub_s5_check.nomad`) | deepdish2, 6 | 73,728 MB and 30,000 MB of disk | 7,861 s and 3,998 s (fields `sec_total`) |

The 32-core job files that `SUBMITTED_JOBS.md` names as reviewed versions for T, T_2 and T_3 never ran; the jobs ran
the 16-core copies `T/cluster/bhh_indep_t_dd5_16.nomad`, `T2_T3/fast/t2/cluster/bhh_indep_t2_dd5_16.nomad` and
`T2_T3/fast/t3/bhh_indep_t3_dd5_16.nomad`, and `fast/t3/make_job_t3.sh` writes the 32-core file
`bhh_indep_t3.nomad`, which the repository leaves out.

## Local paths

In the 17 files below, `<project>` replaces the path of the project folder on the authors' machine and `<scratch>`
the path of a scratch folder; no SHA-256 that a log, a job file or a text cites covers these files, and every other
copied file is byte-identical to the project file.
The scripts `explore/g4j_final_review/run_mutants.sh` and `paper/review_fix/code/t2_run_tests.sh` run after
`<project>` is replaced by the path of the clone.
The program archives of `cert/cluster/bhh_regress.nomad` and `cert/cluster/bhh_t2_half.nomad` record a local user
name in their tar headers; they stay unchanged, because their hashes are cited.

- `explore/deg_final_fix/test_deg_fixes.out`
- `explore/deg_rev_code/mut_run_1.log`
- `explore/deg_rev_code/mutation_results.jsonl`
- `explore/g4j_final_review/run_mutants.sh`
- `explore/independent_checks/M/logs/job_check_dryrun.log`
- `explore/independent_checks/M/logs/production_regress_deg_on_mac.log`
- `explore/independent_checks/T2_T3/fast/t2/logs/job_check_dryrun.log`
- `explore/independent_checks/T2_T3/fast/t3/logs/job_dryrun_t3.log`
- `explore/independent_checks/W/logs/job_check_w2_dryrun.log`
- `explore/independent_checks/upper_bound/logs/run_mac_tests.log`
- `explore/independent_checks/upper_bound/logs/test_job_locally.log`
- `explore/independent_checks/upper_bound/logs/test_job_locally_acceptance.log`
- `explore/spur_rev_code/logs/check_spur_engine_full.log`
- `explore/spur_rev_code/logs/check_spur_tables_full.log`
- `upper/spur_final/logs/final_test_h_spur_replica.log`
- `upper/spur_final/logs/final_test_i_spur_table_enclosures.log`
- `paper/review_fix/code/t2_run_tests.sh`

## Files that the record names and the repository leaves out

`SUBMITTED_JOBS.md`, `RESULTS.md`, `T2_T3/fast/t3/JOB_T3.md`, `W/JOB_W.md` and the two texts name files that the
repository leaves out; no verified number depends on them.

- Job files that never ran, whose names or hashes the records cite: `T/cluster/bhh_indep_t.nomad`,
  `T/cluster/bhh_indep_t_upper.nomad`, `T2_T3/bhh_t2t3_audit.nomad` (with `make_job_audit.py` and
  `audit_parallel.py`), `T2_T3/fast/t2/cluster/bhh_indep_t2.nomad`, `T2_T3/fast/t3/bhh_indep_t3.nomad`,
  `W/cluster/bhh_indep_w1.nomad`, `bhh_indep_w2.nomad`, `bhh_indep_w3.nomad` and `J/cluster/bhh_j_indep.nomad`.
  They are earlier versions or the reviewed 32-core versions of the job files that ran.
  `cert/cluster/bhh_deg_c08.nomad`, whose hash `explore/deg_final_fix/sha256_final.txt` lists, is the reviewed
  16-core job file of Mbar, which never ran (the 8-core file `bhh_deg_c08_8c.nomad` ran), and the job of
  `cert/cluster/bhh_g4_c08.nomad` stopped while it waited for memory and saved no log.
- Backups of earlier versions: `upper_bound/bhh_ub_s5_check.before_acceptance.nomad` (sha256 0a8b1292..., archive
  7f447c5b...), `upper_bound/ub_check.before_acceptance.py`, `upper_bound/make_job_check.before_acceptance.py` and
  `cert/results/cluster_log.before_j17.txt`.
  The repository holds their successors: the job file `bhh_ub_s5_check.nomad` and the checker `ub_check.py` of the
  check job, `make_job_check.py`, which wrote that job file, and `cert/results/cluster_log.txt`, which the assembly
  scripts read.
- Cluster access scripts: `cert/cluster/poll_job.sh` and `upper/cluster/poll_pending.sh`, which log in to the cluster.
- Review folders: `explore/independent_checks/job_review` except `accept_j17.py`, `cert/cluster/review_j17` except
  `review/dryrun/dryrun_stdout.txt` (`SUBMITTED_JOBS.md` names its file `review/extrapolate.out`) and
  `cert/independent_check`; of `explore/review_tour/lower-computations` only the five rerun outputs stay.
- Mutation checks of the second programs: `M/mutcheck/`, `M/logs/mutcheck*`, `W/mutcheck/` (with the
  `make_mutants.py` that `JOB_W.md` names) and `W/logs/mutcheck_*.log`; neither text cites them.
- Changed copies and reviewer copies of the single-change checks: the folders `mutants` and `work` of
  `explore/g4j_final_review`, `mut`, `orig_copy` and `rundeg_copy` of `explore/deg_rev_code`, and `src`, `base`, `mut`,
  `tests_copy` and `tests_mut` of `explore/spur_rev_code`.
  The scripts that make `mutants`, `work`, `mut`, `orig_copy`, `src` and `base` stay, and section "Setup steps"
  recreates these folders; no kept script reads the reviewer copies `rundeg_copy`, `tests_copy` and `tests_mut`, so
  the logs `explore/spur_rev_code/logs/author_tests_on_mutants_1.log` and `_2.log`, which record runs in
  `tests_mut`, cannot be regenerated from the repository.
  Of `explore/spur_rev_code/logs`, the 79 per-change logs `mut_*.log`, which `rev/mut_summary.py` reads and which
  contain absolute local paths, stay out: no text names them, and `logs/mutation.tsv` and `logs/mutation_summary.txt`
  hold their results.
- Files of other exploration folders that `JOB_W.md` names: `explore/g4_impl/draft_section_groups.tex`,
  `explore/joint_lemma/prover_B/joint_lemma.tex` and `explore/g4j_final/run_h100_q1_s4_A_2.out`.
- `explore/Ao_term/design/sim_store.py`, which writes the sample file that `explore/Ao_term/impl/test_sim.py` takes;
  Section S3 (Computations of the lower bound) of the supplement states that it is not among the saved files.
- `explore/review_tour/followup_1`: only its folder `logs` stays.
  The seven scripts that wrote these logs (`check_bitwise.py`, `own_ctab.py`, `own_r.py`, `rev_automaton.py`,
  `rev_costs.py`, `rev_ctab_prod.py`, `rev_sim.py`), the program copies `engine/` and `engine_nofast/` (the second
  compiled without `fastmath`) and the tables `V.npy`, `V_nofast.npy` (145 MB each) and `sel.npz` stay out, so the
  repository cannot regenerate these logs.
- Saved tables V (for example `V_s5.npy`, 27.0 GB) and other large run outputs, among them the four choice tables
  `gap_term/results/choice_coarse.npy`, `choice_mid.npy`, `choice_final.npy` and
  `record/rerun_gap/results/choice_coarse.npy` (1.09 MB, read by no script), which `run_gap.py` and `rerun_gap.py`
  write again and `.gitignore` lists; `run_ub.py --saveV` and the scripts of section "Setup steps" recreate the
  tables.
- `explore/independent_checks/PLAN.md`, `record/draft_independent_implementations.tex` and
  `M/mw_workflow_result.json`: a plan, a draft and a workflow output.
- The paper version c13bcbc4 that `RESULTS.md` describes; `paper` holds the final texts.
- Files that existed only inside job containers (`results/ub_log.txt`, `results/check_log.txt`,
  `results/t3_high.json`, `results/t3_low.json`, `V_s5.npy`, `V_smoke.npy`); the saved job logs hold their output.
- `cert/results/run_g4j_log.txt`, which the argument `nolog` of `run_g4j.py` suppressed.
- The engine snapshot `upper/cluster/src_2345`, whose files the archive of `bhh_ub_w4a.nomad` and `bhh_ub_w4b.nomad`
  holds; `python3 tools/check_archives.py --extract upper/cluster/bhh_ub_w4a.nomad <folder>` writes them.

The repository also leaves out 23 copies of kept logs: 18 files of `upper/spur_final/logs` equal to
the files of the same names in `upper/spur/logs` (records of runs in `upper/spur`), `gap_term/logs/stdout_coarse.txt`,
`stdout_mid.txt` and `stdout_final.txt` (equal to `run_coarse.log`, `run_mid.log` and `run_final.log`, the last with
the line `exit 0` added), the partial copy `bhh-ub-w5a_97e878d4_stdout_partial_2259.txt` of the full output of
`bhh-ub-w5a`, and `upper/engine/logs/row_6x6.out`, equal to `upper/engine/logs/run_ub.log`.

## Origin of the files

Every file outside `tools` and the four top-level files (`README.md`, `requirements.txt`, `.gitignore`,
`.gitattributes`) was copied from the project folder on 27 November 2026, and no copied file was changed.
