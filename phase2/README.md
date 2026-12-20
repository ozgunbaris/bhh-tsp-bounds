# Phase 2: the bounds 0.66905 ≤ β ≤ 0.83034 (verified computation) and β ≤ 0.83265 (Lean 4)

This folder holds the paper "Local dual solutions and finite-state certificates for the Euclidean traveling
salesman constant" and its supplement (PDF only), with the programs, the job files that ran, the saved job outputs
and the test logs behind three new bounds for the Euclidean traveling salesman constant β.
To cite the paper, use the entry `KirCetin2026b` of the section on citing in the top-level `README.md`
(DOI 10.5281/zenodo.25401552, release v2.0).

- **β ≥ 0.66905929834486733: verified computation with directed rounding, not yet checked in Lean.** The bound
  keeps the terms B_3 of the paper in `../paper` and replaces its gap term, degree term and closed-group term by a
  gap term with an overlap correction (0.003138119007491463), a claim term (0.002020828474082245) and the group
  term of the claim (0.000186330635966626). Theorem 5.1 of the paper and Sections S1 to S6 of the supplement give
  the statements, the proofs and the run records.
- **β ≤ 0.8303360210786971: verified computation with directed rounding, not yet checked in Lean.** The lookahead
  certificate on 6 x 10 classes (Theorem 1.2 of the paper, Section S7 of the supplement), job bhh-p1-6x10, folder
  `explore3/P1_lookahead/engine_v2`. Theorem 6.8 of the paper, on which the certificate rests, is proved in Lean;
  the Lean check of the certificate itself is in progress.
- **β ≤ 0.83265: proved in Lean 4** (Lean 4.36.0, Mathlib v4.36.0; cluster build finished 18 December 2026, 03:44 UTC):

  ```
  TSPMain2.bhh_upper_bound_083265 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 83265 / 10 ^ 5
  ```

  `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` and the one `native_decide` axiom of the shard
  `TSPShards2.Upper.certifyU2_U2 : certifyU2 instU2 layU2 35 24 83265000 = true` (log
  `upper/u2/lean2/results_cluster/bhh-l3-u2-t24r_91bd7a2c_stdout.txt`). `IsBHHConstant` is the definition of
  `../lean`. The shard took 87,241 s (24.2 hours) on 24 cores with a peak resident memory of 29,831,328 KiB
  (28.4 GiB). A first build of the same proofs, job bhh-l3-u2-t24w (12 December 2026), passed when the theorem was
  named `TSPMain2.bhh_upper_bound_U2`; the rename of 16 December 2026 changed only the three theorem names and their
  docstrings. The Python run of the same strip rule (window 5, 6 x 10 classes) gave g = 0.8326494316063383
  (`upper/u2/results_cluster`).

The bounds 0.6656 ≤ β ≤ 0.8356 of release v1.4 stay checked in Lean 4 (folder `../lean`).

The paper and the supplement have been reviewed by the authors but have not been peer reviewed; we share them
now so that the latest bounds are available to the community, and we are responsible for any mistakes. We
developed the proofs over many iterations by directing frontier AI models and checking their output at every step.

The files keep the relative paths of the phase-2 project folder, because the scripts, the job archives and the logs
name files by these paths; for example `assemble/final_bound_phase2.py` runs `cert/final_bound_gaps.py` and reads
`gap2/cluster/results/bhh-gap2-full_e166a7b9_stdout.txt`. The supplement cites files by the same paths.

## Check of the lower bound (below 1 s)

```sh
python3 phase2/assemble/final_bound_phase2.py     # needs NumPy; any working folder
# ... (SHA-256 of the 12 input logs, then)
# B3 >= 0.66371402022732700   [cert/final_bound_gaps.py]
# G >= 0.003138119007491463 (exact double 0x1.9b51cd0429da6p-9)   [bhh-gap2-full, audited + overlap correction]
# Cbar >= 0.002020828474082245   [sum_claim.py over the ten G4 logs, all 6528 first squares]
# W_C >= 0.000186330635966626   [postrun_check.py: complete cell sum, audited code, production grid]
# beta >= B = B3 + G + Cbar + W_C in exact rational arithmetic >= 0.66905929834486733
# rounded downward: B >= 0.6690592 and B >= 0.6690
```

The output equals `assemble/final_bound_phase2.out`; Section S1.3 of the supplement lists the checks that the
script makes on each input.

## Folders

| Folder | Content |
|---|---|
| `paper` | `bhh2_bounds.pdf` (the paper, 44 pages) and `bhh2_supplement.pdf` (the supplement, 56 pages), drafts of 18 December 2026 |
| `assemble` | `final_bound_phase2.py`, which adds the four terms of the lower bound, and its saved output |
| `cert` | the published `final_bound_gaps.py` and `final_bound_u2.py` with the three result files they read (B_3), and the phase-1 routines `verified.py`, `verified_ext.py`, `verified_union.py`, `verified_g4.py`, `verified_g4j.py` that the gap and group jobs import; all byte-identical to the files of `../cert` |
| `explore/Ao_term/impl/logs` | the run log whose SHA-256 `cert/results/gaps_log.txt` records (equal to the file of `../explore`) |
| `gap2/verified_proto`, `gap2/verify_numbers` | verified program of the gap term (`vp_*.py`) and its floating-point shadow `vn_core.py` |
| `gap2/overlap/code`, `gap2/overlap/pilot` | overlap correction (`ovl_*.py`, `test_ovl.py`), the two pilot modules that `test_ovl.py` imports, the Mac slice log `run_slices.log` and the log of the pilot job bhh-gap2-ovl-pilot-dd2 in `results_cluster` |
| `gap2/overlap/code/jobs` | `bhh_gap2_ovl_full_named_gap2full_serverA.nomad`, the job bhh-gap2-full (gap term, then the correction, in one allocation) |
| `gap2/cluster/results` | stdout, stderr, status and check file of bhh-gap2-full |
| `gap2` | `palm_tools_ref_250k_x4_s2026.log`, the reference simulation of the gap term (Section S4) |
| `mft/impl/claim` | claim program `verified_claim.py` with copies of the phase-1 primitives, `run_claim.py`, `sum_claim.py`, `regress_deg.py`, `test_claim_phase1.py`; `jobs/g4parts`: the ten job files that ran; `results_g4`: their saved outputs; `results_cluster`: the log of the cross-check job bhh-mft-g2b |
| `mft/impl/group` | group-term program (`verified_g4c.py`, `run_g4c.py`, `sum_g4c.py` and the other files of the job archive), `audit/postrun_check.py`, the job file `bhh_g4c_full.nomad` and its saved outputs in `results_cluster` |
| `mft/design`, `mft/d1_statement`, `mft/d2_values`, `mft/e3_alternatives`, `mft/verify_math` | the design record `DESIGN_MFT.md` with `boxcells.py`, the statement record `STATEMENT.md`, the example programs `find_example.py` and `check_example.py`, the tests `vm_*.py` and the logs and summaries that Sections S6 and S9 of the supplement cite |
| `upper/u2` | engine of the upper bound U2 (`ub_classes.py`, `ub_automaton.py`, `ub_engine.py`, `run_ub.py`), `README.md`, `FIXES.md`, the job file of the 6 x 10 run and its saved outputs |
| `upper/u2/lean2` | Lean library of U2: the 39 files of the archive of job bhh-l3-u2-t24r outside `vendor/phase1`, `README.md`, the job files `jobs/bhh-l3-u2-t24r.nomad` and `jobs/bhh-l3-u2-t24w.nomad` (first build, old theorem names) and their saved outputs in `results_cluster` |
| `explore3/P1_lookahead/engine_v2` | lookahead engine of the bound β ≤ 0.8303360210786971 (`rs_classes.py`, `ub_automaton.py`, `rs_engine.py`, `run_rs.py`), its tests, the check `check/job_repro.*` that reruns the job's commands on 2 x 4, the Mac log `logs/runs.log`, the job file `jobs/bhh-p1-6x10_S1fin_serverD.nomad` and its saved outputs in `results_cluster` |
| `explore3/P1_lookahead/engine` | the engine of the 4 x 8 runs (Section S7.7), its test, the Mac log `logs/runs.log`, the job file `jobs/bhh-p1-4x8_serverA.nomad` and its saved outputs |
| `explore3/P1_lookahead/theorem` | the simulation checks of Theorem 6.8 (`check_mc/*.py` with their logs in `logs`) and the counterexample programs `check/ys_counterexample.py` and `check_v2/ys_counterexample_v2.py` with their logs |
| `paper/checks_gaps_closed`, `paper/checks_v3` | the checks `sym_deltaC.py`, `lin3_box_enum.py` and `lin3_probe_gbox.py`, the log `claim_caprule_n400000_s20261216.log` and the record `ovl_manifest_alignment.md` that Sections S4 to S6 cite |

## Job files and archives

Each job file carries its program as a base64 tar archive, and each log prints the SHA-256 of that archive.
Decoding the archives on 16 and 17 December 2026 and comparing every member with the files of this folder gave no
difference, except two comment lines of `upper/u2/lean2/lakefile.toml` (Section "Local paths and placeholders") and,
in the archive of bhh-l3-u2-t24w, the four files that carry the old theorem names (`TSPMain2/Upper.lean`,
`TSPMain2/Guard.lean`, `TSPMain2/Audit.lean`, `cluster/print_axioms_u2.lean`).

The jobs ran on four GPU servers of the authors' lab, called GPU servers A, B, C and D; the job files reserve
processor cores and memory and request no GPU. Section S11 of the supplement gives their processors and memory.

| Job (allocation) | Job file | GPU server | Archive SHA-256 | Members |
|---|---|---|---|---|
| bhh-gap2-full (e166a7b9) | `gap2/overlap/code/jobs/bhh_gap2_ovl_full_named_gap2full_serverA.nomad` | A | `082bf1c2…` | 19 |
| bhh-mft-g4-w1, w2, w3, d2a, d4a, p1 to p5 | `mft/impl/claim/jobs/g4parts/*.nomad` (d4a ran as `bhh-mft-g4-d4a_serverB.nomad`) | A (d2a), B (d4a, p1 to p5), D (w1 to w3) | `40fbf43c…` | 9 |
| bhh-g4c-full (42e711f4) | `mft/impl/group/bhh_g4c_full.nomad` | B | `d4e93f4b…` | 14 |
| bhh-u2-6x10 (c4a4472f) | `upper/u2/jobs/bhh-u2-6x10_serverA.nomad` | A | `64f17547…` | 4 |
| bhh-l3-u2-t24r (91bd7a2c) | `upper/u2/lean2/jobs/bhh-l3-u2-t24r.nomad` | B | `fd7c082b…` | 39 library files and the 134 vendored phase-1 files |
| bhh-l3-u2-t24w (fb16a3a1), first build under the old theorem names | `upper/u2/lean2/jobs/bhh-l3-u2-t24w.nomad` | D | `d98142cd…` | 39 library files (4 differ from this folder) and the 134 vendored phase-1 files |
| bhh-p1-4x8 (05722c50) | `explore3/P1_lookahead/engine/jobs/bhh-p1-4x8_serverA.nomad` | A | `af2f08b5…` | 4 |
| bhh-p1-6x10 (62db033a) | `explore3/P1_lookahead/engine_v2/jobs/bhh-p1-6x10_S1fin_serverD.nomad` | D | `08430a31…` | 4 |

The 134 vendored phase-1 files that `upper/u2/lean2/vendor/phase1.sha256` lists are equal to the files of `../lean`
(`shasum -a 256 -c` in `../lean`, 16 December 2026). `lakefile.toml` of the library expects the phase-1 package at
`vendor/phase1`, which existed only in the job containers; this repository holds no copy and no link there. To build
here, create the link with `ln -s ../../../../../lean vendor/phase1` in `phase2/upper/u2/lean2`. A build with Lake
was not run for the release; `upper/u2/lean2/README.md` describes the build and the switch of `lakefile.toml` to a
git dependency on a release tag.

## Local paths and placeholders

In the job files and Nomad status files of this folder, `<server-A>` to `<server-D>` replace the host names of the
GPU servers, `<cluster rules file>` the path of the authors' cluster rules and `<project>` the phase-1 project
folder; only comments, the value of the host-name constraint and the line `Node Name` changed, and the archives
inside the job files are unchanged. Five job files whose names contained a host name carry the server letter instead
(`_serverA`, `_serverB`, `_serverD`), and the two Lean job files `bhh-l3-u2-t24r.nomad` and `bhh-l3-u2-t24w.nomad`
carry no node in their names. The SHA-256 of these job files therefore differ from the values that the
supplement gives for the submitted files (for example `a71bea9a…` for the job file of bhh-gap2-full); no log prints
the SHA-256 of a job file. In the development notes `upper/u2/README.md`, `upper/u2/lean2/README.md`,
`mft/design/DESIGN_MFT.md`, `mft/d1_statement/STATEMENT.md` and `paper/checks_v3/ovl_manifest_alignment.md` the same
names are replaced in the text. `paper/checks_gaps_closed/sym_deltaC.py` finds the folder `phase2` from its own path
instead of an absolute path, `paper/checks_v3/lin3_box_enum.py` reads the renamed job file and accepts its SHA-256
as well as that of the submitted file, and in `explore3/P1_lookahead/engine_v2/logs/job_repro.out` `<tmp>` replaces
the temporary folder of the Mac run.

`upper/u2/lean2/lakefile.toml` differs from the member of the archives `fd7c082b…` (bhh-l3-u2-t24r) and `d98142cd…`
(bhh-l3-u2-t24w), which hold the same file, in two comment lines: line 9 names the phase-1 folder `bhh_bound/lean`
instead of the authors' project folder, and line 53 names GPU server A instead of its host name. Lake reads neither
line. The logs of both jobs print the SHA-256 of the archived file,
`7ddc3e4cad82b50bf2d799ab7af1c55f7dfc78d56f99cb36e75f4017eb67c269`; the file in this folder has the SHA-256
`71b410d4dbd20c41203e346559a7862a18b815353424c892a5e43d3965f1864a`.

Three files stay byte-equal to their archive members and still name a GPU server by its host name in a comment,
because a log prints their SHA-256 or the SHA-256 of their archive: `mft/impl/group/regress_g4c.py` (line 5),
`mft/impl/claim/test_claim_phase1.py` (line 13) and `upper/u2/lean2/TSPDiag2/Upper/T9Shard5x6.lean` (line 3). The
file `cert/results/cluster_log.txt` is a byte copy of the file of `../cert`, whose SHA-256 the supplement cites, and
keeps its host names.

## Files that this folder leaves out

- Run data that stayed in the job containers: the shard files of the gap and overlap runs and the tables of the U2
  and lookahead runs. The logs hold their summaries (per-shard lines, digests, counts).
- The TeX sources of the paper and the supplement.
- The poller logs `poll_*.log`, which record the login host of the cluster, and the copies `*_stdout.partial.txt`,
  equal to the saved stdout files; outputs of earlier attempts of d4a that did not finish.
- The design, check and audit records that the supplement names as folders or reports (for example
  `gap2/design/DESIGN.md`, `REPORT_2026-12-07.md`, `gap2/verify_math`, `gap2/e1_forms`, the audit folders and the
  reports of `explore3`), the job generators, the job files that did not run and the compilation caches of the
  lookahead engines. They are available from the authors.
- Of the Lean library: the Mac build outputs and logs, the tests, the review records (`S0_SPLIT.md`, `L1_CHECKER.md`,
  `L2_PROOFS.md`, `L3_INTEGRATION.md`, `R1_REVIEW.md`, `R2_REVIEW.md`, `F1_FIXES.md`, `RENAME_RECORD.md`) and the scripts other than
  `scripts/frozen_check.py`, which `README.md` names.
- The Lean libraries of the lookahead bound and of the new lower bound, whose checks are running; a later release
  will add them.
