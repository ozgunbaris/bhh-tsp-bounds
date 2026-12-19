# lean2: the phase-2 Lean library of the U2 upper bound

Package `TSPBounds2` (Lean 4.36.0, Mathlib v4.36.0 through the phase-1 package). Written by the tasks S0, L1, L2 and L3 of the phase-2 Lean workflow, 8 and 9 December 2026, reviewed by tasks R1 and R2, and corrected by task F1 (9 December 2026, `F1_FIXES.md`); times are Chicago time (CST). Every number is marked run (with its log in `logs/`), read (with its file), count or estimate.

## 1. What the library proves

For every layout `lay` and all `sweeps`, `tasks`, `gNum`: if the computation `certifyU2 instU2 lay sweeps tasks gNum` returns `true`, then every BHH constant satisfies `β ≤ gNum / 10^8`, `E L_n / √n ≤ gNum / 10^8 + ε` for all large `n`, and every limit of `E L_n / √n` is at most `gNum / 10^8` (`TSPConstant2.upper_U2_of_certifyU2`, `expectedTourLength_le_U2_of_certifyU2`, `limit_le_U2_of_certifyU2`, task L2). These theorems use only `propext`, `Classical.choice` and `Quot.sound` (run: `TSPConstant2/Upper/Audit.lean` fixes the lists). `instU2` is the instance of the Python run of 8 December 2026 (window 5, h the double nearest √5.25, 6 x 10 classes, m = 6, T = 16, spurs d = 2, E = 1, k_e = 2, 256 thresholds; read: `../results_cluster/bhh-u2-6x10_c4a4472f_stdout.txt`), and `represents_U2` ties it to the mathematical problem `u2Problem`.

The bound of the 6 x 10 strip certificate, `TSPMain2.bhh_upper_bound_083265 : β ≤ 83265 / 10^5` (with the eventual form `expectedTourLength_le_083265` and the limit form `limit_le_083265`), needs the shard `TSPShards2.Upper.certifyU2_U2 : certifyU2 instU2 layU2 35 24 83265000 = true`, a `native_decide` that runs only on the cluster. The job `bhh-l3-u2-t24r` (GPU server B, 24 cores) built the shard from the files of this folder in 87,241 s (24.2 hours) with 505 CPU-hours of user time and passed on 17 December 2026, 21:44 CST (read: `results_cluster/bhh-l3-u2-t24r_91bd7a2c_stdout.txt`). The earlier job `bhh-l3-u2-t24w` (GPU server D, 24 cores) built the same shard in 73.6 hours and passed on 12 December 2026, when the three theorems were named `bhh_upper_bound_U2`, `expectedTourLength_le_U2` and `limit_le_U2` (read: `results_cluster/bhh-l3-u2-t24w_fb16a3a1_stdout.txt`); the rename of 16 December 2026 changed only these names and their docstrings (`RENAME_RECORD.md`). Its audit `TSPMain2/Audit.lean` admits only the three standard axioms and the one `native_decide` axiom of the shard, the list of the phase-1 `TSPMain.bhh_upper_bound`.

The CI instance shows the whole chain on the Mac: the shard `certifyU2 inst3x4U2 lay3x4U2 30 2 85296646 = true` (every parameter of `instU2` except the grid 3 x 4) and its control `… 85296645 = false` pass by `native_decide`, and `TSPMain2.upper_3x4U2 : β ≤ 85296646 / 10^8` follows through `upper_of_certifyU2` and `represents_equal` (run: `logs/L3_ci_build.log`, 9 December 2026, 00:00 CST; rerun after the changes of task F1: `logs/F1/F1_ci_build.log`, 03:09 to 03:12 CST, no Lean warning). The bound 0.85296646 is weak but true.

## 2. Libraries and files

| Library (`lakefile.toml`) | Default target | Content |
|---|---|---|
| `TSPCheck2` (`precompileModules`) | yes | `Layout.lean` (stored table, `lpos`), `Check.lean` (the check of every state, frozen), `Sweep.lean` (production sweeps, `certifyU2`), `InstU2.lean` (`instU2`, `layU2`), `Inst.lean` (small and medium instances, test helpers, CI instance `inst3x4U2`) |
| `TSPConstant2` | yes | `Bytes`, `Gather`, `CheckSpec`, `BlockSound`, `U2Sound`, `InstU2` (soundness and `represents_U2`), `Audit`, `Guard` |
| `TSPShardsSmall2` | yes | `Upper/U2Small.lean`: the CI shard and its control |
| `TSPMainSmall2` | yes | `Upper.lean`: problem, bridge, eventual, L and limit forms of the CI instance; `Guard.lean` |
| `TSPAudit2` | yes | `Upper.lean`: `#guard_msgs in #print axioms` of the CI theorems |
| `TSPShards2` | no (cluster only) | `Upper/U2.lean`: the 6 x 10 shard |
| `TSPMain2` | no (imports the shard) | `Upper.lean`: eventual, L and limit forms of the U2 bound; `Guard.lean`; `Audit.lean` |
| `TSPDiag2`, program `u2diag` (`U2Diag.lean`) | no (cluster tests) | `Upper/Diag.lean`: residual and largest entry after every sweep; `Upper/T9Shard5x6.lean`: the shard of test T9 |

`TSPShards2/Upper/U2.lean`, `TSPMain2/*.lean`, `TSPMainSmall2/Upper.lean` (theorem block), `TSPMainSmall2/Guard.lean`, `TSPAudit2/Upper.lean`, `cluster/print_axioms_u2.lean` and `tests/L3_Main2Fact.lean` are written by `scripts/gen_u2_targets.py` from one template, so the Mac build of the CI instance checks the proof text and the guard texts of the 6 x 10 main theorem up to names and numerals; do not edit them by hand. `FROZEN.md` lists the 19 checker definitions that the proofs read; `scripts/frozen_check.py` checks them and, since task F1, also fails if `Layout.lean` or `Check.lean` changed in any byte without a change-record row, if a declaration anywhere in the library has the name of an identifier that a frozen definition uses (the shadowing of review R2, mutation MC10), if the commands of `Sweep.lean` before `certifyU2` change, or if any library source (every tree of `lakefile.toml`, the root files, `U2Diag.lean`) holds `implemented_by`, `extern`, `unsafe`, an `attribute [...]` command, a notation, macro or syntax command, an attribute other than `inline`, `simp`, `reducible`, or a `set_option` other than `maxRecDepth`, `maxHeartbeats`, `pp.*` (`FROZEN.md` rule 2; 14 negative controls pass, run: `logs/F1/F1_frozen_check_controls.out`).

## 3. Package options

The package uses option 2 of `../lean_plan/LEAN_PLAN.md` Section 3 until the phase-1 Lean source release tag exists. `lakefile.toml` requires the phase-1 package `TSPConstant` by the relative path `vendor/phase1`, and `lake-manifest.json` lists it as a path dependency followed by the nine packages of the phase-1 manifest at the same commits (Mathlib `fc4f59e5`). The folder `vendor/phase1` exists only in the work folder of a cluster job: the job generator copies 134 phase-1 files into the archive (count): the package files `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, `LICENSE-OKeefe`, the whole library `TSPCheck` (60 files, because Lake loads an imported precompiled library from another package as one shared library of all its modules) and the 69 `TSPConstant` files of the import closure of lean2. No phase-1 shard, main theorem or audit is vendored, so no phase-1 shard is ever rebuilt.

Three checks keep the copy equal to the phase-1 folder:
1. `python3 -I scripts/vendor_phase1.py --check` recomputes the list and the sha256 of every file from `<project>/lean` and compares them with `vendor/phase1.sha256`, and compares `lake-manifest.json` with the one derived from the phase-1 manifest. The job generator stops if it fails.
2. Every job prints the sha256 of its archive and of `vendor/phase1.sha256`, checks every unpacked vendored file against the manifest, and stops before `lake` if a file is missing, differs or is extra, or if a phase-1 shard, main or audit file is present.
3. `scripts/compare_phase1_jobs.py` compares the vendored files with the archives of phase-1 cluster jobs: 127 of 134 equal the archive of `bhh-lean-upper-final` (5 December, β ≤ 0.8356), the other 7 are later TSPCheck lower-bound files, and all 134 equal the archives of `bhh_n10d_pilot`, `bhh_n10d_e_t2b` and `bhh_n10d_e_t2c` of 5 December (run: `logs/L3_vendor_vs_jobs.out`).

Switch to option 1 when the release tag exists:
1. Replace the `[[require]]` block of `lakefile.toml` by the commented git form in that file (`git = <repository URL>`, `rev = <release tag>`, `subDir = "lean"`).
2. Regenerate `lake-manifest.json` with `lake update TSPConstant` on a machine with network access (or edit the entry to `"type": "git"` with the URL, the tag commit and `"subDir": "lean"`), and check that the Mathlib commit stays `fc4f59e5`.
3. In `scripts/make_lean2_job.py`, drop the vendored files from `archive()` and the vendor check from the bootstrap; `vendor_phase1.py --check` can then compare the tag's files with `vendor/phase1.sha256` once, to confirm that the release holds the sources the Mac and the jobs checked.

## 4. Building the CI instance

On the Mac, without `lake`, against the phase-1 build read only (it compiles and loads the phase-1 `.olean` files and shared libraries through `LEAN_PATH` and `--load-dynlib`):

    cd lean2
    scripts/build_ci.sh 2>&1 | tee logs/L3_ci_build.log

It runs `scripts/build.sh` (checker modules), `scripts/prove_l2.sh` (proof modules, audit, guard), then the root modules, the CI shard, the L form, its guard and the audit, and ends with `scan_sources.py`, `frozen_check.py` and `vendor_phase1.py --check`. The last run took 3 minutes 18 seconds (9 December 2026, 03:09:11 to 03:12:29 CST), of which 106 s for the two `native_decide` theorems of the CI shard; the largest resident memory was 5,711,344 KiB (5.4 GiB), in `BlockSound.lean` (run: `logs/F1/F1_ci_build.log`). Every call runs under `nice -n 15` with `lean -j 2` and a watchdog of 10 GB and 3 hours.

The regression tests (task F1) run after a build:

    scripts/run_tests.sh logs/tests

It runs, one at a time with `scripts/test.sh`, `L1_Inst` (instance and state counts), `L1_ShardSmall` (T7), `L1_T1T5_2x4` and `L1_T1T5_3x4` (T1 to T5), `L1_T6T8` (T6, T8) and `R2_TargetProbe` (a check that skips states behind a reflection), about 23 minutes in all, and exits with 1 if one of them fails: since task F1 each of these files throws an error when one of its expectations fails, where before it only printed the result (review R2, finding 2). `tests/R2_CheckProbe.lean` (3 and 7 tasks) and `tests/L1_Balance.lean` (12 tasks) exceed the Mac limit of 2 tasks per process and are not in the list. `LEAN2_LOGS=DIR` sends the logs of `scripts/test.sh` and `scripts/check_l2.sh` to `DIR` instead of `logs/`.

With Lake, on a machine with network access (not run on the Mac, because it downloads the Mathlib cache of about 7 GB):

    python3 -I -B scripts/make_lean2_job.py --export /path/to/work    # lean2 sources and vendor/phase1
    cd /path/to/work && lake exe cache get && lake build

Other checks on the Mac: `scripts/check_l2.sh tests/L3_Main2Fact.lean` elaborates the 6 x 10 main-theorem block with the shard as an instance argument (run: `logs/L3_Main2Fact.log`); `scripts/build_diag.sh` and `scripts/test.sh tests/L3_Diag3x4.lean` run the diagnostic of the cluster tests on 3 x 4 (run: `logs/L3_Diag3x4.log`).

## 5. Cluster jobs

`python3 -I -B scripts/make_lean2_job.py --all` writes the job files into `jobs/` after the four checks of Section 3 (vendored sources, frozen definitions, source scan, generated files). It never submits a job. Each submission needs the authors' approval. Task F1 regenerated all four on 9 December 2026, 03:13 CST, because `FROZEN.md`, `scripts/frozen_check.py`, `Bytes.lean` and `Gather.lean` changed; the job files of task L3 (archives `01de6fd2…`, `b33fd460…`, `eb7ab9ab…`) are superseded and kept only as a record in `logs/F1/jobs_before/`.

| Job file | Node, cores, memory | Archive sha256 (run) | Commands after the bootstrap | Estimated wall time |
|---|---|---|---|---|
| `jobs/bhh-l3-t9t11_serverA.nomad` | GPU server A, 6, 24,000 MB | `5913f6f5…` | `lake build TSPCheck2 u2diag`; `/usr/bin/time -v .lake/build/bin/u2diag 5 6 40 6 20` (T10, T11: largest entry after each of 40 sweeps on 5 x 6, residual from sweep 20 on); `/usr/bin/time -v lake build TSPDiag2.Upper.T9Shard5x6` (T9: shard of 5 x 6, 36 sweeps, bound 83866229); `lake build` (default targets); axiom print | 4.8 to 11.9 h |
| `jobs/bhh-l3-u2-t6_serverA.nomad` | GPU server A, 6, 36,000 MB | `e90c1e3a…` | `lake build` (stop on failure); `/usr/bin/time -v lake build TSPShards2.Upper.U2` (35 sweeps, 6 tasks, 83265000); `lake build TSPMain2`; axiom prints | 51 to 128 h |
| `jobs/bhh-l3-u2-t12_serverB.nomad` | GPU server B, 12, 36,000 MB | `5913f6f5…` | the same with 12 tasks | 26 to 35 h |
| `jobs/bhh-l3-u2-t24_serverB.nomad` | GPU server B, 24, 36,000 MB | `d98142cd…` | the same with 24 tasks | 13 to 21 h |

The full digests are in the first line of each job file; the t9t11 and t12 archives are identical, because both carry the 12-task files of this folder. `python3 -I -B scripts/make_lean2_job.py --verify jobs/*.nomad` decodes each archive, checks its digest against the header and compares every file with the folders: 0 problems, and 0 lean2 files that differ from the folder apart from the 5 generated 6 x 10 files of the t6 and t24 jobs, which equal `gen_u2_targets.py --tasks 6` and `--tasks 24` (run: `logs/F1/F1_verify_jobs.out`). Outside the archive, the new job files differ from those of task L3 only in the header lines and in the `u2diag` command of t9t11 (run: `logs/F1/F1_job_diff_outside_archive.out`); `frozen_check.py` passes inside the unpacked t9t11, t6 and t24 archives (run: `logs/F1/F1_frozen_check_in_archives.out`).

The estimates come from `scripts/l3_estimate.py` (`logs/F1/F1_estimate.out`): candidates per pass (count), the per-core rate of the phase-1 shard on GPU server A (21.0 ns per candidate, read from its 39.49 hours) and on GPU server B (21.3 ns, read), the factors of the production loops measured by task L1 (run), and assumed parallel efficiencies (Section 6 of `L3_INTEGRATION.md`). Task F1 changed two inputs. First, `u2diag` of t9t11 computes 21 residual passes (sweeps 20 to 40) instead of 40, which keeps the T11 data and saves about 1.8 hours at the low end (19 passes of 348 s, estimate; review R2, finding 5). Second, Nomad `cores = 6` reserves 6 of the 12 logical CPUs of GPU server A, which has 6 physical cores (read: `../../verify_lean/NOTES.md` Section 3.1); if these are 3 pairs of hyperthreads, the loops run at the pace of 3 cores, so the high end of both GPU server A jobs is twice that of task L3 (estimate; review R2, finding 4). Prefer `bhh-l3-u2-t24` or `bhh-l3-u2-t12` on GPU server B for the 6 x 10 shard. The memory of the 6 x 10 shard is two stored tables of 14.33 GB each (26.68 GiB, count) plus about 1 GB for the process (run on 4 x 6 by task L1); Nomad counts memory in MiB, so 36,000 MB is 35.2 GiB and leaves about 7.5 GiB of margin, though not enough for a third table.

The job `bhh-l3-u2-t24w` (the t24 job with the node set to GPU server D, job file `jobs/bhh-l3-u2-t24w.nomad`) passed on 12 December 2026 in 74.1 hours; the folder was then regenerated with `--tasks 24`, and `make_lean2_job.py` checks the folder against `gen_u2_targets.py --tasks 24` (`FOLDER_TASKS`). After the rename of the main theorems (16 December 2026), `python3 -I -B scripts/make_lean2_job.py --t24r` wrote the job `bhh-l3-u2-t24r` (24 cores, 36,000 MB, the commands of t24w, job file `jobs/bhh-l3-u2-t24r.nomad`). It ran on GPU server B from 16 December 2026, 21:25 CST, to 17 December 2026, 21:44 CST, and passed (`failed commands: 0`). Its archive `fd7c082b…` holds the 39 lean2 files of this folder, equal byte for byte except two comment lines of `lakefile.toml`, and differs from the t24w archive `d98142cd…` only in `TSPMain2/Upper.lean`, `TSPMain2/Guard.lean`, `TSPMain2/Audit.lean` and `cluster/print_axioms_u2.lean`, the files of the rename.

What the logs show: the archive sha256, the vendor check, `frozen_check.py`, every `DIAG` line of `u2diag` as it is printed, the `Built` lines of Lake, the `/usr/bin/time -v` summary (peak memory, wall time, CPU time), the container memory peak after each command, and the axioms of the main theorems. Nomad deletes finished jobs and their logs after about 4 hours, so the logs must be saved soon after the end. Container files are lost, so the log is the record.

The shard jobs differ only in the task count, which is part of the shard statement. After a shard job passes, run `python3 -I scripts/gen_u2_targets.py --tasks N` with its task count, and then `python3 -I -B scripts/make_lean2_job.py --verify jobs/<that job>.nomad`, which must report 0 files that differ from the folder; then the files in this folder are byte for byte those the job checked (review R1, item 3). The job file itself stays the record of what ran: `--verify` reads its archive.

## 6. The rule for the 6 x 10 shard

`L1_CHECKER.md` Section 6 fixes 35 sweeps (the 31 of the Python run plus 4) and 12 tasks on GPU server A; the jobs above use 6, 12 or 24 tasks.
- Option 1 (recommended, the generated files): `gNum = 83265000`, bound 0.83265, 56.8 units of 10^-8 above the Python value 0.8326494316063384 (read). On 2 x 4, 3 x 4 and 4 x 6 the Lean residual lay 62.5 to 86.0 units below the Python value (run by task L1), and on 5 x 6 it lay 102.6 units below (83,866,069 after 32 and 36 sweeps; run by review R2 on the Mac, `R2_REVIEW.md` Section 4). The T9 shard tests this margin on 5 x 6: it uses the Python 5 x 6 value plus the same 56.8 units (83,866,229), so it passes exactly when the 5 x 6 Lean residual lies at most 57 units above the Python value; the frozen check passed at that bound in the R2 run (run).
- Option 2: `gNum = 83270000`, bound 0.8327, margin 5,056.8 units. Switch with `python3 -I scripts/gen_u2_targets.py --gnum 83270000`, set `U2_GNUM` in `scripts/make_lean2_job.py` and the job headers, and run `make_lean2_job.py --all`.

## 7. Open items

- Run the job `bhh-l3-t9t11` first: it checks the package, the vendored copy and the default build on a node, and gives the largest entry per sweep, the residual from sweep 20 on, the shard memory on 5 x 6 and the container memory peak of the default build before the 6 x 10 shard. Then `bhh-l3-u2-t24` or `bhh-l3-u2-t12` on GPU server B.
- Findings of reviews R1 and R2 that task F1 left open, with reasons: `F1_FIXES.md` Section 3 (the 6 x 10 margin, which only the cluster can measure; the trust in the compiled code behind `native_decide`; the memory of the default build on a node and the rounding of the spur term, which no Mac run measures).
- The guard and audit texts of `TSPMain2` were checked through the CI instance, which uses the same template and passes on the Mac; their own elaboration happens only after the 6 x 10 shard on the cluster.
- The program `u2diag` and the T9 shard were not built on the Mac (no linker step without Lake; the T9 shard would take about 1.4 hours on the Mac, estimate); `diagRun` ran on 3 x 4 through `#eval` (run: `logs/L3_Diag3x4.log`).
- Lake itself was not run to completion on the Mac (no Mathlib download). `lake translate-config` parsed `lakefile.toml`, and `lake env` with HTTPS blocked resolved the path dependency and stopped at fetching Mathlib at the pinned commit (run, scratch copy: `logs/L3_translate_config.txt`, `logs/L3_lake_resolve_blocked.out`).
- The switch to package option 1 (Section 3) once the phase-1 release tag exists.
- The leaving-point refinement (`../lean_plan/LEAN_PLAN.md` Section 7) is a later library.

## 8. Records

| File | Task |
|---|---|
| `S0_SPLIT.md` | the prototype split into library modules; frozen definitions |
| `L1_CHECKER.md` | production sweeps, the 6 x 10 instance checks, the shard rule |
| `L2_PROOFS.md` | soundness proofs, `represents_U2`, audit and guard |
| `L3_INTEGRATION.md` | package, CI instance, 6 x 10 targets, cluster jobs (its job digests and estimates are superseded by Section 5 above) |
| `R1_REVIEW.md` | independent soundness review of the proofs |
| `R2_REVIEW.md` | independent review of the checker, the instance data and the job files |
| `F1_FIXES.md` | the fixes of the review findings, the reruns and the new job files |
| `FROZEN.md` | the 19 frozen definitions, the pinned files and their change record |
| `RENAME_RECORD.md` | the rename of the three 6 x 10 main theorems (16 December 2026), its checks and the job `bhh-l3-u2-t24r` |
