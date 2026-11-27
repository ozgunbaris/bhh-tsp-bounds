# Independent implementations of the verified numbers: results

Paper: `paper/bhh_bounds.tex`, sha256 c13bcbc4c7c6da34..., 76 pages, 0.6642 <= beta <= 0.8356. Plan: `explore/independent_checks/PLAN.md` (Option 1 of 25 November 2026). State of 26 November 2026, about 08:45 UTC. Marks: (run) computed for this record on the Mac, (read) read from a log or result file, (estimate).

## Status

- J, the gap term (1/2)E°[A(o)] and the certificate value g of the upper bound each have a second program that recomputed the bound on the grid of the paper. Each paper value holds under either program (run, `recombine.py`).
- T, T2 and T3 rest on the production routines alone on their final grids. The second program for T agrees with production on seven smaller grids (read). In random cells of the final grids, the audits found no cell value of T above an upper enclosure of the exact cell integral and no cell value of T2 or T3 above the exact integrand at the sampled points (read).
- The jobs bhh-j-indep and bhh-ub-s5-check ran and passed their acceptance rules (read, `SUBMITTED_JOBS.md` and the saved logs). Three job files (two for T, one for the T2/T3 audit) are written and not submitted.
- One logged comparison of each second program was rerun on the Mac for this record, and each rerun returned the logged production and second-program doubles (run). Two exact integrand values of T3 changed by at most 6.1e-13 relative, because `exact_mp.py` changed its quadrature tolerance after the logged run (item T2_T3, discrepancy 4).

## Numbers of the paper

| Number (paper value) | Production value | Second program | Agreement |
|---|---|---|---|
| J upper bound, (0.54, -0.08), 196,608 x 131,072 cells (Jval 0.5877231543) | 0.5877231542681512 (read, job bhh-c08-fine) | 0.5875455390019468 <= J <= 0.5877231542406642 (read, job bhh-j-indep, mlds-deepdish5) | production 2.749e-11 above the second upper sum (relative 4.68e-11); both below Jval (run) |
| J, (0.555, -0.12), 49,152 x 32,768 (Table tab:results, 0.5615710289) | 0.5615710288383299 (read) | [0.5608884273717045, 0.5615710288309008] (read, Mac) | production 7.43e-12 above the second upper sum |
| J, (0.54, -0.08), 49,152 x 32,768 (job bhh-c08) | 0.5879897796729663 (read) | [0.5872793192278339, 0.587989779665498] (read, Mac) | 7.47e-12 above |
| J2, (0.6047, -0.0764), 24,576 x 16,384 (Proposition prop:d2, 0.3728674834) | 0.37286748331875574 (read) | [0.3715555245474747, 0.3728674833161835] (read, Mac) | 2.57e-12 above |
| J on 36 grids from 12 x 8 to 3,072 x 2,048, four parameter sets | J_upper through its interface (read, `J/logs/compare_small_2_10.log`) | upper and lower sums of jind.py (read) | production above the second upper sum by 1.5e-13 to 2.6e-12 relative; the four 3,072 x 2,048 lines reproduced (run) |
| T lower bound, final grid of Section 8.7 (Tthree 0.0176846692) | 0.017684669298083384 (read, job bhh-c08-t-finer) | not computed; job bhh-indep-t written | on seven smaller grids the second program is above T3_lower_u by 6.4e-14 to 4.5e-12 relative (read; four rerun, run); 120,000 random cells of the final grid: no production cell value above the upper enclosure of the exact cell integral, largest ratio 0.993231 (read) |
| T, (0.555, -0.12), grid of Section 7 (Table tab:results, 0.0161394929) | 0.01613949299374354 (read, T_lower with the strip bound) | 0.016206683535666136 (read, exact union bound) | second program 0.42 percent higher because T_lower uses the strip bound for union areas; T3_lower_u, with exact union bounds, gives 0.016206683535592695 on this grid (read) |
| T2 lower bound (Ttwo 0.0059144067) | 0.005914406741295985 (read, job bhh-c08-fine) | no sum on the final grid. Audit of 60,000 random cells at 600,000 points: no production value above the integrand, largest ratio 0.99918. Interval recomputation of 200 cells: never below production, relative excess 8.5e-14 to 6.1e-5. Coarse grid h = 2^-4 (737 cells): 0.00268968474724834 against 0.002689684747247789 (read) | no error found; 4 cells rerun (run) |
| T3 lower bound (Tj 0.0014543150 = 0.00140884528 + 0.00004546973) | 0.0014088452811669492 + 4.5469731517664424e-05 (read, job bhh-t3-c08) | no sum on any grid. Audit of 50,000 random cells at 70,000 points: no violation, largest ratios 0.99249 (high bins) and 0.95397 (low bins). Interval recomputation of 200 cells: never below production, relative excess up to 7.7e-6 (high) and 7.0e-7 (low) (read) | no error found; 4 cells rerun (run) |
| (1/2)E°[A(o)], h = 2^-8, 199 levels (Aval 0.0005335768) | 0.0005335768196326644 (read, `cert/results/gaps_log.txt`) | lower 0.0005335768218190691, upper 0.0005335768226671162 on the same cells (read, Mac) | production 2.19e-12 below the second lower bound; equal numbers of candidate and positive cells at all 199 levels (read) |
| the same sum, h = 2^-7 and h = 2^-6 | 0.000491323782241829 and 0.0003861445146136201 (read) | lower 0.0004913237832658254 and 0.0003861445150222726 (read; h = 2^-6 rerun, run) | production lower by 1.02e-12 and 4.09e-13 |
| g of Theorem ub:thm:main(b) (UBval 0.8355996) | 0.8355995493792606 (read, job bhh-ub-s5a; the rerun in bhh-ub-s5-check returned the same double) | g_check 0.8355995493705973, g_lower 0.8355995493703662 on the table of the rerun (read, job bhh-ub-s5-check, mlds-deepdish2) | checker 8.663e-12 below the engine; UBval - g_check = 5.063e-8 (run) |
| g on nine smaller grids, among them the rows 0.8488232 and 0.8488281 of Table ub:tab:values | g_verified of the engine on Mac tables (read, `upper_bound/logs/engine_runs.log`) | g_check (read, `upper_bound/logs/check_runs.log`) | g_check below g_verified by 8.9e-16 to 8.9e-15 on eight grids in double precision and by 1.64e-12 on the grid 2 x 8 in single precision; equal seven-decimal values; smoke grid rerun (run) |
| B4 (BvalFour 0.6642253) | 0.664225390737 from the logged doubles (run) | larger upper bound of J and smaller lower bound of the gap term: the production doubles, so the same 0.664225390737 (run) | T, T2 and T3 enter from production only |

The rows of Table ub:tab:values without spurs and the row 12 x 16 with spurs (0.8381243) have no second check; Theorem ub:thm:upper uses only the last row.

## Reruns for this record

All runs used the Mac, nice -n 15, NUMBA_NUM_THREADS=2, OMP_NUM_THREADS=2, PYTHONDONTWRITEBYTECODE=1 and numba caches in the session scratchpad, one process at a time. After the runs, `find` on cert, upper, explore/Ao_term, paper and explore/independent_checks found no file outside `record/` changed after 08:28 UTC, when the first run started (run). Logs are in `record/logs`.

1. J, `compare_small.py 10 10` (J folder, 62 s): production J_upper and jind.py on 3,072 x 2,048 cells for (0.555, -0.12), (0.54, -0.08), (0.5, 0) and k = 2 at (0.6047, -0.0764). All 12 doubles equal the lines of `J/logs/compare_small_2_10.log`; for (0.54, -0.08) the sums 0x1.2fcd6cbcfbdb1p-1 and 0x1.29fb82d3a94f2p-1 equal the node values of job bhh-j-indep (run). Log: `rerun_J_compare_small_kexp10.log`.
2. T, `regress_tind.py` (T folder, 20 s): the eight hexadecimal doubles equal `T/logs/job_dryrun.log` (run); the production values in the script equal the umode 1 values of `cert/results/regress_u_mac.out` (read); relative differences 6.4e-14 to 1.36e-12 (run). Log: `rerun_T_regress_tind.log`.
3. T2 and T3, `compare_cells.py` with 4 cells each (T2_T3 folder, 11 s and 20 s). The seeds of the logged runs, 20261126 (T2) and 20261127 (T3), are not in the logs; a search over candidate seeds found them from the first cells. Production values and interval values equal the first four records of `runs/compare_T2.jsonl` and `runs/compare_T3.jsonl`; the T2 exact minima are equal; two T3 exact minima differ by at most 6.1e-13 relative, within their error estimates; in all 8 cells production <= interval value <= exact minimum (run). Files: `runs/rerun_compare_T2_seed20261126_4cells.jsonl`, `runs/rerun_compare_T3_seed20261127_4cells.jsonl`.
4. Gap term, `rerun_gap.py 6 1/128 128 6 coarse` (41 s): imports `gap_term/run_gap.py` unchanged and sets its output folder to `record/rerun_gap`. Level values, cell sets, first-level choice and result fields equal those of `gap_term/results` bit for bit, apart from the times. `gap_term/compare.py` against `cert/results/levels_coarse_cert.npy` printed a file byte-identical to `gap_term/logs/compare_coarse.txt` (sha256 08b18697...): 74 levels, 0 errors, equal counts, every production b_j below the second lower bound, totals 0.0003861445146136201 and 0.0003861445150222726 (run).
5. Upper bound, the smoke case of job bhh-ub-s5-check (w = 5, grid 2 x 4, k_e = 2): engine `upper/spur_final/run_ub.py` with the table saved to the scratchpad (9 s), then `upper_bound/ub_check.py --lower` (8 s). g_verified = 0.8641623202710315 equals the Mac and node values; g_check = 0.864162320271027 (0x1.ba737bcfffc39p-1) and g_lower = 0.8641623202710197 equal the earlier Mac runs; the table has sha256 2fe42cc7..., equal to the review copy `job_review/UB-result/numbers/out/mac_smoke/V_smoke_t6.npy` (run). The node gave g_check 0.8641623202710261, 8 units in the last place lower, for its own table, whose last bits differ because the engine's float sum `wsum` is compiled with fastmath (read, review UB-result). The engine files hash to the values printed by the job (77c6f73d, 545064f1, f0187a03, 4fc21daf) (run). The table was deleted after the check.
6. `recombine.py`: 20 checks, 0 failures (run). Log: `recombine.log`.

## Exact recombination of the final bounds

`recombine.py` uses Fractions of the logged doubles and of the decimals of the paper; it was written from the proofs of Theorem thm:main, Proposition prop:first, Proposition prop:d2 and Theorem ub:thm:main, and `cert/final_bound*.py` were not read.

- With kappa and c the doubles nearest 0.54 and -0.08, 15/8 kappa + c exceeds 0.9325 by 6.5e-17 (run).
- Production doubles: B2 >= 0.662237498905, B3 >= 0.663691813917, B4 >= 0.664225390737, rounded downward, as in the paper (run).
- The macros give 0.66422539055 >= BvalFour = 0.6642253 > 0.6642 (run).
- For J the larger of the two upper bounds and for the gap term the smaller of the two lower bounds are the production doubles, so B4 >= 0.664225390737 holds if, for each of these two terms, one of the two programs is correct (run). With the second-program values of J and of the gap term, B4 >= 0.664225390753 (run), 1.6e-11 higher.
- Without T2 and T3 the bound would be 0.656856669 (run), so 0.0073687 of the stated bound rests on T2 and T3, which have no second sum.
- Proposition prop:first at (0.555, -0.12): either-program bound 0.6559789785 > 0.6559 (run). Proposition prop:d2: 0.644216258340 > 0.6442 (run).
- Upper bound: UBval - g_check = 5.0629e-8, UBval - g_verified = 5.0621e-8, g_check - g_lower = 2.311e-13 (run).

## What each second program read from the production code

Every program was written from the paper. The lists below come from the item results; each item states that its code uses no production arithmetic.

- J (`J/jind.py`): `cert/verified.py` lines 1 to 28 and its def lines, lines 296 to 301 and 329 to 336 (signatures and docstrings of G_upper and J_upper). These ranges also showed three lines of arithmetic: the cap at 1, the indicator rule and the return line of the Theta routine; jind.py takes its indicator rule from Section 7 of the paper and computes Theta by another series in decimal arithmetic. Also the usage, argv and call lines of `cert/run_ext.py` and `cert/run_verified.py` (grid M = 3 x 2^kexp, K = 2^(kexp+1)), the logs, `cert/cluster/make_job.py`, `poll_job.sh` lines 1 to 30, `upper/cluster/make_job_ub.py` lines 1 to 60 and job file headers. J_upper and G_upper were called through their interfaces only.
- T (`T/tind_core.py`, `tind_cells.py`, `run_grid.py`): `cert/run_ext_u.py` (whole, runner); `cert/verified.py` lines 763 to 777 (zeta_grid, tau_grid); `cert/verified_ext.py` lines 508 to 511; `cert/verified_ext_u.py` lines 1 to 20, its def lines, lines 28 to 72 (setup and loop headers of T3_lower_u) and a grep of lines 72 to 120 (accumulation and stop lines). That grep served only `prod_harness.py`, which replaces four loop or accumulation lines of the production source to obtain production cell values. Also `cert/regress_u.py`, `cert/run_T.py` lines 1 to 30, the job tools and the logs. All of this except the runner and the grid builders was read after the implementation and its first comparison; verified_union.py, cell_geometry, Hlo_any and union_geometry were not read.
- T2 and T3 (`T2_T3/exact_mp.py`, `geom_mp.py`, `cell_iv.py`): `cert/run_ext_u2.py` and `run_ext_u3.py` (whole); `cert/verified_ext_u2.py` lines 1 to 15, 23 to 40, 86 to 94 and 96 to 144; `cert/verified_ext_u3.py` lines 1 to 44, 576 to 590 and 654 to 828, a range that printed the whole body of psi3j_low_cell_u (cell_iv.py follows Proposition prop:cells3 of the paper, not that body); `cert/verified_ext.py` def lines and lines 508 to 511; import and def lines of `verified_union.py` and `verified.py`; `make_job.py`; job file headers; `cert/results/cluster_log.txt` lines 8 to 10. Production cell values came from the extracted job archive `prod_t3/` (sha256 dab185a4..., byte-identical to cert/), called through the cell interfaces.
- Gap term (`gap_term/gapcore.py`, `run_gap.py`): the production logs and level files; after gapcore.py and run_gap.py were complete and the coarse run had finished, `cert/run_ao.py` lines 40 to 51, 61 to 64, 66 to 79 and 114 to 163 with grep hits at lines 80, 94, 98 and 177, and `cert/aoverified.py` decorator and def lines, line 33 and lines 250 to 256, 335 to 345, 448 to 452 and 462 to 468 (docstrings and first allocation lines of cell_probs_v, level_E_v, tail_hi and level_value_v). The audit called partition, dcut_and_tail, vtable, cell_probs_v, level_E_v and level_value_v.
- Upper bound (`upper_bound/ub_check.py`, `ivfix.py`, `automaton_check.py`, `classes_check.py`, `kernels_check.py`): `upper/spur_final/run_ub.py` (whole); `ub_automaton.py` lines 1 to 60 and a grep of its def and return lines; `ub_engine.py` lines 1 to 60, 61 to 80 (up, spur_dir), 251 to 262, 509 to 512, 837 to 843, 915 to 937 and the index expressions at lines 384, 550 and 662; the docstring of make_spur in `ub_classes.py` and about 20 lines after it; `upper/cluster/make_job_ub.py`; the head of `bhh_ub_s5a.nomad`; the logs. The checker imports no engine module and reads only the saved table V; tests called build, make_classes, make_spur, build_cost_tables and Problem.residual_ref through their interfaces.

Both programs of each pair implement the formulas of the paper, so an error in a formula of the paper would enter both. Simulations test some of these formulas against the definitions: g(r, z) for T (six triangles, within 1.36 standard errors), the probabilities of T2 and T3 (81 comparisons, within 2.5 standard errors) and the events of the gap term (read).

## Cluster runs

Completed (read, `SUBMITTED_JOBS.md`):

| Job | Job file | Node, resources | Result |
|---|---|---|---|
| bhh-j-indep | `J/cluster/bhh_j_indep_dd5.nomad` (sha256 e8399426..., archive b5174f29...) | mlds-deepdish5, 6 cores, 2,048 MB | 5,910 s; U = 0.5877231542406642, L = 0.5875455390019468; exponent-10 doubles equal to the Mac |
| bhh-ub-s5-check | `upper_bound/bhh_ub_s5_check.nomad` (sha256 b404195f..., archive 4503ef9a...) | mlds-deepdish2, 6 cores, 73,728 MB, 30,000 MB disk | 11,994 s; engine rerun 0.8355995493792606, g_check 0.8355995493705973, g_lower 0.8355995493703662, ACCEPTANCE PASS |

`J/cluster/bhh_j_indep.nomad` (deepdish2) has the same job name and needs no run.

Submitted at 09:34 UTC on 26 November 2026 under the user's pre-approval of 23 November, after review workflow wf_f7de4ad2-c81 (no blocker; files in `job_review/T-J17/`); acceptance rules in `SUBMITTED_JOBS.md`:

| Job | Job file | Node, resources | Allocation | Run time |
|---|---|---|---|---|
| bhh-indep-t | `T/cluster/bhh_indep_t_dd5_16.nomad` (sha256 c2813f18..., archive 03779c13...) | mlds-deepdish5, 16 cores, 2,048 MB | dfe6228c | ran 57,447 s, ended 01:31 UTC on 27 November: T >= 0.017684669298555063 >= Tthree 0.0176846692, 2.667e-11 relative above production; PASSED (SUBMITTED_JOBS.md) |
| bhh-j-indep17 | `J/cluster/bhh_j_indep17_dd2.nomad` (sha256 d7bc3dfc..., archive b5174f29...) | mlds-deepdish2, 6 cores, 2,048 MB | 166c27c6 | ran 39,251 s, ended 20:28 UTC: U = 0.587678741595299 <= Jval 0.5876787417 (production V = 0.5876787416494741, job bhh-c08-j17), L = 0.5875899322060827; ACCEPTANCE PASS (accept_j17.py) |

Remaining (written, not submitted; each run needs the user's approval under the cluster rules):

| Job | Job file | Node, resources | Commands | Run time | Purpose |
|---|---|---|---|---|---|
| bhh-indep-t (replaced) | `T/cluster/bhh_indep_t.nomad` (sha256 3c7f629c..., archive 03779c13...) | mlds-deepdish5, 32 cores, 2,048 MB | regress_tind.py; run_grid.py 0.54 -0.08 8 7 1.0 0.00075 1.001 5.5 0.00125 --mode paper --chunks 40 --label final | 9.5 h, range 7 to 14 h (estimate, item T) | replaced by `T/cluster/bhh_indep_t_dd5_16.nomad`, which runs; do not submit this file while bhh-indep-t runs, because it declares the same job name and Nomad would replace the running allocation |
| bhh-indep-t-upper (optional) | `T/cluster/bhh_indep_t_upper.nomad` (sha256 f83ab5c2..., same archive) | mlds-deepdish5, 32 cores, 2,048 MB | regress_tind.py; run_grid.py ... --mode exact --upper | about 20 h (estimate, item T) | exact-mode lower bound and an upper bound of T |
| bhh-t2t3-audit | `T2_T3/bhh_t2t3_audit.nomad` (sha256 506eaf8d..., archive 29f44ab1...) | mlds-deepdish5, 32 cores, 16,000 MB | audit_parallel.py T2 1000000 7001 2 2000 32 T2big; audit_parallel.py T3 1000000 8001 1 300 32 T3big | about 15 min and 2 h (estimate, item T2_T3) | audit of 10^6 cells per grid (0.34 percent of the 295,271,024 cells of T2, 3.1 percent of the 31,976,658 cells of T3) |
| jind.py at exponent 17 | submitted as bhh-j-indep17 (see above) | | | | |
| bhh-indep-t2 | `T2_T3/fast/t2/cluster/bhh_indep_t2_dd5_16.nomad` (sha256 84d567c3..., archive 323a6b95...; reviewed 32-core file 73f93163...) | mlds-deepdish5, 16 cores, 4,096 MB | regress_t2.py; run_t2.py 0.54 -0.08 9 0.000625 0.575 0.02 192 --chunk-levels 23 --per-level --label final --expect 0.0059144067 | ran 8,129 s, ended 02:02 UTC on 27 November (alloc 4ee8660d) | second lower bound of T2 on the final grid: T2 >= 0.005914406741469887 >= Ttwo 0.0059144067, 2.94e-11 relative above production; PASSED (SUBMITTED_JOBS.md) |
| bhh-indep-t3 | `T2_T3/fast/t3/bhh_indep_t3_dd5_16.nomad` (sha256 0e2893f1..., archive de386658...; rechecked 32-core file 216335d2...) | mlds-deepdish5, 16 cores, 2,048 MB | two self-tests; run_t3.py high and low on the final grid; combine_t3.py | about 1.8 h (estimate) | second lower bounds of the high and low bins of T3 on the final grid (program sound after one fix); submitted at 18:39:59 UTC on 26 November, alloc 5e431b73; PASSED: high >= 0.00140884528117987977764, low >= 0.0000454697315183957022, both at most 1.7e-11 relative above production (SUBMITTED_JOBS.md) |

At 08:45 UTC mlds-deepdish5 also ran bhh-c08-j17, bhh-deg-c08 and bhh-g4j-c08 (read, project state note), so nomad node status must show 32 free cores before the three 32-core jobs can start.

## Open points

1. T2 has a second sum only on a coarse grid of 737 cells, and T3 has none, although the plan lists a coarse full recomputation for T3 as for T2. The audits sample 0.020 percent (T2) and 0.16 percent (T3) of the cells and cannot detect an error in the enumeration of the cells or in the summation.
   - Option 1: submit bhh-t2t3-audit and compute a coarse interval sum of T3 on the Mac (about 700 cells, about 26 minutes at 2.2 s per cell, estimate from `T2_T3/logs/compare_T3.log`); Section 11 then states that T2 and T3 rest on the production routines, tested by audits.
   - Option 2: in addition, write fast second implementations of the cell values of Propositions prop:cells2 and prop:cells3 in doubles with nextafter, as the program for T does, and run them on the final grids. The production runs took 13,959 s (T2) and 4,917 + 2,257 s (T3) on 32 cores (read).
   - Recommended: Option 2. The goal of Option 1 of 25 November is that no stated bound rests on a single program, and 0.0073687 of the bound 0.6642253 comes from T2 and T3 (run); Option 1 can start now as the first step of Option 2.
2. The final gap-term run chooses its first-level cells on the grid h = 2^-7, which leaves out 583 cells that both programs find positive on h = 2^-8; with all 19,080 cells the second program gives 0.0005338676178452865 (read, item gap).
   - Option 1 (recommended): keep Aval = 0.0005335768. Both programs give at least this value, and the gain of 2.9e-7 does not change 0.6642.
   - Option 2: rerun run_ao.py with the choice grid h = 2^-8 (about one hour on the Mac, estimate) and state about 0.0005338676.
3. The production job bhh-c08-j17 (J on 393,216 x 262,144 cells) is running. If the paper takes its value, J rests on J_upper alone until jind.py runs at exponent 17; the fit in `SUBMITTED_JOBS.md` predicts that J_upper then exceeds the jind upper sum by about 5.4e-11.
4. Paper text that the merge has to change: Appendix B says that `bhh_ub_s5b.nomad` has not run and that no number comes from it; its four files of `upper/spur_final` ran in bhh-ub-s5-check and returned UBlog again. The column "Computations" of Table tab:machines does not list the second-program runs (J on the node, the upper-bound check on deepdish2 with mpmath 1.3.0, the gap term and the smaller checks on the Mac); their Python, NumPy and Numba versions equal those of the existing rows. The engine part of the rerun took 7,860.7 s, against 12,091.9 s for bhh-ub-s5a; the review UB-result infers from the phase times that bhh-c08-j-finer shared the cores of bhh-ub-s5a (read).
5. Corrections to the item drafts: the T2 interval excess is at most 6.12e-5, so "6.1e-5" (the T2_T3 draft says 6.2e-5); the automaton comparison of the upper bound covers 12 pairs (w, d) and not (3, 1) and (4, 1), so "every designated index" overstates it; the upper-bound draft calls bhh-ub-s5-check unrun and lists the hashes before the acceptance change (ub_check.py 7a5e1673..., job file 0a8b1292..., archive 7f447c5b...; now a9f77aab..., b404195f..., 4503ef9a..., make_job_check.py f8debe1d...).
6. Facts that limit the checks:
   - The T audit has little power at levels below 0.05 (median P/Xhi 0.034), which hold about 2e-6 of the sampled sum.
   - The production interface of T2 and T3 returns only the sum over the three open vertices, so a per-vertex error offset by slack at another vertex would not show.
   - 660 production cell values of T2 and 561 of T3 are negative subnormal numbers (smallest -3.275e-316); they are valid lower bounds, and the paper does not mention them.
   - The lower sum of J is not stated in the paper; quoting the enclosure needs one sentence (monotonicity in the proof of Proposition prop:Jcells with every corner exchanged).
   - J_upper exceeds the jind upper sum by 7.95e-13 + 1.358e-16 per row; the constant part is unexplained and lies in the safe direction (read, `SUBMITTED_JOBS.md`).
   - The directed rounding of Theta, the weights and the row sums of jind.py relies on Python's decimal module (libmpdec), which production does not use.
   - The interval function iv.atan2 of mpmath 1.3.0 missed the 60-digit value in 174 of 3,000 tests (read, item T2_T3), so `cell_iv.py` uses its own arctangent and takes only iv.exp, iv.sqrt and iv.pi from mpmath. No file of cert/ or upper/ outside the tests and review copies calls iv.atan2 (run, grep); the upper-bound program encloses the arcsine by its own routine checked with the interval sine (`upper/spur_final/ub_classes.py` lines 400 to 446, read).

## Commands

Run in the folder of each program (see the item folders for the tests):

    python3 jind.py 3 0.54 -0.08 16 --chunks 64                                   # J
    python3 run_grid.py 0.54 -0.08 8 7 1.0 0.00075 1.001 5.5 0.00125 --mode paper  # T (job bhh-indep-t)
    python3 audit.py T2|T3 <ncells> <seed> <npts> <ncorner_cells> <out.jsonl>     # T2, T3 audit
    python3 compare_cells.py T2|T3 <ncells> <seed> <out.jsonl>                     # T2, T3 interval cells
    python3 run_gap.py 8 1/32:1/1024,1/8:1/512,1:1/256 304 7 final                  # gap term
    python3 ub_check.py --V V_s5.npy --rule late --w 5 --h2 5 --Ng 6 --Ny 8 --sub 3 --tail 12 --spur \
        --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 --lower --bound 0.8355996   # upper bound
    python3 recombine.py                                                            # final sums (record)

## Files of this record

- `RESULTS.md` (this file); `recombine.py` (sha256 c5808242...), exact sums of the final bounds; `rerun_gap.py` (sha256 a45cb941...), the gap-term rerun with redirected output.
- `draft_independent_implementations.tex`: the paragraph "Independent implementations" for Section 11, Table tab:indep and the rows for Tables tab:files and tab:filesub, with PENDING comments for the jobs bhh-indep-t and bhh-t2t3-audit. A scratch copy of the paper with these parts inserted compiled with pdflatex without errors, undefined references or overfull lines (78 pages) (run).
- `logs/`: `rerun_J_compare_small_kexp10.log`, `rerun_T_regress_tind.log`, `rerun_T2_compare_cells.log`, `rerun_T3_compare_cells.log`, `rerun_gap_coarse.out`, `rerun_gap_compare_coarse_vs_cert.txt`, `rerun_ub_engine_smoke.out`, `rerun_ub_engine_log.txt`, `rerun_ub_check_smoke.out`, `rerun_ub_check_log.txt`, `recombine.log`.
- `runs/`: the two rerun files of `compare_cells.py`; `rerun_gap/`: logs and results of the gap-term rerun.
