# Cluster jobs of the independent checks (submitted 26 November 2026, 04:34 UTC)

Both jobs were reviewed before submission by the workflow wf_f8ec43ce-fe1 (four reviewers and one verifier; review files in job_review/). No reviewer found a blocker.

## bhh-j-indep (J, independent program jind.py)

- Job file: J/cluster/bhh_j_indep_dd5.nomad (sha256 e8399426748ee9771c8aadab8d08e9797d7191efc876f12e4af1115708da55ae). It differs from J/cluster/bhh_j_indep.nomad only in line 12, the node name mlds-deepdish5 instead of mlds-deepdish2, because deepdish2 had no free cores once the upper-bound check was placed there. Source archive unchanged: b5174f29f622f0ae4fa7c687c697e381f45ae2fd4c52c827733edf1f08a672b1.
- Do not submit J/cluster/bhh_j_indep.nomad while this job runs: it declares the same job name, and Nomad would replace the running allocation.
- Allocation 3d4ee440 on mlds-deepdish5 (node 6e06dbf6), 6 cores, 2048 MB. Expected main command: about 2.8 hours, range 2.2 to 3.6 (estimate of the reviewer J-file).
- Logs are saved by cert/cluster/poll_job.sh to J/cluster/results/.
- Acceptance (from the review J-file):
  1. The header shows the archive sha256 above, reserved cores 6, numpy 2.3.5 and numba 0.62.1; every command ends with "=== exit code 0"; the last line says "failed commands: 0".
  2. The line for k=3 kappa=0.54 c=-0.08 grid=196608x131072 has an upper sum U with U <= 0.5877231543 in exact arithmetic (Fraction of the double against the decimal). This confirms the paper's value of J (macro Jval).
  3. Its lower sum L satisfies L <= U and L <= 0.5877231542681512 (the production double).
  4. Expected but not required: the exponent-10 line gives the Mac doubles upper 0x1.2fcd6cbcfbdb1p-1 and lower 0x1.29fb82d3a94f2p-1. A difference in the last digits between x86_64 and arm64 needs an explanation, not a rerun.
- Result: rules 1 to 3 pass and rule 4 holds. Logs saved at 06:34 UTC on 26 November 2026 in J/cluster/results/bhh-j-indep_3d4ee440_{stdout,stderr,status}.txt.
  1. The header shows machine x86_64, reserved cores 6, archive b5174f29..., numpy 2.3.5, numba 0.62.1 and llvmlite 0.45.1. Both commands ended with "=== exit code 0", and the log ends at 06:12:43Z with "failed commands: 0". The main command took 5,910 s (1.64 hours), below the reviewer's range of 2.2 to 3.6 hours.
  2. U = 0.5877231542406642 (0x1.2cea0c9d21988p-1), and Fraction(U) <= 0.5877231543 with a margin of 5.93e-11. The exact decimal row total printed by jind, 0.587723154240664128133..., lies 1.08e-16 below U, so U is that total rounded up to a double.
  3. L = 0.5875455390019468 (0x1.2cd2c4d5d91dap-1), so L <= U and L <= 0.5877231542681512.
  4. The exponent-10 doubles on the x86_64 node equal the arm64 Mac values bit for bit (upper 0x1.2fcd6cbcfbdb1p-1, lower 0x1.29fb82d3a94f2p-1).
- Gap to the production routine: the production J_upper value exceeds jind's U by 2.749e-11 at exponent 16, and the review measured 1.213e-12, 1.631e-12 and 2.461e-12 at exponents 10, 11 and 12 (job_review/J-file/calib_*.out). A least-squares fit gives gap = 7.95e-13 + 1.358e-16 x (number of rows, 3 x 2^kexp), with residuals below 2.5e-15 at all four exponents. The production routine rounds its running total upward after each row (cert/verified.py lines 366 to 369), which adds about one unit in the last place of 0.5877 (1.11e-16) per row, whereas jind adds its rows exactly in decimal arithmetic; the part of the gap that grows with the row count is consistent with that rounding (inference, not tested separately). The constant part, 7.95e-13, is not explained. The fit predicts a gap of 5.4e-11 at exponent 17.
- Speed: 1.37 microseconds per cell and thread on deepdish5, so jind at exponent 17 needs about 6.5 hours on 6 cores (estimate: four times the cells of this run).

## bhh-ub-s5-check (upper bound, independent checker ub_check.py)

- Changed after the review (finding F1 of UB-params, confirmed by verify-UB-params): the only pass/fail field of the checker, check_ge_engine_r_max, encoded a test that the agent had dropped, and it would print 0 for an expected difference with a chance of about one half. ub_check.py now takes --bound and --expect-g, prints the fields g_check_le_bound, engine_value_found, g_lower_le_g_check, g_lower_le_engine_g, engine_g_equals_expected (information only) and acceptance, prints a line "ACCEPTANCE PASS: ..." or "ACCEPTANCE FAIL: ...", and exits with code 3 on FAIL. make_job_check.py passes "--bound 0.8355996 --expect-g 0.8355995493792606" to the main check command only.
- Digests after the change: ub_check.py 7a5e1673... -> a9f77aabb2bfcdcadb93b771cacbd40ea512421c125c43062e248770b75bad79; job archive 7f447c5b... -> 4503ef9ad9a1fee9191ca3a2a5b6cfb668d1b5d57164a77265f328fcddbaae36; job file b404195f574ae6fea2c03355f340fee13bedb8bf753d30be72dfc3cc06cd98e0; the four engine files still pack to 9528e907... (job bhh_ub_s5b). Backups: upper_bound/ub_check.before_acceptance.py, make_job_check.before_acceptance.py, bhh_ub_s5_check.before_acceptance.nomad.
- Local test after the change: test_job_locally.py printed the new archive digest, "ACCEPTANCE PASS: engine_value_found=1, g_lower_le_g_check=1, g_lower_le_engine_g=1" and "failed commands: 0" (upper_bound/logs/test_job_locally_acceptance.log).
- Allocation d3c8e8ef on mlds-deepdish2 (node 5f0a86f1), 6 cores, 73,728 MB, ephemeral disk 30,000 MB. Expected: 4.7 to 6.6 hours (estimates of the reviewers). Peak memory about 54.4 GB, upper value 61.2 GB (estimate). The table V_s5.npy takes 27,009,220,736 bytes in the allocation directory and is deleted by the last command.
- Logs are saved by cert/cluster/poll_job.sh to upper_bound/results/.
- Acceptance (from the reviews UB-params and UB-dryrun):
  1. compare_order.py prints "ORDER AND TABLES EQUAL"; the smoke checks pass.
  2. The main ub_check line on V_s5.npy has states=6752305152, dtype=float32, frontier_live=159 and spur_rows=168, and the job prints "ACCEPTANCE PASS" for it, which means g_check <= 0.8355996 exactly, g_lower <= g_check and g_lower <= the rerun's g_verified. Expected margin to 0.8355996: about 5.06e-8.
  3. For the record: engine_g_equals_expected=1 (the rerun reproduces 0.8355995493792606 with the files of upper/spur_final); check_minus_engine_r_max may be negative, by about 1e-12 to 3e-11, because the engine's cost tables are looser.
  4. The last delete line reads "deleted V_s5.npy (27009220736 bytes)".
- Result: rules 1 to 4 pass. Logs saved at 08:04 UTC on 26 November 2026 in upper_bound/results/bhh-ub-s5-check_d3c8e8ef_{stdout,stderr,status}.txt. The job ran on mlds-deepdish2 from 04:34:03Z to 07:53:57Z (3.33 hours) and ended with exit code 0 and no restarts.
  1. compare_order.py printed "ORDER AND TABLES EQUAL", test_enclosures.py printed "ALL PASS", and the smoke check printed "ACCEPTANCE PASS".
  2. The main check line has states=6752305152, dtype=float32, frontier_live=159, spur_rows=168 and "ACCEPTANCE PASS: g_check_le_bound=1, engine_value_found=1, g_lower_le_g_check=1, g_lower_le_engine_g=1". In exact arithmetic, g_check = 0.8355995493705973 (0x1.abd3b44232b71p-1) lies 5.0629e-8 below 0.8355996, g_lower = 0.8355995493703662 (0x1.abd3b4423234fp-1) lies 2.311e-13 below g_check, and the engine's g_verified lies 8.663e-12 above g_check.
  3. engine_g_equals_expected=1: the engine rerun gave g_verified = 0.8355995493792606 again, and its log line equals the bhh-ub-s5a line in every field other than date, tag and times (28 sweeps, r_min 0.835597215904, r_max 0.835599549379). check_minus_engine_r_max is -8.403e-12.
  4. The log reads "deleted V_s5.npy (27009220736 bytes)" and ends with "failed commands: 0".
- Engine files: this job packed the four engine files of upper/spur_final (archive 9528e907, the files of the job file bhh_ub_s5b.nomad, which has not run), whereas bhh-ub-s5a ran those of upper/spur (archive 1f96e3b2). ub_automaton.py and run_ub.py are identical in both sets. ub_classes.py and ub_engine.py differ only in docstrings, in five class parameters (h, Ng, Ny, ggrid, ygrid) stored in the spur-table dictionary, and in a test in ub_engine.Problem that refuses spur tables made for other classes (diff of upper/spur against upper/spur_final, checked on 26 November). The checked table therefore comes from the upper/spur_final files. The upper-bound theorem (paper/bhh_bounds.tex lines 2610 to 2613) states that some table satisfies the certificate inequality with g = 0.8355996, so this check confirms the theorem with the table of this job. The paper's sentence "This job has not run, so no number of this paper comes from it" about bhh_ub_s5b.nomad remains true for that job file, but the next merge should add that its four files ran in bhh-ub-s5-check.
- Review after the job: workflow wf_8de621b7-f00 (three reviewers; files in job_review/UB-result/).
  - Acceptance logic, confirmed: ub_check.py line 329 compares Fraction(g_check) with Fraction('0.8355996'); g_check is the maximum over all 6,752,305,152 states with upward rounding; no code path prints PASS after a failed test; on small grids an exact rational recomputation from the checker's tables found no violation in 2,816, 3,001 and 60,001 states.
  - Numbers, confirmed: every derived field in the logs equals its recomputation.
  - Provenance: every hash and command matches the submitted job file. The reviewer returned "refuted" only because of the engine-file difference above, since its brief, written on the wrong assumption that the files equal those of bhh-ub-s5a, said to count any mismatch as a blocker.
- Run time: the engine part took 7,860.7 s, whereas bhh-ub-s5a took 12,091.9 s on the same node with 6 threads. The numbers reviewer infers from the phase times that bhh-c08-j-finer shared the same 6 physical cores during all of bhh-ub-s5a and stopped 562 s after this engine run started.
- Smoke case: the cluster's smoke g_check is 8 units in the last place below the Mac value. The engine's float sum is compiled with fastmath, so the last bits of its float table depend on the CPU (inference of the numbers reviewer; the effect, 8.9e-16, does not change any bound because the checker rounds upward for whatever table it reads).
- Housekeeping: a reviewer's Python run wrote upper_bound/__pycache__ (five .pyc files, 08:15 UTC); the folder was moved to the session scratchpad.

## Found during the review, outside these jobs

The running job bhh-c08-j-finer (cert/cluster/bhh_c08_j_finer.nomad, line 83) passes 32 as the grid exponent of run_ext.py J instead of 17. J_upper then has 3 x 2^32 by 2^33 cells and an array of 103 GB in a 16 GiB container, so the job cannot finish (review J-file, finding N1; checked against cert/run_ext.py lines 18 to 22 and cert/verified.py lines 332 to 342). The intended grid 393,216 x 262,144 needs exponent 17.

## Jobs submitted at 09:34 UTC on 26 November 2026

Both jobs were reviewed before submission by workflow wf_f7de4ad2-c81 (three reviewers; files in job_review/T-J17/), and no reviewer found a blocker. They were submitted under the user's pre-approval of 23 November for cluster jobs of this project, after nomad job plan reported "All tasks successfully allocated" for each, with nomad job run -check-index 0.

### bhh-indep-t (T, independent program run_grid.py)

- Job file: T/cluster/bhh_indep_t_dd5_16.nomad (sha256 c2813f18d1bb8ca932f52e273a982f72c7e92bf90189e1c99d3e301bfa39522c), written by cert/cluster/make_job.py with BHH_NODE=mlds-deepdish5 and the four files of T/ as BHH_EXTRA_SOURCES. It differs from T/cluster/bhh_indep_t.nomad only in line 586 (cores 16 instead of 32), because deepdish5 had about 16.8 free cores at 09:33 UTC (observed). Archive 03779c131bb8b16747ac37412698e1dee4d81d7b303faf98e88d9c938786680c: 14 members, of which the 10 cert/ files are packed by make_job.py and not imported.
- Do not submit T/cluster/bhh_indep_t.nomad while this job runs: it declares the same job name.
- Allocation dfe6228c on mlds-deepdish5 (node 6e06dbf6), 16 cores, 2048 MB (measured peak 0.5 GB or less). Expected run time about 14 hours, range 10 to 20 hours, with the first progress line about 19 minutes after the start (estimates of the review T-archive-resources-runtime). With this job about 47 of the 48 logical CPUs of deepdish5 are reserved, so threads share physical cores; this can slow this job and the others on the node by up to a factor of 1.3 (estimate).
- Logs are saved by cert/cluster/poll_job.sh (poller bs99jg7op) to T/cluster/results/.
- Acceptance:
  1. The header shows reserved cores 16, archive 03779c13..., numpy 2.3.5 and numba 0.62.1; both commands end with "=== exit code 0"; the log ends with "failed commands: 0"; the allocation has no restart.
  2. regress_tind.py prints four lines "T kappa=..." and then "consistent". With 16 threads its last bits differ from the 2-thread Mac log T/logs/job_dryrun.log, because the number of blocks is 4 x threads; the review T-commands computed the 16-thread values on the Mac (job_review/T-J17/T-commands/regress_nb.log). A difference from those needs an explanation, not a rerun.
  3. run_grid.py prints exactly "grid: kappa=0.54 c=-0.08 zeta cells 2122 (first 0.00075, growth 1.001, last edge np.float64(5.504227495361902)), split at edge index 848 (zeta np.float64(1.000487306453591)), h_fine 2^-9, h_coarse 2^-8, d=0.00125", then 40 progress lines per part, the last ones ending with "squares 80142/80142" (fine) and "squares 19946/19946" (coarse).
  4. Pass condition: the RESULT line "... T >= X = H; ..." has float.fromhex(H) == float(X) and Fraction(float.fromhex(H)) >= Fraction('0.0176846692') (macro Tthree).
  5. Expected, not required: X exceeds the production double 0.017684669298083384 by a relative 1e-11 to 5e-11 (prediction 2.7e-11 to 2.8e-11, X near 0.01768466929857; review T-commands, from 40,000 cells of the final grid); the fine part A exceeds 0.01542921529663542 by 1e-13 to 8e-13, and the coarse part B exceeds 0.0022554540014479672 by 1e-14 to 1e-13.

### bhh-j-indep17 (J at exponent 17, independent program jind.py)

- Job file: J/cluster/bhh_j_indep17_dd2.nomad (sha256 d7bc3dfcb9e45343c27408ede7006da5109a958725089aea6b45874974f30cfb), same archive b5174f29... as bhh-j-indep. Commands: jind.py 3 0.54 -0.08 10 --chunks 1, then jind.py 3 0.54 -0.08 17 --chunks 128 on the grid 393,216 x 262,144 of production job bhh-c08-j17. The option --chunks only splits the rows for the progress output (bit-identical sums at exponent 10 for chunks 1, 7 and 128, review J17).
- Allocation 166c27c6 on mlds-deepdish2 (node 5f0a86f1), 6 cores, one thread per physical core of the i7-6850K, 2048 MB (peak about 0.5 GiB). Expected run time about 15.6 hours, range 13.0 to 18.9 hours, so it ends after bhh-c08-j17; each 3072-row chunk should take about 440 s (370 to 530 s). A later job on the sibling logical CPUs would slow it by 1.5 to 1.9 times (estimates of the review J17).
- Logs: poller b3ehxn1u8 to J/cluster/results/.
- Acceptance (script job_review/T-J17/J17-all/scripts/accept_j17.py <stdout> <V>, which prints ACCEPTANCE PASS or FAIL): V is the value in the bhh-c08-j17 line "J_upper k=3 kappa=0.54 c=-0.08 grid=393216x262144 value=V", and Jval = ceil(Fraction(V) x 10^10) / 10^10.
  1. The header shows reserved cores 6, archive b5174f29..., numpy 2.3.5 and numba 0.62.1; both jind headers show threads=6; both commands end with exit code 0; the log ends with "failed commands: 0".
  2. The exponent-10 line equals that of bhh-j-indep up to " seconds_rows=" (upper 0x1.2fcd6cbcfbdb1p-1, lower 0x1.29fb82d3a94f2p-1, undecided indicators 6 and 2), and so do both exact decimal lines.
  3. The main line has grid=393216x262144 and follows "rows 393216/393216"; U is the smallest double at or above the exact decimal upper sum, and L the largest double at or below the exact decimal lower sum.
  4. U <= Jval.
  5. L <= U and L <= V.
  Expected, not required: V - U = 5.418e-11 within 1e-12; U - L about 8.88e-5; U below 0.5877231542406642 and L above 0.5875455390019468; V about 0.5876787341 (estimate).

## Prepared at 13:50 UTC on 26 November 2026, not yet submitted: second programs for T2 and T3

Workflow wf_46313e51-5e1 wrote both programs from the paper, tested them on the Mac and had each reviewed adversarially: T2 "sound"; T3 "fix-needed" (finding 1: the acceptance tested only the lower side), fixed, then rechecked "sound". At 13:45 UTC deepdish5 had 4,424 MHz (0.8 cores) free and bhh-c08-j17 was still running (observed), so neither job can start there now. Plan: when bhh-c08-j17 ends, submit bhh-indep-t3 with 16 cores, then bhh-indep-t2 with 16 cores when 16 cores are free again. The 16-core files differ from the reviewed 32-core files only in the cores line (diff checked); NUMBA_NUM_THREADS follows the reserved cores.

### bhh-indep-t2 (T2, independent program t2_core.py)

- Reviewed job file: T2_T3/fast/t2/cluster/bhh_indep_t2.nomad (32 cores, 4096 MB, sha256 73f93163...); 16-core copy to submit: T2_T3/fast/t2/cluster/bhh_indep_t2_dd5_16.nomad (sha256 84d567c31b38bb4d1a7b543104099c7fd59dea3dbd6f273db8a861e95bbc164c). Archive 323a6b95dd28bcc9b436a7e957b62a07d1ccb050db549709dcb3b1a5c2c97962 (14 members; t2_core.py a812edad..., run_t2.py 53aba98b..., regress_t2.py 52bbf681..., tind_core.py d0d149ff...).
- Commands: regress_t2.py; run_t2.py 0.54 -0.08 9 0.000625 0.575 0.02 192 --chunk-levels 23 --per-level --label final --expect 0.0059144067 (h = 2^-10, 321,296 squares, 919 used level cells, 295,271,024 cells).
- Run time with 16 cores: about 2.0 to 2.5 hours, range 1.6 to 5 hours (estimate: twice the builder's 32-core estimate of 1.0 to 1.25 hours).
- Acceptance (builder's rules 1 to 5, with two changes):
  1. Header: archive 323a6b95..., reserved cores 16, numpy 2.3.5, numba 0.62.1; both commands end with "=== exit code 0"; "failed commands: 0".
  2. regress_t2.py prints "REGRESS kxy=3 zeta_step=0.05: 0x1.608ad80d4d644p-9", "REGRESS kxy=4 zeta_step=0.0125: 0x1.2ce92e21ab60bp-8" (both equal to the Mac) and "REGRESSION EQUAL". The 256 blocks of squares do not depend on the thread count, so these doubles should not change with 16 threads; a difference needs an explanation, not a rerun.
  3. The main command prints the file hashes above and the line "GRID final kappa=0.54 c=-0.08 h=2^-10 squares=321296 zeta_cells=920 (step 0.000625, first edge 0.0, last edge 0.5750000000000001) levels 0..919: used 919, skipped 1; cells 295271024; d=0.02 rings=192 blocks=256 threads=16" (threads=16 instead of the builder's 32).
  4. 40 PROGRESS lines, the last beginning "PROGRESS chunk 40/40 levels 898..919 done (919/919 level cells)"; 919 LEVEL lines; a COUNTERS line beginning "COUNTERS cells 295271024,".
  5. The RESULT line "... 4 pi kappa sum >= D >= v = H, seconds S" and the line "ACCEPTANCE PASS: T2_lower >= 0.0059144067 in exact rational arithmetic, margin M" (Fraction(D) >= Fraction('0.0059144067')).
  6. Added here, required (the T3 review's finding 1 applies to T2 as well): (v - P)/P <= 1e-7 in exact arithmetic, with P = 0.005914406741295985 (production, cert/results/cluster_log.txt line 8). The limit lies above the worst-case loss of a downward-rounded running sum over 295,271,024 cells, 295,271,024 x 2^-52 = 6.6e-8 relative. Expected excess: 6e-15 to 1.2e-14 absolute (about 1e-12 to 2e-12 relative), so D near 0.00591440674130 and margin M near 4.1e-11 (estimates of the builder); an excess above 1e-10 relative needs a cell-level explanation before the paper states agreement.
- Independence note from the builder: one sed command displayed eight accumulation lines of the older production routine T2p_lower (cert/verified_ext.py lines 500 to 507); the cell arithmetic of psi2_cell_u2 was not read.

### bhh-indep-t3 (T3, independent programs t3_core.py and t3_cells.py)

- Reviewed and rechecked job file: T2_T3/fast/t3/bhh_indep_t3.nomad (32 cores, 2048 MB, sha256 216335d2...); 16-core copy to submit: T2_T3/fast/t3/bhh_indep_t3_dd5_16.nomad (sha256 0e2893f16cc67a9f899426732573a0233ea0e97364ab7b01aba685702f8dce9f). Archive de386658c62ad737d85fc8fd0cc9d159b697a46a20d8714ac91c5665ca9f41a4 (16 members). Documentation: T2_T3/fast/t3/JOB_T3.md.
- Commands: two self-test runs on h = 2^-3; run_t3.py high and low on the final grid (h = 2^-9, 80,142 squares, level cells 1 to 399, dstep 0.04, dbin 0.005, --expect TjHigh and TjLow); combine_t3.py.
- Run time with 16 cores: about 1.8 hours, range 1.3 to 2.7 hours (estimate: twice the builder's 32-core estimate of 55 minutes, range 40 to 80).
- Acceptance (from the fix report, JOB_T3.md):
  1. Header: archive de386658..., reserved cores 16 (instead of 32), numpy 2.3.5, numba 0.62.1; all five commands end with "=== exit code 0"; "failed commands: 0".
  2. Commands 3 and 4 each print the final-grid line (h=2^-9, 80142 squares, cells 1 to 399, dstep 0.04, dbin 0.005), 40 progress lines, the RESULT line with "radius failures 0", and "ACCEPTANCE PASS" for the paper value.
  3. combine_t3.py prints five comparison lines ending with ": True" and "ACCEPTANCE PASS": high >= 0.00140884528 (TjHigh), low >= 0.00004546973 (TjLow), high + low >= 0.0014543150 (Tj), and in each part (independent - production)/production <= 1e-8 with production 0.0014088452811669492 (high) and 4.5469731517664424e-05 (low).
  Expected, not required: the self-tests give 0x1.e04a8ed3ff808p-12 and 0x1.e7a40bc9e3bedp-20 (their last bits may change with the thread count); the excesses over production are about 2.5e-12 to 1.1e-10 (high) and 5.4e-12 to 2.0e-10 (low).

## 18:40 UTC on 26 November 2026: result of bhh-c08-j17, and bhh-indep-t3 submitted

- Production job bhh-c08-j17 (alloc ebbde33d, deepdish5, 16 cores) ended at 18:36:34Z after 48,462 s for the main command, exit code 0, no restart, "failed commands: 0" (observed; logs cert/cluster/results/bhh-c08-j17_ebbde33d_*). Header: archive fade88ba..., reserved cores 16; regress_u2.py "consistent"; exponent-10 line value=0.5933641415315482 (equal to the Mac). Main line: "J_upper k=3 kappa=0.54 c=-0.08 grid=393216x262144 value=0.5876787416494741 seconds=48462", below the exponent-16 value 0.5877231542681512 and inside the predicted range 0.5876787167 to 0.5876787536 (cert/cluster/review_j17/review/extrapolate.out).
- The line was appended to cert/results/cluster_log.txt (backup cert/results/cluster_log.before_j17.txt). The assembly scripts now print B2 >= 0.66225970521464161, B3 >= 0.66371402022732700 and B4 >= 0.66424759704695966, each 2.2206309e-5 above the paper's values; the independent recombination (a copy of record/recombine.py with this J) gives the same values to 12 decimals.
- Target for bhh-j-indep17: V = 0.5876787416494741, so Jval = ceil(V x 10^10)/10^10 = 0.5876787417. Run job_review/T-J17/J17-all/scripts/accept_j17.py on the bhh-j-indep17 stdout with this V; expected U about V - 5.418e-11 = 0.58767874159.
- bhh-indep-t3 (T2_T3/fast/t3/bhh_indep_t3_dd5_16.nomad, sha256 0e2893f1...) was submitted at 18:39:59Z under the pre-approval, after deepdish5 showed 90,216 MHz free (observed 18:39 UTC) and nomad job plan reported "All tasks successfully allocated": alloc 5e431b73 on mlds-deepdish5, 16 cores; poller brekppo6t, logs to T2_T3/fast/t3/results/. bhh-indep-t2 waits for 16 free cores.

## 20:35 UTC on 26 November 2026: result of bhh-j-indep17

- The job (alloc 166c27c6, deepdish2, 6 cores) ended at 20:28:41Z with exit code 0, no restart and "failed commands: 0" (observed; logs J/cluster/results/bhh-j-indep17_166c27c6_*). The rows took 39,086 s (10.9 hours, below the review's estimate of 13.0 to 18.9 hours) and the exact combination 155 s.
- accept_j17.py with V = 0.5876787416494741 printed "ACCEPTANCE PASS" (exit code 0): R1 to R3 hold, including the exponent-10 line equal to the deepdish5 and Mac line; R4: U = 0.587678741595299 (0x1.2ce43a5f6998dp-1) <= Jval = 0.5876787417, margin 1.047e-10; R5: L = 0.5875899322060827 <= U and <= V.
- Information: V - U = 5.4175e-11 against the predicted 5.4180e-11 (fit of SUBMITTED_JOBS.md, band +-1e-12); U - L = 8.8809e-5.
- So the finer value Jval = 0.5876787417 rests on two programs.

## 23:50 UTC on 26 November 2026: after the VPN outage (about 20:41 to 23:45 UTC)

- All four pollers had stopped at their first poll after the VPN dropped ("Could not resolve hostname"). At 23:45 UTC (observed) bhh-indep-t was running, and bhh-indep-t3, bhh-g4j-c08 and bhh-deg-c08 had ended; their logs were saved by hand with nomad alloc logs and nomad alloc status, about 3 h, 2 h and 1 h after their ends.
- bhh-indep-t3 (alloc 5e431b73) PASSED (logs T2_T3/fast/t3/results/bhh-indep-t3_5e431b73_*): header archive de386658..., reserved cores 16; both self-tests printed the expected doubles 0x1.e04a8ed3ff808p-12 and 0x1.e7a40bc9e3bedp-20; T3_high sum >= 0.00140884528117987977764045063848 (ACCEPTANCE PASS, margin 1.17987e-12 over TjHigh) and T3_low sum >= 0.0000454697315183957022270342792248 (margin 1.51839e-12 over TjLow); combine_t3.py printed five lines ending ": True" (high exceeds production by 9.1781e-12 relative, low by 1.6083e-11, high + low exceeds Tj by 1.26982e-11) and "ACCEPTANCE PASS"; five commands exit 0, "failed commands: 0", status complete, no restart; 18:39:59 to 20:46:24 UTC.
- Production bhh-g4j-c08 (alloc fecbb961) ended 21:48:51Z, complete, "failed commands: 0": grid 3 (h = 1/200, q = 2, s = 2, 232 size intervals) W >= 0.0002438361696121696 (0x1.ff5c8bf859a1dp-13), 73,867 s on 6 threads; logs cert/cluster/results/bhh-g4j-c08_fecbb961_*.
- Production bhh-deg-c08 (alloc 610d9370) ended 22:41:30Z with client status "failed" and "failed commands: 1". The failed command is the first one, regress_deg.py, whose output digest 314e795b... differs from the Mac digest 8d2df7b8.... The node's 50 regression lines equal the Mac's except union lines 3, 4, 8, 9 and 10 of 12, and their values equal the "two roundings" values that the merge-readiness review predicted for x86_64 (explore/review_2026-11-26/merge/logs/regress_deg_inputs.out): the random radii of these test inputs are drawn differently on the two processors, while the union routine gives equal doubles for equal inputs. All 16 ranges exited 0, and sum_ranges_deg.py printed "sum, rounded downward: 0.0011358506500696653" (exact sum of the logged doubles 0.0011358506500696666), "the code field of the lines equals the SHA-256 values of the code files" and "the ranges cover all 6528 first squares". Logs cert/cluster/results/bhh-deg-c08_610d9370_*.
- Merged bound from these values (estimate until the merge text and script exist): B4 with the finer J 0.66424759704695966 + Mbar 0.0011358506500696653 + W 0.0002438361696121696 = 0.665627283866 rounded down, 2.73e-5 above 0.6656.
- Submitted under the pre-approval: bhh-indep-t2 (T2_T3/fast/t2/cluster/bhh_indep_t2_dd5_16.nomad, sha256 84d567c3...) at 23:46:59Z, alloc 4ee8660d, deepdish5, 16 cores, poller bm832wvib, logs to T2_T3/fast/t2/cluster/results/; its GRID line ends "blocks=256 threads=16" as expected. bhh-indep-w3 (W/cluster/bhh_indep_w3_dd5_14.nomad, sha256 396be77a..., a copy of the rechecked bhh_indep_w3.nomad with cores 14 instead of 32, because deepdish5 had 79,492 MHz free) at 23:48:37Z, alloc a0475dc8, deepdish5, 14 cores, poller bgl2jvewm, logs to W/cluster/results/; acceptance with W/accept_w.py against the production grid-3 line above (R5: |W_indep - W_prod| <= 2e-7 W_prod). The poller of bhh-indep-t was restarted (b66tr8r99).

## 01:50 UTC on 27 November 2026: result of bhh-indep-t

- The job (alloc dfe6228c, deepdish5, 16 cores) ended at 01:31:46Z after 57,447 s (16.0 hours, inside the review's range of 10 to 20 hours), exit code 0, no restart, "failed commands: 0" (observed; logs T/cluster/results/bhh-indep-t_dfe6228c_*).
- Acceptance: rules 1 to 5 hold.
  1. Header: reserved cores 16, archive 03779c13..., numpy 2.3.5, numba 0.62.1.
  2. regress_tind.py printed the four 16-thread lines and "consistent", exit code 0.
  3. The grid line is exactly the expected one; 40 progress lines per part, ending with "squares 80142/80142" (fine) and "squares 19946/19946" (coarse).
  4. RESULT: T >= 0.017684669298555063 = 0x1.21bee111c89c2p-6; the hex equals the decimal, and Fraction(T) >= Fraction('0.0176846692') with a margin of 9.856e-11.
  5. Agreement: (X - P)/P = 2.667e-11 with P = 0.017684669298083384 (required range 1e-11 to 5e-11; predicted 2.7e-11 to 2.8e-11); fine part A exceeds 0.01542921529663542 by 4.308e-13 (predicted 4.5e-13), coarse part B exceeds 0.0022554540014479672 by 4.086e-14 (predicted 4.2e-14); unions 61,812,603,872 (0.19 percent below 6.193e10) and covered stops 141,066,045 (0.02 percent below 1.411e8).
- So T >= 0.0176846692 rests on two programs. Of the lower-bound numbers of the paper, only T2 (job bhh-indep-t2, running) still waits for its second program; for the new terms, W runs (bhh-indep-w3) and M waits for its recheck and for 32 free cores.

## 02:20 UTC on 27 November 2026: result of bhh-indep-t2, and bhh-indep-m submitted

- bhh-indep-t2 (alloc 4ee8660d, deepdish5, 16 cores) ended at 02:02:42Z after 8,129 s for the main command, exit code 0, no restart, "failed commands: 0" (observed; logs T2_T3/fast/t2/cluster/results/bhh-indep-t2_4ee8660d_*). Rules 1 to 6 hold:
  1. Header: archive 323a6b95..., reserved cores 16, numpy 2.3.5, numba 0.62.1.
  2. regress_t2.py: both REGRESS doubles equal the Mac values (0x1.608ad80d4d644p-9, 0x1.2ce92e21ab60bp-8) and "REGRESSION EQUAL", so the 256 fixed blocks make the result independent of the thread count.
  3. File hashes a812edad..., 53aba98b..., d0d149ff...; the GRID line is exactly the expected one with threads=16.
  4. 40 PROGRESS lines of the final grid, the last one "PROGRESS chunk 40/40 levels 898..919 done (919/919 level cells)"; 919 LEVEL lines; "COUNTERS cells 295271024, ...".
  5. RESULT: 4 pi kappa sum >= 0.005914406741469887155971837 >= v = 0.005914406741469887 = 0x1.839b4787a4955p-8, and "ACCEPTANCE PASS: T2_lower >= 0.0059144067 in exact rational arithmetic, margin 0.0000000000414698".
  6. (v - P)/P = 2.940e-11 with P = 0.005914406741295985, below the limit 1e-7 and below the explanation threshold 1e-10. The builder had expected 1e-12 to 2e-12; the T check showed a similar excess (2.667e-11).
- So T2 >= 0.0059144067 rests on two programs, and with it every number of the present lower bound.
- bhh-indep-m (M/cluster/bhh_indep_m.nomad, sha256 eb71dc11..., archive f4754e4d..., 32 cores, 2048 MB) was submitted at 02:18:33Z under the pre-approval, after deepdish5 showed 176,008 MHz free and nomad job plan reported "All tasks successfully allocated": alloc fa2c3835, poller bew5td5yw, logs to M/cluster/results/. The program and the job file are those the review checked (the fix stage changed only tests); the recheck of the test changes was still running at submission. Its regress_mind.py compares a digest with the Mac, which may differ on x86 as regress_deg.py did; the 16 ranges and sum_mind.py run in any case. Acceptance with M/accept_m.py. Expected run time about 3.6 hours (estimate of the builder: about 91 core-hours of production speed on 32 threads).

## 03:35 UTC on 27 November 2026: result of bhh-indep-w3

- The job (alloc a0475dc8, deepdish5, 14 cores) ended at 03:28:37Z after 13,147 s for the main command, exit code 0, no restart, "failed commands: 0" (observed; logs W/cluster/results/bhh-indep-w3_a0475dc8_*).
- W/accept_w.py (production log cert/cluster/results/bhh-g4j-c08_fecbb961_stdout.txt, grid 200 2 2 0.08 2.5 1.015, --archive 743e8fe9..., --cores 14) printed "ACCEPTANCE PASS" (exit code 0):
  - R1: header, archive and exit codes pass.
  - R2: the 8 regression lines have counters equal to production and relative excesses 3.630e-14 to 5.668e-11; "REGRESSION EQUAL".
  - R3 and R4: one main line, and its counters equal production's exactly: coarse_cells 274,441,887, positive 274,019,930, fine_cells 4,332,198,844, volume 1.345988, union_cases [0, 4, 15656044, 30256, 63231262, 0].
  - R5: W_indep >= 0.000243836169653959172874772252794 and W_prod = 0.0002438361696121696; W_indep - W_prod = 4.179e-14, relative 1.714e-10, inside the limit of 2e-7 on both sides.
- min(W_indep, W_prod) rounded down to ten decimals: 0.0002438361 (the value Wval of the merge). So W of grid 3 rests on two programs.

## 05:55 UTC on 27 November 2026: bhh-indep-m, progress and regression digest

- At 05:43 UTC (observed) 6 of the 16 ranges had ended, each in 1,383 to 2,216 s on 32 cores; the remaining 10 ranges put the end near 10:30 to 11:00 UTC (estimate), later than the builder's 3.6 hours.
- Its first command, regress_mind.py, ended with exit code 1: digest 7445a39c... instead of the Mac digest 03bb7518.... Of its 52 lines, all GRID and CELL lines (the regression values of M) equal the Mac log explore/independent_checks/M/logs/regress_mind_mac.log; only UNION lines 0, 3, 4, 5, 6, 10 and 11 of 12 differ, with the digest line.
- Cause, checked on the Mac (scratch script replay_m_union.py): the 36 test radii come from numpy rng.uniform(0.05, 2.0). On the Mac they equal the fused multiply-add fma(1.95, U, 0.05) of the generator's double U, while two roundings, 0.05 + 1.95 U, change the radii of tests 0, 3, 4, 5, 6, 8 and 10 and 11. Recomputing all 12 UNION lines with mind_core.union_test on the Mac from the two-rounding radii gives exactly the 12 lines of the node. So the union routine returns the same doubles for the same inputs on both machines; only the test inputs differ (test 8 changes its radii but not its outward-rounded enclosures).
- Consequence for the acceptance: rules R1 (exit codes) and R2 (digest) of accept_m.py fail for this explained reason, as regress_deg.py did in the production job. The other rules apply when the job ends.

## 09:50 UTC on 27 November 2026: result of bhh-indep-m

- The job (alloc fa2c3835, deepdish5, 32 cores) ended at 09:35:42Z; all 16 range commands and sum_mind.py exited 0, and "failed commands: 1" is the regression command above (observed; logs M/cluster/results/bhh-indep-m_fa2c3835_*).
- accept_m.py (production log cert/cluster/results/bhh-deg-c08_610d9370_stdout.txt) printed R1 FAIL and R2 FAIL for the regression digest only, and R3 to R7 pass: 16 RESULT lines with the production grid and ranges and code fields equal to the archive; event counts equal to production in 16 of 16 ranges; the independent value at or above production in every range in exact arithmetic, by a relative 8.9e-8 to 2.05e-7 (limit 3e-6); the SUM line covers 6528 of 6528 squares: total >= 0.001135850783075508813709703 (double 0x1.29c1a7dda3d63p-10 = 0.0011358507830755086) against the production sum 0.001135850650069666678 (excess 1.171e-7 relative).
- With the explanation of the regression digest above, M rests on two programs. \MindVal of the merged paper is 0.0011358507830755086.
