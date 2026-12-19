# U2 sweep code for the window-5 upper bound, with lumping and reflection (7 December 2026)

The program in this folder runs the U2 plan of `REPORT_2026-12-07.md` Section 5: it stores the value table only on lumped states (classes that no later step reads are dropped) and on one configuration of every reflected pair, sweeps with two tables, and certifies the bound by a verified pass over every state of the full, unlumped and unreflected table. Lumping alone reproduces the value table of the phase-1 program `upper/spur_final` bit for bit, and with reflection added `g_verified` equals the phase-1 value to the last bit on 2 x 4, 3 x 4, 4 x 4 and 4 x 6 with the phase-1 sub-classes 3/12 and on 3 x 4 and 4 x 4 with 6 sub-classes 6/16; it also equals the logged values of the earlier programs on 5 x 6 (3/12 and 6/24) and 2 x 10 (Ny = 10); on 4 x 6 with 6/16 the U2 mode ended 1.6e-8 higher, a valid bound for a table that differs in the last float32 unit (run, `tests/logs/eq_*.json`, `logs/runs.log`, Section 4). The largest table entry was 10.57 at most, below the 32-bit Lean limit of 42.94967295; the Lean iteration stores entries of about V_max + g, so the margin is about a factor 3.8 (42.95 / (10.57 + 0.84), computed from the run values; logged as `lean32_margin` since task B6). Lumping cuts the stored entries by 2.88 at 6 x 10 but the work of a sweep only by about 1.55, and the candidates of a Lean pass by about 1.84, not 2.9 (count, Section 6). A 6 x 10 run needs two tables of 13.3 GiB each and about 55 to 59 CPU-hours, about 9 to 10 hours on 6 cores of GPU server A (estimate, Section 6). Job files are written; nothing was submitted.

Times are Chicago time (CST). Every number is marked run (with its log file), read (with its file) or estimate (with its basis).

## 1. Files

| File | Content |
|---|---|
| `ub_engine.py` | engine: stored layout (`lpos`, `relevance`, `check_relevance`), sweep kernel with visit modes 0 (stored states), 1 (every state of the full table) and 2 (every lumped state), value iteration with two tables, float pass, verified pass; copied from `../spur_refl/ub_engine.py`, with the class check of `../spur_final` |
| `run_ub.py` | command line; options `--nolump`, `--norefl`, `--verify full|lumped|both`, `--floatpass lumped|full`, `--maxseconds` (no limit by default since task B6); logs `g_verified`, `g_verified_lumped`, `vi_stop` (why the value iteration stopped), `V_max`, `lean32_margin`, times, peak memory |
| `ub_classes.py`, `ub_automaton.py` | unchanged copies of `../spur_final/ub_classes.py` and `../spur_refl/ub_automaton.py` |
| `make_job_u2.py` | writes Nomad job files (never submits); presets `test5x6`, `u1_5x10`, `u2_6x10`; node, cores and memory are parameters |
| `jobs/*.nomad` | the job files written for this report (not submitted) |
| `cost_model.py` | memory, sweeps and hours for 5 x 6, 5 x 10, 6 x 10 and 7 x 11 |
| `tests/test_equiv.py` | equivalence tests against the phase-1 engine `../spur_final/ub_engine.py` (loaded read-only) |
| `tests/bench_sweep.py` | time of single sweeps in the four layouts and in the phase-1 program |
| `tests/run_py.sh`, `tests/run_tests_small.sh`, `tests/run_chain2.sh` to `run_chain5.sh` | Mac runs (nice 15, 2 threads, caches in the scratch folder, `/usr/bin/time -l`; the chains wait in 60 s steps while the 1-minute load is above 10; chains 2 and 3 were stopped and replaced by the next one to fit the time plan) |
| `tests/logs/` | outputs of the tests; `logs/runs.log` holds one line per `run_ub.py` run; `logs/cost_model.out` the output of `cost_model.py` |
| `FIXES.md`, `check_b6/` | task B6 (7 to 8 December 2026): the findings of the checks B3 and B4, the changes, and the rerun of the tests of B1 to B4 |

Usage (the U2 run):

    python3 run_ub.py --rule late --w 5 --h2 5.25 --Ng 6 --Ny 10 --sub 6 --tail 16 --spur --spos 2 --emax 1 \
        --ke 2 --c0 0.1 --step 0.01 --K 256 --dtype f4 --tol 1e-8 --verify both --maxseconds 300000

Quote `g_quote` (the next double above `g_verified`) as the bound. Check that the log line has `vi_stop=tol` or `vi_stop=stall`: after `maxseconds` or `maxsweeps` the bound is valid but not converged, and the program prints a WARNING line. Until task B6 the default of `--maxseconds` was 1500 s, which would have stopped a 6 x 10 run on 6 cores after about 3 sweeps (estimate of B3); the default is now no limit.

## 2. What the program stores and what it checks

**State and full table.** As in phase 1, a state is s = (f, c) with f one of the 159 live frontier states of the late rule with spurs (designated index 2, one extension piece) and c = (y_5, g_4, y_4, ..., g_1, y_1) the classes of the window, NC = Ny^5 Ng^4 configurations. The certificate is the phase-1 inequality r(s) <= g at every state s of the full table, with r computed in upward-rounded double arithmetic (`ub_engine.py`, module docstring).

**Relevant digits (lumping).** For each frontier state f the program marks as relevant the heights y_k of the window positions k that are not closed, the height y_1, the heights of positions spos - emax to spos when f allows a spur, and the gaps g_k with k < jstar(f), where jstar(f) is the oldest position with a relevant height. `Problem.set_layout` checks by enumeration of the automaton (6,157 items for w = 5) that:
- (i) every edge of every choice of f and of its spur target uses only relevant digits of f and the new classes (a, b);
- (ii) the spur row of f uses only relevant digits of f and the new gap class a;
- (iii) every relevant digit of every next state (after any choice of f or of its spur target) is a relevant digit of f or one of (a, b).
It refuses to run if any item fails. With `--nolump` every digit is relevant.

**Stored table.** One flat float32 array; frontier state f owns a block, indexed by its relevant digits in the order of c. With reflection (default; Ny must be even and the height classes equal) the block keeps only the configurations whose oldest relevant height y_jstar is below Ny/2; any other configuration is read at the configuration with every relevant height b replaced by Ny - 1 - b (function `lpos`). The stored table therefore stands for the full table

    Vfull(f, c) = V[lpos(f, c)]   for every c < NC and f < F.

**Value iteration.** Relative value iteration with two tables (the one-table option `--inplace` diverged and is not offered), float32 entries and float32 minimisation as in phase 1, visiting only the stored states (vmode 0). The low groups of configurations are handed to the threads in chunks of 16, because the work per group varies with its zero digits; the arithmetic of every state is the same under any schedule.

**Verified pass (the certificate).** `verified_pass(pb, V, vmode=1)` visits every state (f, c) of the full table, c < NC, f < F, reads V(s) and every V(next) through `lpos`, and evaluates r(s) with the operations of the phase-1 verified pass. Its maximum is `g_verified`. This pass uses no symmetry of the model and no lumping lemma: whatever the stored table is, it checks the phase-1 inequality on Vfull state by state, and Vfull >= 0 is finite because every one of its entries is a stored entry. The tests (Section 4) show that on random tables it returns the same doubles as the phase-1 program on the expanded table, per low group and in total, and that on the converged lumped tables of T5 it returns the phase-1 bound.

**Verified pass on lumped states.** `verified_pass(pb, V, vmode=2)` visits only the base configurations of each f (every digit that is not relevant for f equal to 0), in both reflection halves: 2.9 times fewer states. Its maximum, `g_verified_lumped`, is logged next to `g_verified`, and `run_ub.py` exits with an error if they differ. The proof below shows that it equals the maximum over every state; this is the statement a lumped Lean check would need.

## 3. Proof that the lumped check implies the full check

Claim. For every stored table V (finite, >= 0), the maximum of the upward-rounded r over the lumped states equals the maximum over all states of the full table Vfull.

Lemma. Let c and c' be two configurations that agree on the relevant digits of f. Then the verified pass computes the same double r(f, c) and r(f, c').

Proof of the lemma. In `sweep_kernel` the double r(f, c) is computed from the following inputs, always by the same sequence of operations (the loops over (a, b), over the choices of f and of its spur target, and over the edges of an edge set do not depend on c):
1. the cost-table entries of the edges of the choices of f and of f2 = spur_to[f]: an edge (i, j) reads the entry indexed by y_i, y_j and g_i, ..., g_{j-1} (index 0 = the new point); by (i) these are relevant digits of f or (a, b). The buffers `sc`, `ec` of an edge set are sums of these entries in a fixed order;
2. the values Vfull(t, c_next) of the next states t of these choices, with c_next the next configuration for (a, b): `lpos(t, c_next)` reads only the relevant digits of t in c_next (the reflection flag is decided by y_jstar(t), a relevant digit), and by (iii) these are relevant digits of f in c or (a, b);
3. the spur row of f for each a (only when f2 >= 0): by (ii) it reads relevant digits of f and a; the spur tables and the thresholds do not depend on c;
4. the weights wab, which do not depend on c;
5. V(s) = Vfull(f, c) = V[lpos(f, c)], which reads only relevant digits of f.
Since all inputs coincide for c and c', and the operations and their order coincide, the resulting doubles coincide. The facts (i), (ii) and (iii) are finite statements about the automaton and the spur parameters, checked by enumeration at every start of the program (`check_relevance`).

Proof of the claim. Every configuration c has a base configuration c* (the irrelevant digits of f set to 0) with the same relevant digits, and the lumped pass visits (f, c*) for every f and every base configuration c*. By the lemma r(f, c) = r(f, c*). Hence the set of doubles r over all states equals the set over the lumped states, and the two maxima (and minima) are the same double.

Consequences. (1) g_verified_lumped is a valid upper bound on beta under the phase-1 theorem, given the lemma. (2) The default certificate of this program is still the full pass, which needs neither the lemma nor the symmetry; the lumped pass is a cross-check here and the template for a lumped Lean check. (3) The reflection needs no argument at all: the expansion `lpos` defines the full table, and both passes evaluate the inequality on it. The model's reflection symmetry is used only to choose a good table, not to prove anything.

What a lumped Lean check needs: a proof of the lemma for the Lean checker's own evaluation function (costs, spur rows and next-state reads depend only on the relevant digits), which reduces to the finite facts (i) to (iii) for the 159 frontier states, 587 choices and 41 spur states, plus index arithmetic for the stored layout. The probabilistic part of the phase-1 proof is unchanged.

## 4. Tests

All tests use the window-5 design of phase 1 (rule late, spurs with designated index 2 and one extension piece, ke = 2, thresholds 0.1 + 0.01 j, K = 256) at h^2 = 5.25, float32 tables and tolerance 1e-8, and compare with the phase-1 engine `../spur_final/ub_engine.py`, which `tests/test_equiv.py` loads read-only under another module name (2 threads, nice 15).

| Test | What it compares |
|---|---|
| T1 | cost tables of u2 and phase 1: same doubles (skipped where the phase-1 Problem reuses the u2 tables) |
| T2 | `Problem.expand` (numba, `lpos`) against an independent numpy implementation of the layout; every stored position is the image of exactly one stored base configuration |
| T3 | random stored tables (the zero table and 1 to 3 random tables with entries up to 0.5, 3 and 20): float pass (vmode 1 and 2) and verified pass (vmode 1 and 2) of u2 against `float_pass` and `verified_pass` of phase 1 on the expanded full table, and the per-low-group minima and maxima of the vmode-1 verified pass against the phase-1 kernel |
| T4 | one value-iteration step (float32) from a random table: every stored entry is written and equals the phase-1 step at its base configuration |
| T5 | value iteration with lumping and without reflection against the phase-1 value iteration: expanded tables, number of sweeps and g_verified |
| T6 | value iteration with lumping and reflection (the U2 mode): g_verified (vmode 1) and g_verified_lumped (vmode 2) against the phase-1 g_verified |

Every comparison in T1 to T5 is for equality of doubles (bit for bit); T6 asks for equality of g_verified and g_verified_lumped and a difference below 1e-9 from phase 1.

Results (run; `tests/logs/eq_<grid>_s<m>t<T>.json` and `.out`):

| Grid | m / T | Reflection | Full states | Lumped states | Stored entries | T1 to T5 | Phase-1 g_verified | U2-mode g_verified (= g_verified_lumped) | Sweeps | V_max | Log |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 x 4 | 3 / 12 | yes | 2,605,056 | 1,075,652 | 537,826 | pass pass pass pass pass | 0.8652110150148601 | 0.8652110150148601 (equal) | 28 | 7.48171 | `tests/logs/eq_2x4_s3_bc.json` |
| 2 x 4 | 3 / 12 | yes | 2,605,056 | 1,075,652 | 537,826 | pass pass pass pass pass | 0.8652110150148601 | 0.8652110150148601 (equal) | 28 | 7.48171 | `tests/logs/eq_2x4_final_bc.json` |
| 3 x 4 | 3 / 12 | yes | 13,188,096 | 5,374,468 | 2,687,234 | pass pass pass pass pass | 0.855193532562276 | 0.855193532562276 (equal) | 31 | 8.66713 | `tests/logs/eq_3x4_s3t12_final.json` |
| 3 x 4 | 6 / 16 | yes | 13,188,096 | 5,374,468 | 2,687,234 | pass pass pass pass pass | 0.8529670906207266 | 0.8529670906207266 (equal) | 31 | 8.66472 | `tests/logs/eq_3x4_s6t16_final.json` |
| 4 x 4 | 3 / 12 | yes | 41,680,896 | 16,876,164 | 8,438,082 | pass pass pass pass pass | 0.8518245937417587 | 0.8518245937417587 (equal) | 30 | 9.53736 | `tests/logs/eq_4x4_s3t12.json` |
| 4 x 4 | 6 / 16 | yes | 41,680,896 | 16,876,164 | 8,438,082 | pass pass pass pass pass | 0.849693221310167 | 0.849693221310167 (equal) | 29 | 9.53552 | `tests/logs/eq_4x4_s6t16.json` |
| 4 x 6 | 3 / 12 | yes | 316,514,304 | 117,991,590 | 58,995,795 | pass pass pass pass pass | 0.841415010361752 | 0.841415010361752 (equal) | 28 | 9.88878 | `tests/logs/eq_4x6_s3t12.json` |
| 4 x 6 | 6 / 16 | yes | 316,514,304 | 117,991,590 | 58,995,795 | - pass pass pass pass | 0.8402707235271977 | 0.8402707399148018 (equal) | 28 | 9.88720 | `tests/logs/eq_4x6_s6t16.json` |
| 4 x 5 | 3 / 12 | no | 127,200,000 | 49,021,005 | 49,021,005 | pass pass pass pass pass | 0.8451599905719985 | (no reflection; T5 lumped value 0.8451599905719985) | 28 | 9.81808 | `tests/logs/eq_4x5_s3t12.json` |
| 4 x 5 | 6 / 16 | no | 127,200,000 | 49,021,005 | 49,021,005 | - pass pass pass pass | 0.8436585148409429 | (no reflection; T5 lumped value 0.8436585148409429) | 28 | 9.81645 | `tests/logs/eq_4x5_s6t16.json` |

The 4 x 6 tests with 3/12 used 3 random tables in T3; the later ones 1 (time plan). T1 is "-" where the phase-1 Problem reused the u2 cost tables (`--share_tables`). The 4 x 5 grid has odd Ny and runs without reflection, so T6 does not apply; its T5 value is the lumped g_verified.

Value iteration on 5 x 6 in the U2 mode (run, `logs/runs.log`, tags `t56_*`), against the reflected prototype `../spur_refl` (read, `../../upper_grid_shape/ub_shape_log.txt`; that program is not lumped, so its float tables can differ from the lumped ones in the last float32 unit):

| Grid, m / T, h^2 | u2, lumping and reflection: g_verified (run, `logs/runs.log`) | Earlier program (read) |
|---|---|---|
| 5 x 6, 3 / 12, 5.25 | 0.8397471620913618 (tag `t56_lump_refl_s3t12`, 31 sweeps) | 0.8397471620913618, `../spur_refl` (reflection only), 31 sweeps |
| 5 x 6, 6 / 24, 5.25 | 0.8386176119993359 (tag `t56_lump_refl_s6t24`, 31 sweeps) | 0.8386176119993359, `../spur_refl` (reflection only), 31 sweeps |
| 5 x 6, 6 / 16, 5.25 | 0.8386617163764766 (tag `t56_lump_refl_s6t16`, 32 sweeps) | not run before |
| 2 x 10, 3 / 12, 5 | 0.851523178736585 (tag `t210_lump_refl_h5`, 29 sweeps) | 0.851523178736585, `../spur` (full phase-1 program), 29 sweeps |

The 2 x 10 line tests the height count Ny = 10 of the U2 grid; the phase-1 program needs two tables of 1.0 GB there, so it was compared with its logged value instead of a new run. The 5 x 6 grid with 6/16 gives 0.83866, 0.00109 below 3/12 (run).

The value table of the lumped iteration equals the phase-1 table bit for bit (T5), so lumping changes no number. A reflected table is symmetric by construction, whereas the phase-1 table is symmetric only up to the last float32 unit (at a reflected configuration the sum over the new point runs over b in the opposite order, `../spur_refl/README.md`), so the reflected iteration can end at a slightly different table. g_verified came out as the same double on every grid except 4 x 6 with 6/16, where the U2 mode ended 1.6e-8 higher (Section 10, item 1).

Bounds checking: the 2 x 4 run of `tests/test_equiv.py` of 17:07 CST (all six tests) ran with `NUMBA_BOUNDSCHECK=1` on a fresh compilation and found no index outside an array (run, `tests/logs/eq_2x4_s3_bc.json`); the sweep kernel has not changed since then (only the thread schedule in `Problem.sweep` and two docstring lines). The later runs with the same setting (3 x 4 at 17:37, 2 x 4 with the final files at 20:25, `eq_3x4_s3t12_boundscheck.json`, `eq_2x4_final_bc.json`) passed as well, but they may have loaded compiled code from the numba cache, so I do not count them as bounds-checked.

Not tested: `--dtype f8`, runs without spurs, Ny = 10 beyond the 2 x 10 comparison with a logged value (larger grids with Ny = 10 do not fit the 4 GB limit of the Mac with the phase-1 program as reference), thread counts other than 2 and the cluster's Linux build of numba, the rules `early` and `free` (the relevance check would accept or refuse them by enumeration). The 3 x 4 and 4 x 4 runs of 17:07 to 17:30 CST used the engine before the change of the thread schedule (Section 10, item 8); the 3 x 4 tests were rerun with the final engine and gave the same doubles.

## 5. Time and memory on the Mac (2 threads)

Lumping and reflection together make a sweep 2.2 to 2.6 times faster than a sweep of the phase-1 program and cut its two tables by 5.4 at 4 x 6 (run). The u2 code costs about 1.3 times more per unit of work than the phase-1 code at 4 x 6 (it computes a position for every state it reads and decides per state whether to visit it); this overhead falls as Ng Ny grows.

Single sweeps of `tests/bench_sweep.py` on 4 x 6, m = 3, T = 12, all layouts in one process with the same tables (run, `tests/logs/bench_4x6.json`, 17:39 to 17:57 CST, 1-minute load average of the Mac between 9 and 31 from other processes, so the times are inflated and only their ratios are meaningful):

| Layout | Stored entries | One float32 table | Sweep, CPU s (2 runs) | Sweep relative to phase 1 | Verified pass over every state, CPU s | Verified pass over lumped states, CPU s |
|---|---|---|---|---|---|---|
| lumping and reflection (U2 mode) | 58,995,795 | 236 MB | 12.3, 12.0 | 0.45 | 140.7 (includes compilation) | 59.1 |
| lumping only (`--norefl`) | 117,991,590 | 472 MB | 16.7, 17.2 | 0.62 | 109.4 | 48.2 |
| reflection only (`--nolump`) | 158,257,152 | 633 MB | 20.5, 18.6 | 0.72 | 107.2 | 97.8 |
| neither (`--nolump --norefl`) | 316,514,304 | 1266 MB | 34.6, 36.5 | 1.31 | 106.3 | 118.9 |
| phase-1 program | 316,514,304 | 1266 MB | 24.7, 29.7 | 1.00 | 130.9 | not offered |

Value iteration in complete runs (run, wall seconds per sweep with 2 threads, peak resident memory from `getrusage` and `/usr/bin/time -l`):

| Run (tag in `logs/runs.log`) | Grid, m / T, h^2 | Layout | Stored entries | Sweeps | Wall s per sweep | CPU s per sweep | Two tables | Peak resident memory | g_verified (= g_verified_lumped) | V_max |
|---|---|---|---|---|---|---|---|---|---|---|
| t56_lump_refl_s6t16 | 5 x 6, 6 / 16, 5.25 | lumping and reflection | 143,657,283 | 32 | 12.45 | 24.8 | 1149 MB | 1405 MB | 0.8386617163764766 (equal) | 10.56 |
| t46_lump_refl | 4 x 6, 3 / 12, 5.25 | lumping and reflection | 58,995,795 | 28 | 4.65 | 9.2 | 472 MB | 671 MB | 0.841415010361752 (equal) | 9.89 |
| t46_refl | 4 x 6, 3 / 12, 5.25 | reflection only | 158,257,152 | 28 | 9.62 | 19.0 | 1266 MB | 1468 MB | 0.841415010361752 (equal) | 9.89 |
| t210_lump_refl_h5 | 2 x 10, 3 / 12, 5 | lumping and reflection | 44,687,005 | 29 | 3.71 | 7.3 | 357 MB | 568 MB | 0.851523178736585 (equal) | 8.16 |
| t46_refl_s6t16 | 4 x 6, 6 / 16, 5.25 | reflection only | 158,257,152 | 28 | 9.67 | 19.2 | 1266 MB | 1412 MB | 0.8402707235271977 (equal) | 9.89 |
| t56_lump_refl_s3t12 | 5 x 6, 3 / 12, 5.25 | lumping and reflection | 143,657,283 | 31 | 12.42 | 24.7 | 1149 MB | 1364 MB | 0.8397471620913618 (equal) | 10.57 |
| t56_lump_refl_s6t24 | 5 x 6, 6 / 24, 5.25 | lumping and reflection | 143,657,283 | 31 | 12.97 | 25.5 | 1149 MB | 1806 MB | 0.8386176119993359 (equal) | 10.56 |
| phase-1 program (`tests/logs/eq_4x6_s3t12.json`, T5) | 4 x 6, 3 / 12, 5.25 | full table | 316,514,304 | 28 | 12.7 | not logged | 2532 MB | not logged (two tables 2.53 GB) | 0.841415010361752 | 9.89 |

The verified pass over every state of the full table (vmode 1) costs the same in every layout because it visits every state; in the U2 mode it took 9 to 13 sweeps of CPU time on the Mac. The pass over the lumped states (vmode 2) takes 0.45 times the full pass (run, 5 x 6: 150.6 against 329.9 CPU seconds).

## 6. Cost model for 5 x 10, 6 x 10 and 7 x 11 (and 7 x 10, 7 x 12)

Output of `cost_model.py` (estimates, except the state counts):

| Grid | Full states | Lumped states | Stored entries | Two float32 tables | CPU-h per sweep | VI CPU-h (30 to 35 sweeps) | Passes CPU-h (float, verified full, verified lumped) | Cost tables CPU-h (m 6, T 16, Mac rate) | Total CPU-h | Wall h on 6 / 12 / 24 cores |
|---|---|---|---|---|---|---|---|---|---|---|
| 5 x 6 | 7.727e+08 | 2.873e+08 | 1.437e+08 | 1.1 GiB | 0.02 | 1 to 1 | 1 | 0.1 | 1 to 1 | 0.2 to 0.2 / 0.1 to 0.1 / 0.0 to 0.1 |
| 5 x 10 | 9.938e+09 | 3.458e+09 | 1.729e+09 | 12.9 GiB | 0.35 | 10 to 12 | 11 | 0.4 | 22 to 24 | 3.7 to 4.0 / 1.9 to 2.0 / 0.9 to 1.0 |
| 6 x 10 | 2.061e+10 | 7.163e+09 | 3.582e+09 | 26.7 GiB | 0.87 | 26 to 30 | 28 | 0.8 | 55 to 59 | 9.2 to 9.9 / 4.6 to 5.0 / 2.3 to 2.5 |
| 7 x 11 (lumping only: the code refuses reflection for odd Ny) | 6.148e+10 | 2.117e+10 | 2.117e+10 | 157.7 GiB | 6.64 | 199 to 232 | 108 | 1.8 | 309 to 342 | 51.5 to 57.0 / 25.7 to 28.5 / 12.9 to 14.2 |
| 7 x 11 (with a reflection rule for odd Ny that keeps 6 of 11 classes; not implemented) | 6.148e+10 | 2.117e+10 | 1.155e+10 | 86.0 GiB | 3.62 | 109 to 127 | 108 | 1.8 | 218 to 236 | 36.4 to 39.4 / 18.2 to 19.7 / 9.1 to 9.8 |
| 7 x 10 | 3.818e+10 | 1.326e+10 | 6.630e+09 | 49.4 GiB | 1.88 | 56 to 66 | 61 | 1.5 | 119 to 128 | 19.8 to 21.4 / 9.9 to 10.7 / 5.0 to 5.3 |
| 7 x 12 | 9.499e+10 | 3.246e+10 | 1.623e+10 | 120.9 GiB | 5.57 | 167 to 195 | 182 | 2.1 | 351 to 379 | 58.5 to 63.1 / 29.2 to 31.6 / 14.6 to 15.8 |

(run of `cost_model.py`, `logs/cost_model.out`; every number estimate except the state counts)

Basis. Work units are counts from the automaton and the layout (module docstring of `cost_model.py`). Absolute rates come from the phase-1 Python job bhh-ub-s5a on GPU server A (read, `../cluster/results/bhh-ub-s5a_b9c7b4c2_stdout.txt`: 6 x 8, 28 sweeps, cpu_vi 53,221.7 s, cpu_verified 15,131.2 s); the u2 code is charged 1.34 times the phase-1 cost per unit (the 4 x 6 benchmark, which is pessimistic: the 5 x 6 run of 18:33 CST used 0.87 ns per unit against the 1.30 ns of the benchmark). The number of sweeps is taken as 30 to 35 (28 for 6 x 8 in phase 1, 28 to 32 on the Mac grids). GPU server B is assumed as fast per core as a reserved core of GPU server A; the Lean shards suggest it is not slower. Memory: two float32 stored tables plus about 1 GB (the 5 x 6 run peaked at 1.41 GB for two tables of 0.57 GB and the 6 sub-class cost tables).

Reading of the table:
- 6 x 10 needs 26.7 GiB for the two tables (estimate with the 1 GB margin: about 28 GiB) against 154 GiB for the phase-1 program, so it fits GPU server B (94 GiB) and GPU server A (126 GiB) with room for other jobs. The job files reserve 39,000 MB.
- 6 x 10 costs about 55 to 59 CPU-hours: about 9 to 10 hours on 6 cores of GPU server A, 4.6 to 5.0 hours on 12 cores and 2.3 to 2.5 hours on 24 cores of GPU server B. The phase-1 program would need about 81 CPU-hours and 154 GiB (same rates).
- Half of the 6 x 10 cost is in the passes after the iteration: the verified pass over every state (16 CPU-hours at the GPU server A rate, which charges a verified pass 8 sweeps of the full program) and the verified pass over the lumped states (10 CPU-hours). `--verify full` saves the second one.
- 7 x 11 has an odd number of height classes, which the code cannot reflect: with lumping alone it needs 158 GiB for two tables (no node in the records) and about 310 to 340 CPU-hours; with a reflection rule for odd Ny (not written) 86 GiB and about 220 to 240 CPU-hours. 7 x 10 needs 49 GiB and about 120 to 130 CPU-hours, 7 x 12 121 GiB (GPU server A only) and about 350 to 380 CPU-hours.

Lean planning (estimate, correction of `explore2/E4_upper/NOTES.md` Section 2 and `REPORT_2026-12-07.md` Section 8): lumping cuts the stored states by 2.88 at 6 x 10 but the candidates per pass only by about 1.84 (count: the 50 frontier states with all five positions open keep all their configurations and carry 294 of the 587 choices; their spur targets must be evaluated at the same configurations). A lumped Lean check of U2 would therefore cost about 590 to 860 / 1.84 = 320 to 470 CPU-hours, not 200 to 300, if its cost per candidate stays as in phase 1. Its memory falls by the full factor 2.88.

## 7. Job files (written, not submitted)

`make_job_u2.py` follows `../cluster/make_job_ub.py`: the four sources travel as a base64 tar archive with its sha256, a bootstrap installs numpy 2.3.5, numba 0.62.1 and mpmath 1.3.0 in `python:3.12-slim`, runs the commands and prints the log lines and the peak memory of the container. Node, cores and memory are parameters (default GPU server B; `--node <server-A>`).

| File | Node | Cores | Memory reserved | Commands |
|---|---|---|---|---|
| `jobs/bhh-u2-test5x6_serverB.nomad` | GPU server B | 6 | 6,000 MB | 5 x 6 with 6/16, then 5 x 6 with 3/12; compare with the Mac lines `t56_lump_refl_s6t16` and `t56_lump_refl_s3t12` of `logs/runs.log` |
| `jobs/bhh-u2-5x10_serverB.nomad` | GPU server B | 12 | 21,000 MB | 5 x 10, 6/16 |
| `jobs/bhh-u2-6x10_serverB.nomad` | GPU server B | 12 | 39,000 MB | 6 x 10, 6/16 |
| `jobs/bhh-u2-test5x6_serverA.nomad`, `jobs/bhh-u2-5x10_serverA.nomad`, `jobs/bhh-u2-6x10_serverA.nomad` | GPU server A | 6 | 6,000 / 21,000 / 39,000 MB | the same runs |

All jobs use h^2 = 5.25, the phase-1 spur parameters, float32 tables, tolerance 1e-8 and `--verify both`, and log `V_max`, `lean32_margin` and `vi_stop`. The archive sha256 of every file is 64f17547db781e55f41b1894eef9ededd14fa4c081b7e82d2c92ba093d7fd95b (sources: `ub_engine.py` e938553c..., `run_ub.py` 7e657bfd..., `ub_classes.py` 77c6f73d..., `ub_automaton.py` 545064f1...; rewritten by task B6 on 7 December 2026 at 23:19 CST after the changes of `FIXES.md`, with the same commands, cores and memory as the files of 20:04 CST, whose archive was 02919530...). Each submission needs the authors' approval; the GPU server B files assume that the phase-1 Lean job has left the node.

Acceptance of the 5 x 6 test job: `verify_match=1`, `vi_stop` equal to `tol` or `stall`, and each `g_verified` within 1e-7 of its Mac line (`t56_lump_refl_s6t16` 0.8386617163764766, `t56_lump_refl_s3t12` 0.8397471620913618). Equality to the last bit is not required: the weighted sum `wsum` of the float pass and the value iteration is compiled with fastmath, so its order of additions can depend on the vector unit of the node (B3, not measured on the cluster). The verified pass does not use `wsum` and gives the same double for the same table on any machine.

## 8. Options for the next step

- **Option 1 (recommended).** Submit `jobs/bhh-u2-test5x6_serverA.nomad` first (well under an hour), check that its two lines meet the acceptance rule of Section 7 (within 1e-7 of the Mac lines `t56_lump_refl_s6t16` and `t56_lump_refl_s3t12`), then run 6 x 10 on GPU server A with 6 cores (about 9 to 10 hours, 27 GiB for the tables, estimate). Reasons: GPU server A was free at 1:15 PM while GPU server B is reserved for the gap-term run (`REPORT_2026-12-07.md` Section 9); 6 x 10 fits GPU server A with 99 GiB to spare; U2 is the planned grid.
- **Option 2.** Run 5 x 10 first (about 22 to 24 CPU-hours, 13 GiB, about 4 hours on 6 cores of GPU server A), as plan U1 with the new code, and decide on 6 x 10 after it. It adds about 4 hours of node time to Option 1 and gives a bound of about 0.8340 (estimate, plan U1 of `REPORT_2026-12-07.md` Section 5) before the 6 x 10 run starts.

## 9. What is left

- Cluster runs (each needs approval): the 5 x 6 test (well under an hour), then 5 x 10 (about 22 to 24 CPU-hours) or 6 x 10 (55 to 59 CPU-hours), estimates of Section 6.
- The Lean side of U2: a phase-2 Lean library with sweeps on the stored layout and either the full check (no new lemma) or a lumped check with the lemma of Section 3. Not started here.
- The leaving-point refinement (construction B of E4, about -0.0005 beyond U2, estimate) is not in this code; its verified pass would take the minimum over the choices once per fine cell of the leaving point.
- A 7 x 11 job file: `make_job_u2.py --name bhh-u2-7x11 --node <server-A> --cores 6 --memory 100000 --cmd "run_ub.py --Ng 7 --Ny 11 ..."` writes it, but Ny = 11 is odd, so it needs `--norefl` (two tables of 158 GiB, which fit no node) or a reflection rule for odd Ny; a grid with even Ny (7 x 10, 7 x 12) avoids this.

## 10. Problems found, and corrections to earlier notes

1. **T6 on 4 x 6 with 6/16 (run, `tests/logs/eq_4x6_s6t16.json`).** The U2-mode iteration gave g_verified = 0.8402707399148018 against 0.8402707235271977 for the phase-1 program, 1.6e-8 higher, so the test's own limit of 1e-9 failed. T1 to T5 passed on the same grid, including the bit-for-bit equality of the lumped iteration without reflection, and g_verified_lumped equalled g_verified. The difference comes from the reflected iteration: the stored table is symmetric by construction, whereas the phase-1 table is symmetric only up to the last float32 unit (at a reflected configuration its sum over the new point runs over b in the opposite order, `../spur_refl/README.md`), so the two iterations end at tables that differ in the last units, and the verified pass certifies the table it is given. With reflection alone (`--nolump`) the same grid gives 0.8402707235271977, equal to phase 1 (run, `logs/runs.log`, tag `t46_refl_s6t16`), and with lumping alone T5 is bit-exact; only the combination, in which the reflection is decided by the oldest relevant height instead of y_5, moves the float table and with it the bound. The bound is valid in both cases; 1.6e-8 is far below the planning precision of 1e-4.
2. **Memory limit.** The first 4 x 6 run of `tests/test_equiv.py` (3/12, 18:00 to 18:33 CST) reached 4.77 GB resident memory (8.2 GB peak footprint), above the 4 GB limit of this task, because it kept two expanded full tables and the boolean arrays of a full-table comparison. I changed the test to compare column by column and to free the expanded tables early; the 4 x 6 run with 6/16 then peaked at 3.44 GB resident (4.66 GB footprint, which on macOS also counts compressed pages). The `run_ub.py` runs stayed at or below 1.47 GB.
3. **Load of the Mac.** Other processes kept the 1-minute load average between 7 and 36 during these runs, so wall times on the Mac are inflated and differ between runs of the same work by up to a factor 2; the cost model therefore takes absolute rates from the phase-1 cluster job and only ratios from the Mac.
4. **Lumping saves less CPU than states (correction of `explore2/E4_upper/NOTES.md` Section 2 and `REPORT_2026-12-07.md` Section 8).** The stored states fall by 2.88 at 6 x 10, but the 50 frontier states with all window positions open keep every configuration and carry 294 of the 587 choices, and with spurs their spur targets are evaluated at the same configurations. A Python sweep does about 1.55 times less work (count; measured 2.07 on 4 x 6 including overheads, run), and a Lean pass about 1.84 times fewer candidates (count), so the U2 Lean check with lumping would cost about 320 to 470 CPU-hours (estimate: 590 to 860 divided by 1.84), not 200 to 300. Memory falls by the full 2.88.
5. **Odd Ny (7 x 11).** `ub_engine.py` refuses reflection for odd Ny, because a reflection rule for odd Ny must keep the middle class, (Ny + 1)/2 of Ny classes. E4's figure of 1.06e10 stored rows for 7 x 11 assumed exact halving; with 6 of 11 classes it is 1.155e10 (86 GiB for two tables), and with lumping alone 2.117e10 (158 GiB), which fits no node in the records (count, `logs/cost_model.out`). Even height counts (7 x 10, 7 x 12) avoid this.
6. **The verified pass is half of the cost.** At the GPU server A rates the verified pass over every state of 6 x 10 costs about 16 CPU-hours and the one over the lumped states about 10, against 26 to 30 for the whole value iteration (estimate). The full pass is kept as the certificate because it needs no lemma.
7. **Overhead of the new code.** Without lumping and reflection the u2 sweep costs 1.31 times the phase-1 sweep on 4 x 6 (run, benchmark), because it computes a position for every state it reads or writes and decides per state whether to visit it. The cost model charges this factor (1.34 per unit of work) at every grid; on 5 x 6 the measured cost per unit was lower (0.87 against 1.30 ns, run).
8. **Thread schedule.** With the static schedule of numba, a lumped sweep was slower than a phase-1 sweep on 3 x 4 and 4 x 4 (25.6 against 19.2 s and 111 against 63 s for the whole iteration, run, `tests/logs/eq_3x4_s3t12.json`, `eq_4x4_s3t12.json`), because low groups with many zero digits carry more states. The engine now hands out chunks of 16 low groups (`numba.set_parallel_chunksize`); the 3 x 4 rerun took 13.2 against 17.9 s (run, `eq_3x4_s3t12_final.json`). The arithmetic of a state does not depend on the schedule, and the reruns gave the same doubles.
