# Skeptic review of the MPFR checks of 27 November 2026

Reviewed on 27 November 2026, about 21:00 to 21:30 local time, from the code, the logs and small reruns in this folder.
Check 2 stands. Check 1 stands for 34 of its 35 quantities and for g_bounds. The conclusion on `_pw_lo` and `_pw_hi` stands only after a correction: their stated run range misses the input 2^-1074. At that input `_pw_hi(a, 2)` returns 0, below a^2/2. The bound on Mbar stays valid there, because the atom area that `_pw_hi` receives is then exactly 0. That argument has to appear in the paper or the supplement.

The folder has no `report.md`, although `check1_enclosures.py` (docstring of `run_range`) and `make_tables.py` refer to it. So no proposed paper sentence was on disk, and Section 6 below gives a corrected one.

## 1. Verdicts

| Conclusion of the checks | Verdict | Reason |
|---|---|---|
| Check 1: 34 quantities (exp, atan, acos, erf, erfc, incomplete gamma of orders 5/2 to 19/2, powers U^-(n+1/2), H and I_7 to I_11, Q_hi, tail_upper(3, .), edge_bounds, sqrt rounding), 10^7 inputs each, 0 violations | Stands, as a test on sampled inputs | Production code is used (Section 2); comparisons have the right direction (Section 3); 256 bits decided every comparison |
| Check 1b: g_bounds, 10^7 inputs x 7 orders, 0 violations | Stands, as a test | Same arguments; no run range was measured for it, so no run-range statement may be attached |
| `_pw_lo`/`_pw_hi`: 801,504 violations, all for a below about 2.11e-154, "outside the run range" | Needs a correction | `_pw_hi` receives a = 2^-1074 in reachable code (Section 4) |
| Check 2: 260,662 doubles of the class data, the weights and the spur tables of job bhh-ub-s5a, 0 failures | Stands, within its scope | Tests (A3) and (A3') for that run only; it does not test (A5') (Section 5) |
| crosscheck_refs.py: references against MPFR gamma_inc, erfc bounds, 30 constants | Stands | 0 mismatches; I did not rerun it |

## 2. Are the production routines tested?

They are. `prod_calls.py` imports `verified.py`, `verified_ext.py`, `verified_ext_u3.py`, `verified_deg.py`, `verified_g4j.py` and `verified_union.py` from `cert/` itself, and the log records their SHA-256 values. I decoded the source archives embedded in the six final job files `cert/cluster/bhh_c08_fine.nomad`, `bhh_c08_j17.nomad`, `bhh_c08_t_finer.nomad`, `bhh_deg_c08_8c.nomad`, `bhh_g4j_c08.nomad` and `bhh_t3_c08.nomad` (scratch script `archcmp.py`). Every routine file in them equals the file in `cert/` (for example `verified_deg.py` 59bc8a7f..., `verified_g4j.py` 2027ff54..., `verified_ext_u3.py` 68bc14ba...). The Numba wrappers only store the returned doubles, and a sample of direct dispatcher calls agreed bit for bit in every family (2,000 inputs per family, 40,000 for g_bounds).

The checks ran on the Apple M5, whereas the values of the paper come from the AMD node. The transfer to the node rests on the separate result that the whole routines return equal doubles on both machines (paragraph Checks of Section 10).

The job of Check 2 did not save its tables. `regen_upper.py` rebuilt them on the Mac with the four files of the job archive (hashes equal to `upper/spur`, checked in `check2_upper.log`), the job options from its stdout (`--w 5 --h2 5 --Ng 6 --Ny 8 --sub 3 --tail 12 --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256`) and mpmath 1.3.0, which the job file pins. mpmath's interval arithmetic uses integer operations, and the Python and gmpy2 backends gave the same file, so equality with the job's tables is likely. That equality is an inference and has not been observed.

## 3. Direction, precision and the reruns

`mpfr_ref._cls_lo` passes a lower end L when L <= the 256-bit lower bound of the exact value and records a violation when L > the upper bound; upper ends are treated symmetrically, and `Tally.add` of Check 2 does the same at 320 bits. Doubles are converted exactly (256 and 1100 bits), and the arguments U r^2 and A r^2 (at most 159 bits) are exact. No comparison was undecided, so the 1024-bit recheck never ran.

I reran a small part of each check, one Python process at a time, with 2 Numba threads (scratch folder `.../scratchpad/sk`):

- `rerun1.py`, 5,000 inputs for each of the 16 families of Check 1: the same results as the full run (0 violations; 369 for `_pw`, all below 2.2e-154). The largest resident memory was 545 MB (gamma_z).
- Mutation test in the same script: every lower end moved up, or upper end moved down, by 1, 2, 4 and 64 steps of doubles. At 64 steps every family reports violations except erfc for x > 6, where `erfc_hi` returns an upper bound of exp(-x^2), or 1e-300 for x^2 > 700. That value lies more than 64 steps above the reference upper end e^{-x^2}/(x sqrt(pi)), so the check is valid there but cannot detect a small error. Its lower end is always 0.
- `rerun2.py`: the tables were regenerated (SHA-256 bd130552..., equal to the earlier file) and Check 2 recomputed with 0 failures in 260,662 doubles. Moving the upper doubles 2 steps down made 110,503 of 130,355 comparisons fail, and moving the lower doubles 2 steps up made 120,321 of 130,307 fail; the comparisons that still pass include doubles that lie more than 2 steps from the reference, such as the 48 weights (3 steps). The largest resident memory was 2.66 GB, because one process recomputed the references five times.

## 4. The correction for `_pw_lo` and `_pw_hi`

`_pw_hi(a, 2) = 0.5 * up(a*a)`. For a = 2^-1074 the product a*a rounds to 0, up(0) = 2^-1074, and 0.5 * 2^-1074 rounds to 0, which is less than a^2/2 (verified with the production routine in `pwcheck.py`).

`cell_event` in `verified_deg.py` (lines 1112 to 1154) forms every upper atom bound as `v = up(...)` and keeps v when v > 0. All union bounds Ulo, Uhi and the constants PI_LO, PI_HI are doubles of at least 2, so they and every intermediate result that reaches the last subtraction are multiples of 2^-51; an intermediate below 2 makes the result negative. Therefore:

- `_pw_lo` receives 0 or a value of at least dn(2^-51) = 2^-51 - 2^-104;
- `_pw_hi` receives 0, a value of at least 2^-51, or 2^-1074, the last one exactly when the last subtraction returns 0.

The run range of `run_range('pw')` (a = 0 or 4.4e-16 <= a <= 1e3) omits 2^-1074, and so does the range [dn(2^-51), 1e3] of `pw_violations.py`. The bound for Mbar still holds at that input: a subtraction of two doubles returns 0 only when they are equal, so the exact atom area is at most 0 and hence 0. The terms with m_T = 2 of that atom are then 0, which is the value `_pw_hi` returns. I did not determine whether a final run reached this case. The paper or the supplement should state the three input sets above and this argument. Changing the code would require new runs, so it is not an option before 28 November.

## 5. Coverage

Check 1 tests 30 of the 31 reachable functions that are named after an elementary function (`paper/option1_2026-11-27/scripts/line_counts_output.txt`). `aoverified.exp_union` is not tested; it calls `expneg` at the two ends of an interval. `gamma_complete` is tested through `gamma_seq_both` at z = 0 and through the constants in `crosscheck_refs.py`. `H_hi` of `verified.py` is tested only through `H_hi0`, which has the same arithmetic for r > 0.

These enclosures composed from the tested routines are not tested: `H5c_lo/hi`, `I7c_lo/hi`, `I9c_lo/hi`, `I11c_lo`, the `*_any` selectors, `G_upper`, `lens_bounds`, `lens_enc30`, `tail_hi` and `exp_union` of `aoverified.py`, `mdeg_hi`, `gamma3_lo/hi` (tested only inside `edge_bounds`), `phi_lo/phi_hi`, and the interval operations `iadd`, `isub`, `imul`, `isqr`, `idiv_pos` of `verified_union.py`. Of `tail_upper` only k = 3 is tested, which is the value that the final J run passes (`run_ext.py`, `J_upper(kappa, c, 3, kexp)`).

The run ranges in `run_range()` are constants in the code, and no file on disk records how they were obtained. Because every family except `_pw` had 0 violations over all its inputs, which extend beyond these ranges, the ranges change only the counts "in run range" and the `_pw` statement. g_bounds has no run-range count.

With 10^7 sampled inputs per quantity, Check 1 is a test, which can miss errors at inputs it did not draw, and it does not prove the enclosures.

Check 2 recomputes each table entry from a formula written separately from `ub_classes.py`: the rectangle areas use corner areas with atan2 in place of the arcsin primitive, and Theta_J uses summation by parts. The class means, the class variances, the radius gamma^2/4 - v_p - tau^2 and the piece rectangles follow the same definitions as the program (docstring of `make_spur`). So Check 2 tests the rounding of these tables, which is (A3) and (A3') for this run, and not that the definitions match Sections 9.3 and 9.4, which is (A5'). It covers only the run of Theorem 9.1(b); the other runs of the table of upper-bound values were not checked.

## 6. Corrected paper sentence

Proposed text for the place of `%MPFR-RESULTS` in `paper/split_2026-11-27/final/bhh_bounds_unfrozen.tex` (line 3978). It needs a bibitem for MPFR, for example L. Fousse, G. Hanrot, V. Lefèvre, P. Pélissier, P. Zimmermann, MPFR: a multiple-precision binary floating-point library with correct rounding, ACM Trans. Math. Software 33 (2007), Article 13.

> A script compared the enclosures of (c) with MPFR \cite{MPFR} (version 4.2.1, through gmpy2) on the Apple M5: for $35$ quantities computed by the production routines, among them the exponential, arctangent, arccosine, error function and incomplete gamma functions of half-integer order from $5/2$ to $19/2$, the functions $H$ and $I_7$ to $I_{11}$, the size integrals of $\overline M$ and the powers $a^m/m!$ of its sums over counts, it checked on $10^7$ inputs per quantity that each lower end lies below a $256$-bit lower bound of the exact value and each upper end above a $256$-bit upper bound.
> No end lay on the wrong side, except that $a^2/2$ in \code{\_pw\_lo} and \code{\_pw\_hi} underflows for $a<2.2\cdot10^{-154}$.
> The program passes to \code{\_pw\_lo} only $0$ or numbers of at least $2^{-51}-2^{-104}$, and to \code{\_pw\_hi} only $0$, numbers of at least $2^{-51}$, or $2^{-1074}$; the last value occurs only when the upper bound of an atom area is exactly $0$ before its final upward rounding, so that atom area is $0$ and the terms that \code{\_pw\_hi} sets to $0$ are $0$.
> The same comparison at $320$ bits placed all $260{,}662$ doubles of the class data, the weights and the spur tables of the run of Theorem~\ref{ub:thm:main}(b), regenerated with the program files and the mpmath version of that run, on their safe side, which tests (A3) and (A3$'$) for this run.
> These comparisons test sampled inputs and do not prove the enclosures.

Corrections relative to the summary in the task text:

1. Replace "fail only below about 2.1e-154, outside the run range" by the three input sets of Section 4 and the argument for 2^-1074. The largest violating input is 2.1090e-154 (`logs/pw_violations.log`), so the bound in the sentence is 2.2e-154.
2. Say "on sampled inputs" or "tested". The words "verified" and "proved" do not fit Check 1.
3. Name the machine (Apple M5). The final values come from the AMD node, and the paragraph Checks already covers the transfer.
4. Say "regenerated" for Check 2, and limit it to (A3) and (A3') of the run of Theorem 9.1(b). Do not cite it for (A5').
5. Do not write "all enclosures": Section 5 lists the composed enclosures that were not tested.

## 7. Memory use of the earlier attempt

The earlier attempt reached 153 GB because gmpy2 2.2.1 with MPFR 4.2.1 under Python 3.13.9 does not return the memory of freed mpfr objects. I measured about 50 bytes per operation (`memprobe3.py`: 24.5 MB per 500,000 multiplications, the same with and without a context object, and also for exp) and 16 kB per input of the g_bounds reference (`memprobe2.py`: 162 MB per 10,000 inputs). The first run of Check 1 created one pool of 3 worker processes and reused it for all 16 families, so the retained memory added up over expneg to pow and then HI. At about 16 kB per input, 10^7 inputs need about 160 GB, which matches the 153 GB. `run_check1b.sh` avoids this by starting a new process for every 50,000 inputs (1.96 GB peak per process). Any further run should do the same, or use `Pool(maxtasksperchild=1)`.

## Files of this review

- This file: `explore/mpfr_checks_2026-11-27/skeptic.md`.
- Scratch scripts and logs (temporary): `<scratch>/sk/` with `rerun1.py`, `rerun1.log`, `rerun2.py`, `pwcheck.py`, `archcmp.py`, `memprobe2.py`, `memprobe3.py`, `tables_py.npz`.
- No file in `paper/`, `cert/` or `upper/`, and no log of the checks, was changed.
