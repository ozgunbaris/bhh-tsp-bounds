# MPFR checks of the enclosures and of the upper-bound tables (27 November 2026)

No production enclosure and no double of the upper-bound tables lies on the wrong side of its exact value in the argument ranges of the final runs.
- Check 1 compared 34 quantities of the elementary-function enclosures in cert/ with MPFR at 256 bits, on 10^7 inputs each.
- Check 1b did the same for the size integrals g_bounds of the run of Mbar: 10^7 inputs, 7 orders, 7*10^7 comparisons at each end.
- Check 2 compared all 260,662 doubles of the class data and spur tables of Theorem 9.1(b) with MPFR at 320 bits.

The only violations are in _pw_lo/_pw_hi, for arguments below 2.11e-154 where the square underflows. The run range of these routines starts at 2^-51 (Section 4).

All checks ran on the Apple M5 Mac with Python 3.13.9, NumPy 2.3.5, Numba 0.62.1, gmpy2 2.2.1 and MPFR 4.2.1. The production modules were imported from cert/ and upper/spur/ themselves. Their SHA-256 hashes in the logs equal those of the files at 20:51 on 27 November (verified.py 0d70b4f5..., verified_deg.py 59bc8a7f..., verified_g4j.py 2027ff54..., verified_ext.py cdaed315..., verified_union.py 614d6f95..., ub_classes.py eb1b5f6b..., ub_engine.py 1e774bfe...). Numba wrote its cache to a scratch folder, so nothing was written into cert/.

## 1. Method of checks 1 and 1b

For each routine, a script draws inputs with a fixed seed and runs the production routine on all of them (prod_calls.py, compiled by Numba from cert/). For each exact value, mpfr_ref.py computes an MPFR interval [lo, hi] with directed rounding: lo rounds toward minus infinity and hi toward plus infinity at every operation, so the exact value lies in [lo, hi].
- A returned lower end L fails when L > hi and passes when L <= lo.
- A returned upper end H fails when H < lo and passes when H >= hi.
- Any other case is undecided and is recomputed at 1024 bits.

A sample of inputs (2,000 per family in check 1, 200 per slice in check 1b) was also run through direct calls of the Numba dispatchers. All sampled doubles agreed bit for bit with the parallel loops.

crosscheck_refs.py (logs/crosscheck_refs.log) tested the references themselves, and every comparison passed:
- the closed form of Gamma(n+1/2, z), n = 0..9, against MPFR gamma_inc: 12,160 comparisons on 608 values of z in [0, 2000], all overlapping;
- Gamma(3, x), the Poisson probabilities, the closed form of tail_upper and U^-(n+1/2): no comparison without overlap;
- the elementary erfc bounds for x > 6.5 against MPFR erfc: 304 arguments, all inside;
- 30 production constants (PI_LO, PI_HI, DMAX, GDER, gamma_complete and others): all on the correct side.

The inputs of each family (inputs.py) mix:
- uniform points over the run ranges;
- log-uniform points over a wider range;
- the doubles next to range ends and branch points;
- random bit patterns and powers of two;
- values from the grids of the final runs.

The run range of each family is set in run_range() of check1_enclosures.py.

## 2. Check 1: elementary-function enclosures (34 quantities)

Commands (one main process with 3 worker processes):
  nice -n 15 python3 -B check1_enclosures.py
  nice -n 15 python3 -B check1_enclosures.py HI Q tail3 edge pw sqrt   (resume)
  nice -n 15 python3 -B pw_violations.py
  nice -n 15 python3 -B crosscheck_refs.py

Outputs: logs/check1.log, logs/check1_results.json, logs/pw_violations.log, logs/crosscheck_refs.log. The first run stopped at 15:47 during family HI. The resumed run (20:08 to 20:15) repeated HI from the start, so every family has one complete run of 10^7 inputs.

Columns: family | run range | inputs in the run range | violations over all inputs | violations in the run range. No family had an undecided case at 256 bits.
- expneg | 0..2e7 | 9,999,226 | 0 | 0
- atan_small | 0..0.25 | 8,219,901 | 0 | 0
- atan (verified.py) | 0 or 2^-28..2^28 | 6,756,294 | 0 | 0
- atan (verified_deg.py) | same range | 6,783,624 | 0 | 0
- acos (verified.py) | -1..1 | 10^7 | 0 | 0
- acos (verified_deg.py) | -1..1 | 10^7 | 0 | 0
- erf_series | 0..6 | 10^7 | 0 | 0
- erfc, x <= 6 | 0..6 | 10^7 | 0 | 0
- erfc, x > 6 | 6..4300 | 9,655,338 | 0 | 0
- Gamma(5/2, 7/2, 9/2, 11/2; z), 4 quantities | 0..2e7 | 9,999,436 | 0 | 0
- gamma_seq_both, M = 0..6 | 0..2e7 | 9,999,436 | 0 | 0
- pow_m52/m72/m92/m112 | pi..2100 | 6,341,164 | 0 | 0
- H_lo/H_hi0, I7, I9, I11_lo | pi..2100 and r in 0.0134..118.6 | 8,744,512 | 0 | 0
- Q_hi | 0..400 | 9,955,889 | 0 | 0
- tail_upper(3, a) | 0.148..11.26 | 7,855,483 | 0 | 0
- edge_bounds Gamma(3) and phi | x in 5..13 and r in 0.08..2.54 | 5,963,414 | 0 | 0
- _pw_lo/_pw_hi | 0 or 4.4e-16..1e3 | 5,181,451 | 801,504 | 0
- dn/up sqrt (Numba, this Mac) | all doubles | 10^7 | 0 | 0

The largest relative widths in the run ranges run from 4.4e-16 (_pw, sqrt) to 6.6 (Gamma(5/2, z) near z = 36, and H). The check tests whether each bound is on the correct side, not how tight it is.

## 3. Check 1b: g_bounds (size integrals of Mbar)

For M = 0..6, verified_deg.g_bounds returns bounds glo[M] <= G_M(U) <= ghi[M] for every U in [Ulo, Uhi], where
  G_M(U) = U^-(M+7/2) [Gamma(M+7/2, U D0^2) - Gamma(M+7/2, U D1^2)].
G_M decreases in U, so the claim is equivalent to glo[M] <= G_M(Uhi) and ghi[M] >= G_M(Ulo). The script tests exactly these two inequalities.

I reviewed check1b_gbounds.py and run_check1b.sh before continuing the run:
- The script's G_M is the production docstring (cert/verified_deg.py line 286).
- gamma_half(z, 9) uses Gamma(s+1, z) = s Gamma(s, z) + z^s e^-z starting from sqrt(pi) erfc(sqrt z). Index M+3 gives Gamma(M+7/2, z), and pow_neg(U, M+3) gives U^-(M+7/2). The argument z = U D^2 is exact at 256 bits.
- The difference of the two gamma values uses opposite ends of the two intervals, and a negative lower end is set to 0 (G_M >= 0).
- D0 = dn(0.08/up(up(1.08 b)*0.005)), b = 1..3000, with D1 the edge of bin b-1 (1e300 for b = 1). These match the bins that pair_cell_value (line 1346) passes for kappa = 0.54, c = -0.08 and tstep = 0.005.
- 30 percent of the inputs are random pairs in [0.005, 20], and 10 percent use gmode 0.
- Ulo lies in [3, 3000]. Uhi is Ulo, Ulo plus one to four doubles, or Ulo(1 + 10^-u) with u in [1, 15].
- The driver runs one process per 50,000 inputs and skips slices that already have a part file. The merge checks how many inputs the parts cover.

Command: sh run_check1b.sh. Slices 3,550,000 to 10,000,000 ran from 20:48:35 to 21:00:10 at about 5.3 s per slice, then the merge ran. One slice peaks at about 1.96 GB resident.

Result (logs/check1b_gbounds.log, merged at 21:00:10, and the g_bounds entry of logs/check1_results.json):
- 200 parts covering 10,000,000 of 10,000,000 inputs;
- 70,000,000 comparisons at each end, 0 violations, 0 undecided at 256 bits;
- direct-call samples of 40,000 inputs, 0 differing doubles;
- 301,404 inputs with D1 = infinity and 1,000,726 with gmode 0;
- no lower end equal to 0;
- 3,463,810 values whose reference lies below the normal range;
- largest relative width with Uhi = Ulo <= 60: 494, at U = 56.94, D0 = 0.948, D1 = 19.01, M = 4;
- largest relative width overall: 4.8e45, at Ulo = 2969, Uhi = 3203, M = 6.
The time was 130 s for the production routines and 914 s for MPFR.

## 4. The _pw underflow

_pw_lo(a, 2) returns 0.5 dn(a*a), and _pw_hi(a, 2) returns 0.5 up(a*a). Below a = 2^-510.5 = 2.1095e-154, a*a/2 is subnormal or a*a underflows, so the halving is inexact.

pw_violations.py recomputed a^2/2 exactly at 2200 bits:
- 35,674 violations of _pw_lo, the largest at a = 2.1078e-154;
- 765,830 violations of _pw_hi, the largest at a = 2.1090e-154;
- no violations for a in [dn(2^-51), 1e3].

Why the run range starts at 2^-51: the atoms that cell_event passes to phi_lo and phi_hi are differences or alternating sums of union areas U >= pi and of PI_LO/PI_HI. These are doubles of magnitude at least 2, hence multiples of 2^-51, and each sum is followed by dn or up and a clamp at 0. So a lower end alo is 0 or at least dn(2^-51).

The upper end ahi can also equal 2^-1074, when the last subtraction before up is exactly 0. In that case _pw_hi returns 0, which is below the exact value. This does not change phi_hi: every _pw_hi value there is multiplied and rounded with up, which turns a product of 0 into 2^-1074, and 2^-1074 exceeds the exact term. This rests on reading lines 349 to 420 of cert/verified_deg.py. A small test after the run confirmed it: _pw_hi(2^-1074, 2) = 0, and phi_hi on three atom vectors containing 2^-1074 (limits 2,2,2) was at least the exact sum computed in rational arithmetic.

## 5. Check 2: class data and spur tables of Theorem 9.1(b)

The job bhh-ub-s5a did not save its tables. regen_upper.py rebuilt them with upper/spur and the job's options:
- h = sqrt 5;
- make_classes(h, 6, 8, 'eq', 'eq', sub=3, tail=12);
- make_spur(cls, 5, 2, 1, 2, '0.1', '0.01', 256);
- weights_up.

It ran with mpmath's pure-Python backend (the one in the job container) and with its gmpy2 backend. The two table files are identical (both SHA-256 bd130552...).

check2_upper.py then:
- decodes upper/cluster/bhh_ub_s5a.nomad in memory and confirms that its four program files equal those in upper/spur;
- recomputes every quantity at 320 bits with directed rounding, from formulas written independently of ub_classes.py.

Commands:
  MPMATH_NOGMPY=1 nice -n 15 python3 -B regen_upper.py A.npz
  nice -n 15 python3 -B regen_upper.py B.npz
  nice -n 15 python3 -B check2_upper.py A.npz B.npz

Result (logs/check2_upper.log, logs/check2_results.json): 260,662 doubles compared, 0 failures, 0 undecided. The doubles are:
- the class data pg, py, gm, gv, gsm, gsv, gsw, ym, yv, yvs, dmid and dms, both ends;
- the 48 weights wab;
- tab and tab_lo for 1-R_J, R_J and Theta_J: 43,008 entries each with J >= 1 and 168 each with J = 0.

The largest relative width of the references is 6.5e-91.

## 6. Limitations

- The checks use 10^7 sampled inputs per routine. They are not a proof for all doubles in the run ranges.
- They assume that MPFR 4.2.1 and gmpy2 2.2.1 round as documented. The reference formulas were cross-checked against MPFR gamma_inc, erfc and pow.
- For z > 42.25, the Gamma(n+1/2, z) reference uses elementary erfc bounds with relative width up to 0.0118 at any precision. A production end closer than that to the exact value would stay undecided even at 1024 bits. No such case occurred.
- g_bounds is loose where G_M is small (width 494 at a single U) and where [Ulo, Uhi] is wide, because the term GDER(Uhi - Ulo) is added. Its validity is not affected.
- The union-area cases, the strip bound, the cell geometry and the sums are not checked by MPFR.
- Check 2 tests regenerated tables, not tables saved by the job.
- The table files and the check 1b input file are in the scratchpad of an earlier session (/private/tmp/claude-501/.../700f5ca6-8a01-4887-acc4-8631e5f4b246/scratchpad/option1/mpfr/), which a reboot can delete. The scripts regenerate them from fixed seeds.
- Everything ran on one Mac.

## 7. Memory

gmpy2 2.2.1 keeps about 16 kB per evaluated input after its objects are freed (81 MB per 5,000 inputs, measured with memprobe.py). One process over 10^7 inputs therefore grows toward 160 GB, which matches the 153 GB the user saw. That process also held all inputs as Python lists. One process per 50,000 inputs keeps the peak near 2 GB.

## 8. Proposed sentence for Section 10 (at %MPFR-RESULTS)

The sentence is given in proposed_paper_sentence. It needs a \bibitem{MPFR}: L. Fousse, G. Hanrot, V. Lefevre, P. Pelissier, P. Zimmermann, MPFR: a multiple-precision binary floating-point library with correct rounding, ACM Trans. Math. Software 33 (2007), no. 2, Art. 13.

=== end of report.md ===

The user also asked why the Mac ran out of memory. Section 7 answers this: gmpy2 keeps about 16 kB per input, so 10^7 inputs in one process need about 160 GB. The user's research questions (integrals for large groups, whether triplets were used before, what the AI contributed) are outside this step and are left to the parent session.

Files: <project>/explore/mpfr_checks_2026-11-27/logs/check1b_gbounds.log, .../logs/check1_results.json, .../logs/check1b_parts/ (200 files), .../logs/check1b_stdout3.txt, .../logs/check1.log, .../logs/pw_violations.log, .../logs/check2_upper.log, .../logs/crosscheck_refs.log.
