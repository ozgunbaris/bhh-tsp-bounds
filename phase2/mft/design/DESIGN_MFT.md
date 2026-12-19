# Verified scheme for the degree-type term of phase 2 (claims of the MfT family)

Written 7 December 2026 in `mft/design` (task design). Nothing outside this folder was written. Labels such as
`prop:Mcells` refer to the frozen phase-1 paper `paper/bhh_bounds.tex`; d1, d2, e1, e2, e3 are the folders
`mft/d1_statement`, `mft/d2_values`, `mft/e1_forms`, `mft/e2_scheme`, `mft/e3_alternatives`. Every number is labelled
run (with its file; files without a folder are in `mft/design`) or estimate (with its basis). All values are at
(κ, c) = (0.54, −0.08), the doubles of the phase-1 run. Nothing here is verified: the runs are floating point.

## 1. Recommendation and summary

Option 1 is recommended: replace M by the claim Mfc.5t and compute it with the phase-1 cell sum of prop:Mcells applied
box by box, on the phase-1 grid, with the group term Δ'(G) − C(G) recomputed by the phase-1 W code. The expected
verified claim term is 0.00202 (run of a floating-point emulation of the cell sum, 69.3 percent of its exact value),
and the expected change of the bound is +0.00083 over the phase-1 M + W = 0.0013797 (estimate, Section 5). The
verified run needs 1,350 to 2,500 core-hours for the claim and 100 to 150 for the group term (estimate, Section 6).

**The claim Mfc.5t.** For u with N3(u) = (p1, p2, p3), nearest first:
C(u) = min_i s_u(p_i) (w(u, p_i) − τ_i), τ_i = max{min(w(u, p_i), w(p_i, p_j)) : j a partner of i} (0 without partner).
- Shares: s_u(p) = 1 on a one-sided pair (u ∉ N3(p)). On a mutual pair, s_u(p) = 1/2 + (1/2)([p is the third nearest
  point of u] − [u is the third nearest point of p]), which takes the values 0, 1/2 and 1. This is the coarse rule
  of e3 at λ = 1/2 (e3 Mfc.5) and the weights G_1 of e1.
- Partners: j is a partner of i when {u, p_i, p_j} ∈ F+, and in addition {p1, p2} are always partners of each other
  (the letter t).

| | Option 1 (recommended) | Option 2 | Option 3 |
|---|---|---|---|
| Form | Mfc.5t, phase-1 grid h = 2^-6 | Mfc.5t, grid h = 2^-7 | Mft: shares 1/2, F+ partners, {p1, p2} always partners; grid h = 2^-6 |
| Ideal value E°[C] (run) | 0.0029199 ± 0.0000089 (run_lam) | same | 0.0023551 ± 0.0000060 (run_mf) |
| Ideal gain on B5, E°[(C − M); o in no closed group] | 0.0012448 (run: run_lam, run_box, group_part) | same | 0.0007004 (run: run_mf, group_part) |
| Expected verified claim term | 0.0020234 ± 0.0000074 (run, emulation, 69.3 %) | 0.0023108 ± 0.0000063 (run, emulation, 79.0 %) | 0.0015944 ± 0.0000058 (run, emulation, 67.7 %) |
| Expected verified group term W_C | 0.000189 (estimate: 0.925 × 0.0002047) | 0.000189 | 0.000208 (estimate: 0.925 × 0.0002251) |
| Gain over the phase-1 M = 0.0011359 (claim term minus M) | +0.00089 | +0.00118 | +0.00046 |
| Change of the bound (claim + W_C − 0.0011359 − 0.0002438) | +0.00083 (+0.00080 to +0.00085) | +0.00112 (+0.00109 to +0.00114) | +0.00042 (+0.00040 to +0.00044) |
| Cell variables | squares Z1, Z2 (4 coordinates), level cell, size bin (D integral in closed form); 1 disc per centre per signed term | same | same |
| Signed terms per active cell | 12.1 against 3.6 for M (run, run_box, λ = 0.4 boxes) | same | 3.1 against 3.6 (run, run_mf) |
| Verified core-hours, claim | 1,350 to 2,500 | 8,400 to 15,600 | 240 to 480 |
| Verified core-hours, group term | 100 to 150 | 100 to 150 | 100 to 150 |
| Pilot core-hours | 20 to 50 (cluster) plus Mac runs | 50 to 100 | 10 to 30 |
| Main risks | per-cell cost (R1), proof of the cell proposition (R2), tour test of Mfc.5t not yet run (R3) | cost | smaller gain; R2, R3 |

Reasons for Option 1:
1. Its expected change of the bound, +0.00083, is twice that of Option 3 (+0.00042) and 90 percent of the +0.00092
   that e3 estimated for Mfc.4 under an assumed 69.9 percent efficiency; here the efficiency is measured by an
   emulation that reproduces the verified phase-1 M to 0.1 percent (Section 5.1).
2. Every signed term has one disc per centre, so the verified primitives of `cert/verified_deg.py` (union areas of at
   most four disks by lem:power, I_p enclosures, rounding rules, symmetry classes) apply unchanged; the new code is the
   box loop and its cap rules (Proposition 6).
3. Its run of 1,450 to 2,650 core-hours takes 0.5 to 2.6 days of the 1,000 to 3,000 core-hours per day that the
   cluster provides (gap2/design/DESIGN.md Section 1).
4. The code of Option 3 is a special case of the same box loop (half-share mode), so Option 3 is the first milestone
   and the fallback without new code.

Option 2 adds about +0.00029 for six times the cost; it is listed for a later decision only.

The verified gain is about 30 percent smaller than the simulated MfT gain (0.0013524, e3), for three reasons that this
design measures: the claim itself is 2.9 percent below Mfc.4 and 4.1 percent below MfT (run), the cell sum keeps 69.3
percent of the claim (run), and the group term W_C is smaller than W by 0.0000581 (run).

## 2. Validity: statements and status

**Lemma 1 (claims of the family).** Let s_u(p) ∈ [0, 1] be determined by the point set, with s_u(p) + s_p(u) ≤ 1 on
every mutual pair, and let every F+ partner be a partner. Then for every finite X with at least five points, every
closed tour H through X and every w ≥ 0:
(a) C(u) ≤ s_u(p)(w(u, p) − γ_S) for every S = {u, p, p'} ∈ F+ with p, p' ∈ N3(u);
(b) Δ'(G) − C(G) ≥ 0 for every closed group G;
(c) Σ_{e ∉ H} w(e) ≥ Σ_{S ∈ F+_X} γ_S + Σ_{G ∈ 𝒢_X} (Δ'(G) − C(G)) + Σ_{u ∈ V_X} C(u);
(d) if C ≤ M at every point of every closed group, (c) holds with Δ'(G) − M(G).
Proof: e3 README Theorem 1 (proof there, following thm:joint and lem:localmax); d1 STATEMENT Lemma 1 and Theorem 2 for
MfT. Mfc.5t and Mft are members: the coarse rule satisfies clip(1/2 + t) + clip(1/2 − t) = 1 (e3 Lemma 3), the
constant 1/2 trivially, and their partner sets contain the F+ partners.

**Lemma 2 (bound).** For 0 < κ < 1 and c < 0 and every claim of Lemma 1,
β ≥ 15κ/8 + c − J/2 + T + T2 + T3 + G_gap + E°[C(o)] + W_C,
where G_gap is the phase-1 gap term (1/2)E°[A(o)] or the phase-2 linear form (gap2/design/DESIGN.md Theorem 10), and
W_C is the mean per unit area of Σ_G (Δ'(G) − C(G)). Proof: d1 STATEMENT Theorem 4 with Lemma 3 (length form);
e3 Corollary 5 states that the proof uses only items (a) and (b) of Lemma 1 and C(u) ≤ w(u, p) ≤ 3κ d3(u). The gap term
bounds the gaps of tour edges and the claims bound the excesses of pairs outside the tour, which are disjoint sums of
eq:four, so any gap form that is at most A/2 pointwise can be used.

**Joint validity with the other terms.**

| Term | Status for the claims of Lemma 1 | Status for Mfc.5t and Mft themselves |
|---|---|---|
| T, T2, T3 (Σ γ_S over F+_X) | proved (Lemma 1(c)); tested: MfT (d2, 3.5·10^6 sets), Mfc.4, Mfc.5, Mf, Mg (e3, 5·10^6 sets), 0 violations | proved; not tested (gate G0) |
| gap term, phase-1 A/2 | proved (Lemma 2); tested: d2 (MfT with A/2), e3 (whole bound with A/2) | proved; not tested (G0) |
| gap term, phase-2 linear form and its largest selection | proved (Lemma 2; both are at most A/2 pointwise, d2 README); tested: d2 (MfT with lin and lsel) | proved; not tested (G0) |
| W with the own group term Δ'(G) − C(G) | proved (Lemma 1(b), (c)); tested: d2 (MfT), e3 (all 24 claims), e2 (Mf) | proved; not tested (G0) |
| phase-1 W (Δ'(G) − M(G)) with C | false: d1 five-point example (excess 0.0149558780 at λ = 0.3, run, d1 example_remjoint.log), d2 example (0.1281), e3 (138,830 failures for Mfc.4) | false; Lemma 1(d) does not apply because C > M occurs at group points (E°[C; group] = 0.0000727 against E°[M; group] = 0.0000145, run, group_part logs) |

## 3. The integrand: classes, boxes, one disc per centre

On A_D = {no point of the process in B(o, D)} write x_j = Dξ_j, ξ3 = (1, 0), ρ_j = |ξ_j|, λ_ij = |ξ_i − ξ_j|,
d_j = d3(x_j)/D, μ_j = min_{i ≠ j} max(ρ_j, λ_ij), K_j = #{i ≠ j : λ_ij < ρ_j}.

**Lemma 3 (classes; e3 Proposition 4).** (a) o ∉ N3(x_j) ⟺ d_j < ρ_j; o is the third nearest point of x_j ⟺ d_j = ρ_j;
o ∈ N2(x_j) ⟺ d_j > ρ_j. (b) x_j is closed in {o, x_j, x_i} ⟺ d_j > max(ρ_j, λ_ij); hence x_j is closed in some triple
with o ⟺ d_j > μ_j, and then in the triple with its nearest star point. (c) {o, x1, x2, x3} is a closed group ⟺
d_j = max(ρ_j, λ_ij, λ_lj) for j = 1, 2, 3. Proof: e3 README Section 3 (checked with 0 mismatches in 1.2·10^8 and
2.4·10^8 identities and 1.5·10^7 box indicators per claim, run, e3 logs).

Classes of x_j: A (d_j < ρ_j, share 1), B (d_j = ρ_j; Mfc.5t share 0 at x1, x2 and 1/2 at x3), O (ρ_j < d_j ≤ μ_j),
Cl (d_j > μ_j) with share 1/2 at x1, x2 and 1 at x3 for O and Cl; O and Cl merge into one class M (d_j > ρ_j) at a
centre whose closedness decides no F+ status. With {p1, p2} always partners, the closedness of x_j matters only when x3
and x_j (j = 1 or 2) are each other's nearest star points; elsewhere each centre has the classes A, B, M.

**Lemma 4 (Mecke formula and levels).** E°[C(o)] = πκ ∫_0^∞ dη ∫∫_{|ξ1| < |ξ2| < 1} dξ1 dξ2 ∫_0^∞ 2D^6
P(A_D, C(o) > κDη) dD, and P(A_D, C(o) > κDη) is nonincreasing in η. Proof: the first part of the proof of
prop:Mformula (Mecke formula with k = 3, rotation about o, scaling), as in d1 Proposition 8; E[C 1_{A_D}] = ∫_0^∞
P(C > s, A_D) ds with s = κDη.

**Lemma 5 (boxes; e3 Section 3 and lem:Mlevels).** Fix a joint class (one class per centre). Then the shares and the
partner sets are fixed, and {C(o) > κDη} ∩ A_D ∩ {joint class} = A_D ∩ ∩_j {L_j < d_j < U_j}, with
L_j = max(class lower end, σ_j), σ_j = η/s_j + ρ_j/κ − 1 − c/(κD), and U_j = min(class upper end,
min over partners i of j of [1 + (λ_ij − ρ_i)/κ − η/s_i]); the class B is the single value d_j = ρ_j with the
conditions σ_j < ρ_j < U_j. Its probability is Σ_ε (−1)^|ε| P(A_D, d_j > r_j^ε for all j), and by lem:counts and
lem:threedisks each term caps the number of outside points in one disc per centre: 7 cells and the 8 union areas of
prop:Mformula. The class B is {N(B(x_j, ρ_jD) \ B(o, D)) ≤ 2 − K_j} minus {N(same disc) ≤ 1 − K_j}.
Proof: lem:Mlevels with the share s_j in place of 1/2; (φ)_+ − (φ')_+ > s' ⟺ φ > s' and φ − φ' > s'.
Check (run): the exact box sum reproduces E°[Mfc.4] = 0.0030062 ± 0.0000067 against the simulation 0.0030027 ± 0.0000021
(e3), E°[Mfc.5] = 0.0029369 against 0.0029375 (e3), E°[M] = 0.0016169 against 0.0016272 (e3) and E°[Mf] = 0.0024697
against 0.0024745 (e3) (run_box_m16_R8_s1300_h6.log, run_mf_m16_R8_s1300_h6.log).

**Proposition 6 (cell bound box by box; extension of prop:Mcells).** Use the squares, δ = h/√2 (δ_3 = 0), level cells
and size bins of prop:Mcells, and the bounds ρ̲, ρ̄, λ̲, λ̄ and θ̲_ij ≤ λ_ij − ρ_i of its items (i), (ii) (with lem:Mgrad).
For a cell (Z1, Z2, l, b) and each joint class form, at the upper level end η_l and with τ̄_b in place of
−c/(κD):
- lower end: radius r_j = (upper bound of L_j over the cell) + δ_j, cap k_j = 2 − #(known points whose lower distance
  bound is at most r_j); no disc when the bound is ≤ 0;
- upper end: radius r̄_j = (lower bound of U_j) − δ_j, cap k̄_j = 2 − #(known points whose upper distance bound is
  below r̄_j); for the end μ_j of class O, when the partner bound is surely above μ_j, the cap counts the known point at
  distance μ_j as well (k̄_j = 2 − 1 − #(known points surely nearer than μ̲_j); with K_j = 0 this is "at least one
  outside point in B(a_j, μ̲_j − δ_j)");
- class B only at x3 (δ_3 = 0, exact disc B(ξ3, 1)) and only where K_3 is constant on the cell and σ_3 < 1 < U_3 hold
  on the whole cell; at x1 and x2 the class B is dropped (share 0 for Mfc.5t, so nothing is lost);
- a triple whose F+ status is not decided on the cell (the nearest star point of a centre not decided) counts as F+.
A box is usable if r̄_j ≥ r_j, k̄_j ≤ k_j and r̄_j > 0 at every centre (prop:Mcells (v)). Let Ψ_box be the signed sum
of prop:Mcells for these disks and caps, and Ψ = Σ_boxes max(0, Ψ_box). Then
E°[C(o)] ≥ πκ Σ_{Z1, Z2} μ_{Z1} μ_{Z2} Σ_l (η_l − η_{l−1}) Σ_b Ψ_{Z1, Z2, l, b},
with the class reduction of prop:Mcells (exchange and reflection), because Mfc.5t and Mft are symmetric in x1, x2.
Proof (to be written out for the phase-2 paper; each step is a step of the proof of prop:Mcells): for each box the
cell event E'_box implies, at every point of the cell, the class of the box at each centre and the level conditions
with the pessimistic partner set; a larger partner set lowers the claim (e1 Lemma A(a)), so E'_box ⊂ {C(o) ≥ κDη}.
Different boxes differ in the class of some centre, so their cell events are disjoint, and every Ψ_box is the integral
of a probability, so negative box sums may be replaced by 0 (gap2/design/DESIGN.md Lemma 2, selection). The
inclusion {N(upper disc) ≤ k̄_j} ⊂ {N(lower disc) ≤ k_j} gives the inclusion and exclusion over ε as in
prop:Mcells. Check (run): the emulation gives the phase-1 value for M, 0.0011350 ± 0.0000040 against the verified
0.0011358506 (run_box_m16_R8_s1300_h6.log); a domination test at sampled points is gate G1.

**Lemma 7 (group term).** W_C = (π/2) ∫_{𝒟4} ∫_0^∞ r^6 Δ*_C(−c/r; v, z) e^{−r² U4(v, z)} dr dv dz with Δ*_C as in
eq:reduced4 with C*_x in place of M*_x; on a closed group all ranks and F+ statuses are functions of the shape
(lem:groupfacts (b), (d)). A cell bound is lem:cellD4 with (vi) replaced by an upper bound Ĉ*_x: the largest share
over the rank orders possible on the cell, the partners surely F+ only, and Ĉ*_x = min_p s̄_p (w̄_xp − τ̲_p) with
τ̲_p = max over sure partners p' of min(w̲_xp, w̲_pp'). Proof: lem:shape4 and the proof of lem:cellD4; Lemma 1(b) gives
Δ*_C ≥ 0. (d1 Definition 3 and Theorem 4 for MfT.)

## 4. Grids

- Claim (Options 1 and 3): the phase-1 grid of sec:degree. Squares of side h = 2^-6 with δ = h/√2 rounded up; 60 level
  cells [0.005(l − 1), 0.005 l], l ≤ 60, which omit 0.3 < η (allowed by Lemma 4; the largest observed η is 0.4358 for
  Mfc.4, e3); size bins D_b = −c/(2κbϑ), ϑ = 0.005 (τ̄_b = 0.01 b), b from 1 to the first bin with no usable box;
  6,528 first squares in the upper half plane; exchange and reflection classes.
- Claim (Option 2): h = 2^-7, other parameters unchanged.
- Group term: the phase-1 grid of the W run (n = 200, q = s = 2, size edges 0.08 · 1.015^τ up to 2.530532, 232
  intervals; run bhh-g4j-c08, 344,968 CPU-seconds).
- Rejected refinements (run): the graded grid of 80 levels (e2 Section 5) adds +0.0000451 to the λ = 0.4 cell sum for
  33 percent more cells (run_box_m16_R8_s1300_h6_graded.log), about 10,000 core-hours per 0.001; τ bins of 0.005 double
  the bins for about +0.00007 (estimate from e2's 5.25 to 2.67 percent bin loss of MfT).

## 5. Loss budget and expected values

### 5.1 Option 1

| Item | Value | Label and basis |
|---|---|---|
| E°[MfT], λ = 0.3 | 0.0030452 | run, d2 (200 tori) |
| E°[Mfc.4] (e3 Option 1) | 0.0030062 ± 0.0000067 | run, run_box_m16_R8_s1300_h6.log (simulation 0.0030027, e3) |
| λ = 0.5 instead of 0.4, and {p1, p2} always partners: E°[Mfc.5t] | 0.0029199 ± 0.0000089 | run, run_lam_m16_R8_s1300_h6.log (paired runs: T12 always costs 0.0000588 at λ = 0.4, run_box log) |
| class B dropped at x1, x2 | 0 | Mfc.5t has share 0 there |
| cell sum on the phase-1 grid (squares, rings at the class ends, levels, bins) | −0.0008965, leaving 0.0020234 ± 0.0000074 (69.3 %) | run, run_lam_m16_R8_s1300_h6.log |
| directed rounding of the verified code | below 0.00001 | estimate: the emulation of M is 0.07 % below the verified phase-1 M |
| claim term | 0.00202 | |
| group term W_C, exact | 0.0002047 | run: W = 0.0002628 (e3) minus E°[C; group] − E°[M; group] = 0.0000727 − 0.0000145 (group_part_m18_R8_s2200_lam0.5.log) |
| group term W_C, verified | 0.000189 (0.000184 to 0.000190) | estimate: phase-1 ratio 0.925 of verified to simulated W; range 0.90 to 0.93 |
| phase-1 M + W, verified | 0.0011358506 + 0.0002438362 = 0.0013796868 | run, phase 1 |
| change of the bound | +0.00083 (+0.00080 to +0.00085) | sum; the range covers the W ratio and ±0.5 % of the claim term |

Paired differences of the cell sums at h = 2^-6 (run, run_lam log): λ = 0.3 gives −0.0001902, λ = 0.4 gives
−0.0000889 and λ = 0.45 gives −0.0000414 against λ = 0.5; at h = 2^-7 the order is the same (run,
run_lam_m16_R8_s1400_h7.log). Keeping exact F+ classes for {p1, p2} instead of always
subtracting lowers the λ = 0.4 cell sum by 0.0002088 (run, run_box log: 0.0017257 against 0.0019345), because the
closedness boundaries add rings of width 2δ at x1 and x2.

### 5.2 Option 3

E°[Mft] = 0.0023551 (run; Mf without the always-pair is 0.0024697, run, and 0.0024745 in e3's simulation); cell sum
0.0015944 ± 0.0000058 (run, 67.7 %, run_mf_m16_R8_s1300_h6.log); W_Mft = 0.0002628 − (0.0000523 − 0.0000145) =
0.0002251 (run, group_part logs), verified about 0.000208 (estimate, ratio 0.925); change of the bound +0.00042
(estimate). Mft ≥ M pointwise (shares 1/2 and fewer partners), but the phase-1 W still cannot be kept, because Lemma
1(d) needs C ≤ M at group points.

### 5.3 Option 2

At h = 2^-7 the Mfc.5t cell sum is 0.0023108 ± 0.0000063, 79.0 percent of its exact value 0.0029237 (run,
run_lam_m16_R8_s1400_h7.log), against 0.0020234 at h = 2^-6. M rises from 0.0011350 to 0.0012858 in the run_box runs
(run), close to e2's 0.0012899. Change of the bound: 0.0023108 + 0.000189 − 0.0013797 = +0.00112 (estimate for the
group term as in 5.1).

### 5.4 What stays out of reach

Against the simulated MfT gain 0.0013524 (e3), Option 1 recovers +0.00083: the claim form loses 0.0000727 of ideal
gain against Mfc.4 (0.0013175, e3) and 0.0001076 against MfT (runs above), the cell sum loses 0.00090 of claim value (run), the group
term loses 0.0000156 in its verified ratio (estimate). The cell loss is the same in kind as M's 30 percent; e2 found
that second-order cells reduce it by at most 1.1 points, so only finer squares (Option 2) reduce it.

## 6. Core-hours

- Basis (run): the phase-1 M run evaluated 2.643·10^10 cells in 652,689 CPU-seconds (181 core-hours, 24.7 µs per cell;
  e2 Section 7, cert/cluster/results/bhh-deg-c08_610d9370_stdout.txt). The W run used 344,968 CPU-seconds (96
  core-hours, bhh-g4j-c08_fecbb961_stdout.txt).
- Per-cell cost ratio (run, time_cells_m14_s3300.log, one thread, Mac load average 8): the box cell of Mfc.4 costs 5.5
  (mass-weighted cells) to 6.3 (uniform cells) times the M cell (86.7 against 15.8 µs and 82.5 against 13.2 µs); the
  signed terms per active cell are 12.1 against 3.6 (run, run_box log), a ratio 3.4. The verified cost per term is
  dominated by the union-area bounds, so the ratio lies between 3.4 and 6.3 (estimate).
- Cell count (estimate): the share of cells with a positive value is 0.296 against 0.131 (mass-weighted) and 0.252
  against 0.114 (uniform) (run, time_cells log); the phase-1 loop stops at the first bin without a usable box, so the
  number of evaluated cells grows by about 2.2.
- Option 1: 181 × (3.4 to 6.3) × 2.2 = 1,350 to 2,500 core-hours; group term 96 × (1.0 to 1.5) = 100 to 150.
- Option 2: phase-1 estimate for M at h = 2^-7, 1,128 core-hours (explore/deg_impl/REPORT.md), times the same factors:
  8,400 to 15,600.
- Option 3: 3.1 signed terms per cell against 3.6 (run, run_mf log), a cost ratio 0.9 to 1.2 per cell (estimate) and a
  cell count ratio 1.5 to 2.2 (estimate between M and Mfc): 240 to 480 core-hours.
- Pilots: Mac emulations (each run of this design took 30 to 75 seconds for 5·10^5 points); a verified prototype on
  a slice of first squares, 20 to 50 core-hours on the cluster.
Every cluster run needs the authors' approval; this design ran nothing on the
cluster.

## 7. Risks and go/no-go gates

Risks:
- R1 (cost): the verified cost per box term may exceed the M cost per term; at the floating-point ratio 6.3 the run
  takes 2,500 core-hours. Caching the union-area bounds shared by boxes of a cell would lower it (not measured).
- R2 (proof): Proposition 6 combines class ends, level ends and partner ends; its cap rules at the ends ρ_j and μ_j,
  where a known point lies exactly on the threshold, are the new part and need a written proof and a domination test.
- R3 (validity of the exact claims): Mfc.5t and Mft are covered by Lemma 1, but the brute-force tour tests were run
  for Mfc.4, Mfc.5, Mf and Mg (e3), not for these two partner rules.
- R4 (group term): the upper bound Ĉ*_x of Lemma 7 is wider than M̂*_x on shape cells where rank orders change; the
  verified ratio may fall below 0.925 (each 0.01 of ratio costs 0.000002).
- R5 (estimates): the per-cell cost ratio and the cell-count ratio are floating-point measurements on the Mac under
  load and a proxy; the cluster per-core speed was not measured.

Gates:
- G0 (Mac, about 1 hour): tour tests of Mfc.5t and Mft with their own group terms in the four modes of e3
  (`e3_tours.py`, 2·10^6 sets), with the controls; 0 violations required. Otherwise stop.
- G1 (Mac, floating point): emulation at 2^18 × 8 points with an independent second implementation of the cell rules;
  claim term at least 0.00198; domination test: at 10^6 sampled (point of the cell, outside configuration) pairs,
  every usable box event implies the exact class and {C(o) ≥ κDη}; 0 violations.
- G2 (verified prototype on a slice of first squares, cluster, after approval): cost per cell at most 6.3 × 24.7 µs =
  0.16 ms, and the slice sum within 1 percent of the emulation on the same slice.
- G3 (verified group term, cluster, after approval): W_C ≥ 0.000184. Otherwise use Option 3's group term check, or
  replace the group term by Δ'(G) − C(G) on fewer shape cells.
- G4 (verified claim run, cluster, after approval): claim term ≥ 0.00198; between 0.00190 and 0.00198 find the loss that
  exceeds Section 5.1 before using the value; below 0.00190 stop and fall back to Option 3.

## 8. Implementation plan (reuse of the gap-term and phase-1 code)

1. Exact claims and tour tests (G0): add the partner rule "F+ plus {p1, p2}" and the half-share rule to a copy of
   e3lib.py; run e3_tours.py. Reuse d2 tour_tests.py modes for a second seed.
2. Floating-point reference: `design/boxcells.py` (box loop, classes, cap rules, exact mode for checks),
   `design/run_lam.py`, `design/run_mf.py`. Add a second implementation of the cell rules for G1 and the domination test
   (simulate the outside process in the cell's disks with gap2/palm_tools.py style sampling).
3. Verified claim code: extend `cert/verified_deg.py` (phase-1 M cells): keep its primitives (lem:power union bounds in
   `verified_union.py`, I_p enclosures, directed rounding of (i) to (iii) of prop:Mcells, μ_Z rule, symmetry classes,
   range bookkeeping, output hashes); add the class loop, the pessimistic F+ rule, the cap rules of Proposition 6 and
   the class B disc at x3.
4. From the gap-term design reuse: Lemma 1 (levels, right ends), Lemma 2 (selection: max(0, ·) per box), the
   outward-rounded summation and the second program that recomputes the total from stored cell values (DESIGN.md
   Section 3.8 step 6), the mutation tests of cert/test_mutation.py, the 40-digit mpmath comparisons of primitives.
   Not reused: second-order cells (e2: at most 1.1 points), exact angle tables (no far points), Harris products (the
   box probabilities are exact).
5. Group term: copy the phase-1 W code (the run_g4j.py of bhh-g4j-c08) and replace M̂*_x of lem:cellD4 (vi) by Ĉ*_x of
   Lemma 7; tests as for W (exact_v4.py style shape averages against d2's W_MfT and this design's W_C).
6. Cluster: prototype slice (G2), group term (G3), full claim run (G4), each after the authors' approval.
7. Write-up for the phase-2 paper: Lemmas 1 to 5 and 7 from d1, e3 and the paper, Proposition 6 with its full proof,
   the run logs.

## 9. Checks run for this design (all with nice -n 15, at most 2 threads, under 2 minutes each)

| File | Content |
|---|---|
| boxcells.py, capprob.py | box integrand and cell bound; capprob.py is a copy of the cap-probability code of e2 mftp.py |
| run_box.py, run_box_m16_R8_s1300_h6.log | exact M, Mfc.4, Mfc.4t, Mfc.4t without B at x1, x2, Mfc.5; cell sums of M and Mfc.4 at h = 2^-6 |
| run_box_m16_R8_s1400_h7.log | the same at h = 2^-7 |
| run_box_m16_R8_s1300_h6_graded.log | the same at h = 2^-6 with 80 graded levels |
| run_lam.py, run_lam_m16_R8_s1300_h6.log | Mfc.λt for λ = 0.3, 0.4, 0.45, 0.5, exact and cells |
| run_lam_m16_R8_s1400_h7.log | the same at h = 2^-7 |
| run_mf.py, run_mf_m16_R8_s1300_h6.log | M, Mf, Mft exact and cells |
| group_part.py, group_part_m18_R8_s2200.log, group_part_m18_R8_s2200_lam0.5.log | E°[C; o in a closed group] and P(o in a closed group) = 0.0525131 |
| time_cells.py, time_cells_m14_s3300.log | time per cell, M against the Mfc.4 boxes |

The sampler, weights and seed 1300 are those of e2 p1cells.py; at the same seed the exact M (0.0016169) and the M cell
sum (0.0011350) agree with e2's values to all printed digits, and Mf (0.0024697) as well.
