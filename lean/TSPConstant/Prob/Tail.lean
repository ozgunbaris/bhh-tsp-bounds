/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.Prob.Marked
import TSPConstant.Prob.Sample
import TSPConstant.OKeefe.Geometry.DiskMeasure

/-!
# Tail bounds

Package WP-P6 (BLUEPRINT.md Sections 4.1 and 5.2; `arch_probability.md` Sections 1.3, 3.4, 4.3,
5.3 and 5.7; `verify_math.md` Section 4).

* `binom_le_two_le` (frozen, AP:287-291): `P(Bin(m, p) ≤ 2) ≤ (1 + mp + (mp)²/2) e^{-p(m-2)}`.
* Torus balls (REVIEW_1.md finding 11): `volume_torBall_half` (radius `√n/2`, measure `π/4`),
  `ofReal_pi_div_four_le_volume_torBall` (larger radii, measure at least `π/4`), and `ballProb n s`,
  the measure of a rescaled ball of radius `s`: `π s²/n` below `√n/2`, at least `π/4` above, `1`
  from `√(n/2)` on and `0` for `s < 0`.
* Counts: `torPi_card_le` (the binomial law of the number of sample points in a set), `binCdf`,
  `binTail`, and the Poisson limits `tendsto_binCdf_ballProb`, `tendsto_binTail_ballProb`.
* The third nearest distance in a marked sample (`Prob/Marked`): `torPi_third_gt_le_binTail` and
  the uniform bound `torPi_third_gt_le_tailG`, with the dominating function
  `tailG s = 16 e^{-π max(s, 0)²/16}` (`binTail_ballProb_le_tailG`); the laws
  `torPi_third_cons_gt`, `torPi_third_marked_zero_gt` (no marked point) and
  `torPi_third_marked_one_gt` (one marked point).
* Pair term (Proposition 5.1 with Lemma 5.2): `lintegral_posPart_sub_le` (layer cake),
  `lintegral_wPair_marked_le` and `eventually_lintegral_wPair_marked_le` (the hypothesis `hdom` of
  `tendsto_tuples_of_dominated` with `H = pairDom κ`), `lintegral_pairDom_ne_top` (`hH`),
  `integrableOn_tailG`.
* Gap tail ((8.14) of Proposition 8.24): `eventually_binTail_ballProb_le_tailG`,
  `measurable_binTail_ballProb`, `lintegral_tailG_affine_ne_top` and its form over `Fin 1 → Pt`,
  for the majorants `B m` of `limsup_tuples_le_of_dominated`.

The dominating function `tailG` replaces `g(s) = (1 + πs² + π²s⁴/2) e^{-πs²/2}` of
`arch_probability.md` Section 4.3. For radii between `√n/2` and `√(n/2)` the bound applies
`binom_le_two_le` with `p ≥ π/4` instead of the factor `(1 - π/4)^(n-4)` of BLUEPRINT.md
Section 1.2, item 7, so it needs neither an induction over `n` nor the monotonicity of `g`.
`tailG` is integrable against every polynomial weight, which is all that the dominated limits use.
Facts about the objects of other packages (`marked`, `Dn`, `third`, `wPair`) are in the namespace
`TSPConstant.WP_P6`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

/-! ### The binomial lower tail -/

namespace WP_P6

/-- One term of the binomial lower tail: `C(m, j) p^j (1-p)^{m-j} ≤ (mp)^j/j! · e^{-p(m-2)}` for
`j ≤ 2`. -/
theorem binom_term_le (m j : ℕ) (hj : j < 3) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) ≤
      ((m * p) ^ j / j.factorial) * Real.exp (-(p * ((m : ℝ) - 2))) := by
  rcases le_or_gt j m with hjm | hjm
  · have h1 : (m.choose j : ℝ) ≤ (m : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j m
    have h2 : (1 - p) ^ (m - j) ≤ Real.exp (-(p * ((m : ℝ) - 2))) := by
      have hq : 0 ≤ 1 - p := by linarith
      have hqe : 1 - p ≤ Real.exp (-p) := Real.one_sub_le_exp_neg p
      calc (1 - p) ^ (m - j) ≤ Real.exp (-p) ^ (m - j) := pow_le_pow_left₀ hq hqe _
        _ = Real.exp (-(p * ((m - j : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
            ring_nf
        _ ≤ Real.exp (-(p * ((m : ℝ) - 2))) := by
            apply Real.exp_le_exp.mpr
            have hc : ((m - j : ℕ) : ℝ) = m - j := Nat.cast_sub hjm
            have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hj
            rw [hc]
            nlinarith
    have hpj : 0 ≤ p ^ j := pow_nonneg hp0 j
    have hq : 0 ≤ (1 - p) ^ (m - j) := pow_nonneg (by linarith) _
    calc (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)
        ≤ ((m : ℝ) ^ j / j.factorial) * p ^ j * Real.exp (-(p * ((m : ℝ) - 2))) := by
          gcongr
      _ = ((m * p) ^ j / j.factorial) * Real.exp (-(p * ((m : ℝ) - 2))) := by
          rw [mul_pow]
          ring
  · rw [Nat.choose_eq_zero_of_lt hjm, Nat.cast_zero, zero_mul, zero_mul]
    positivity

end WP_P6

/-- **Binomial lower tail**, the uniform bound of the pair term and of the gap term
(BLUEPRINT.md Section 5.2, AP:287-291): `P(Bin(m, p) ≤ 2) ≤ (1 + mp + (mp)²/2) e^{-p(m-2)}`. With
`mp → πs²` the right side tends to `P(Poi(πs²) ≤ 2)`, so this is the finite-n form of the bound
`P(V > s) ≤ P(Poi(πs²) ≤ 2)` of Lemma 5.2 (paper:656) and Proposition 8.24 (paper:2105). -/
theorem binom_le_two_le (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j ∈ Finset.range 3, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) ≤
      (1 + m * p + (m * p) ^ 2 / 2) * Real.exp (-(p * ((m : ℝ) - 2))) := by
  calc ∑ j ∈ Finset.range 3, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)
      ≤ ∑ j ∈ Finset.range 3, ((m * p) ^ j / j.factorial) * Real.exp (-(p * ((m : ℝ) - 2))) :=
        Finset.sum_le_sum fun j hj =>
          WP_P6.binom_term_le m j (Finset.mem_range.mp hj) hp0 hp1
    _ = (1 + m * p + (m * p) ^ 2 / 2) * Real.exp (-(p * ((m : ℝ) - 2))) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Nat.succ_eq_add_one]
        push_cast
        ring

/-! ### Rescaled torus balls -/

namespace WP_P6

/-- The closed plane disk of radius `√n/2` inside `cubeQ n` has area `π n / 4`: it contains the
open disk of that radius and lies in the closed one. -/
theorem volume_halfDisk_inter_cubeQ {n : ℕ} (hn : n ≠ 0) :
    volume ({q : Pt | euclidDist q (0, 0) ≤ Real.sqrt n / 2} ∩ cubeQ n) =
      ENNReal.ofReal (Real.pi * (Real.sqrt n / 2) ^ 2) := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  set R := Real.sqrt n / 2 with hR
  have hR0 : 0 ≤ R := by positivity
  apply le_antisymm
  · calc volume ({q : Pt | euclidDist q (0, 0) ≤ R} ∩ cubeQ n)
        ≤ volume (BHHBounds.disk (0, 0) R) := by
          apply measure_mono
          intro q hq
          exact (BHHBounds.euclidDist_le_iff hR0).mp hq.1
      _ = ENNReal.ofReal (Real.pi * R ^ 2) := BHHBounds.Geometry.volume_disk _ hR0
  · rw [← BHHBounds.Geometry.volume_openDisk (0, 0) hR0]
    apply measure_mono
    intro q hq
    have hq' : BHHBounds.sqDist q (0, 0) < R ^ 2 := hq
    have hd : euclidDist q (0, 0) < R := by
      have h0 := BHHBounds.sqDist_nonneg q (0, 0)
      unfold BHHBounds.euclidDist
      rw [show R = Real.sqrt (R ^ 2) from (Real.sqrt_sq hR0).symm]
      exact Real.sqrt_lt_sqrt h0 hq'
    refine ⟨hd.le, ?_⟩
    have h1 := WP_P1.abs_fst_sub_le_euclidDist q (0, 0)
    have h2 := WP_P1.abs_snd_sub_le_euclidDist q (0, 0)
    simp only [sub_zero] at h1 h2
    obtain ⟨h1a, h1b⟩ := abs_lt.mp (h1.trans_lt hd)
    obtain ⟨h2a, h2b⟩ := abs_lt.mp (h2.trans_lt hd)
    simp only [cubeQ, mem_prod, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end WP_P6

/-- **The rescaled torus ball of radius `√n/2`** (REVIEW_1.md finding 11): the closed ball of
radius `1/2` of the unit torus is the disk inscribed in the fundamental square, of area `π/4`. -/
theorem volume_torBall_half {n : ℕ} (hn : n ≠ 0) (a : Tor) :
    volume {z : Tor | Real.sqrt n * torDist a z ≤ Real.sqrt n / 2} =
      ENNReal.ofReal (Real.pi / 4) := by
  have h := volume_torBall hn a (Real.sqrt n / 2)
  rw [WP_P6.volume_halfDisk_inter_cubeQ hn] at h
  have he : Real.pi * (Real.sqrt n / 2) ^ 2 = (n : ℝ) * (Real.pi / 4) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [he, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast] at h
  exact (ENNReal.mul_right_inj (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)).mp h

/-- **Rescaled torus balls of radius at least `√n/2` have measure at least `π/4`**
(REVIEW_1.md finding 11; `arch_probability.md` Section 1.3), the case of the tail bound of
BLUEPRINT.md Section 1.2, item 7, in which the factor `(1 - π/4)^(n-4)` appears. -/
theorem ofReal_pi_div_four_le_volume_torBall (n : ℕ) (a : Tor) {r : ℝ}
    (hr : Real.sqrt n / 2 ≤ r) :
    ENNReal.ofReal (Real.pi / 4) ≤ volume {z : Tor | Real.sqrt n * torDist a z ≤ r} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hr0 : 0 ≤ r := by simpa using hr
    have huniv : {z : Tor | Real.sqrt ((0 : ℕ) : ℝ) * torDist a z ≤ r} = univ := by
      ext z
      simp [hr0]
    rw [huniv, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith [Real.pi_lt_four])
  · rw [← volume_torBall_half hn a]
    exact measure_mono fun z hz =>
      (show Real.sqrt n * torDist a z ≤ Real.sqrt n / 2 from hz).trans hr

/-- The probability that a uniform point of the torus lies within rescaled distance `s` of a given
point (the same for every point, `volume_torBall_eq_ballProb`). -/
def ballProb (n : ℕ) (s : ℝ) : ℝ := (volume {z : Tor | Real.sqrt n * torDist 0 z ≤ s}).toReal

/-- Rescaled torus balls around any point have the measure `ballProb n s`. -/
theorem volume_torBall_eq_ballProb (n : ℕ) (a : Tor) (s : ℝ) :
    volume {z : Tor | Real.sqrt n * torDist a z ≤ s} = ENNReal.ofReal (ballProb n s) := by
  unfold ballProb
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 := volume_torBall hn a s
    have h2 := volume_torBall hn 0 s
    rw [← h2] at h1
    exact (ENNReal.mul_right_inj (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)).mp h1

theorem ballProb_nonneg (n : ℕ) (s : ℝ) : 0 ≤ ballProb n s := ENNReal.toReal_nonneg

theorem ballProb_le_one (n : ℕ) (s : ℝ) : ballProb n s ≤ 1 := by
  unfold ballProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem monotone_ballProb (n : ℕ) : Monotone (ballProb n) := by
  intro s t hst
  unfold ballProb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun z hz => (show Real.sqrt n * torDist 0 z ≤ s from hz).trans hst

theorem measurable_ballProb (n : ℕ) : Measurable (ballProb n) := (monotone_ballProb n).measurable

/-- For a radius below `√n/2` the ball has probability `π s² / n`. -/
theorem ballProb_eq_of_lt {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < Real.sqrt n / 2) : ballProb n s = Real.pi * s ^ 2 / n := by
  have h := volume_torBall_of_lt hn 0 hs
  have hset : {q : Pt | euclidDist q (0, 0) ≤ s} = BHHBounds.disk (0, 0) s := by
    ext q
    exact BHHBounds.euclidDist_le_iff hs0
  rw [hset, BHHBounds.Geometry.volume_disk _ hs0] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at h'
  unfold ballProb
  field_simp
  linarith

/-- For a radius of at least `√n/2` the ball has probability at least `π/4`. -/
theorem pi_div_four_le_ballProb (n : ℕ) {s : ℝ} (hs : Real.sqrt n / 2 ≤ s) :
    Real.pi / 4 ≤ ballProb n s := by
  have h := ofReal_pi_div_four_le_volume_torBall n 0 hs
  unfold ballProb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h

/-- For a radius of at least `√(n/2)` the ball is the whole torus. -/
theorem ballProb_eq_one (n : ℕ) {s : ℝ} (hs : Real.sqrt (n / 2) ≤ s) : ballProb n s = 1 := by
  have huniv : {z : Tor | Real.sqrt n * torDist 0 z ≤ s} = univ := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have h1 := torDist_le_sqrt_half 0 z
    have h2 : Real.sqrt n * Real.sqrt (1 / 2) = Real.sqrt (n / 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      ring_nf
    calc Real.sqrt n * torDist 0 z ≤ Real.sqrt n * Real.sqrt (1 / 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (n / 2) := h2
      _ ≤ s := hs
  unfold ballProb
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- For a negative radius the ball is empty. -/
theorem ballProb_eq_zero (n : ℕ) {s : ℝ} (hs : s < 0) : ballProb n s = 0 := by
  have hempty : {z : Tor | Real.sqrt n * torDist 0 z ≤ s} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le (mul_nonneg (Real.sqrt_nonneg _) (torDist_nonneg _ _))
  unfold ballProb
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-! ### The binomial law of counts -/

/-- The binomial lower tail `P(Bin(m, p) ≤ 2)`, the left side of `binom_le_two_le`. -/
def binTail (m : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 3, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

theorem binTail_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binTail m p :=
  Finset.sum_nonneg fun j _ => by
    have : 0 ≤ 1 - p := by linarith
    positivity

theorem binTail_zero (m : ℕ) : binTail m 0 = 1 := by
  simp [binTail, Finset.sum_range_succ]

theorem binTail_one {m : ℕ} (hm : 3 ≤ m) : binTail m 1 = 0 := by
  unfold binTail
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj3 := Finset.mem_range.mp hj
  rw [sub_self, zero_pow (by omega), mul_zero]

theorem continuous_binTail (m : ℕ) : Continuous (binTail m) := by
  unfold binTail
  fun_prop

/-- `binom_le_two_le` for `binTail`. -/
theorem binTail_le (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binTail m p ≤ (1 + m * p + (m * p) ^ 2 / 2) * Real.exp (-(p * ((m : ℝ) - 2))) :=
  binom_le_two_le m hp0 hp1

/-- The binomial distribution function `P(Bin(m, p) ≤ K)`. -/
def binCdf (K m : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

theorem binTail_eq_binCdf (m : ℕ) (p : ℝ) : binTail m p = binCdf 2 m p := rfl

theorem continuous_binCdf (K m : ℕ) : Continuous (binCdf K m) := by
  unfold binCdf
  fun_prop

namespace WP_P6

/-- The cylinder set of the samples whose points in `A` are exactly those with index in `S`. -/
def exactSet {m : ℕ} (A : Set Tor) (S : Finset (Fin m)) : Set (Fin m → Tor) :=
  Set.univ.pi fun j => if j ∈ S then A else Aᶜ

theorem mem_exactSet {m : ℕ} {A : Set Tor} {S : Finset (Fin m)} {z : Fin m → Tor} :
    z ∈ exactSet A S ↔ ∀ j, (z j ∈ A ↔ j ∈ S) := by
  simp only [exactSet, mem_univ_pi]
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ S <;> simp [hj]

theorem measurableSet_exactSet {m : ℕ} {A : Set Tor} (hA : MeasurableSet A) (S : Finset (Fin m)) :
    MeasurableSet (exactSet A S) :=
  MeasurableSet.univ_pi fun j => by
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      exact hA
    · simp only [hj, ↓reduceIte]
      exact hA.compl

theorem torPi_exactSet (m : ℕ) {A : Set Tor} (hA : MeasurableSet A) (S : Finset (Fin m)) :
    torPi m (exactSet A S) = volume A ^ S.card * (1 - volume A) ^ (m - S.card) := by
  rw [torPi_eq, exactSet, Measure.pi_pi]
  have h : ∀ j : Fin m, (volume : Measure Tor) (if j ∈ S then A else Aᶜ) =
      if j ∈ S then volume A else 1 - volume A := by
    intro j
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, prob_compl_eq_one_sub hA]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1
    ext j
    simp
  · rw [show (Finset.univ.filter fun j : Fin m => j ∉ S) = Sᶜ by ext j; simp,
      Finset.card_compl, Fintype.card_fin]

/-- The samples with at most `K` points in `A` are the disjoint union of the cylinder sets of the
index sets with at most `K` elements. -/
theorem card_le_eq_biUnion {m : ℕ} (K : ℕ) (A : Set Tor) [DecidablePred (· ∈ A)] :
    {z : Fin m → Tor | (Finset.univ.filter fun j => z j ∈ A).card ≤ K} =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ K), exactSet A S := by
  ext z
  simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun j => z j ∈ A, h, ?_⟩
    rw [mem_exactSet]
    intro j
    simp
  · rintro ⟨S, hS, hz⟩
    rw [mem_exactSet] at hz
    have hSeq : (Finset.univ.filter fun j => z j ∈ A) = S := by
      ext j
      simp [hz j]
    rw [hSeq]
    exact hS

theorem pairwiseDisjoint_exactSet {m : ℕ} (A : Set Tor) (𝒮 : Finset (Finset (Fin m))) :
    (𝒮 : Set (Finset (Fin m))).PairwiseDisjoint (exactSet A) := by
  intro S _ S' _ hne
  refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
  rw [mem_exactSet] at hz hz'
  ext j
  rw [← hz j, hz' j]

end WP_P6

/-- **The binomial law of a count**: the probability that at most `K` of `m` uniform points of
the torus lie in a measurable set `A` is `∑_{j ≤ K} C(m, j) |A|^j (1 - |A|)^{m-j}`. -/
theorem torPi_card_le (K m : ℕ) {A : Set Tor} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) :
    torPi m {z | (Finset.univ.filter fun j => z j ∈ A).card ≤ K} =
      ∑ j ∈ Finset.range (K + 1),
        (m.choose j : ℝ≥0∞) * volume A ^ j * (1 - volume A) ^ (m - j) := by
  rw [WP_P6.card_le_eq_biUnion,
    measure_biUnion_finset (WP_P6.pairwiseDisjoint_exactSet A _)
      (fun S _ => WP_P6.measurableSet_exactSet hA S)]
  simp_rw [WP_P6.torPi_exactSet m hA]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (K + 1))
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib : ((Finset.univ.filter fun S : Finset (Fin m) => S.card ≤ K).filter
      fun S => S.card = j) = Finset.univ.powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard_univ]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hjK, h⟩
  rw [hfib, Finset.sum_congr rfl fun S hS => by
    rw [(Finset.mem_powersetCard_univ.mp hS)], Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The binomial law of a count, as `binCdf`. -/
theorem torPi_card_le_eq_binCdf (K m : ℕ) {A : Set Tor} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) :
    torPi m {z | (Finset.univ.filter fun j => z j ∈ A).card ≤ K} =
      ENNReal.ofReal (binCdf K m (volume A).toReal) := by
  have hp0 : 0 ≤ (volume A).toReal := ENNReal.toReal_nonneg
  have hp1 : (volume A).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  rw [torPi_card_le K m hA, binCdf, ENNReal.ofReal_sum_of_nonneg fun j _ => by
    have : 0 ≤ 1 - (volume A).toReal := by linarith
    positivity]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 0 ≤ 1 - (volume A).toReal := by linarith
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow h1,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **The binomial law of a count** for at most two points. -/
theorem torPi_card_le_two (m : ℕ) {A : Set Tor} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    torPi m {z | (Finset.univ.filter fun j => z j ∈ A).card ≤ 2} =
      ∑ j ∈ Finset.range 3, (m.choose j : ℝ≥0∞) * volume A ^ j * (1 - volume A) ^ (m - j) :=
  torPi_card_le 2 m hA

/-- The binomial law of a count, as `binTail`. -/
theorem torPi_card_le_two_eq_binTail (m : ℕ) {A : Set Tor} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) :
    torPi m {z | (Finset.univ.filter fun j => z j ∈ A).card ≤ 2} =
      ENNReal.ofReal (binTail m (volume A).toReal) :=
  torPi_card_le_eq_binCdf 2 m hA

/-! ### The dominating function -/

/-- **The dominating function of the tails of `d₃`**: a Gaussian in `max s 0`. It bounds the
probability that the third nearest distance of a point of a marked sample exceeds `s`, uniformly
in the sample size (`binTail_ballProb_le_tailG`, `torPi_third_gt_le_tailG`). -/
def tailG (s : ℝ) : ℝ := 16 * Real.exp (-(Real.pi * max s 0 ^ 2 / 16))

theorem tailG_pos (s : ℝ) : 0 < tailG s := by
  unfold tailG
  positivity

theorem tailG_le (s : ℝ) : tailG s ≤ 16 := by
  unfold tailG
  have : Real.exp (-(Real.pi * max s 0 ^ 2 / 16)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * max s 0 ^ 2 / 16 := by positivity
    linarith
  linarith

theorem continuous_tailG : Continuous tailG := by
  unfold tailG
  fun_prop

theorem measurable_tailG : Measurable tailG := continuous_tailG.measurable

namespace WP_P6

/-- `binTail m p ≤ 16 e^{-mp/4}` for `m ≥ 4`. -/
theorem binTail_le_exp {m : ℕ} (hm : 4 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binTail m p ≤ 16 * Real.exp (-(m * p / 4)) := by
  set y := (m : ℝ) * p with hy
  have hy0 : 0 ≤ y := by positivity
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := binTail_le m hp0 hp1
  have h2 : Real.exp (-(p * ((m : ℝ) - 2))) ≤ Real.exp (-(y / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : 1 + y + y ^ 2 / 2 ≤ 16 * Real.exp (y / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 4 by positivity)
    nlinarith
  have h4 : 0 ≤ 1 + y + y ^ 2 / 2 := by positivity
  calc binTail m p ≤ (1 + y + y ^ 2 / 2) * Real.exp (-(p * ((m : ℝ) - 2))) := h1
    _ ≤ (1 + y + y ^ 2 / 2) * Real.exp (-(y / 2)) := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 16 * Real.exp (y / 4) * Real.exp (-(y / 2)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 16 * Real.exp (-(y / 4)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

end WP_P6

/-- **Uniform bound of the binomial tail of a torus ball**: for `m ≥ 4` points and the scale
`n ≤ 2m`, the probability `P(Bin(m, ballProb n s) ≤ 2)` is at most `tailG s` for every `s`. The
three cases of `verify_math.md` Section 4: below `√n/2` the ball has probability `π s²/n`; from
`√n/2` to `√(n/2)` at least `π/4` (`pi_div_four_le_ballProb`), where `binom_le_two_le` replaces the
factor `(1 - π/4)^(n-4)` of BLUEPRINT.md Section 1.2, item 7; from `√(n/2)` on the ball is the
whole torus. -/
theorem binTail_ballProb_le_tailG {n m : ℕ} (hm : 4 ≤ m) (hnm : n ≤ 2 * m) (s : ℝ) :
    binTail m (ballProb n s) ≤ tailG s := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [ballProb_eq_zero n hs0, binTail_zero]
    unfold tailG
    rw [max_eq_right hs0.le]
    simp
  rcases le_or_gt (Real.sqrt (n / 2)) s with hs2 | hs2
  · rw [ballProb_eq_one n hs2, binTail_one (by omega)]
    exact (tailG_pos s).le
  have hp0 := ballProb_nonneg n s
  have hp1 := ballProb_le_one n s
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hnm' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hnm
  have hy : Real.pi * s ^ 2 / 4 ≤ m * ballProb n s := by
    rcases lt_or_ge s (Real.sqrt n / 2) with hs1 | hs1
    · have hn : n ≠ 0 := by
        rintro rfl
        simp only [Nat.cast_zero, Real.sqrt_zero, zero_div] at hs1
        linarith
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [ballProb_eq_of_lt hn hs0 hs1, mul_div_assoc', le_div_iff₀ hn']
      have : 0 ≤ Real.pi * s ^ 2 := by positivity
      nlinarith
    · have hp := pi_div_four_le_ballProb n hs1
      have hs2' : s ^ 2 < n / 2 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ n / 2 by positivity)
        nlinarith [Real.sqrt_nonneg ((n : ℝ) / 2)]
      have : Real.pi * s ^ 2 / 4 ≤ m * (Real.pi / 4) := by
        have := Real.pi_pos
        nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  calc binTail m (ballProb n s) ≤ 16 * Real.exp (-(m * ballProb n s / 4)) :=
        WP_P6.binTail_le_exp hm hp0 hp1
    _ ≤ 16 * Real.exp (-(Real.pi * max s 0 ^ 2 / 16)) := by
        rw [max_eq_left hs0]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = tailG s := rfl

/-! ### The third nearest distance in a marked sample -/

namespace WP_P6

/-- If `s < d₃` at the point `i₀`, at most two of the indices `j` with `P j` exist, when `P j`
implies that `x (f j)` lies within distance `s` of `x i₀`. -/
theorem card_le_two_of_lt_third {N m : ℕ} (hN : 4 ≤ N) (x : Fin N → Tor) (i₀ : Fin N)
    (f : Fin m → Fin N) (hf : Function.Injective f) (hfi : ∀ j, f j ≠ i₀) {s : ℝ}
    (h : s < third (Dn x) i₀) (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ j, P j → Dn x i₀ (f j) ≤ s) :
    (Finset.univ.filter P).card ≤ 2 := by
  have h3 : ¬ third (Dn x) i₀ ≤ s := not_le.mpr h
  rw [third_le_iff hN] at h3
  have hle : (Finset.univ.filter P).card ≤
      ((Finset.univ.erase i₀).filter fun p => Dn x i₀ p ≤ s).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_erase.mpr ⟨hfi j, Finset.mem_univ _⟩, hP j hj.2⟩
    · exact hf.injOn
  omega

/-- Conversely, if every other point is some `x (f j)`, and at most two indices `j` with `P j`
exist, where `P j` holds when `x (f j)` lies within distance `s` of `x i₀`, then `s < d₃` at
`i₀`. -/
theorem lt_third_of_card_le_two {N m : ℕ} (hN : 4 ≤ N) (x : Fin N → Tor) (i₀ : Fin N)
    (f : Fin m → Fin N) (hsurj : ∀ p, p ≠ i₀ → ∃ j, f j = p) {s : ℝ} (P : Fin m → Prop)
    [DecidablePred P] (hP : ∀ j, Dn x i₀ (f j) ≤ s → P j)
    (h : (Finset.univ.filter P).card ≤ 2) :
    s < third (Dn x) i₀ := by
  by_contra hc
  rw [not_lt, third_le_iff hN] at hc
  have hsub : ((Finset.univ.erase i₀).filter fun p => Dn x i₀ p ≤ s) ⊆
      (Finset.univ.filter P).image f := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_erase] at hp
    obtain ⟨j, rfl⟩ := hsurj p hp.1.1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP j hp.2⟩, rfl⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- The general form of the tail bound: the point `i₀` is fixed at `a`, and the points `f j` are
the free points. -/
theorem torPi_third_gt_le_of {N m : ℕ} (hN : 4 ≤ N) (x : (Fin m → Tor) → Fin N → Tor)
    (i₀ : Fin N) (f : Fin m → Fin N) (hf : Function.Injective f) (hfi : ∀ j, f j ≠ i₀)
    (a : Tor) (ha : ∀ z, x z i₀ = a) (hfree : ∀ z j, x z (f j) = z j) (s : ℝ) :
    torPi m {z | s < third (Dn (x z)) i₀} ≤ ENNReal.ofReal (binTail m (ballProb N s)) := by
  have hA : MeasurableSet {w : Tor | Real.sqrt N * torDist a w ≤ s} :=
    measurableSet_le ((measurable_torDist_left a).const_mul _) measurable_const
  have hsub : {z | s < third (Dn (x z)) i₀} ⊆ {z : Fin m → Tor | (Finset.univ.filter fun j =>
      z j ∈ {w : Tor | Real.sqrt N * torDist a w ≤ s}).card ≤ 2} := by
    intro z hz
    refine card_le_two_of_lt_third hN (x z) i₀ f hf hfi hz _ fun j hj => ?_
    have hj' : Real.sqrt N * torDist a (z j) ≤ s := hj
    simpa only [Dn, ha z, hfree z j] using hj'
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [torPi_card_le_two_eq_binTail m hA, volume_torBall_eq_ballProb,
    ENNReal.toReal_ofReal (ballProb_nonneg _ _)]

/-- The general form of the law: as `torPi_third_gt_le_of`, when the points `f j` are all the
other points. -/
theorem torPi_third_gt_eq_of {N m : ℕ} (hN : 4 ≤ N) (x : (Fin m → Tor) → Fin N → Tor)
    (i₀ : Fin N) (f : Fin m → Fin N) (hf : Function.Injective f) (hfi : ∀ j, f j ≠ i₀)
    (hsurj : ∀ p, p ≠ i₀ → ∃ j, f j = p)
    (a : Tor) (ha : ∀ z, x z i₀ = a) (hfree : ∀ z j, x z (f j) = z j) (s : ℝ) :
    torPi m {z | s < third (Dn (x z)) i₀} = ENNReal.ofReal (binTail m (ballProb N s)) := by
  have hA : MeasurableSet {w : Tor | Real.sqrt N * torDist a w ≤ s} :=
    measurableSet_le ((measurable_torDist_left a).const_mul _) measurable_const
  have hset : {z | s < third (Dn (x z)) i₀} = {z : Fin m → Tor | (Finset.univ.filter fun j =>
      z j ∈ {w : Tor | Real.sqrt N * torDist a w ≤ s}).card ≤ 2} := by
    ext z
    constructor
    · intro hz
      refine card_le_two_of_lt_third hN (x z) i₀ f hf hfi hz _ fun j hj => ?_
      have hj' : Real.sqrt N * torDist a (z j) ≤ s := hj
      simpa only [Dn, ha z, hfree z j] using hj'
    · intro hz
      refine lt_third_of_card_le_two hN (x z) i₀ f hsurj _ (fun j hj => ?_) hz
      change Real.sqrt N * torDist a (z j) ≤ s
      simpa only [Dn, ha z, hfree z j] using hj
  rw [hset, torPi_card_le_two_eq_binTail m hA, volume_torBall_eq_ballProb,
    ENNReal.toReal_ofReal (ballProb_nonneg _ _)]

/-- The index of the free point `j` in a marked sample. -/
def freeIdx (k m : ℕ) (j : Fin m) : Fin (k + m + 1) := (Fin.natAdd k j).succ

theorem freeIdx_injective (k m : ℕ) : Function.Injective (freeIdx k m) := by
  intro j j' h
  have := congrArg Fin.val h
  simp only [freeIdx, Fin.val_succ, Fin.val_natAdd] at this
  exact Fin.ext (by omega)

theorem freeIdx_ne_stdTuple (k m : ℕ) (j : Fin m) (i : Fin (k + 1)) :
    freeIdx k m j ≠ stdTuple k m i := by
  intro h
  have := congrArg Fin.val h
  simp only [freeIdx, Fin.val_succ, Fin.val_natAdd, stdTuple, Function.Embedding.coeFn_mk,
    Fin.val_castLE] at this
  have := i.isLt
  omega

/-- The free points of a marked sample. -/
theorem marked_freeIdx {k m : ℕ} (n : ℕ) (v : Fin k → Pt) (z : Fin m → Tor) (j : Fin m) :
    marked n v z (WP_P6.freeIdx k m j) = z j := by
  simp [marked, WP_P6.freeIdx, Fin.cons_succ, Fin.append_right]

/-- The marked points of a marked sample: the origin and the points `iota n (v l)`. -/
theorem marked_stdTuple {k m : ℕ} (n : ℕ) (v : Fin k → Pt) (z : Fin m → Tor) (i : Fin (k + 1)) :
    marked n v z (stdTuple k m i) =
      (Fin.cons (0 : Tor) (fun l => iota n (v l)) : Fin (k + 1) → Tor) i := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [marked, stdTuple]
  · have h : stdTuple k m l.succ = (Fin.castAdd m l).succ := by
      ext
      simp [stdTuple]
    rw [h]
    simp [marked, Fin.cons_succ, Fin.append_left]

/-- A marked sample is a measurable function of its free points. -/
theorem measurable_marked {k m : ℕ} (n : ℕ) (v : Fin k → Pt) :
    Measurable fun z : Fin m → Tor => marked n v z := by
  refine Measurable.of_eval fun p => ?_
  refine Fin.cases ?_ (fun q => ?_) p
  · simp only [marked, Fin.cons_zero]
    exact measurable_const
  · simp only [marked, Fin.cons_succ]
    refine Fin.addCases (fun l => ?_) (fun j => ?_) q
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact measurable_pi_apply j

/-- `d₃` of a point is a measurable function of the sample. Deprecated (review of WP-P6,
finding 3): WP-P2a's `TSPConstant.measurable_third_Dn` (`Prob/Sample.lean`) holds for every sample
size, without `4 ≤ N`, and outside this namespace the short name means that lemma. The name is
kept because the review's scratch files use it. -/
@[deprecated TSPConstant.measurable_third_Dn +typeChanged (since := "2026-11-29")]
theorem measurable_third_Dn {N : ℕ} (_hN : 4 ≤ N) (i : Fin N) :
    Measurable fun x : Fin N → Tor => third (Dn x) i :=
  TSPConstant.measurable_third_Dn i

end WP_P6

/-- **Tail of `d₃` at a marked point**: whatever the marked positions, the probability that the
third nearest distance of the origin or of a marked point exceeds `s` is at most the binomial tail
of the `m` free points in the rescaled ball of radius `s`. This is the finite-n form of the bound
`P(V > s) ≤ P(Poi(πs²) ≤ 2)` of Lemma 5.2 (paper:656) and Proposition 8.24 (paper:2105). -/
theorem torPi_third_gt_le_binTail (k m : ℕ) (hkm : 3 ≤ k + m) (v : Fin k → Pt)
    (i : Fin (k + 1)) (s : ℝ) :
    torPi m {z | s < third (Dn (marked (k + m + 1) v z)) (stdTuple k m i)} ≤
      ENNReal.ofReal (binTail m (ballProb (k + m + 1) s)) :=
  WP_P6.torPi_third_gt_le_of (by omega) (marked (k + m + 1) v) (stdTuple k m i)
    (WP_P6.freeIdx k m) (WP_P6.freeIdx_injective k m) (fun j => WP_P6.freeIdx_ne_stdTuple k m j i)
    _ (fun z => WP_P6.marked_stdTuple (k + m + 1) v z i)
    (fun z j => WP_P6.marked_freeIdx (k + m + 1) v z j) s

/-- **Uniform tail bound of `d₃` in a marked sample** (`arch_probability.md` Sections 4.3 and 5.3,
`verify_math.md` Section 4): for `m ≥ 4` free points and `k + 1 ≤ m`, the probability that `d₃`
of the origin or of a marked point exceeds `s` is at most `tailG s`, whatever the marked positions
and the sample size. With `binom_le_two_le` this is the finite-n form of the bound
`P(V > s) ≤ P(Poi(πs²) ≤ 2)` of Lemma 5.2 (paper:656) and Proposition 8.24 (paper:2105), made
uniform in `m`. -/
theorem torPi_third_gt_le_tailG {k m : ℕ} (hm : 4 ≤ m) (hkm : k + 1 ≤ m) (v : Fin k → Pt)
    (i : Fin (k + 1)) (s : ℝ) :
    torPi m {z | s < third (Dn (marked (k + m + 1) v z)) (stdTuple k m i)} ≤
      ENNReal.ofReal (tailG s) :=
  (torPi_third_gt_le_binTail k m (by omega) v i s).trans
    (ENNReal.ofReal_le_ofReal (binTail_ballProb_le_tailG hm (by omega) s))

/-- **Law of `d₃` of the first point** (the first term, `arch_probability.md` Section 5.1): with
the first point at `a` and `m` uniform points, `P(d₃ > s)` is the binomial tail of the ball of
radius `s`. This is the finite-n form of the law `P^o(d₃(o) > s) = e^{-πs²}(1 + πs² + π²s⁴/2)` of
Theorem 4.1, Step 2 (paper:537-538). Its ball has radius `ballProb (m + 1) s`, whereas
`tendsto_binTail_ballProb 0` has `ballProb (0 + m + 1) s`; a `zero_add` rewrite joins them. -/
theorem torPi_third_cons_gt (m : ℕ) (hm : 3 ≤ m) (a : Tor) (s : ℝ) :
    torPi m {z | s < third (Dn (Fin.cons a z : Fin (m + 1) → Tor)) 0} =
      ENNReal.ofReal (binTail m (ballProb (m + 1) s)) :=
  WP_P6.torPi_third_gt_eq_of (by omega) (fun z => (Fin.cons a z : Fin (m + 1) → Tor)) 0
    Fin.succ (Fin.succ_injective _) (fun j => Fin.succ_ne_zero j)
    (fun p hp => Fin.exists_succ_eq.mpr hp) a (fun _ => Fin.cons_zero _ _)
    (fun _ _ => Fin.cons_succ _ _ _) s

/-- **Law of `d₃` of the origin in a sample without marked points**: the form of
`torPi_third_cons_gt` for `marked` with `k = 0`, the finite-n form of the law of Theorem 4.1,
Step 2 (paper:537-538), in the indexing of `le_liminf_tuples` and `tendsto_binTail_ballProb 0`. -/
theorem torPi_third_marked_zero_gt (m : ℕ) (hm : 3 ≤ m) (v : Fin 0 → Pt) (s : ℝ) :
    torPi m {z | s < third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)} =
      ENNReal.ofReal (binTail m (ballProb (0 + m + 1) s)) := by
  have hsurj : ∀ p : Fin (0 + m + 1), p ≠ stdTuple 0 m 0 → ∃ j, WP_P6.freeIdx 0 m j = p := by
    intro p hp
    have hp0 : p ≠ 0 := by
      intro h
      apply hp
      rw [h]
      ext
      simp [stdTuple]
    obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp0
    refine ⟨⟨q.val, by have := q.isLt; omega⟩, ?_⟩
    ext
    simp [WP_P6.freeIdx]
  exact WP_P6.torPi_third_gt_eq_of (by omega) (marked (0 + m + 1) v) (stdTuple 0 m 0)
    (WP_P6.freeIdx 0 m) (WP_P6.freeIdx_injective 0 m) (fun j => WP_P6.freeIdx_ne_stdTuple 0 m j 0)
    hsurj 0 (fun z => by rw [WP_P6.marked_stdTuple]; rfl)
    (fun z j => WP_P6.marked_freeIdx (0 + m + 1) v z j) s

/-- **Poisson limit of the binomial distribution function of a ball**: for a fixed radius
`s ≥ 0`, `P(Bin(m, ballProb (k + m + 1) s) ≤ K)` tends to `P(Poi(π s²) ≤ K)`. -/
theorem tendsto_binCdf_ballProb (K k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ => binCdf K m (ballProb (k + m + 1) s)) atTop
      (𝓝 (∑ j ∈ Finset.range (K + 1),
        Real.exp (-(Real.pi * s ^ 2)) * (Real.pi * s ^ 2) ^ j / (j.factorial : ℝ))) := by
  set p : ℕ → ℝ := fun m => Real.pi * s ^ 2 / ((k + m + 1 : ℕ) : ℝ) with hp
  have hev : ∀ᶠ m : ℕ in atTop, binCdf K m (p m) = binCdf K m (ballProb (k + m + 1) s) := by
    have h1 : Tendsto (fun m : ℕ => ((k + m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun m => by simp only [id_eq]; omega) tendsto_id)
    have hlim : Tendsto (fun m : ℕ => Real.sqrt ((k + m + 1 : ℕ) : ℝ) / 2) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp h1).atTop_div_const two_pos
    filter_upwards [hlim.eventually_gt_atTop s] with m hm
    rw [ballProb_eq_of_lt (by omega) hs hm]
  have hr : Tendsto (fun m : ℕ => (m : ℝ) * p m) atTop (𝓝 (Real.pi * s ^ 2)) := by
    have h := (tendsto_natCast_div_add_atTop ((k : ℝ) + 1)).const_mul (Real.pi * s ^ 2)
    rw [mul_one] at h
    refine h.congr fun m => ?_
    simp only [hp]
    push_cast
    ring
  exact (tendsto_finsetSum (Finset.range (K + 1)) fun j _ =>
    ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j hr).congr' hev

/-- `P(Poi(π s²) ≤ 1) = e^{-π s²}(1 + π s²)`, the integrand of `Theta`, as the limit of the
binomial distribution function of a ball. -/
theorem tendsto_binCdf_one_ballProb (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ => binCdf 1 m (ballProb (k + m + 1) s)) atTop
      (𝓝 (Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2))) := by
  have h := tendsto_binCdf_ballProb 1 k hs
  have hval : ∑ j ∈ Finset.range (1 + 1), Real.exp (-(Real.pi * s ^ 2)) * (Real.pi * s ^ 2) ^ j /
      (j.factorial : ℝ) = Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rwa [hval] at h

/-- **Poisson limit of the binomial tail** (`arch_probability.md` Sections 5.1, 5.3 and 5.7): for
a fixed radius `s ≥ 0`, `P(Bin(m, ballProb (k + m + 1) s) ≤ 2)` tends to
`P(Poi(π s²) ≤ 2) = e^{-π s²}(1 + π s² + π² s⁴/2)`, the integrand of `Ew_le_tail`. The limit is
the law `P^o(d₃(o) > s)` of Theorem 4.1, Step 2 (paper:537-538). -/
theorem tendsto_binTail_ballProb (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ => binTail m (ballProb (k + m + 1) s)) atTop
      (𝓝 (Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2 + Real.pi ^ 2 * s ^ 4 / 2))) := by
  have h := tendsto_binCdf_ballProb 2 k hs
  have hval : ∑ j ∈ Finset.range (2 + 1), Real.exp (-(Real.pi * s ^ 2)) * (Real.pi * s ^ 2) ^ j /
      (j.factorial : ℝ) =
      Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2 + Real.pi ^ 2 * s ^ 4 / 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [hval] at h
  exact h

/-- The binomial tail of a ball is measurable in the radius (for the majorants `B m` of
`limsup_tuples_le_of_dominated`). -/
theorem measurable_binTail_ballProb (m n : ℕ) : Measurable fun s => binTail m (ballProb n s) :=
  (continuous_binTail m).measurable.comp (measurable_ballProb n)

/-! ### The pair term and the gap tail: dominating functions -/

namespace WP_P6

/-- `tailG (x + y) ≤ 16 e^{π y²/16} e^{-π x²/32}` for `x ≥ 0`: a centred Gaussian bound. -/
theorem tailG_add_le {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    tailG (x + y) ≤ 16 * Real.exp (Real.pi * y ^ 2 / 16) * Real.exp (-(Real.pi * x ^ 2 / 32)) := by
  unfold tailG
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hpi := Real.pi_pos
  have key : x ^ 2 / 2 - y ^ 2 ≤ max (x + y) 0 ^ 2 := by
    rcases le_or_gt 0 (x + y) with h | h
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (x + 2 * y)]
    · rw [max_eq_right h.le]
      nlinarith
  nlinarith

/-- `tailG (b + t) ≤ 16 e^{-π b²/16} e^{-π t²/16}` for `b, t ≥ 0`. -/
theorem tailG_add_le_mul {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    tailG (b + t) ≤ 16 * Real.exp (-(Real.pi * b ^ 2 / 16)) *
      Real.exp (-(Real.pi / 16) * t ^ 2) := by
  unfold tailG
  rw [max_eq_left (by linarith), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hpi := Real.pi_pos
  have : b ^ 2 + t ^ 2 ≤ (b + t) ^ 2 := by nlinarith [mul_nonneg hb ht]
  nlinarith

/-- `∫_0^∞ e^{-π t²/16} dt = 2`, as a lower integral. -/
theorem lintegral_gauss_Ioi :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(Real.pi / 16) * t ^ 2)) =
      ENNReal.ofReal 2 := by
  have hb : 0 < Real.pi / 16 := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb).integrableOn
    (ae_of_all _ fun t => (Real.exp_pos _).le), integral_gaussian_Ioi]
  congr 1
  rw [show Real.pi / (Real.pi / 16) = 4 ^ 2 by field_simp; norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end WP_P6

/-- **Mean excess over a level** (layer cake, `arch_probability.md` Section 5.3): if `P(V > s)` is
at most `tailG s` for every `s ≥ 0`, then `E[(V - b)₊] ≤ 32 e^{-π b²/16}` for every `b ≥ 0`. -/
theorem lintegral_posPart_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {V : α → ℝ}
    (hV : Measurable V) {b : ℝ} (hb : 0 ≤ b)
    (htail : ∀ s, 0 ≤ s → μ {z | s < V z} ≤ ENNReal.ofReal (tailG s)) :
    ∫⁻ z, ENNReal.ofReal (max (V z - b) 0) ∂μ ≤
      ENNReal.ofReal (32 * Real.exp (-(Real.pi * b ^ 2 / 16))) := by
  have hf : Measurable fun z => max (V z - b) 0 := (hV.sub_const b).max measurable_const
  rw [lintegral_eq_lintegral_meas_lt μ (f := fun z => max (V z - b) 0)
    (ae_of_all _ fun z => le_max_right _ _) hf.aemeasurable]
  calc ∫⁻ t in Ioi 0, μ {z | t < max (V z - b) 0}
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (16 * Real.exp (-(Real.pi * b ^ 2 / 16))) *
          ENNReal.ofReal (Real.exp (-(Real.pi / 16) * t ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        have hset : {z | t < max (V z - b) 0} = {z | b + t < V z} := by
          ext z
          simp only [mem_ofPred_eq, lt_max_iff, ht0.not_gt, or_false]
          constructor <;> intro h <;> linarith
        rw [hset, ← ENNReal.ofReal_mul (by positivity)]
        exact (htail (b + t) (by linarith)).trans
          (ENNReal.ofReal_le_ofReal (WP_P6.tailG_add_le_mul hb ht0.le))
    _ = ENNReal.ofReal (16 * Real.exp (-(Real.pi * b ^ 2 / 16))) * ENNReal.ofReal 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, WP_P6.lintegral_gauss_Ioi]
    _ = ENNReal.ofReal (32 * Real.exp (-(Real.pi * b ^ 2 / 16))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf

namespace WP_P6

/-- **Pathwise bound of the excess of a pair** (Lemma 5.2, `lem:tail`, paper:654-656): with
`b = (d(u, w) - c)/(2κ)`, `w(u, w) ≤ κ (d₃(u) - b)₊ + κ (d₃(w) - b)₊`. -/
theorem wPair_le {κ c : ℝ} (hκ : 0 < κ) {n : ℕ} (d : Fin n → Fin n → ℝ) (u w : Fin n) :
    wPair κ c d u w ≤ κ * max (third d u - (d u w - c) / (2 * κ)) 0 +
      κ * max (third d w - (d u w - c) / (2 * κ)) 0 := by
  unfold wPair excess pot
  have h1 := le_max_left (third d u - (d u w - c) / (2 * κ)) 0
  have h2 := le_max_left (third d w - (d u w - c) / (2 * κ)) 0
  have h3 := le_max_right (third d u - (d u w - c) / (2 * κ)) 0
  have h4 := le_max_right (third d w - (d u w - c) / (2 * κ)) 0
  refine max_le ?_ (add_nonneg (mul_nonneg hκ.le h3) (mul_nonneg hκ.le h4))
  have he : κ * third d u + c / 2 + (κ * third d w + c / 2) - d u w =
      κ * (third d u - (d u w - c) / (2 * κ)) + κ * (third d w - (d u w - c) / (2 * κ)) := by
    field_simp
    ring
  rw [he]
  have := mul_le_mul_of_nonneg_left h1 hκ.le
  have := mul_le_mul_of_nonneg_left h2 hκ.le
  linarith

/-- In a sample with one marked point `v 0` in `cubeQ n`, the rescaled distance between the origin
and the marked point is the plane norm of `v 0`. -/
theorem Dn_marked_zero_one {m : ℕ} (v : Fin 1 → Pt) (hv : v 0 ∈ cubeQ (1 + m + 1))
    (z : Fin m → Tor) :
    Dn (marked (1 + m + 1) v z) (stdTuple 1 m 0) (stdTuple 1 m 1) = euclidNorm (v 0) := by
  have hn : 1 + m + 1 ≠ 0 := by omega
  simp only [Dn, WP_P6.marked_stdTuple]
  have h0 : (Fin.cons (0 : Tor) (fun l => iota (1 + m + 1) (v l)) : Fin (1 + 1) → Tor) 0 = 0 :=
    rfl
  have h1 : (Fin.cons (0 : Tor) (fun l => iota (1 + m + 1) (v l)) : Fin (1 + 1) → Tor) 1 =
      iota (1 + m + 1) (v 0) := rfl
  rw [h0, h1, sqrt_mul_torDist_zero hn, torLift_iota hn hv]
  unfold BHHBounds.euclidDist BHHBounds.sqDist euclidNorm
  simp

/-- Counting the other points within distance `s` of `x i₀`: the fixed indices `M` and the free
indices `f j`. -/
theorem card_filter_erase_eq {N m : ℕ} (x : Fin N → Tor) (i₀ : Fin N) (f : Fin m → Fin N)
    (hf : Function.Injective f) (hfi : ∀ j, f j ≠ i₀) (M : Finset (Fin N))
    (hM : ∀ p, p ∈ M ↔ p ≠ i₀ ∧ ∀ j, f j ≠ p) (s : ℝ) :
    ((Finset.univ.erase i₀).filter fun p => Dn x i₀ p ≤ s).card =
      (M.filter fun p => Dn x i₀ p ≤ s).card +
        (Finset.univ.filter fun j => Dn x i₀ (f j) ≤ s).card := by
  have hunion : (Finset.univ.erase i₀).filter (fun p => Dn x i₀ p ≤ s) =
      M.filter (fun p => Dn x i₀ p ≤ s) ∪
        (Finset.univ.filter fun j => Dn x i₀ (f j) ≤ s).map ⟨f, hf⟩ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_map, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨hp, hd⟩
      by_cases hpf : ∃ j, f j = p
      · obtain ⟨j, rfl⟩ := hpf
        exact Or.inr ⟨j, hd, rfl⟩
      · exact Or.inl ⟨(hM p).mpr ⟨hp, fun j hj => hpf ⟨j, hj⟩⟩, hd⟩
    · rintro (⟨hpM, hd⟩ | ⟨j, hd, rfl⟩)
      · exact ⟨((hM p).mp hpM).1, hd⟩
      · exact ⟨hfi j, hd⟩
  have hdisj : Disjoint (M.filter fun p => Dn x i₀ p ≤ s)
      ((Finset.univ.filter fun j => Dn x i₀ (f j) ≤ s).map ⟨f, hf⟩) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_map] at hp'
    obtain ⟨j, _, rfl⟩ := hp'
    exact ((hM _).mp hp.1).2 j rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]

/-- The general form of the law of `d₃` at a fixed point `i₀` when `r ≤ 2` of the other fixed
points lie within distance `s` of it: `P(d₃ > s) = P(Bin(m, ballProb N s) ≤ 2 - r)`. -/
theorem torPi_third_gt_eq_of_fixed {N m : ℕ} (hN : 4 ≤ N) (x : (Fin m → Tor) → Fin N → Tor)
    (i₀ : Fin N) (f : Fin m → Fin N) (hf : Function.Injective f) (hfi : ∀ j, f j ≠ i₀)
    (M : Finset (Fin N)) (hM : ∀ p, p ∈ M ↔ p ≠ i₀ ∧ ∀ j, f j ≠ p)
    (a : Tor) (ha : ∀ z, x z i₀ = a) (hfree : ∀ z j, x z (f j) = z j) (s : ℝ) (r : ℕ)
    (hr2 : r ≤ 2) (hr : ∀ z, (M.filter fun p => Dn (x z) i₀ p ≤ s).card = r) :
    torPi m {z | s < third (Dn (x z)) i₀} = ENNReal.ofReal (binCdf (2 - r) m (ballProb N s)) := by
  have hA : MeasurableSet {w : Tor | Real.sqrt N * torDist a w ≤ s} :=
    measurableSet_le ((measurable_torDist_left a).const_mul _) measurable_const
  have hset : {z | s < third (Dn (x z)) i₀} = {z : Fin m → Tor | (Finset.univ.filter fun j =>
      z j ∈ {w : Tor | Real.sqrt N * torDist a w ≤ s}).card ≤ 2 - r} := by
    ext z
    have hcard : (Finset.univ.filter fun j => Dn (x z) i₀ (f j) ≤ s) =
        Finset.univ.filter fun j => z j ∈ {w : Tor | Real.sqrt N * torDist a w ≤ s} := by
      refine Finset.filter_congr fun j _ => ?_
      simp only [Dn, ha z, hfree z j, mem_ofPred_eq]
    change s < third (Dn (x z)) i₀ ↔ (Finset.univ.filter fun j =>
      z j ∈ {w : Tor | Real.sqrt N * torDist a w ≤ s}).card ≤ 2 - r
    rw [← not_le, third_le_iff hN, card_filter_erase_eq (x z) i₀ f hf hfi M hM s, hr z, hcard]
    omega
  rw [hset, torPi_card_le_eq_binCdf (2 - r) m hA, volume_torBall_eq_ballProb,
    ENNReal.toReal_ofReal (ballProb_nonneg _ _)]

/-- The indices of a sample with one marked point: `0`, `1` and the free indices. -/
theorem mem_singleton_iff_marked_one {m : ℕ} (i o : Fin (1 + 1)) (hio : i ≠ o)
    (p : Fin (1 + m + 1)) :
    p ∈ ({stdTuple 1 m o} : Finset (Fin (1 + m + 1))) ↔
      p ≠ stdTuple 1 m i ∧ ∀ j, freeIdx 1 m j ≠ p := by
  have hio' : i.val ≠ o.val := fun h => hio (Fin.ext h)
  have hi := i.isLt
  have ho := o.isLt
  simp only [Finset.mem_singleton, ne_eq, Fin.ext_iff, stdTuple, Function.Embedding.coeFn_mk,
    Fin.val_castLE, freeIdx, Fin.val_succ, Fin.val_natAdd]
  constructor
  · intro h
    refine ⟨by omega, fun j => by omega⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    have hp2 : 2 ≤ p.val := by omega
    exact h2 ⟨p.val - 2, by have := p.isLt; omega⟩ (by simp only; omega)

end WP_P6

/-- **Law of `d₃` at the origin and at the marked point of a sample with one marked point**
(the terms `Θ(a)` of (5.3); Proposition 5.1, paper:621-627 and :635): with the marked point
`v 0` in `cubeQ (m + 2)` at plane distance `|v 0|` from the origin, `P(d₃ > s)` is
`P(Bin(m, ballProb (m + 2) s) ≤ 1)` when `|v 0| ≤ s`, and `P(Bin(m, ballProb (m + 2) s) ≤ 2)`
otherwise. -/
theorem torPi_third_marked_one_gt {m : ℕ} (hm : 2 ≤ m) (v : Fin 1 → Pt)
    (hv : v 0 ∈ cubeQ (1 + m + 1)) (i : Fin (1 + 1)) (s : ℝ) :
    torPi m {z | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i)} =
      ENNReal.ofReal (binCdf (if euclidNorm (v 0) ≤ s then 1 else 2) m
        (ballProb (1 + m + 1) s)) := by
  have key : ∀ o : Fin (1 + 1), i ≠ o → (∀ z : Fin m → Tor,
      Dn (marked (1 + m + 1) v z) (stdTuple 1 m i) (stdTuple 1 m o) = euclidNorm (v 0)) →
      torPi m {z | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i)} =
        ENNReal.ofReal (binCdf (if euclidNorm (v 0) ≤ s then 1 else 2) m
          (ballProb (1 + m + 1) s)) := by
    intro o hio hD
    have hr : ∀ z : Fin m → Tor, (({stdTuple 1 m o} : Finset (Fin (1 + m + 1))).filter fun p =>
        Dn (marked (1 + m + 1) v z) (stdTuple 1 m i) p ≤ s).card =
        if euclidNorm (v 0) ≤ s then 1 else 0 := by
      intro z
      rw [Finset.filter_singleton, hD z]
      split_ifs <;> simp
    have h := WP_P6.torPi_third_gt_eq_of_fixed (by omega) (marked (1 + m + 1) v)
      (stdTuple 1 m i) (WP_P6.freeIdx 1 m) (WP_P6.freeIdx_injective 1 m)
      (fun j => WP_P6.freeIdx_ne_stdTuple 1 m j i) {stdTuple 1 m o}
      (WP_P6.mem_singleton_iff_marked_one i o hio) _
      (fun z => WP_P6.marked_stdTuple (1 + m + 1) v z i)
      (fun z j => WP_P6.marked_freeIdx (1 + m + 1) v z j) s
      (if euclidNorm (v 0) ≤ s then 1 else 0) (by split_ifs <;> omega) hr
    rw [h]
    split_ifs <;> rfl
  fin_cases i
  · exact key 1 (by decide) fun z => WP_P6.Dn_marked_zero_one v hv z
  · refine key 0 (by decide) fun z => ?_
    have h := WP_P6.Dn_marked_zero_one v hv z
    simp only [Dn] at h ⊢
    rw [torDist_comm]
    exact h

/-- The dominating function of the pair term: a Gaussian in the marked position. -/
def pairDom (κ : ℝ) (v : Fin 1 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (64 * κ * Real.exp (-(Real.pi * euclidNorm (v 0) ^ 2 / (64 * κ ^ 2))))

/-- **Uniform bound of the pair term** (`arch_probability.md` Section 5.3, `verify_math.md`
Section 4): for `m ≥ 4` free points and a marked point `v 0` in `cubeQ (m + 2)`, the conditional
mean of the excess of the pair (origin, marked point) is at most `pairDom κ v`. This is `hdom` of
`tendsto_tuples_of_dominated` with `k = 1` for `F n x t = ofReal (wPair κ c (Dn x) (t 0) (t 1))`,
and the finite-n form of the bound `E^{o,u}[w(o,u)] ≤ 2κ ∫_b^∞ P(V > s) ds` of Lemma 5.2
(paper:654-655). -/
theorem lintegral_wPair_marked_le {κ c : ℝ} (hκ : 0 < κ) (hc : c ≤ 0) {m : ℕ} (hm : 4 ≤ m)
    (v : Fin 1 → Pt) (hv : ∀ j, v j ∈ cubeQ (1 + m + 1)) :
    ∫⁻ z, ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)
      (stdTuple 1 m 1)) ∂torPi m ≤ pairDom κ v := by
  set D := euclidNorm (v 0) with hDdef
  set b := (D - c) / (2 * κ) with hbdef
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hDz := WP_P6.Dn_marked_zero_one v (hv 0)
  have hmeas : ∀ i : Fin (1 + 1), Measurable fun z : Fin m → Tor =>
      third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i) := fun i =>
    (measurable_third_Dn _).comp (WP_P6.measurable_marked (1 + m + 1) v)
  have hpt : ∀ z : Fin m → Tor,
      ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) (stdTuple 1 m 1)) ≤
        ENNReal.ofReal κ * ENNReal.ofReal
            (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) - b) 0) +
          ENNReal.ofReal κ * ENNReal.ofReal
            (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) - b) 0) := by
    intro z
    have h := WP_P6.wPair_le (c := c) hκ (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)
      (stdTuple 1 m 1)
    rw [hDz z] at h
    rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_mul hκ.le]
    exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le)
  have htail : ∀ i : Fin (1 + 1), ∀ s, 0 ≤ s → torPi m {z | s <
      third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i)} ≤ ENNReal.ofReal (tailG s) :=
    fun i s _ => torPi_third_gt_le_tailG hm (by omega) v i s
  have hE : ∀ i : Fin (1 + 1), ∫⁻ z, ENNReal.ofReal
      (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i) - b) 0) ∂torPi m ≤
        ENNReal.ofReal (32 * Real.exp (-(Real.pi * b ^ 2 / 16))) :=
    fun i => lintegral_posPart_sub_le (torPi m) (hmeas i) hb (htail i)
  have hm0 : Measurable fun z : Fin m → Tor => ENNReal.ofReal κ * ENNReal.ofReal
      (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) - b) 0) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((hmeas 0).sub_const b).max measurable_const))
  have hexp : Real.exp (-(Real.pi * b ^ 2 / 16)) ≤
      Real.exp (-(Real.pi * D ^ 2 / (64 * κ ^ 2))) := by
    apply Real.exp_le_exp.mpr
    have hbD : D / (2 * κ) ≤ b := by
      rw [hbdef]
      gcongr
      linarith
    have hDk : 0 ≤ D / (2 * κ) := by positivity
    have hsq : (D / (2 * κ)) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hDk hbD 2
    have hpi := Real.pi_pos
    have hk : (D / (2 * κ)) ^ 2 = D ^ 2 / (4 * κ ^ 2) := by
      field_simp
      ring
    rw [hk] at hsq
    have : Real.pi * D ^ 2 / (64 * κ ^ 2) = Real.pi * (D ^ 2 / (4 * κ ^ 2)) / 16 := by
      field_simp
      ring
    rw [this]
    nlinarith
  calc ∫⁻ z, ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)
        (stdTuple 1 m 1)) ∂torPi m
      ≤ ∫⁻ z, (ENNReal.ofReal κ * ENNReal.ofReal
            (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) - b) 0) +
          ENNReal.ofReal κ * ENNReal.ofReal
            (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) - b) 0)) ∂torPi m :=
        lintegral_mono hpt
    _ = ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal
            (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) - b) 0) ∂torPi m +
          ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal
            (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) - b) 0) ∂torPi m := by
        rw [lintegral_add_left hm0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal (32 * Real.exp (-(Real.pi * b ^ 2 / 16))) +
          ENNReal.ofReal κ * ENNReal.ofReal (32 * Real.exp (-(Real.pi * b ^ 2 / 16))) := by
        gcongr
        · exact hE 0
        · exact hE 1
    _ = ENNReal.ofReal (64 * κ * Real.exp (-(Real.pi * b ^ 2 / 16))) := by
        rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ ≤ pairDom κ v := by
        unfold pairDom
        rw [← hDdef]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- `hdom` of `tendsto_tuples_of_dominated` for the pair term, with `H = pairDom κ`. -/
theorem eventually_lintegral_wPair_marked_le {κ c : ℝ} (hκ : 0 < κ) (hc : c ≤ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ v : Fin 1 → Pt, (∀ j, v j ∈ cubeQ (1 + m + 1)) →
      ∫⁻ z, ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)
        (stdTuple 1 m 1)) ∂torPi m ≤ pairDom κ v :=
  (eventually_ge_atTop 4).mono fun _ hm v hv => lintegral_wPair_marked_le hκ hc hm v hv

/-! ### Integrability over the plane -/

namespace WP_P6

/-- A centred Gaussian in the plane norm has a finite integral over the plane. -/
theorem lintegral_exp_neg_mul_euclidNorm_sq_ne_top {α : ℝ} (hα : 0 < α) :
    ∫⁻ p : Pt, ENNReal.ofReal (Real.exp (-(α * euclidNorm p ^ 2))) ≠ ∞ := by
  have hsplit : ∀ p : Pt, ENNReal.ofReal (Real.exp (-(α * euclidNorm p ^ 2))) =
      ENNReal.ofReal (Real.exp (-α * p.1 ^ 2)) * ENNReal.ofReal (Real.exp (-α * p.2 ^ 2)) := by
    intro p
    have hn : euclidNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [hn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  simp_rw [hsplit]
  have hf : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-α * x ^ 2))) volume := by
    fun_prop
  rw [Measure.volume_eq_prod, show (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-α * p.1 ^ 2)) *
      ENNReal.ofReal (Real.exp (-α * p.2 ^ 2)) ∂(volume.prod volume)) =
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-α * x ^ 2))) *
        ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-α * y ^ 2)) from lintegral_prod_mul hf hf]
  have h := (integrable_exp_neg_mul_sq hα).lintegral_lt_top
  exact ENNReal.mul_ne_top h.ne h.ne

/-- The integral over `Fin 1 → Pt` of a function of the only point is its integral over the
plane. -/
theorem lintegral_fin_one {f : Pt → ℝ≥0∞} :
    ∫⁻ v : Fin 1 → Pt, f (v 0) = ∫⁻ p : Pt, f p := by
  have h := (volume_preserving_funUnique (Fin 1) Pt).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) f
  exact h

end WP_P6

/-- **The dominating function of the pair term is integrable** (`hH` of
`tendsto_tuples_of_dominated`). -/
theorem lintegral_pairDom_ne_top {κ : ℝ} (hκ : 0 < κ) : ∫⁻ v, pairDom κ v ≠ ∞ := by
  have hα : 0 < Real.pi / (64 * κ ^ 2) := by positivity
  have h : ∀ v : Fin 1 → Pt, pairDom κ v = ENNReal.ofReal (64 * κ) *
      ENNReal.ofReal (Real.exp (-(Real.pi / (64 * κ ^ 2) * euclidNorm (v 0) ^ 2))) := by
    intro v
    unfold pairDom
    rw [← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    WP_P6.lintegral_fin_one (f := fun p => ENNReal.ofReal
      (Real.exp (-(Real.pi / (64 * κ ^ 2) * euclidNorm p ^ 2))))]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (WP_P6.lintegral_exp_neg_mul_euclidNorm_sq_ne_top hα)

/-- **The dominating function of the gap tail is integrable**: for `α > 0`,
`∫ tailG (α |p| + β) dp < ∞` over the plane (the bound `g(|v|)` of (8.14), paper:2104-2108, has
this form with `α = 1/κ`). -/
theorem lintegral_tailG_affine_ne_top {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∫⁻ p : Pt, ENNReal.ofReal (tailG (α * euclidNorm p + β)) ≠ ∞ := by
  have hα' : 0 < Real.pi * α ^ 2 / 32 := by positivity
  have hle : ∀ p : Pt, ENNReal.ofReal (tailG (α * euclidNorm p + β)) ≤
      ENNReal.ofReal (16 * Real.exp (Real.pi * β ^ 2 / 16)) *
        ENNReal.ofReal (Real.exp (-(Real.pi * α ^ 2 / 32 * euclidNorm p ^ 2))) := by
    intro p
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((WP_P6.tailG_add_le (x := α * euclidNorm p)
      (mul_nonneg hα.le (Real.sqrt_nonneg _)) β).trans (le_of_eq ?_))
    ring_nf
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (WP_P6.lintegral_exp_neg_mul_euclidNorm_sq_ne_top hα')

/-- The form of `lintegral_tailG_affine_ne_top` over `Fin 1 → Pt`. -/
theorem lintegral_tailG_affine_fin_one_ne_top {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∫⁻ v : Fin 1 → Pt, ENNReal.ofReal (tailG (α * euclidNorm (v 0) + β)) ≠ ∞ := by
  rw [WP_P6.lintegral_fin_one (f := fun p => ENNReal.ofReal (tailG (α * euclidNorm p + β)))]
  exact lintegral_tailG_affine_ne_top hα β

/-- `tailG` is integrable on every half-line `(a, ∞)` (for the dominated convergence in the
level `s`, `arch_probability.md` Section 5.3). -/
theorem integrableOn_tailG (a : ℝ) : IntegrableOn tailG (Ioi a) := by
  have hb : 0 < Real.pi / 32 := by positivity
  have hg : Integrable fun s : ℝ =>
      16 * Real.exp (Real.pi * a ^ 2 / 16) * Real.exp (-(Real.pi / 32) * (s - a) ^ 2) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right a).const_mul _
  refine hg.integrableOn.mono' continuous_tailG.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 ≤ s - a := by
    have : a < s := hs
    linarith
  rw [Real.norm_of_nonneg (tailG_pos s).le]
  have h := WP_P6.tailG_add_le hs' a
  rw [sub_add_cancel] at h
  refine h.trans (le_of_eq ?_)
  ring_nf

/-- `hdom` for the binomial majorants of the gap tail: eventually in `m`, for every radius,
`P(Bin(m, ballProb (k + m + 1) s) ≤ 2) ≤ tailG s`. This is the finite-n form of the bound
`P(V > s) ≤ P(Poi(πs²) ≤ 2)` of Lemma 5.2 (paper:656) and Proposition 8.24 (paper:2105), made
uniform in `m`. -/
theorem eventually_binTail_ballProb_le_tailG (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, binTail m (ballProb (k + m + 1) s) ≤ tailG s :=
  (eventually_ge_atTop (k + 4)).mono fun _ hm s =>
    binTail_ballProb_le_tailG (by omega) (by omega) s

end

end TSPConstant
