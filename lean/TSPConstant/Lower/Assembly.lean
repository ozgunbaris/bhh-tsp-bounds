/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Bounds
import TSPConstant.OKeefe.Asymptotics
import TSPConstant.Terms.First
import TSPConstant.Terms.Pair
import TSPConstant.Terms.Closed
import TSPConstant.Prob.Plane.Polar
import TSPConstant.Prob.SampleExt
import TSPConstant.Terms.Family
import TSPConstant.Terms.Gap
import TSPConstant.Terms.Degree
import TSPConstant.Terms.Group

/-!
# Assembly of the lower bound and the hypothesis forms

Frozen statements (BLUEPRINT.md Section 5.5, AP:941-983, BC:155-235), owned by WP-T9.

* `eventually_lower_M1`, `_M2`, `_M3`, `_B5`: the parametric lower bounds of milestones M1 to M4
  for `liminf E L_n/√n` (Theorem 4.1 `thm:bound`, Lemma 8.1, Lemma 8.19, Theorem 8.49 `thm:B5`),
  from the pathwise inequalities of `Prob/Sample`, `Prob/SampleExt` and the per-term limits of
  `Terms/*` (route of BLUEPRINT.md Section 2.1, item 5). `eventually_lower_M1` is proved from
  `pathwise_M1`, `le_liminf_first`, `limsup_pair_le`, `le_liminf_closedSum` and the torus facts
  `integrable_torTourLength`, `integral_torTourLength_le`; `_M2`, `_M3`, `_B5` are proved the
  same way from `pathwise_M2`, `pathwise_M3`, `pathwise_B5` and `le_liminf_famSum`,
  `le_liminf_gapSum`, `le_liminf_degSum`, `le_liminf_groupSum`, with the helpers in the
  namespaces `TSPConstant.WP_T9` and `TSPConstant.WP_T9b` (below) that split the mean of a sum
  of nonnegative terms.
* `le_beta_of_bounds_M1`, `_M2`, `_M3`, `le_beta_of_bounds`: the same for every BHH constant `β`
  and any numerical bounds of the terms, with complete proofs from the statements above.
* The hypothesis forms (form H of BLUEPRINT.md Section 2.2): Proposition 7.1 (`prop:first`,
  `0.6563452 ≤ β`), `B₃` (`0.6637140 ≤ β`), `B₄` (`0.6642475 ≤ β`) and `B₅` (Theorem 1.1,
  `0.6656272 ≤ β`) at the paper's numbers, with complete proofs.
* `expectedTourLength_lower` (AP:1016): Theorem 1.1 in eventual form, `0.6656 - ε ≤ E L_n/√n`
  for all large `n` from the seven numbers of the paper, with a complete proof. A bound `t ≤ β`
  for every BHH constant holds vacuously if no BHH constant exists, whereas this form bounds
  `liminf E L_n/√n` (REVIEW_1.md finding 2).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

/-! ## Helpers of WP-T9 for the milestones

`J ≥ 0` (needed because `limsup_pair_le` bounds the pair term by `ENNReal.ofReal (J/2)`), the
integrated pathwise inequality per point for any nonnegative remainder (`perPoint_pathwise`), and
the passage from the limits in `ℝ≥0∞` to the eventual real bound
(`eventually_lower_of_perPoint`). -/

namespace WP_T9

variable {κ c : ℝ}

/-! ### `J ≥ 0` -/

/-- The Poisson weight `e^{-A} A^k / k!` is nonnegative for `A ≥ 0`. -/
theorem pw_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : 0 ≤ pw A k := by
  unfold pw
  positivity

/-- `Q(k, A) = P(Poi(A) ≤ k)` is nonnegative for `A ≥ 0`. -/
theorem poiCdf_nonneg (k : ℤ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ poiCdf k A :=
  Finset.sum_nonneg fun j _ => pw_nonneg hA j

/-- The lens area `Λ(s, t, ρ)` is at most the area `π s²` of the first disk (`area_cdisk` of
`Prob/Plane/Polar`). -/
theorem lens_le_left {s : ℝ} (hs : 0 ≤ s) (t ρ : ℝ) : lens s t ρ ≤ Real.pi * s ^ 2 := by
  rw [← area_cdisk (0, 0) hs]
  unfold lens area
  exact ENNReal.toReal_mono (volume_cdisk_ne_top _ _) (measure_mono inter_subset_left)

/-- The lens area `Λ(s, t, ρ)` is at most the area `π t²` of the second disk. -/
theorem lens_le_right (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ρ : ℝ) : lens s t ρ ≤ Real.pi * t ^ 2 := by
  rw [← area_cdisk (ρ, 0) ht]
  unfold lens area
  exact ENNReal.toReal_mono (volume_cdisk_ne_top _ _) (measure_mono inter_subset_right)

/-- The probability `G(s, t; ρ)` of (5.1) is nonnegative for `s, t ≥ 0`: the three areas of the
two disks are nonnegative. -/
theorem GJ_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) : 0 ≤ GJ s t ρ := by
  unfold GJ
  dsimp only
  have h12 : 0 ≤ lens s t ρ := ENNReal.toReal_nonneg
  have h1 : 0 ≤ Real.pi * s ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_left hs t ρ)
  have h2 : 0 ≤ Real.pi * t ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_right s ht ρ)
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (pw_nonneg h12 m) (poiCdf_nonneg _ h1)) (poiCdf_nonneg _ h2)

/-- `Θ(a)` of (5.2) is nonnegative. -/
theorem Theta_nonneg (a : ℝ) : 0 ≤ Theta a :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity

/-- The mean excess `E^{o,u}[w(o,u)]` of (5.3) is nonnegative when `a(ρ) ≥ 0`. -/
theorem Ew_nonneg (hκ : 0 < κ) {ρ : ℝ} (ha : 0 ≤ aJ κ c ρ) : 0 ≤ Ew κ c ρ := by
  unfold Ew
  refine mul_nonneg hκ.le (add_nonneg (mul_nonneg zero_le_two (Theta_nonneg _)) ?_)
  exact intervalIntegral.integral_nonneg ha fun s hs =>
    GJ_nonneg hs.1 (sub_nonneg.mpr hs.2) ρ

/-- **`J ≥ 0`** (the integral (5.4) of a nonnegative integrand). The bound of the pair term enters
the assembly as `-J/2`, and its upper limit `limsup_pair_le` is stated in `ℝ≥0∞`, where
`ENNReal.ofReal (J/2)` forgets the sign of `J`; this fact restores it. -/
theorem J_def_nonneg (hκ : 0 < κ) (hc : c < 0) : 0 ≤ J_def κ c := by
  unfold J_def
  refine setIntegral_nonneg measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
  have ha : 0 ≤ aJ κ c ρ := div_nonneg (by linarith) hκ.le
  exact mul_nonneg (by positivity) (Ew_nonneg hκ ha)

/-! ### The integrated pathwise inequality for fixed `n` -/

/-- The sum of the `d₃` of a sample is nonnegative. -/
theorem sum_third_Dn_nonneg {n : ℕ} (x : Fin n → Tor) : 0 ≤ ∑ i, third (Dn x) i :=
  Finset.sum_nonneg fun i _ => third_Dn_nonneg x i

/-- The sum of the `d₃` of a sample is measurable. -/
theorem measurable_sum_third_Dn (n : ℕ) :
    Measurable fun x : Fin n → Tor => ∑ i, third (Dn x) i :=
  Finset.measurable_sum _ fun i _ => measurable_third_Dn i

/-- A pathwise inequality of the form of `pathwise_M1` (and of `pathwise_M2`, `_M3`, `_B5`) for a
nonnegative functional `F`, written in `ℝ≥0∞`. -/
theorem ofReal_pathwise {n : ℕ} (hκ : 0 < κ) {F : (Fin n → Tor) → ℝ} {x : Fin n → Tor}
    (hF : 0 ≤ F x)
    (h : 2 * κ * ∑ i, third (Dn x) i + F x ≤
      Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n) :
    ENNReal.ofReal (2 * κ) * ENNReal.ofReal (∑ i, third (Dn x) i) + ENNReal.ofReal (F x) ≤
      ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal (torTourLength x) +
        ENNReal.ofReal (pairSum (wPair κ c (Dn x))) + ENNReal.ofReal (-c * n) := by
  have hS := sum_third_Dn_nonneg x
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hF,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  calc ENNReal.ofReal (2 * κ * ∑ i, third (Dn x) i + F x)
      ≤ ENNReal.ofReal (Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + -c * n) :=
        ENNReal.ofReal_le_ofReal h
    _ ≤ _ := by
        refine ENNReal.ofReal_add_le.trans ?_
        gcongr
        exact ENNReal.ofReal_add_le

/-- The mean of `√n · L_torus` per point is at most `E L_n/√n`: the torus tour is at most the
square tour (`integral_torTourLength_le`, which replaces Lemma 2.1 `lem:poisson`). -/
theorem ofReal_sqrt_mul_lintegral_div_le {n : ℕ} (hn : n ≠ 0) :
    ENNReal.ofReal (Real.sqrt n) * (∫⁻ x, ENNReal.ofReal (torTourLength x) ∂torPi n) / n ≤
      ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_torTourLength n)
    (ae_of_all _ torTourLength_nonneg)]
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hpos.le
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hpos
  calc ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal (∫ x, torTourLength x ∂torPi n) / n
      ≤ ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal (BHHBounds.expectedTourLength n) / n := by
        gcongr
        exact integral_torTourLength_le n
    _ = ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_div_of_pos hpos]
        congr 1
        calc Real.sqrt n * BHHBounds.expectedTourLength n / n
            = Real.sqrt n * BHHBounds.expectedTourLength n / (Real.sqrt n * Real.sqrt n) := by
              rw [hs]
          _ = BHHBounds.expectedTourLength n / Real.sqrt n := mul_div_mul_left _ _ hsq.ne'

/-- **The pathwise inequality integrated over the torus, per point** (Theorem 4.1, Step 1 with
the expectation and the division by `n` of Step 6, paper:521-534 and :578-581, for fixed `n ≥ 1`):
if `2κ Σ d₃ + F ≤ √n · L_torus + Σ w + (-c) n` for every sample and `F ≥ 0`, then the means per
point satisfy `2κ · E[Σ d₃]/n + E[F]/n ≤ E L_n/√n + E[Σ w]/n - c` in `ℝ≥0∞`. No integrability
of `F` or of the sums is needed, because the means are lower integrals (`perPoint`). Milestones
M2 to M4 use it with `pathwise_M2`, `pathwise_M3`, `pathwise_B5`. -/
theorem perPoint_pathwise {n : ℕ} (hn : n ≠ 0) (hκ : 0 < κ) {F : (Fin n → Tor) → ℝ}
    (hF : ∀ x, 0 ≤ F x)
    (h : ∀ x, 2 * κ * ∑ i, third (Dn x) i + F x ≤
      Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n) :
    ENNReal.ofReal (2 * κ) * perPoint n (fun x => ∑ i, third (Dn x) i) + perPoint n F ≤
      ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n) +
        perPoint n (fun x => pairSum (wPair κ c (Dn x))) + ENNReal.ofReal (-c) := by
  have hN0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hNt : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hm1 : Measurable fun x : Fin n → Tor => ENNReal.ofReal (∑ i, third (Dn x) i) :=
    (measurable_sum_third_Dn n).ennreal_ofReal
  have hmL : Measurable fun x : Fin n → Tor => ENNReal.ofReal (torTourLength x) :=
    (measurable_torTourLength n).ennreal_ofReal
  have hint := lintegral_mono (μ := torPi n) fun x => ofReal_pathwise (c := c) hκ (hF x) (h x)
  rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
    lintegral_add_right _ measurable_const, lintegral_add_left (hmL.const_mul _),
    lintegral_const_mul _ hmL, lintegral_const, measure_univ, mul_one] at hint
  have hdiv := ENNReal.div_le_div_right hint (n : ℝ≥0∞)
  have hcn : ENNReal.ofReal (-c * n) / n = ENNReal.ofReal (-c) := by
    rw [ENNReal.ofReal_mul' (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right hN0 hNt]
  rw [ENNReal.add_div, ENNReal.add_div, ENNReal.add_div, hcn] at hdiv
  simp only [perPoint]
  calc ENNReal.ofReal (2 * κ) * ((∫⁻ x, ENNReal.ofReal (∑ i, third (Dn x) i) ∂torPi n) / n) +
        (∫⁻ x, ENNReal.ofReal (F x) ∂torPi n) / n
      = ENNReal.ofReal (2 * κ) * (∫⁻ x, ENNReal.ofReal (∑ i, third (Dn x) i) ∂torPi n) / n +
          (∫⁻ x, ENNReal.ofReal (F x) ∂torPi n) / n := by
        rw [mul_div_assoc]
    _ ≤ _ := hdiv
    _ ≤ _ := by
        gcongr
        exact ofReal_sqrt_mul_lintegral_div_le hn

/-- `perPoint_pathwise` for milestone M1, from `pathwise_M1` (Theorem 4.1, Step 1). Step 5 of the
paper (sets of at most three points) is not needed, because the torus model has `n ≥ 4` points
for all large `n`. -/
theorem perPoint_pathwise_M1 {n : ℕ} (hn : 4 ≤ n) (hκ : 0 < κ) :
    ENNReal.ofReal (2 * κ) * perPoint n (fun x => ∑ i, third (Dn x) i) +
        perPoint n (fun x => closedSum κ c (Dn x)) ≤
      ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n) +
        perPoint n (fun x => pairSum (wPair κ c (Dn x))) + ENNReal.ofReal (-c) :=
  perPoint_pathwise (by omega) hκ (fun x => closedSum_nonneg κ c (Dn x))
    fun x => pathwise_M1 hn x

/-! ### From limits in `ℝ≥0∞` to eventual real bounds -/

/-- A lower limit `ENNReal.ofReal a ≤ liminf u` gives `ENNReal.ofReal (a - δ) ≤ u n` for all
large `n`, for every `δ > 0`; for `a ≤ 0` the bound is `0 ≤ u n`. -/
theorem eventually_ofReal_sub_le {u : ℕ → ℝ≥0∞} {a : ℝ}
    (h : ENNReal.ofReal a ≤ liminf u atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a - δ) ≤ u n := by
  by_cases ha : 0 < a
  · exact (eventually_lt_of_lt_liminf (lt_of_lt_of_le
      (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, ha⟩) h)).mono fun n hn => hn.le
  · exact Eventually.of_forall fun n => by
      rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact zero_le

/-- An upper limit `limsup u ≤ ENNReal.ofReal a` with `a ≥ 0` gives
`u n < ENNReal.ofReal (a + δ)` for all large `n`, for every `δ > 0`. -/
theorem eventually_lt_ofReal_add {u : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : limsup u atTop ≤ ENNReal.ofReal a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, u n < ENNReal.ofReal (a + δ) :=
  eventually_lt_of_limsup_lt (lt_of_le_of_lt h
    (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, by linarith⟩))

/-- **The combination of the limits** (Theorem 4.1, Step 6, paper:578-581; BLUEPRINT.md
Section 2.1, item 5): if the means per point satisfy the integrated pathwise inequality of
`perPoint_pathwise` for all large `n`, with a remainder `Q n` that is eventually at least
`ENNReal.ofReal (t - δ)` for every `δ > 0`, then the first term (`le_liminf_first`, `15/16`) and
the pair term (`limsup_pair_le`, `J/2`) give `(15/8) κ + c - J/2 + t - ε ≤ E L_n/√n` for all
large `n`. Milestone M1 takes `Q n = E[closedSum]/n` and `t = T`; milestones M2 to M4 take the
remainders of their pathwise inequalities. -/
theorem eventually_lower_of_perPoint (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {t : ℝ}
    {Q : ℕ → ℝ≥0∞} (hQ : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (t - δ) ≤ Q n)
    (hpath : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (2 * κ) * perPoint n (fun x => ∑ i, third (Dn x) i) + Q n ≤
        ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n) +
          perPoint n (fun x => pairSum (wPair κ c (Dn x))) + ENNReal.ofReal (-c)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  intro ε hε
  set δ := ε / (2 * κ + 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδε : (2 * κ + 2) * δ = ε := by
    rw [hδ]
    field_simp
  have hJ := J_def_nonneg hκ hc
  have hJδ : 0 ≤ J_def κ c / 2 + δ := by linarith
  have hc' : 0 ≤ -c := by linarith
  have h1 := eventually_ofReal_sub_le le_liminf_first hδpos
  have h2 := eventually_lt_ofReal_add (by linarith) (limsup_pair_le hκ hκ1 hc) hδpos
  filter_upwards [h1, h2, hQ δ hδpos, hpath] with n hn1 hn2 hn3 hn4
  have hE : 0 ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
    div_nonneg (integral_nonneg fun x => BHHBounds.tourLength_nonneg x) (Real.sqrt_nonneg _)
  have hcomb : ENNReal.ofReal (2 * κ * (15 / 16 - δ) + (t - δ)) ≤
      ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n + (J_def κ c / 2 + δ) + -c) := by
    calc ENNReal.ofReal (2 * κ * (15 / 16 - δ) + (t - δ))
        ≤ ENNReal.ofReal (2 * κ * (15 / 16 - δ)) + ENNReal.ofReal (t - δ) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (2 * κ) * ENNReal.ofReal (15 / 16 - δ) + ENNReal.ofReal (t - δ) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * κ) * (perPoint n fun x => ∑ i, third (Dn x) i) + Q n := by
          gcongr
      _ ≤ _ := hn4
      _ ≤ ENNReal.ofReal (BHHBounds.expectedTourLength n / Real.sqrt n) +
            ENNReal.ofReal (J_def κ c / 2 + δ) + ENNReal.ofReal (-c) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (add_nonneg hE hJδ) hc', ENNReal.ofReal_add hE hJδ]
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hcomb
  linarith

end WP_T9

/-! ## Helpers of WP-T9b for milestones M2 to M4

The remainders of `pathwise_M3` and `pathwise_B5` are sums of nonnegative terms, and the term
theorems bound the mean of each term separately; `perPoint_add_le` and `eventually_add` combine
the per-term bounds into a bound for the mean of the sum. -/

namespace WP_T9b

/-- The mean per point of a sum of two nonnegative functionals is at least the sum of the means
(no measurability is needed, `le_lintegral_add`). -/
theorem perPoint_add_le {n : ℕ} (F G : (Fin n → Tor) → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hG : ∀ x, 0 ≤ G x) : perPoint n F + perPoint n G ≤ perPoint n fun x => F x + G x := by
  unfold perPoint
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  calc (∫⁻ x, ENNReal.ofReal (F x) ∂torPi n) + ∫⁻ x, ENNReal.ofReal (G x) ∂torPi n
      ≤ ∫⁻ x, ENNReal.ofReal (F x) + ENNReal.ofReal (G x) ∂torPi n := le_lintegral_add _ _
    _ = ∫⁻ x, ENNReal.ofReal (F x + G x) ∂torPi n := by
      congr 1
      funext x
      rw [ENNReal.ofReal_add (hF x) (hG x)]

/-- Eventual lower bounds `a - δ ≤ u n` and `b - δ ≤ v n` for every `δ > 0` give
`a + b - δ ≤ w n` for every `δ > 0` when `u n + v n ≤ w n`. -/
theorem eventually_add {u v w : ℕ → ℝ≥0∞} {a b : ℝ}
    (hu : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a - δ) ≤ u n)
    (hv : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (b - δ) ≤ v n)
    (hw : ∀ n, u n + v n ≤ w n) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a + b - δ) ≤ w n := by
  intro δ hδ
  filter_upwards [hu (δ / 2) (by positivity), hv (δ / 2) (by positivity)] with n h1 h2
  calc ENNReal.ofReal (a + b - δ) = ENNReal.ofReal ((a - δ / 2) + (b - δ / 2)) := by
        congr 1
        ring
    _ ≤ ENNReal.ofReal (a - δ / 2) + ENNReal.ofReal (b - δ / 2) := ENNReal.ofReal_add_le
    _ ≤ u n + v n := add_le_add h1 h2
    _ ≤ w n := hw n

/-- The gap term `(1/2) Σ_v A_v` of Lemma 8.19 is nonnegative. -/
theorem half_gapSum_nonneg {n : ℕ} (κ c : ℝ) (x : Fin n → Tor) :
    0 ≤ (1 / 2) * gapSum κ c (Dn x) := by
  have := gapSum_nonneg κ c (Dn x)
  positivity

end WP_T9b

section Milestones

variable {κ c : ℝ}

/-- **Top theorem of milestone M1** (parametric `B(κ, c)` of Theorem 4.1 with cells for `T`).
Proof: `pathwise_M1` integrated over the torus per point (`WP_T9.perPoint_pathwise_M1`, with
`L_torus ≤ L_square` in the mean), then the lower limits `15/16` of `E[Σ d₃]/n`
(`le_liminf_first`) and `T` of `E[closedSum]/n` (`le_liminf_closedSum`) and the upper limit
`J/2` of `E[Σ w]/n` (`limsup_pair_le`), combined as in Step 6 of the paper by
`WP_T9.eventually_lower_of_perPoint`. -/
theorem eventually_lower_M1 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (cT : TCells κ c) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + cT.value - ε ≤
        BHHBounds.expectedTourLength n / Real.sqrt n :=
  WP_T9.eventually_lower_of_perPoint hκ hκ1 hc
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_closedSum hκ hκ1 hc cT) hδ)
    ((eventually_ge_atTop 4).mono fun _ hn => WP_T9.perPoint_pathwise_M1 hn hκ)

/-- Milestone M2: Lemma 8.1 with the family `𝓕⁺`, terms `J`, `T`, `T₂`, `T₃` (bound `B₃`).
Proof: `pathwise_M2` integrated per point, with the lower limit `T + T₂ + T₃` of
`E[famSum]/n` (`le_liminf_famSum`), combined by `WP_T9.eventually_lower_of_perPoint`. -/
theorem eventually_lower_M2 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (cT : TCells κ c) (cT2 : T2Cells κ c) (cT3 : T3Cells κ c) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + cT.value + cT2.value + cT3.value - ε ≤
        BHHBounds.expectedTourLength n / Real.sqrt n := by
  have h := WP_T9.eventually_lower_of_perPoint hκ hκ1 hc
    (t := cT.value + cT2.value + cT3.value)
    (Q := fun n => perPoint n fun x => famSum κ c (Dn x))
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_famSum hκ hκ1 hc cT cT2 cT3) hδ)
    ((eventually_ge_atTop 5).mono fun _ hn => WP_T9.perPoint_pathwise (by omega) hκ
      (fun x => famSum_nonneg κ c (Dn x)) fun x => pathwise_M2 hn x)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  linarith

/-- Milestone M3: Lemma 8.19 with `𝓕⁺` and the gap term (bound `B₄`). Proof: `pathwise_M3`
integrated per point; the mean of the remainder `famSum + (1/2) gapSum` is split into the two
means (`WP_T9b.perPoint_add_le`), bounded below by `le_liminf_famSum` and `le_liminf_gapSum`. -/
theorem eventually_lower_M3 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (cT : TCells κ c) (cT2 : T2Cells κ c) (cT3 : T3Cells κ c) (cA : GapData κ c) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + cT.value + cT2.value + cT3.value + cA.value - ε ≤
        BHHBounds.expectedTourLength n / Real.sqrt n := by
  have hQ := WP_T9b.eventually_add
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_famSum hκ hκ1 hc cT cT2 cT3) hδ)
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_gapSum hκ hκ1 hc cA) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _ (fun x => famSum_nonneg κ c (Dn x))
      (WP_T9b.half_gapSum_nonneg κ c))
  have h := WP_T9.eventually_lower_of_perPoint hκ hκ1 hc hQ
    ((eventually_ge_atTop 5).mono fun _ hn => WP_T9.perPoint_pathwise (by omega) hκ
      (fun x => add_nonneg (famSum_nonneg κ c (Dn x)) (WP_T9b.half_gapSum_nonneg κ c x))
      fun x => by have := pathwise_M3 hn (κ := κ) (c := c) x; linarith)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  linarith

/-- **Top theorem of Stage 2** (parametric `B₅`, milestone M4; Theorem 8.49). Proof:
`pathwise_B5` integrated per point; the mean of the remainder
`famSum + groupSum + degSum + (1/2) gapSum` is split into four means, bounded below by
`le_liminf_famSum`, `le_liminf_groupSum` (`W`), `le_liminf_degSum` (`M`) and
`le_liminf_gapSum` (`A`). -/
theorem eventually_lower_B5 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (cT : TCells κ c) (cT2 : T2Cells κ c) (cT3 : T3Cells κ c) (cA : GapData κ c)
    (cM : MCells κ c) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + cT.value + cT2.value + cT3.value + cA.value + cM.value +
          W_def κ c - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  have hfg := WP_T9b.eventually_add
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_famSum hκ hκ1 hc cT cT2 cT3) hδ)
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_groupSum hκ hκ1 hc) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _ (fun x => famSum_nonneg κ c (Dn x))
      (groupSum_Dn_nonneg κ c))
  have hfgd := WP_T9b.eventually_add hfg
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_degSum hκ hκ1 hc cM) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _
      (fun x => add_nonneg (famSum_nonneg κ c (Dn x)) (groupSum_Dn_nonneg κ c x))
      (fun x => degSum_nonneg κ c (Dn x)))
  have hQ := WP_T9b.eventually_add hfgd
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_gapSum hκ hκ1 hc cA) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _
      (fun x => add_nonneg (add_nonneg (famSum_nonneg κ c (Dn x)) (groupSum_Dn_nonneg κ c x))
        (degSum_nonneg κ c (Dn x)))
      (WP_T9b.half_gapSum_nonneg κ c))
  have h := WP_T9.eventually_lower_of_perPoint hκ hκ1 hc hQ
    ((eventually_ge_atTop 5).mono fun _ hn => WP_T9.perPoint_pathwise (by omega) hκ
      (fun x => add_nonneg (add_nonneg (add_nonneg (famSum_nonneg κ c (Dn x))
        (groupSum_Dn_nonneg κ c x)) (degSum_nonneg κ c (Dn x))) (WP_T9b.half_gapSum_nonneg κ c x))
      fun x => by have := pathwise_B5 hn (κ := κ) (c := c) x; linarith)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  linarith

/-- Milestone M1 for any numerical bounds of `J` and `T`. -/
theorem le_beta_of_bounds_M1 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (Jb Tb : ℝ)
    (hJ : J_def κ c ≤ Jb) (hT : ∃ C : TCells κ c, Tb ≤ C.value)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : 15 / 8 * κ + c - Jb / 2 + Tb ≤ β := by
  obtain ⟨cT, hcT⟩ := hT
  refine BHHBounds.le_of_eventually_expectedTourLength hβ fun ε hε => ?_
  filter_upwards [eventually_lower_M1 hκ hκ1 hc cT ε hε] with n hn
  linarith

/-- Milestone M2 for any numerical bounds of `J`, `T`, `T₂`, `T₃`. -/
theorem le_beta_of_bounds_M2 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (Jb Tb T2b T3b : ℝ)
    (hJ : J_def κ c ≤ Jb) (hT : ∃ C : TCells κ c, Tb ≤ C.value)
    (hT2 : ∃ C : T2Cells κ c, T2b ≤ C.value) (hT3 : ∃ C : T3Cells κ c, T3b ≤ C.value)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) :
    15 / 8 * κ + c - Jb / 2 + Tb + T2b + T3b ≤ β := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  refine BHHBounds.le_of_eventually_expectedTourLength hβ fun ε hε => ?_
  filter_upwards [eventually_lower_M2 hκ hκ1 hc cT cT2 cT3 ε hε] with n hn
  linarith

/-- Milestone M3 for any numerical bounds of `J`, `T`, `T₂`, `T₃` and the gap term. -/
theorem le_beta_of_bounds_M3 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (Jb Tb T2b T3b Ab : ℝ)
    (hJ : J_def κ c ≤ Jb) (hT : ∃ C : TCells κ c, Tb ≤ C.value)
    (hT2 : ∃ C : T2Cells κ c, T2b ≤ C.value) (hT3 : ∃ C : T3Cells κ c, T3b ≤ C.value)
    (hA : ∃ A : GapData κ c, Ab ≤ A.value) (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) :
    15 / 8 * κ + c - Jb / 2 + Tb + T2b + T3b + Ab ≤ β := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  obtain ⟨cA, hcA⟩ := hA
  refine BHHBounds.le_of_eventually_expectedTourLength hβ fun ε hε => ?_
  filter_upwards [eventually_lower_M3 hκ hκ1 hc cT cT2 cT3 cA ε hε] with n hn
  linarith

/-- **The final theorem for any numerical bounds**: Stage 3 may certify weaker numbers (coarser
grids) and still obtain a theorem; the combination is a complete proof from the statements of
Stage 2. -/
theorem le_beta_of_bounds (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (Jb Tb T2b T3b Ab Mb Wb : ℝ) (hJ : J_def κ c ≤ Jb) (hT : ∃ C : TCells κ c, Tb ≤ C.value)
    (hT2 : ∃ C : T2Cells κ c, T2b ≤ C.value) (hT3 : ∃ C : T3Cells κ c, T3b ≤ C.value)
    (hA : ∃ A : GapData κ c, Ab ≤ A.value) (hM : ∃ C : MCells κ c, Mb ≤ C.value)
    (hW : Wb ≤ W_def κ c) (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) :
    15 / 8 * κ + c - Jb / 2 + Tb + T2b + T3b + Ab + Mb + Wb ≤ β := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cM, hcM⟩ := hM
  refine BHHBounds.le_of_eventually_expectedTourLength hβ fun ε hε => ?_
  filter_upwards [eventually_lower_B5 hκ hκ1 hc cT cT2 cT3 cA cM ε hε] with n hn
  linarith

end Milestones

/-! ## Hypothesis forms at the paper's numbers (`PROJECT/paper/bhh_values.tex`) -/

/-- M1-H, Proposition 7.1: `0.6563452 ≤ β` from the two numbers of `J` and `T`. -/
theorem lower_prop71 (hJ : J_def kappa0 c0 ≤ 5876787417 / 10 ^ 10)
    (hT : ∃ C : TCells kappa0 c0, 176846692 / 10 ^ 10 ≤ C.value)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (6563452 : ℝ) / 10 ^ 7 ≤ β := by
  have h := le_beta_of_bounds_M1 kappa0_pos kappa0_lt_one c0_neg _ _ hJ hT β hβ
  have h1 := first_term_bound
  linarith

/-- M2-H, Theorem 8.49 for `B₃`: `0.6637140 ≤ β`. -/
theorem lower_B3_of_numbers (hJ : J_def kappa0 c0 ≤ 5876787417 / 10 ^ 10)
    (hT : ∃ C : TCells kappa0 c0, 176846692 / 10 ^ 10 ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, 59144067 / 10 ^ 10 ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, 14543150 / 10 ^ 10 ≤ C.value)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (6637140 : ℝ) / 10 ^ 7 ≤ β := by
  have h := le_beta_of_bounds_M2 kappa0_pos kappa0_lt_one c0_neg _ _ _ _ hJ hT hT2 hT3 β hβ
  have h1 := first_term_bound
  linarith

/-- M3-H, Theorem 8.49 for `B₄`: `0.6642475 ≤ β`. -/
theorem lower_B4_of_numbers (hJ : J_def kappa0 c0 ≤ 5876787417 / 10 ^ 10)
    (hT : ∃ C : TCells kappa0 c0, 176846692 / 10 ^ 10 ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, 59144067 / 10 ^ 10 ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, 14543150 / 10 ^ 10 ≤ C.value)
    (hA : ∃ A : GapData kappa0 c0, 5335768 / 10 ^ 10 ≤ A.value)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (6642475 : ℝ) / 10 ^ 7 ≤ β := by
  have h := le_beta_of_bounds_M3 kappa0_pos kappa0_lt_one c0_neg _ _ _ _ _ hJ hT hT2 hT3 hA β hβ
  have h1 := first_term_bound
  linarith

/-- M4-H, Theorem 8.49 for `B₅` (Theorem 1.1): `0.6656272 ≤ β` from the seven numbers. -/
theorem lower_B5_of_numbers (h3 : Stage3Bounds) (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) :
    (6656272 : ℝ) / 10 ^ 7 ≤ β := by
  have h := le_beta_of_bounds kappa0_pos kappa0_lt_one c0_neg _ _ _ _ _ _ _ h3.J_le h3.T_ge
    h3.T2_ge h3.T3_ge h3.A_ge h3.M_ge h3.W_ge β hβ
  have h1 := first_term_bound
  linarith

/-- M4-H in eventual form (AP:1016-1030), Theorem 1.1 for `E L_n/√n`: from the seven numbers of
the paper, `0.6656 - ε ≤ E L_n/√n` for all large `n`. Complete proof from `eventually_lower_B5`. -/
theorem expectedTourLength_lower (h3 : Stage3Bounds) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6656 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  intro ε hε
  obtain ⟨cT, hT⟩ := h3.T_ge
  obtain ⟨cT2, hT2⟩ := h3.T2_ge
  obtain ⟨cT3, hT3⟩ := h3.T3_ge
  obtain ⟨cA, hA⟩ := h3.A_ge
  obtain ⟨cM, hM⟩ := h3.M_ge
  filter_upwards [eventually_lower_B5 kappa0_pos kappa0_lt_one c0_neg cT cT2 cT3 cA cM ε hε]
    with n hn
  have hJ := h3.J_le
  have hW := h3.W_ge
  have h1 := first_term_bound
  linarith

end TSPConstant
