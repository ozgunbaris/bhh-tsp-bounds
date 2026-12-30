/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Prob.Harris

/-!
# Poisson masses, tail probabilities and the splitting of a Poisson count (stage S1, overlap)

Tools for the statements O1 to O3 of `lean_lower2/PLAN.md` Section 3.3 (Lemmas O1 to O3 of
`gap2/overlap/DESIGN_OVERLAP.md`, Section 4 of `paper/proof_note_lower_06690_v2.md`). All laws are
Mathlib's `poissonMeasure μ` on `ℕ` with `μ : ℝ≥0`.

* `pmass μ n = e^{-μ} μ^n / n!` (`= (poissonMeasure μ).real {n}`), `pmassZ` its extension by `0` to
  negative integers;
* `cdf μ k = P(Po(μ) ≤ k)` and `sf μ m = P(Po(μ) ≥ m)` for integer thresholds (`cdf μ k = 0` for
  `k < 0`, `sf μ m = 1` for `m ≤ 0`, the rule "a threshold `≤ 0` always holds");
* `integral_po_add`: `∫ g dPo(a + b) = ∫∫ g(u + w) dPo(b)(w) dPo(a)(u)` (Mathlib's
  `poissonMeasure_conv_poissonMeasure`), the splitting of one Poisson count into two independent
  ones that Corollary O1 uses;
* `cdf_add`, `sf_add`, monotonicity of `cdf` and `sf` in the threshold and in the mean, and the
  point masses `sf μ m - sf μ (m + 1) = pmassZ μ m`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-! ### Bounded functions on discrete spaces -/

theorem integrable_bdd {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

theorem abs_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C :=
  Harris.abs_integral_le_of h

/-- Fubini for bounded functions of two counts. -/
theorem integral_swap_bdd {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : ℕ → ℕ → ℝ) {C : ℝ} (h : ∀ x y, |f x y| ≤ C) :
    ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap (integrable_bdd (X := ℕ × ℕ) (μ := μ.prod ν) fun z => h z.1 z.2)

theorem integral_mono_bdd {μ : Measure ℕ} [IsFiniteMeasure μ] {f g : ℕ → ℝ} {C D : ℝ}
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ D) (h : ∀ n, f n ≤ g n) :
    ∫ n, f n ∂μ ≤ ∫ n, g n ∂μ :=
  integral_mono (integrable_bdd hf) (integrable_bdd hg) h

theorem integral_sub_bdd {μ : Measure ℕ} [IsFiniteMeasure μ] {f g : ℕ → ℝ} {C D : ℝ}
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ D) :
    ∫ n, (f n - g n) ∂μ = ∫ n, f n ∂μ - ∫ n, g n ∂μ :=
  integral_sub (integrable_bdd hf) (integrable_bdd hg)

theorem integral_add_bdd {μ : Measure ℕ} [IsFiniteMeasure μ] {f g : ℕ → ℝ} {C D : ℝ}
    (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ D) :
    ∫ n, (f n + g n) ∂μ = ∫ n, f n ∂μ + ∫ n, g n ∂μ :=
  integral_add (integrable_bdd hf) (integrable_bdd hg)

theorem integral_nonneg_of {μ : Measure ℕ} {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) :
    0 ≤ ∫ n, f n ∂μ :=
  integral_nonneg h

theorem abs_ite_le_one (p : Prop) [Decidable p] : |(if p then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-! ### Poisson masses -/

/-- The Poisson mass `p_μ(n) = e^{-μ} μ^n / n!`. -/
def pmass (μ : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (n.factorial : ℝ)

/-- `p_μ(k)` for an integer `k`, `0` for `k < 0`. -/
def pmassZ (μ : ℝ≥0) (k : ℤ) : ℝ := if 0 ≤ k then pmass μ k.toNat else 0

theorem pmass_nonneg (μ : ℝ≥0) (n : ℕ) : 0 ≤ pmass μ n := by
  unfold pmass; positivity

theorem pmassZ_nonneg (μ : ℝ≥0) (k : ℤ) : 0 ≤ pmassZ μ k := by
  unfold pmassZ; split_ifs
  · exact pmass_nonneg μ _
  · exact le_rfl

theorem hasSum_pmass (μ : ℝ≥0) : HasSum (pmass μ) 1 := hasSum_one_poissonMeasure μ

theorem summable_pmass (μ : ℝ≥0) : Summable (pmass μ) := (hasSum_pmass μ).summable

theorem tsum_pmass (μ : ℝ≥0) : ∑' n, pmass μ n = 1 := (hasSum_pmass μ).tsum_eq

theorem pmass_le_one (μ : ℝ≥0) (n : ℕ) : pmass μ n ≤ 1 := by
  rw [← tsum_pmass μ]
  exact (summable_pmass μ).le_tsum n fun j _ => pmass_nonneg μ j

theorem pmassZ_le_one (μ : ℝ≥0) (k : ℤ) : pmassZ μ k ≤ 1 := by
  unfold pmassZ; split_ifs
  · exact pmass_le_one μ _
  · exact zero_le_one

theorem real_singleton_eq_pmass (μ : ℝ≥0) (n : ℕ) : (poissonMeasure μ).real {n} = pmass μ n :=
  poissonMeasure_real_singleton μ n

theorem pmass_zero_mean (n : ℕ) : pmass 0 n = if n = 0 then 1 else 0 := by
  unfold pmass
  rcases n with _ | n
  · simp
  · simp

theorem summable_pmass_mul (μ : ℝ≥0) {f : ℕ → ℝ} {C : ℝ} (h : ∀ n, |f n| ≤ C) :
    Summable fun n => pmass μ n * f n :=
  Summable.of_norm_bounded ((summable_pmass μ).mul_right C) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pmass_nonneg μ n)]
    exact mul_le_mul_of_nonneg_left (h n) (pmass_nonneg μ n)

/-- The integral against `Po(μ)` as the series of Poisson masses (no integrability needed). -/
theorem integral_po (μ : ℝ≥0) (f : ℕ → ℝ) :
    ∫ n, f n ∂poissonMeasure μ = ∑' n, pmass μ n * f n := by
  rw [integral_poissonMeasure]
  rfl

theorem integral_po_zero (f : ℕ → ℝ) : ∫ n, f n ∂poissonMeasure 0 = f 0 := by
  rw [integral_po, tsum_eq_single 0]
  · simp [pmass_zero_mean]
  · intro n hn
    simp [pmass_zero_mean, hn]

/-- **Splitting of a Poisson count**: `Po(a + b)` is the law of `U + W` for independent
`U ~ Po(a)`, `W ~ Po(b)`. -/
theorem integral_po_add (a b : ℝ≥0) (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    ∫ n, g n ∂poissonMeasure (a + b) =
      ∫ u, ∫ w, g (u + w) ∂poissonMeasure b ∂poissonMeasure a := by
  rw [← poissonMeasure_conv_poissonMeasure]
  change ∫ n, g n ∂Measure.map (fun x : ℕ × ℕ => x.1 + x.2)
    ((poissonMeasure a).prod (poissonMeasure b)) = _
  rw [integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  exact integral_prod (fun z : ℕ × ℕ => g (z.1 + z.2))
    (integrable_bdd (X := ℕ × ℕ) fun z => hg (z.1 + z.2))

/-- The same splitting with the added count innermost on the left: `∫ g dPo(a + b) =
∫_w ∫_u g(u + w) dPo(a) dPo(b)`. -/
theorem integral_po_add' (a b : ℝ≥0) (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    ∫ n, g n ∂poissonMeasure (a + b) =
      ∫ w, ∫ u, g (u + w) ∂poissonMeasure a ∂poissonMeasure b := by
  rw [integral_po_add a b g hg]
  exact integral_swap_bdd (fun u w => g (u + w)) fun u w => hg (u + w)

/-! ### Distribution function and tail -/

/-- `P(Po(μ) ≤ k)`; `0` for `k < 0`. -/
def cdf (μ : ℝ≥0) (k : ℤ) : ℝ := ∫ n, (if (n : ℤ) ≤ k then (1 : ℝ) else 0) ∂poissonMeasure μ

/-- `P(Po(μ) ≥ m)`; `1` for `m ≤ 0`. -/
def sf (μ : ℝ≥0) (m : ℤ) : ℝ := ∫ n, (if m ≤ (n : ℤ) then (1 : ℝ) else 0) ∂poissonMeasure μ

theorem cdf_nonneg (μ : ℝ≥0) (k : ℤ) : 0 ≤ cdf μ k :=
  integral_nonneg fun n => by split_ifs <;> norm_num

theorem sf_nonneg (μ : ℝ≥0) (m : ℤ) : 0 ≤ sf μ m :=
  integral_nonneg fun n => by split_ifs <;> norm_num

theorem abs_cdf_le (μ : ℝ≥0) (k : ℤ) : |cdf μ k| ≤ 1 :=
  abs_integral_le fun n => abs_ite_le_one _

theorem abs_sf_le (μ : ℝ≥0) (m : ℤ) : |sf μ m| ≤ 1 :=
  abs_integral_le fun n => abs_ite_le_one _

theorem cdf_le_one (μ : ℝ≥0) (k : ℤ) : cdf μ k ≤ 1 := (le_abs_self _).trans (abs_cdf_le μ k)

theorem sf_le_one (μ : ℝ≥0) (m : ℤ) : sf μ m ≤ 1 := (le_abs_self _).trans (abs_sf_le μ m)

theorem cdf_mono (μ : ℝ≥0) {k k' : ℤ} (h : k ≤ k') : cdf μ k ≤ cdf μ k' :=
  integral_mono_bdd (fun n => abs_ite_le_one _) (fun n => abs_ite_le_one _) fun n => by
    split_ifs with h1 h2 <;> norm_num <;> omega

theorem sf_anti (μ : ℝ≥0) {m m' : ℤ} (h : m ≤ m') : sf μ m' ≤ sf μ m :=
  integral_mono_bdd (fun n => abs_ite_le_one _) (fun n => abs_ite_le_one _) fun n => by
    split_ifs with h1 h2 <;> norm_num <;> omega

theorem cdf_of_neg (μ : ℝ≥0) {k : ℤ} (hk : k < 0) : cdf μ k = 0 := by
  unfold cdf
  have : (fun n : ℕ => if (n : ℤ) ≤ k then (1 : ℝ) else 0) = fun _ => 0 := by
    funext n; rw [ite_eq_right]; omega
  rw [this, integral_zero]

theorem sf_of_nonpos (μ : ℝ≥0) {m : ℤ} (hm : m ≤ 0) : sf μ m = 1 := by
  unfold sf
  have : (fun n : ℕ => if m ≤ (n : ℤ) then (1 : ℝ) else 0) = fun _ => 1 := by
    funext n; rw [ite_eq_left]; omega
  rw [this, Harris.integral_const_prob]

/-- `P(Po(μ) ≤ k) = 1 - P(Po(μ) ≥ k + 1)`. -/
theorem cdf_eq_one_sub_sf (μ : ℝ≥0) (k : ℤ) : cdf μ k = 1 - sf μ (k + 1) := by
  unfold cdf sf
  have h1 : (fun n : ℕ => if (n : ℤ) ≤ k then (1 : ℝ) else 0) =
      fun n : ℕ => (1 : ℝ) - if k + 1 ≤ (n : ℤ) then (1 : ℝ) else 0 := by
    funext n; split_ifs <;> norm_num <;> omega
  rw [h1, integral_sub_bdd (C := 1) (D := 1) (fun _ => by simp) (fun n => abs_ite_le_one _),
    Harris.integral_const_prob]

/-- The point mass as a difference of tails: `P(Po(μ) ≥ m) - P(Po(μ) ≥ m + 1) = p_μ(m)`. -/
theorem sf_sub_sf_succ (μ : ℝ≥0) (m : ℤ) : sf μ m - sf μ (m + 1) = pmassZ μ m := by
  unfold sf
  rw [← integral_sub_bdd (fun n => abs_ite_le_one _) (fun n => abs_ite_le_one _), integral_po]
  by_cases hm : 0 ≤ m
  · rw [tsum_eq_single m.toNat]
    · rw [pmassZ, ite_eq_left hm]
      have h1 : m ≤ ((m.toNat : ℕ) : ℤ) := by omega
      have h2 : ¬ (m + 1 ≤ ((m.toNat : ℕ) : ℤ)) := by omega
      rw [ite_eq_left h1, ite_eq_right h2]; ring
    · intro n hn
      have : n ≠ m.toNat := hn
      split_ifs with h1 h2 <;> first | (exfalso; omega) | ring
  · rw [pmassZ, ite_eq_right hm]
    have : ∀ n : ℕ, pmass μ n * ((if m ≤ (n : ℤ) then (1 : ℝ) else 0) -
        if m + 1 ≤ (n : ℤ) then 1 else 0) = 0 := by
      intro n
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    simp only [this, tsum_zero]

/-- `P(Po(μ) ≤ k) - P(Po(μ) ≤ k - 1) = p_μ(k)`. -/
theorem cdf_sub_cdf_pred (μ : ℝ≥0) (k : ℤ) : cdf μ k - cdf μ (k - 1) = pmassZ μ k := by
  rw [cdf_eq_one_sub_sf, cdf_eq_one_sub_sf, sub_add_cancel, ← sf_sub_sf_succ]
  ring

theorem pmassZ_eq_zero_of_neg (μ : ℝ≥0) {k : ℤ} (hk : k < 0) : pmassZ μ k = 0 := by
  rw [pmassZ, ite_eq_right (by omega)]

/-- Splitting the mean of a distribution function: `P(U + W ≤ k) = E_W P(U ≤ k - W)`. -/
theorem cdf_add (a b : ℝ≥0) (k : ℤ) :
    cdf (a + b) k = ∫ w, cdf a (k - w) ∂poissonMeasure b := by
  unfold cdf
  rw [integral_po_add' a b _ fun n => abs_ite_le_one _]
  congr 1; funext w; congr 1; funext u
  push_cast
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- Splitting the mean of a tail: `P(U + W ≥ m) = E_W P(U ≥ m - W)`. -/
theorem sf_add (a b : ℝ≥0) (m : ℤ) :
    sf (a + b) m = ∫ w, sf a (m - w) ∂poissonMeasure b := by
  unfold sf
  rw [integral_po_add' a b _ fun n => abs_ite_le_one _]
  congr 1; funext w; congr 1; funext u
  push_cast
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- `P(Po(μ) ≥ m)` is nondecreasing in the mean. -/
theorem sf_mono_mean {a b : ℝ≥0} (hab : a ≤ b) (m : ℤ) : sf a m ≤ sf b m := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_tsub_cancel_of_le hab).symm⟩
  rw [sf_add]
  calc sf a m = ∫ _w, sf a m ∂poissonMeasure d := (Harris.integral_const_prob _).symm
    _ ≤ ∫ w, sf a (m - w) ∂poissonMeasure d :=
      integral_mono_bdd (fun _ => abs_sf_le a m) (fun w => abs_sf_le a _)
        fun w => sf_anti a (by omega)

/-- `P(Po(μ) ≤ k)` is nonincreasing in the mean. -/
theorem cdf_anti_mean {a b : ℝ≥0} (hab : a ≤ b) (k : ℤ) : cdf b k ≤ cdf a k := by
  rw [cdf_eq_one_sub_sf, cdf_eq_one_sub_sf]
  linarith [sf_mono_mean hab (k + 1)]

end

end TSPConstantL2.Overlap
