/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Basic

/-!
# Lemma O1: the Chebyshev step for one shared Poisson atom with its exact remainder

Statement O1 of `lean_lower2/PLAN.md` Section 3.3, Lemma O1 of `gap2/overlap/DESIGN_OVERLAP.md`
(Section 4.4 of `paper/proof_note_lower_06690_v2.md`). For `W, W', W''` independent `Po(ε)` and
bounded `φ, ψ`:

`E[φ(W')] E[ψ(W'')] - E[φ(W) ψ(W)] = ∑_{0 ≤ w < w'} p_ε(w) p_ε(w') (φ(w) - φ(w')) (ψ(w') - ψ(w))`,

and the remainder is `≥ 0` when `φ` is nonincreasing and `ψ` nondecreasing (`chebRem_nonneg`). The
second case of the lemma (both nondecreasing) is `cheb_identity` applied to `-φ`
(`cheb_identity_mono`). `cheb_identity_avg` is the form with the other counts `Y` averaged out
(any probability law on a discrete space).

Proof (as in the design): `E[φ(W')] E[ψ(W'')] - E[φ(W) ψ(W)] = ∑_{w,w'} p p' φ(w) (ψ(w') - ψ(w))`;
the sum is unchanged under the exchange of `w` and `w'`, and the symmetrized summand equals the
symmetrization of the summand of the remainder, which vanishes on the diagonal.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-- The inner sum of the remainder at `w'`: `∑_{w < w'} p(w) p(w') (φ w - φ w') (ψ w' - ψ w)`. -/
def chebTerm (ε : ℝ≥0) (φ ψ : ℕ → ℝ) (w' : ℕ) : ℝ :=
  ∑ w ∈ Finset.range w', pmass ε w * pmass ε w' * ((φ w - φ w') * (ψ w' - ψ w))

/-- The exact remainder of Lemma O1: `∑_{0 ≤ w < w'} p(w) p(w') (φ w - φ w') (ψ w' - ψ w)`. -/
def chebRem (ε : ℝ≥0) (φ ψ : ℕ → ℝ) : ℝ := ∑' w', chebTerm ε φ ψ w'

theorem summable_pp (ε : ℝ≥0) : Summable fun z : ℕ × ℕ => pmass ε z.1 * pmass ε z.2 :=
  (summable_pmass ε).mul_of_nonneg (summable_pmass ε) (fun n => pmass_nonneg ε n)
    (fun n => pmass_nonneg ε n)

theorem summable_of_le_pp (ε : ℝ≥0) {F : ℕ × ℕ → ℝ} (K : ℝ)
    (h : ∀ z, |F z| ≤ K * (pmass ε z.1 * pmass ε z.2)) : Summable F :=
  Summable.of_norm_bounded ((summable_pp ε).mul_left K) fun z => by
    rw [Real.norm_eq_abs]; exact h z

theorem abs_sub_le_of {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) : |a - b| ≤ 2 * C := by
  rw [abs_le] at *; constructor <;> linarith

theorem abs_chebTerm_le (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) (w' : ℕ) : |chebTerm ε φ ψ w'| ≤ 4 * C * D * pmass ε w' := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hψ 0)
  unfold chebTerm
  calc |∑ w ∈ Finset.range w', pmass ε w * pmass ε w' * ((φ w - φ w') * (ψ w' - ψ w))|
      ≤ ∑ w ∈ Finset.range w', |pmass ε w * pmass ε w' * ((φ w - φ w') * (ψ w' - ψ w))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ Finset.range w', pmass ε w * (4 * C * D * pmass ε w') := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pmass_nonneg ε w),
          abs_of_nonneg (pmass_nonneg ε w')]
        have h1 := abs_sub_le_of (hφ w) (hφ w')
        have h2 := abs_sub_le_of (hψ w') (hψ w)
        have h3 : |φ w - φ w'| * |ψ w' - ψ w| ≤ (2 * C) * (2 * D) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
        have hp := pmass_nonneg ε w
        have hp' := pmass_nonneg ε w'
        nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hp hp')]
    _ = (∑ w ∈ Finset.range w', pmass ε w) * (4 * C * D * pmass ε w') :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (4 * C * D * pmass ε w') := by
        refine mul_le_mul_of_nonneg_right ?_ (by have := pmass_nonneg ε w'; positivity)
        rw [← tsum_pmass ε]
        exact (summable_pmass ε).sum_le_tsum _ fun j _ => pmass_nonneg ε j
    _ = 4 * C * D * pmass ε w' := one_mul _

theorem summable_chebTerm (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) : Summable (chebTerm ε φ ψ) :=
  Summable.of_norm_bounded ((summable_pmass ε).mul_left (4 * C * D)) fun w' => by
    rw [Real.norm_eq_abs]; exact abs_chebTerm_le ε hφ hψ w'

/-- **Lemma O1 (pointwise form)**: for independent `W, W', W'' ~ Po(ε)` and bounded `φ, ψ`,
`E φ(W') E ψ(W'') - E φ(W) ψ(W)` equals the exact remainder `chebRem`. -/
theorem cheb_identity (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) :
    (∫ w, φ w ∂poissonMeasure ε) * (∫ w, ψ w ∂poissonMeasure ε) -
        ∫ w, φ w * ψ w ∂poissonMeasure ε = chebRem ε φ ψ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hψ 0)
  set p := pmass ε with hp
  have p0 : ∀ n, 0 ≤ p n := pmass_nonneg ε
  rw [integral_po, integral_po, integral_po]
  -- norms of the one-variable series
  have sφ : Summable fun n => ‖p n * φ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_pmass ε).mul_right C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p0 n)]
    exact mul_le_mul_of_nonneg_left (hφ n) (p0 n)
  have sψ : Summable fun n => ‖p n * ψ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_pmass ε).mul_right D)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p0 n)]
    exact mul_le_mul_of_nonneg_left (hψ n) (p0 n)
  have sφψ : Summable fun n => ‖p n * (φ n * ψ n)‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_pmass ε).mul_right (C * D))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p0 n), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hφ n) (hψ n) (abs_nonneg _) hC) (p0 n)
  have s1 : Summable fun n => ‖p n‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (p0 _)] using summable_pmass ε
  -- products of series as series over pairs
  have e1 : (∑' n, p n * φ n) * (∑' n, p n * ψ n) =
      ∑' z : ℕ × ℕ, p z.1 * φ z.1 * (p z.2 * ψ z.2) := tsum_mul_tsum_of_summable_norm sφ sψ
  have e2 : ∑' n, p n * (φ n * ψ n) = ∑' z : ℕ × ℕ, p z.1 * (φ z.1 * ψ z.1) * p z.2 := by
    rw [tsum_mul_tsum_of_summable_norm sφψ s1 |>.symm]
    have : ∑' n, p n = 1 := tsum_pmass ε
    rw [this, mul_one]
  set G : ℕ × ℕ → ℝ := fun z => p z.1 * p z.2 * (φ z.1 * (ψ z.2 - ψ z.1)) with hG
  set H : ℕ × ℕ → ℝ := fun z => if z.1 < z.2 then
    p z.1 * p z.2 * ((φ z.1 - φ z.2) * (ψ z.2 - ψ z.1)) else 0 with hH
  have bG : ∀ z, |G z| ≤ (C * (2 * D)) * (p z.1 * p z.2) := by
    intro z
    rw [hG, abs_mul, abs_of_nonneg (mul_nonneg (p0 _) (p0 _)), abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hφ _) (abs_sub_le_of (hψ _) (hψ _)) (abs_nonneg _) hC)
      (mul_nonneg (p0 _) (p0 _))
  have bH : ∀ z, |H z| ≤ ((2 * C) * (2 * D)) * (p z.1 * p z.2) := by
    intro z
    simp only [hH]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (p0 _) (p0 _)), abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (abs_sub_le_of (hφ _) (hφ _)) (abs_sub_le_of (hψ _) (hψ _)) (abs_nonneg _)
          (by linarith)) (mul_nonneg (p0 _) (p0 _))
    · rw [abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg (p0 _) (p0 _))
  have sG : Summable G := summable_of_le_pp ε _ bG
  have sH : Summable H := summable_of_le_pp ε _ bH
  have sGs : Summable fun z => G (Prod.swap z) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 sG
  have sHs : Summable fun z => H (Prod.swap z) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 sH
  have hGswap : ∑' z, G (Prod.swap z) = ∑' z, G z := (Equiv.prodComm ℕ ℕ).tsum_eq G
  have hHswap : ∑' z, H (Prod.swap z) = ∑' z, H z := (Equiv.prodComm ℕ ℕ).tsum_eq H
  -- the left side as the series of `G`
  have hL : (∑' n, p n * φ n) * (∑' n, p n * ψ n) - ∑' n, p n * (φ n * ψ n) = ∑' z, G z := by
    rw [e1, e2]
    have sA : Summable fun z : ℕ × ℕ => p z.1 * φ z.1 * (p z.2 * ψ z.2) :=
      summable_of_le_pp ε (C * D) fun z => by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (p0 _), abs_of_nonneg (p0 _)]
        have := mul_le_mul (hφ z.1) (hψ z.2) (abs_nonneg _) hC
        nlinarith [mul_nonneg (p0 z.1) (p0 z.2), abs_nonneg (φ z.1), abs_nonneg (ψ z.2)]
    have sB : Summable fun z : ℕ × ℕ => p z.1 * (φ z.1 * ψ z.1) * p z.2 :=
      summable_of_le_pp ε (C * D) fun z => by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (p0 _), abs_of_nonneg (p0 _)]
        have := mul_le_mul (hφ z.1) (hψ z.1) (abs_nonneg _) hC
        nlinarith [mul_nonneg (p0 z.1) (p0 z.2), abs_nonneg (φ z.1), abs_nonneg (ψ z.1)]
    rw [← sA.tsum_sub sB]
    congr 1; funext z; rw [hG]; ring
  -- symmetrization
  have hsym : ∀ z, G z + G (Prod.swap z) = H z + H (Prod.swap z) := by
    intro z
    obtain ⟨a, b⟩ := z
    simp only [hG, hH, Prod.swap_prod_mk]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [ite_eq_left hab, ite_eq_right (by omega)]; ring
    · simp
    · rw [ite_eq_right (by omega), ite_eq_left hab]; ring
  have hGH : ∑' z, G z = ∑' z, H z := by
    have h2 : 2 * ∑' z, G z = 2 * ∑' z, H z := by
      calc 2 * ∑' z, G z = ∑' z, G z + ∑' z, G (Prod.swap z) := by rw [hGswap]; ring
        _ = ∑' z, (G z + G (Prod.swap z)) := (sG.tsum_add sGs).symm
        _ = ∑' z, (H z + H (Prod.swap z)) := by simp only [hsym]
        _ = ∑' z, H z + ∑' z, H (Prod.swap z) := sH.tsum_add sHs
        _ = 2 * ∑' z, H z := by rw [hHswap]; ring
    linarith
  -- the series of `H` as the iterated series with `w'` outside
  have hHit : ∑' z, H z = chebRem ε φ ψ := by
    rw [← hHswap, sHs.tsum_prod]
    unfold chebRem
    congr 1; funext w'
    rw [tsum_eq_sum (s := Finset.range w')]
    · unfold chebTerm
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [hH, Prod.swap_prod_mk]
      rw [ite_eq_left (Finset.mem_range.1 hw)]
    · intro w hw
      simp only [hH, Prod.swap_prod_mk]
      rw [ite_eq_right (by simpa using hw)]
  rw [hL, hGH, hHit]

/-- The remainder is nonnegative when `φ` is nonincreasing and `ψ` nondecreasing. -/
theorem chebTerm_nonneg (ε : ℝ≥0) {φ ψ : ℕ → ℝ} (hφ : Antitone φ) (hψ : Monotone ψ) (w' : ℕ) :
    0 ≤ chebTerm ε φ ψ w' := by
  unfold chebTerm
  refine Finset.sum_nonneg fun w hw => ?_
  have hlt : w ≤ w' := (Finset.mem_range.1 hw).le
  exact mul_nonneg (mul_nonneg (pmass_nonneg ε w) (pmass_nonneg ε w'))
    (mul_nonneg (sub_nonneg.2 (hφ hlt)) (sub_nonneg.2 (hψ hlt)))

theorem chebRem_nonneg (ε : ℝ≥0) {φ ψ : ℕ → ℝ} (hφ : Antitone φ) (hψ : Monotone ψ) :
    0 ≤ chebRem ε φ ψ :=
  tsum_nonneg fun w' => chebTerm_nonneg ε hφ hψ w'

/-- **Lemma O1, first case**: `E[φ(W) ψ(W)] ≤ E[φ(W')] E[ψ(W'')]` for `φ` nonincreasing and `ψ`
nondecreasing, with the exact remainder. -/
theorem cheb_le (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C) (hψ : ∀ n, |ψ n| ≤ D)
    (hφa : Antitone φ) (hψm : Monotone ψ) :
    ∫ w, φ w * ψ w ∂poissonMeasure ε ≤
      (∫ w, φ w ∂poissonMeasure ε) * (∫ w, ψ w ∂poissonMeasure ε) := by
  have := cheb_identity ε hφ hψ
  have := chebRem_nonneg ε hφa hψm
  linarith

/-- **Lemma O1, second case**: for `φ, ψ` both nondecreasing,
`E[φ(W) ψ(W)] - E[φ(W')] E[ψ(W'')] = ∑_{w < w'} p p' (φ w' - φ w) (ψ w' - ψ w) ≥ 0`. -/
theorem cheb_identity_mono (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) :
    ∫ w, φ w * ψ w ∂poissonMeasure ε -
        (∫ w, φ w ∂poissonMeasure ε) * (∫ w, ψ w ∂poissonMeasure ε) =
      chebRem ε (fun n => -φ n) ψ := by
  have h := cheb_identity ε (φ := fun n => -φ n) (C := C) (fun n => by rw [abs_neg]; exact hφ n)
    hψ
  simp only [integral_neg, neg_mul] at h
  linarith

theorem chebRem_neg_nonneg (ε : ℝ≥0) {φ ψ : ℕ → ℝ} (hφ : Monotone φ) (hψ : Monotone ψ) :
    0 ≤ chebRem ε (fun n => -φ n) ψ :=
  chebRem_nonneg ε (fun _ _ h => neg_le_neg (hφ h)) hψ

/-- A finite part of the remainder is at most the remainder (all terms `≥ 0`). -/
theorem sum_chebTerm_le (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) (hφa : Antitone φ) (hψm : Monotone ψ) (s : Finset ℕ) :
    ∑ w' ∈ s, chebTerm ε φ ψ w' ≤ chebRem ε φ ψ :=
  (summable_chebTerm ε hφ hψ).sum_le_tsum s fun w' _ => chebTerm_nonneg ε hφa hψm w'

/-- `|chebRem| ≤ 4 C D`. -/
theorem abs_chebRem_le (ε : ℝ≥0) {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) : |chebRem ε φ ψ| ≤ 4 * C * D := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hψ 0)
  rw [← cheb_identity ε hφ hψ]
  have h1 := abs_integral_le (μ := poissonMeasure ε) hφ
  have h2 := abs_integral_le (μ := poissonMeasure ε) hψ
  have h3 := abs_integral_le (μ := poissonMeasure ε) (f := fun w => φ w * ψ w) fun n => by
    rw [abs_mul]; exact mul_le_mul (hφ n) (hψ n) (abs_nonneg _) hC
  have h4 : |(∫ w, φ w ∂poissonMeasure ε) * ∫ w, ψ w ∂poissonMeasure ε| ≤ C * D := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hC
  calc _ ≤ |(∫ w, φ w ∂poissonMeasure ε) * ∫ w, ψ w ∂poissonMeasure ε| +
        |∫ w, φ w * ψ w ∂poissonMeasure ε| := abs_sub _ _
    _ ≤ C * D + C * D := add_le_add h4 h3
    _ ≤ 4 * C * D := by nlinarith [mul_nonneg hC hD]

/-- **Lemma O1 with the other counts averaged out**: for a probability law `ν` of the other counts
`Y` on a discrete space and `φ(·, y)` nonincreasing, `ψ(·, y)` nondecreasing,
`E[φ(W', Y) ψ(W'', Y)] - E[φ(W, Y) ψ(W, Y)] = E_Y[remainder] ≥ 0`. -/
theorem cheb_identity_avg {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (ε : ℝ≥0) {φ ψ : ℕ → Ω → ℝ} {C D : ℝ}
    (hφ : ∀ n y, |φ n y| ≤ C) (hψ : ∀ n y, |ψ n y| ≤ D) :
    ∫ y, (∫ w, φ w y ∂poissonMeasure ε) * (∫ w, ψ w y ∂poissonMeasure ε) ∂ν -
        ∫ y, ∫ w, φ w y * ψ w y ∂poissonMeasure ε ∂ν =
      ∫ y, chebRem ε (fun n => φ n y) (fun n => ψ n y) ∂ν := by
  obtain ⟨y0⟩ := nonempty_of_isProbabilityMeasure ν
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 0 y0)
  have b1 : ∀ y, |(∫ w, φ w y ∂poissonMeasure ε) * (∫ w, ψ w y ∂poissonMeasure ε)| ≤ C * D :=
    fun y => by
      rw [abs_mul]
      exact mul_le_mul (abs_integral_le fun n => hφ n y) (abs_integral_le fun n => hψ n y)
        (abs_nonneg _) hC
  have b2 : ∀ y, |∫ w, φ w y * ψ w y ∂poissonMeasure ε| ≤ C * D := fun y =>
    abs_integral_le fun n => by rw [abs_mul]; exact mul_le_mul (hφ n y) (hψ n y) (abs_nonneg _) hC
  rw [← integral_sub (integrable_bdd b1) (integrable_bdd b2)]
  congr 1; funext y
  exact cheb_identity ε (fun n => hφ n y) (fun n => hψ n y)

theorem cheb_avg_nonneg {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (ε : ℝ≥0) {φ ψ : ℕ → Ω → ℝ}
    (hφa : ∀ y, Antitone fun n => φ n y) (hψm : ∀ y, Monotone fun n => ψ n y) :
    0 ≤ ∫ y, chebRem ε (fun n => φ n y) (fun n => ψ n y) ∂ν :=
  integral_nonneg fun y => chebRem_nonneg ε (hφa y) (hψm y)

end

end TSPConstantL2.Overlap
