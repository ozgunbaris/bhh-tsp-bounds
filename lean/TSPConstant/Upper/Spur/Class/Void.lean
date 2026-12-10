/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.OKeefe.Upper.PoissonRenewal


/-!
# Void probabilities of a Poisson number of uniform points

Owned by WP-U6a, helper of `Upper/Spur/Class` (Lemma 9.13(a), `ub:lem:spurclass`): a Poisson
number of i.i.d. uniform points of a rectangle `D` misses a subset `U` with probability
`exp(-area U)`, the formula behind `P(J_n > j | C) = 1 - R_j(ρ_n)` of (9.5).

* `hasSum_poissonProb_mul_pow`, `tsum_ofReal_poissonProb_mul_pow`:
  `∑_k P(Poisson(A) = k) (1 - u/A)^k = exp(-u)`.
* `pi_cond_avoid`: `k` independent uniform points of `D` all miss `U ⊆ D` with probability
  `(1 - |U|/|D|)^k`.
* `tsum_poissonProb_void`: a Poisson(`λ`) number of i.i.d. points with any law `ν` misses `U`
  with probability `exp(-λ ν(U))`.
-/

open MeasureTheory ProbabilityTheory Set

namespace TSPConstant.WP_U6a

noncomputable section

open BHHBounds.Upper (poissonProb)

/-- The void probability of a Poisson number of i.i.d. uniform points (Lemma 9.13(a), first
step): if each of the `k` points misses a set with probability `1 - u/A`, and `k` is Poisson
with mean `A`, no point falls into the set with probability `exp(-u)`. -/
theorem hasSum_poissonProb_mul_pow {A : ℝ} (hA : A ≠ 0) (u : ℝ) :
    HasSum (fun k : ℕ => poissonProb A k * (1 - u / A) ^ k) (Real.exp (-u)) := by
  have hexp : HasSum (fun k : ℕ => (A - u) ^ k / (k.factorial : ℝ)) (Real.exp (A - u)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (A - u)
  have h := hexp.mul_left (Real.exp (-A))
  have h1 : Real.exp (-A) * Real.exp (A - u) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1] at h
  refine h.congr_fun fun k => ?_
  unfold poissonProb
  have : A ^ k * (1 - u / A) ^ k = (A - u) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  rw [← this]
  ring

/-- The same identity in `ℝ≥0∞`, for `u ≤ A`. -/
theorem tsum_ofReal_poissonProb_mul_pow {A u : ℝ} (hA : 0 < A) (huA : u ≤ A) :
    ∑' k : ℕ, ENNReal.ofReal (poissonProb A k * (1 - u / A) ^ k) =
      ENNReal.ofReal (Real.exp (-u)) := by
  have hnn : ∀ k : ℕ, 0 ≤ poissonProb A k * (1 - u / A) ^ k := fun k =>
    mul_nonneg (BHHBounds.Upper.poissonProb_nonneg hA.le k)
      (pow_nonneg (by rw [sub_nonneg, div_le_one hA]; exact huA) k)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hasSum_poissonProb_mul_pow hA.ne' u).summable,
    (hasSum_poissonProb_mul_pow hA.ne' u).tsum_eq]

open ProbabilityTheory in
/-- The probability that `k` independent uniform points of `D` all miss `U ⊆ D` is
`(1 - |U|/|D|)^k`. -/
theorem pi_cond_avoid {D U : Set BHHBounds.Pt} (hD : MeasurableSet D) (hU : MeasurableSet U)
    (hUD : U ⊆ D) (h0 : volume D ≠ 0) (htop : volume D ≠ ⊤) (k : ℕ) :
    (Measure.pi fun _ : Fin k => cond volume D) (Set.pi Set.univ fun _ => Uᶜ) =
      ENNReal.ofReal ((1 - (volume U).toReal / (volume D).toReal) ^ k) := by
  have : IsProbabilityMeasure (cond volume D) := cond_isProbabilityMeasure_of_finite h0 htop
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prob_compl_eq_one_sub (μ := cond volume D) hU, cond_apply hD, Set.inter_eq_right.mpr hUD]
  have hUtop : volume U ≠ ⊤ := ne_top_of_le_ne_top htop (measure_mono hUD)
  rw [ENNReal.ofReal_pow (by
      rw [sub_nonneg, div_le_one (ENNReal.toReal_pos h0 htop)]
      exact ENNReal.toReal_mono htop (measure_mono hUD))]
  congr 1
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal hUtop,
    ENNReal.ofReal_toReal htop, ENNReal.div_eq_inv_mul]

/-- The void probability of a Poisson number of i.i.d. points with any law `ν` (Lemma 9.13(a)):
a Poisson(`lam`) number of independent points with law `ν` misses the set `U` with probability
`exp(-lam ν(U))`. -/
theorem tsum_poissonProb_void {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {U : Set α} (hU : MeasurableSet U) {lam : ℝ} (hlam : 0 < lam) :
    ∑' k : ℕ, ENNReal.ofReal (poissonProb lam k) *
        (Measure.pi fun _ : Fin k => ν) (Set.pi Set.univ fun _ => Uᶜ) =
      ENNReal.ofReal (Real.exp (-(lam * (ν U).toReal))) := by
  have hp1 : (ν U).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν) (s := U))
  have hp0 : 0 ≤ (ν U).toReal := ENNReal.toReal_nonneg
  have hterm : ∀ k : ℕ, ENNReal.ofReal (poissonProb lam k) *
      (Measure.pi fun _ : Fin k => ν) (Set.pi Set.univ fun _ => Uᶜ) =
      ENNReal.ofReal (poissonProb lam k * (1 - lam * (ν U).toReal / lam) ^ k) := by
    intro k
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prob_compl_eq_one_sub hU, mul_div_cancel_left₀ _ hlam.ne',
      ENNReal.ofReal_mul (BHHBounds.Upper.poissonProb_nonneg hlam.le _),
      ENNReal.ofReal_pow (sub_nonneg.mpr hp1), ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [tsum_congr hterm]
  exact tsum_ofReal_poissonProb_mul_pow hlam (by nlinarith)

end

end TSPConstant.WP_U6a
