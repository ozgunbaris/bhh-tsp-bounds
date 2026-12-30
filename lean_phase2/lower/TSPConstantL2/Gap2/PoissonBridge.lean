/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.PoissonJ

/-!
# G12, integrand step: the product of three Poisson laws gives `Jexp`

`prodPoisson_eq_Jexp`: for means `a, b, U ≥ 0`,
`P(Y_a + Y_s ≥ m₂, Y_b + Y_s ≥ m₃) = Jexp m₂ m₃ a b U` under
`Poisson(a) ⊗ (Poisson(b) ⊗ Poisson(U))`. With `atomProb_two_counts` of `Gap2Prob/Atoms.lean`
(another agent) this gives `Jg = Jexp` at the atom areas `|B₂ \ B₃ \ O|`, `|B₃ \ B₂ \ O|`,
`|B₂ ∩ B₃ \ O|`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

theorem poisson_singleton (r : ℝ≥0) (n : ℕ) : poissonMeasure r {n} = ENNReal.ofReal (pw r n) := by
  rw [poissonMeasure_apply_eq_tsum, tsum_eq_single n fun m hm => indicator_of_notMem
    (by simpa using hm) _, indicator_of_mem (mem_singleton n)]
  rfl

theorem poisson_lt (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {y | y < n} = ENNReal.ofReal (∑ j ∈ Finset.range n, pw r j) := by
  have hs : {y : ℕ | y < n} = ↑(Finset.range n) := by ext y; simp
  rw [hs, ← sum_measure_singleton, ENNReal.ofReal_sum_of_nonneg fun j _ => pw_nonneg (NNReal.coe_nonneg r) j]
  exact Finset.sum_congr rfl fun j _ => poisson_singleton r j

theorem sum_pw_le_one' (r : ℝ≥0) (n : ℕ) : ∑ j ∈ Finset.range n, pw r j ≤ 1 :=
  sum_pw_le_one (NNReal.coe_nonneg r) _

theorem poisson_ge (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {y | n ≤ y} = ENNReal.ofReal (ptail n r) := by
  have hc : {y : ℕ | n ≤ y} = {y | y < n}ᶜ := by ext y; simp
  rw [hc, prob_compl_eq_one_sub (MeasurableSet.of_discrete), poisson_lt, ptail,
    ENNReal.ofReal_sub _ (Finset.sum_nonneg fun j _ => pw_nonneg (NNReal.coe_nonneg r) j), ENNReal.ofReal_one]

theorem poisson_add_ge (r : ℝ≥0) (m k : ℕ) :
    poissonMeasure r {y | m ≤ y + k} = ENNReal.ofReal (ptail (m - k) r) := by
  have hs : {y : ℕ | m ≤ y + k} = {y | m - k ≤ y} := by ext y; simp only [mem_ofPred_eq]; omega
  rw [hs, poisson_ge]

theorem ptail_nonneg (r : ℝ≥0) (m : ℕ) : 0 ≤ ptail m r := by
  unfold ptail; linarith [sum_pw_le_one' r m]

theorem ptail_zero (A : ℝ) : ptail 0 A = 1 := by simp [ptail]

/-- **The product of three Poisson laws gives `Jexp`.** -/
theorem prodPoisson_eq_Jexp (a b U : ℝ≥0) (m2 m3 : ℕ) :
    (((poissonMeasure a).prod ((poissonMeasure b).prod (poissonMeasure U)))
      {y | m2 ≤ y.1 + y.2.2 ∧ m3 ≤ y.2.1 + y.2.2}).toReal = Jexp m2 m3 a b U := by
  -- integrate out `y.1`, then `y.2.1`, conditionally on the shared count `k = y.2.2`
  have h1 : ((poissonMeasure a).prod ((poissonMeasure b).prod (poissonMeasure U)))
      {y | m2 ≤ y.1 + y.2.2 ∧ m3 ≤ y.2.1 + y.2.2} =
      ∫⁻ z, ENNReal.ofReal (ptail (m2 - z.2) a) * {z : ℕ × ℕ | m3 ≤ z.1 + z.2}.indicator 1 z
        ∂((poissonMeasure b).prod (poissonMeasure U)) := by
    rw [Measure.prod_apply_symm (MeasurableSet.of_discrete)]
    refine lintegral_congr fun z => ?_
    by_cases hz : m3 ≤ z.1 + z.2
    · rw [indicator_of_mem (show z ∈ {z : ℕ × ℕ | m3 ≤ z.1 + z.2} from hz), Pi.one_apply, mul_one,
        ← poisson_add_ge]
      congr 1
      ext y; simp [hz]
    · rw [indicator_of_notMem (show z ∉ {z : ℕ × ℕ | m3 ≤ z.1 + z.2} from hz), mul_zero]
      have : (fun x => (x, z)) ⁻¹' {y : ℕ × ℕ × ℕ | m2 ≤ y.1 + y.2.2 ∧ m3 ≤ y.2.1 + y.2.2} = ∅ := by
        ext y; simp [hz]
      rw [this, measure_empty]
  have h2 : ∫⁻ z, ENNReal.ofReal (ptail (m2 - z.2) a) * {z : ℕ × ℕ | m3 ≤ z.1 + z.2}.indicator 1 z
        ∂((poissonMeasure b).prod (poissonMeasure U)) =
      ∑' k, ENNReal.ofReal (ptail (m2 - k) a) * ENNReal.ofReal (ptail (m3 - k) b) *
        ENNReal.ofReal (pw U k) := by
    rw [lintegral_prod_symm _ (Measurable.of_discrete).aemeasurable, lintegral_countable']
    refine tsum_congr fun k => ?_
    rw [poisson_singleton]
    congr 1
    have : (fun y : ℕ => ENNReal.ofReal (ptail (m2 - (y, k).2) a) *
        {z : ℕ × ℕ | m3 ≤ z.1 + z.2}.indicator 1 (y, k)) =
        fun y => ENNReal.ofReal (ptail (m2 - k) a) * {y : ℕ | m3 ≤ y + k}.indicator 1 y := by
      funext y
      by_cases hy : m3 ≤ y + k
      · rw [indicator_of_mem (show (y, k) ∈ {z : ℕ × ℕ | m3 ≤ z.1 + z.2} from hy),
          indicator_of_mem (show y ∈ {y : ℕ | m3 ≤ y + k} from hy), Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem (show (y, k) ∉ {z : ℕ × ℕ | m3 ≤ z.1 + z.2} from hy),
          indicator_of_notMem (show y ∉ {y : ℕ | m3 ≤ y + k} from hy)]
    rw [this, lintegral_const_mul _ (Measurable.of_discrete), lintegral_indicator_one
      (MeasurableSet.of_discrete), poisson_add_ge]
  -- back to real numbers
  have hnn : ∀ k, 0 ≤ ptail (m2 - k) a * ptail (m3 - k) b * pw U k := fun k =>
    mul_nonneg (mul_nonneg (ptail_nonneg a _) (ptail_nonneg b _)) (pw_nonneg (NNReal.coe_nonneg U) k)
  have hsum : Summable fun k => ptail (m2 - k) a * ptail (m3 - k) b * pw U k := by
    refine Summable.of_nonneg_of_le hnn (fun k => ?_) (summable_pw (NNReal.coe_nonneg U))
    have h1 : ptail (m2 - k) a ≤ 1 := by unfold ptail; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m2 - k)) => pw_nonneg (NNReal.coe_nonneg a) j]
    have h2 : ptail (m3 - k) b ≤ 1 := by unfold ptail; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m3 - k)) => pw_nonneg (NNReal.coe_nonneg b) j]
    have := pw_nonneg (NNReal.coe_nonneg U) k
    have h3 : ptail (m2 - k) a * ptail (m3 - k) b ≤ 1 := by
      nlinarith [ptail_nonneg a (m2 - k), ptail_nonneg b (m3 - k)]
    nlinarith [ptail_nonneg a (m2 - k), ptail_nonneg b (m3 - k)]
  have h3 : ∑' k, ENNReal.ofReal (ptail (m2 - k) a) * ENNReal.ofReal (ptail (m3 - k) b) *
      ENNReal.ofReal (pw U k) =
      ENNReal.ofReal (∑' k, ptail (m2 - k) a * ptail (m3 - k) b * pw U k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (ptail_nonneg a _) (ptail_nonneg b _)),
      ENNReal.ofReal_mul (ptail_nonneg a _)]
  rw [h1, h2, h3, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  -- split the sum at `M = max m2 m3`
  set M := max m2 m3 with hM
  rw [← hsum.sum_add_tsum_nat_add M]
  have htail : ∀ k, ptail (m2 - (k + M)) a * ptail (m3 - (k + M)) b * pw U (k + M) = pw U (k + M) := by
    intro k
    rw [show m2 - (k + M) = 0 by omega, show m3 - (k + M) = 0 by omega, ptail_zero, ptail_zero]
    ring
  simp_rw [htail]
  have hU : ∑' k, pw U (k + M) = ptail M U := by
    have := (summable_pw (NNReal.coe_nonneg U)).sum_add_tsum_nat_add M
    rw [tsum_pw (NNReal.coe_nonneg U)] at this
    unfold ptail
    linarith
  rw [hU]
  unfold Jexp
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `prodPoisson_eq_Jexp` at the threshold `3` of `Jg`. -/
theorem prodPoisson_eq_JexpN (a b U : ℝ≥0) (n2 n3 : ℕ) :
    (((poissonMeasure a).prod ((poissonMeasure b).prod (poissonMeasure U)))
      {y | 3 ≤ y.1 + y.2.2 + n2 ∧ 3 ≤ y.2.1 + y.2.2 + n3}).toReal = JexpN n2 n3 a b U := by
  have hs : {y : ℕ × ℕ × ℕ | 3 ≤ y.1 + y.2.2 + n2 ∧ 3 ≤ y.2.1 + y.2.2 + n3} =
      {y | 3 - n2 ≤ y.1 + y.2.2 ∧ 3 - n3 ≤ y.2.1 + y.2.2} := by
    ext y; simp only [mem_ofPred_eq]; omega
  rw [hs]
  exact prodPoisson_eq_Jexp a b U _ _

/-- `Q(k, A) = 1 - ptail (3 - k) A` for `A ≥ 0`; its derivatives come from `hasDerivAt_ptail`. -/
theorem Qf_eq_ptail {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : Qf k A = 1 - ptail (3 - k) A := by
  have hs : {n : ℕ | n + k ≤ 2} = {n | n < 3 - k} := by ext n; simp only [mem_ofPred_eq]; omega
  have hc : ((A.toNNReal : ℝ)) = A := Real.coe_toNNReal _ hA
  unfold Qf
  rw [hs, poisson_lt, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun j _ => pw_nonneg (NNReal.coe_nonneg _) j), hc, ptail]
  ring

/-- `S(k, A) = ptail (3 - k) A` for `A ≥ 0`. -/
theorem Sf_eq_ptail {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : Sf k A = ptail (3 - k) A := by
  have hs : {n : ℕ | 3 ≤ n + k} = {n | 3 - k ≤ n} := by ext n; simp only [mem_ofPred_eq]; omega
  have hc : ((A.toNNReal : ℝ)) = A := Real.coe_toNNReal _ hA
  unfold Sf
  rw [hs, poisson_ge, ENNReal.toReal_ofReal (ptail_nonneg _ _), hc]

end Gap2

end

end TSPConstantL2
