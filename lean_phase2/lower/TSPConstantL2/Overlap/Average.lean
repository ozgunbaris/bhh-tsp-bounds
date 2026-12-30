/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.HarrisLoss

/-!
# Lemma O2: the `p₁` average and the two parts of the correction

Statement O2 of `lean_lower2/PLAN.md` Section 3.3 (Lemma O2 of `gap2/overlap/DESIGN_OVERLAP.md`,
Section 4.5 of the proof note).

For a far point `x` the quantities `A, σ, a₂, a₃, U, k₀, e, k₂', k₃'` do not depend on `p₁`; `p₁`
enters only through `a = 1{p₁ ∈ X}` and the pattern `i = (i₂, i₃) = (1{p₁ ∈ B₂}, 1{p₁ ∈ B₃})`,
with thresholds `K = 2 - k₀ - a`, `m₂ = m₂ᵉ - i₂`, `m₃ = m₃ᵉ - i₃` (`m₂ᵉ = 3 - k₂' - e₂`,
`m₃ᵉ = 3 - k₃' - e₃`). The `p₁` average is the finite mixture with the weights `P(a, i)`
(`π_i = P(0, i) + P(1, i)`, `f_i = P(1, i)`, `fc = ∑ f_i`). `p1_average_identity` is the identity

`∑_{a,i} P(a, i) Φ_{a,i}(ν) = L6_x - γ_cpl - γ_ovl`,

with `L6_x = Q(k₀, A) ∑ π_i J(e, i) - dQ_{k₀}(A) fc J(e, 00)` (the integrand of DESIGN Lemma 6),
`γ_cpl = dQ_{k₀}(A) [f₁₀ v₁₀ + f₀₁ v₀₁ + f₁₁ (v₁₀ + v₀₁ + v₁₁)]` and
`γ_ovl = ∑ P(a, i) [Φ_{a,i}(0) - Φ_{a,i}(ν)]`; `p1_average_le` adds the bound by the exact
probability `Φ_{a,i}(σ)` (Corollary O1), and both parts are `≥ 0`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-- `0` or `1`. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem bitZ_true : bitZ true = 1 := rfl
@[simp] theorem bitZ_false : bitZ false = 0 := rfl

/-- The membership pattern `(i₂, i₃)` of `p₁` in `(B₂, B₃)`. -/
abbrev Pat := Bool × Bool

/-- `Q(k, A) = P(Po(A) ≤ 2 - k)`. -/
def Qk (A : ℝ≥0) (k : ℤ) : ℝ := cdf A (2 - k)

/-- `dQ_k(A) = p_A(2 - k)` (`0` for `k ≥ 3`). -/
def dQk (A : ℝ≥0) (k : ℤ) : ℝ := pmassZ A (2 - k)

theorem Qk_succ (A : ℝ≥0) (k : ℤ) : Qk A (k + 1) = Qk A k - dQk A k := by
  unfold Qk dQk
  have h := cdf_sub_cdf_pred A (2 - k)
  rw [show 2 - (k + 1) = 2 - k - 1 by ring]
  linarith

theorem dQk_nonneg (A : ℝ≥0) (k : ℤ) : 0 ≤ dQk A k := pmassZ_nonneg A _

/-- `J(e, i) = J(m₂ᵉ - i₂, m₃ᵉ - i₃; a₂, a₃, U)`. -/
def Jpat (a2 a3 U : ℝ≥0) (m2e m3e : ℤ) (i : Pat) : ℝ :=
  Jf a2 a3 U (m2e - bitZ i.1) (m3e - bitZ i.2)

/-- `L6_x = Q(k₀, A) ∑_i π_i J(e, i) - dQ_{k₀}(A) fc J(e, 00)`, the integrand of DESIGN Lemma 6. -/
def L6 (k0 m2e m3e : ℤ) (A a2 a3 U : ℝ≥0) (π : Pat → ℝ) (fc : ℝ) : ℝ :=
  Qk A k0 * ∑ i, π i * Jpat a2 a3 U m2e m3e i - dQk A k0 * fc * Jf a2 a3 U m2e m3e

/-- The coupling part `γ_cpl = dQ_{k₀}(A) [f₁₀ v₁₀ + f₀₁ v₀₁ + f₁₁ (v₁₀ + v₀₁ + v₁₁)]`, the `v`'s at
`(m₂ᵉ, m₃ᵉ)` and means `(a₂, a₃, U)`. -/
def gammaCpl (k0 m2e m3e : ℤ) (A a2 a3 U : ℝ≥0) (f : Pat → ℝ) : ℝ :=
  dQk A k0 * (f (true, false) * v10 a2 a3 U m2e m3e + f (false, true) * v01 a2 a3 U m2e m3e +
    f (true, true) * (v10 a2 a3 U m2e m3e + v01 a2 a3 U m2e m3e + v11 a2 a3 U m2e m3e))

/-- `Φ_{a,i}(ν)`: the model with the thresholds of the memberships `(a, i)` of `p₁`. -/
def PhiAI (k0 m2e m3e : ℤ) (A a2 a3 U ν2 ν3 ν23 : ℝ≥0) (a : Bool) (i : Pat) : ℝ :=
  PhiNu (2 - k0 - bitZ a) (m2e - bitZ i.1) (m3e - bitZ i.2) A a2 a3 U ν2 ν3 ν23

/-- The overlap part `γ_ovl = ∑_{a,i} P(a, i) [Φ_{a,i}(0) - Φ_{a,i}(ν)]`. -/
def gammaOvl (k0 m2e m3e : ℤ) (A a2 a3 U ν2 ν3 ν23 : ℝ≥0) (P : Bool → Pat → ℝ) : ℝ :=
  ∑ a, ∑ i, P a i * (PhiAI k0 m2e m3e A a2 a3 U 0 0 0 a i -
    PhiAI k0 m2e m3e A a2 a3 U ν2 ν3 ν23 a i)

theorem PhiAI_zero (k0 m2e m3e : ℤ) (A a2 a3 U : ℝ≥0) (a : Bool) (i : Pat) :
    PhiAI k0 m2e m3e A a2 a3 U 0 0 0 a i = Qk A (k0 + bitZ a) * Jpat a2 a3 U m2e m3e i := by
  unfold PhiAI PhiNu Qk Jpat
  rw [show meansAt A a2 a3 U 0 0 0 = ⟨A, 0, 0, 0, a2, a3, U⟩ by simp [meansAt],
    Phi_zero_shared]
  congr 2; ring

/-- `∑_{a,i} P(a, i) Φ_{a,i}(0) = L6_x - γ_cpl` (the coupling part of Lemma O2). -/
theorem p1_average_zero (k0 m2e m3e : ℤ) (A a2 a3 U : ℝ≥0) (P : Bool → Pat → ℝ) :
    ∑ a, ∑ i, P a i * PhiAI k0 m2e m3e A a2 a3 U 0 0 0 a i =
      L6 k0 m2e m3e A a2 a3 U (fun i => P false i + P true i) (∑ i, P true i) -
        gammaCpl k0 m2e m3e A a2 a3 U (P true) := by
  simp only [PhiAI_zero, L6, gammaCpl, Jpat, Fintype.sum_bool, Fintype.sum_prod_type,
    bitZ_true, bitZ_false, sub_zero, add_zero]
  have e10 : Jf a2 a3 U (m2e - 1) m3e = Jf a2 a3 U m2e m3e + v10 a2 a3 U m2e m3e := by
    unfold v10; ring
  have e01 : Jf a2 a3 U m2e (m3e - 1) = Jf a2 a3 U m2e m3e + v01 a2 a3 U m2e m3e := by
    unfold v01; ring
  have e11 := Jf_pred_pred a2 a3 U m2e m3e
  have q := Qk_succ A k0
  rw [e10, e01, show Jf a2 a3 U (m2e - 1) (m3e - 1) = Jf a2 a3 U m2e m3e +
    (v10 a2 a3 U m2e m3e + v01 a2 a3 U m2e m3e + v11 a2 a3 U m2e m3e) by linarith, q]
  ring

/-- **Lemma O2 (identity)**: `∑_{a,i} P(a, i) Φ_{a,i}(ν) = L6_x - γ_cpl - γ_ovl`. -/
theorem p1_average_identity (k0 m2e m3e : ℤ) (A a2 a3 U ν2 ν3 ν23 : ℝ≥0)
    (P : Bool → Pat → ℝ) :
    ∑ a, ∑ i, P a i * PhiAI k0 m2e m3e A a2 a3 U ν2 ν3 ν23 a i =
      L6 k0 m2e m3e A a2 a3 U (fun i => P false i + P true i) (∑ i, P true i) -
        gammaCpl k0 m2e m3e A a2 a3 U (P true) - gammaOvl k0 m2e m3e A a2 a3 U ν2 ν3 ν23 P := by
  rw [← p1_average_zero, gammaOvl]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem gammaCpl_nonneg (k0 m2e m3e : ℤ) (A a2 a3 U : ℝ≥0) {f : Pat → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ gammaCpl k0 m2e m3e A a2 a3 U f := by
  unfold gammaCpl
  have h10 := v10_nonneg a2 a3 U m2e m3e
  have h01 := v01_nonneg a2 a3 U m2e m3e
  have h11 := v11_nonneg a2 a3 U m2e m3e
  refine mul_nonneg (dQk_nonneg A k0) ?_
  have := hf (true, false); have := hf (false, true); have := hf (true, true)
  positivity

/-- `γ_ovl ≥ 0` (Corollary O1 for every `(a, i)`). -/
theorem gammaOvl_nonneg (k0 m2e m3e : ℤ) {A a2 a3 U ν2 ν3 ν23 : ℝ≥0} (hA : ν2 + ν3 + ν23 ≤ A)
    (h2 : ν2 ≤ a2) (h3 : ν3 ≤ a3) (h23 : ν23 ≤ U) {P : Bool → Pat → ℝ} (hP : ∀ a i, 0 ≤ P a i) :
    0 ≤ gammaOvl k0 m2e m3e A a2 a3 U ν2 ν3 ν23 P := by
  unfold gammaOvl PhiAI
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => mul_nonneg (hP a i) ?_
  have := (overlap_chain (2 - k0 - bitZ a) (m2e - bitZ i.1) (m3e - bitZ i.2) hA h2 h3 h23
    le_rfl le_rfl le_rfl).2.1
  linarith

/-- **Lemma O2 (bound)**: with `0 ≤ ν ≤ σ` and nonnegative weights, the `p₁` average of the exact
probabilities `Φ_{a,i}(σ) = P(x bad, E₂, E₃ | F, x)` is at most `L6_x - γ_cpl - γ_ovl`, and
`γ_cpl, γ_ovl ≥ 0`. -/
theorem p1_average_le (k0 m2e m3e : ℤ) {A a2 a3 U σ2 σ3 σ23 ν2 ν3 ν23 : ℝ≥0}
    (hA : σ2 + σ3 + σ23 ≤ A) (h2 : σ2 ≤ a2) (h3 : σ3 ≤ a3) (h23 : σ23 ≤ U)
    (hν2 : ν2 ≤ σ2) (hν3 : ν3 ≤ σ3) (hν23 : ν23 ≤ σ23) {P : Bool → Pat → ℝ}
    (hP : ∀ a i, 0 ≤ P a i) :
    ∑ a, ∑ i, P a i * PhiAI k0 m2e m3e A a2 a3 U σ2 σ3 σ23 a i ≤
      L6 k0 m2e m3e A a2 a3 U (fun i => P false i + P true i) (∑ i, P true i) -
        gammaCpl k0 m2e m3e A a2 a3 U (P true) - gammaOvl k0 m2e m3e A a2 a3 U ν2 ν3 ν23 P ∧
      0 ≤ gammaCpl k0 m2e m3e A a2 a3 U (P true) ∧
      0 ≤ gammaOvl k0 m2e m3e A a2 a3 U ν2 ν3 ν23 P := by
  have hAν : ν2 + ν3 + ν23 ≤ A := le_trans (add_le_add (add_le_add hν2 hν3) hν23) hA
  refine ⟨?_, gammaCpl_nonneg _ _ _ _ _ _ _ fun i => hP true i,
    gammaOvl_nonneg _ _ _ hAν (hν2.trans h2) (hν3.trans h3) (hν23.trans h23) hP⟩
  rw [← p1_average_identity]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hP a i)
  exact (overlap_chain (2 - k0 - bitZ a) (m2e - bitZ i.1) (m3e - bitZ i.2) hA h2 h3 h23
    hν2 hν3 hν23).1

end

end TSPConstantL2.Overlap
