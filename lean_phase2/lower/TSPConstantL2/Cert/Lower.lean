/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Lower.Assembly

/-!
# Combination lemmas of phase 2 with one bound per term (`lean_lower2/PLAN.md` Sections 2.2, 2.3)

Copies of the phase-1 `TSPConstant.WP_N10c.eventually_lower_B5_of_bounds`
(`TSPConstant/Cert/Lower.lean`): from an upper bound of `J`, lower bounds of `T`, `T₂`, `T₃` (the
phase-1 term theorems of `B₃`) and lower bounds of the other terms, every constant `t` at most the
sum of the bound (5.5) of the proof note satisfies `t - ε ≤ E L_n/√n` for all large `n`. The
generated combinations of the large instances (`TSPMainL2`) and of the CI instance
(`TSPMainSmallL2`) call these lemmas, as `m06656_eventually` calls the phase-1 lemma.

* `eventually_lower_B5G_of_bounds`: milestone 0.6682 (or 0.6681), the gap data of phase 2 with the
  phase-1 `M` and `W`;
* `eventually_lower_B5C_of_bounds`: 0.6690 (or 0.6689), the gap data, the claim cells and `W_C`.
-/

open Filter

namespace TSPConstantL2

open TSPConstant

/-- **Milestone combination** (PLAN Section 2.3): `eventually_lower_B5_of_bounds` with the gap
data of phase 2. -/
theorem eventually_lower_B5G_of_bounds {Jb Tb T2b T3b Ab Mb Wb t : ℝ}
    (hJ : J_def kappa0 c0 ≤ Jb) (hT : ∃ C : TCells kappa0 c0, Tb ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, T2b ≤ C.value) (hT3 : ∃ C : T3Cells kappa0 c0, T3b ≤ C.value)
    (hA : ∃ A : GapData2 kappa0 c0, Ab ≤ A.value) (hM : ∃ C : MCells kappa0 c0, Mb ≤ C.value)
    (hW : Wb ≤ W_def kappa0 c0)
    (ht : t ≤ 15 / 8 * kappa0 + c0 - Jb / 2 + Tb + T2b + T3b + Ab + Mb + Wb) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cM, hcM⟩ := hM
  intro ε hε
  filter_upwards [eventually_lower_B5G kappa0_pos kappa0_lt_one c0_neg cT cT2 cT3 cA cM ε hε]
    with n hn
  linarith

/-- **Combination of the phase-2 bound** (PLAN Section 2.2): `eventually_lower_B5_of_bounds` with
the gap data, the claim cells and `W_C` in place of `GapData`, `MCells` and `W`. -/
theorem eventually_lower_B5C_of_bounds {Jb Tb T2b T3b Gb Cb Wb t : ℝ}
    (hJ : J_def kappa0 c0 ≤ Jb) (hT : ∃ C : TCells kappa0 c0, Tb ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, T2b ≤ C.value) (hT3 : ∃ C : T3Cells kappa0 c0, T3b ≤ C.value)
    (hG : ∃ A : GapData2 kappa0 c0, Gb ≤ A.value)
    (hC : ∃ C : ClaimCells kappa0 c0, Cb ≤ C.value)
    (hW : Wb ≤ WC_def kappa0 c0)
    (ht : t ≤ 15 / 8 * kappa0 + c0 - Jb / 2 + Tb + T2b + T3b + Gb + Cb + Wb) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  obtain ⟨cA, hcA⟩ := hG
  obtain ⟨cC, hcC⟩ := hC
  intro ε hε
  filter_upwards [eventually_lower_B5C kappa0_pos kappa0_lt_one c0_neg cT cT2 cT3 cA cC ε hε]
    with n hn
  linarith

end TSPConstantL2
