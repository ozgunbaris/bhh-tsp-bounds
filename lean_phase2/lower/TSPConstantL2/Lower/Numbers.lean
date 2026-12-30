/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Cert.Lower

/-!
# The targets of phase 2 from numbers (hypothesis forms)

Each theorem gives `t - ε ≤ E L_n/√n` for all large `n` from one bound per term, with complete
proofs from `eventually_lower_B5C_of_bounds` or `eventually_lower_B5G_of_bounds` and `norm_num`.
The bounds of `J`, `T`, `T₂`, `T₃` are the numbers of the phase-1 term theorems `m06656_J`,
`m06656_T`, `m06656_T2`, `m06656_T3` (`P1/lean/TSPMain/Lower.lean`), which `TSPMainL2/B3.lean`
copies, and for the milestones those of `m06656_M` and `m06656_W`. The bounds of the new terms are
the round numbers that each Lean term must reach (`lean_lower2/PLAN.md` Section 1, table):

| Target | Gap term `G` | Claim term `C` | `W_C` | Python values (G, C, W_C) | Margin of the numbers |
|---|---|---|---|---|---|
| 0.6690 | 0.00313 | 0.00202 | 0.000186 | 0.0031381, 0.0020208, 0.00018633 | 5.0e-5 |
| 0.6689 | 0.00303 | 0.00202 | 0.000186 | 0.0030729 (no overlap), same | 5.0e-5 |
| 0.6682 | 0.003125 | phase-1 M | phase-1 W | 0.0031381 | 5.0e-7 |
| 0.6681 | 0.003025 | phase-1 M | phase-1 W | 0.0030729 (no overlap) | 5.0e-7 |

The Python values are the verified runs of the proof note (Sections 6.2 to 6.5); the Lean value of
`B₃` is `0.6637139986`.
-/

open Filter

namespace TSPConstantL2

open TSPConstant

/-- **0.6690 from numbers**: `B₃` of the phase-1 shards, `G ≥ 0.00313`, `C ≥ 0.00202`,
`W_C ≥ 0.000186`. -/
theorem expectedTourLength_ge_06690_of_bounds
    (hJ : J_def kappa0 c0 ≤ (5876787474867239987616910 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20)
    (hT : ∃ C : TCells kappa0 c0, (176846506020797389089154 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, (59144067355547321229862 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, (14543150104607383322329 : ℝ) / 10 ^ 25 ≤ C.value)
    (hG : ∃ A : GapData2 kappa0 c0, (313 : ℝ) / 10 ^ 5 ≤ A.value)
    (hC : ∃ C : ClaimCells kappa0 c0, (202 : ℝ) / 10 ^ 5 ≤ C.value)
    (hW : (186 : ℝ) / 10 ^ 6 ≤ WC_def kappa0 c0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6690 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_B5C_of_bounds hJ hT hT2 hT3 hG hC hW (by norm_num [kappa0, c0])

/-- **0.6689 from numbers** (gap term without the overlap correction): `G ≥ 0.00303`. -/
theorem expectedTourLength_ge_06689_of_bounds
    (hJ : J_def kappa0 c0 ≤ (5876787474867239987616910 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20)
    (hT : ∃ C : TCells kappa0 c0, (176846506020797389089154 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, (59144067355547321229862 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, (14543150104607383322329 : ℝ) / 10 ^ 25 ≤ C.value)
    (hG : ∃ A : GapData2 kappa0 c0, (303 : ℝ) / 10 ^ 5 ≤ A.value)
    (hC : ∃ C : ClaimCells kappa0 c0, (202 : ℝ) / 10 ^ 5 ≤ C.value)
    (hW : (186 : ℝ) / 10 ^ 6 ≤ WC_def kappa0 c0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6689 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_B5C_of_bounds hJ hT hT2 hT3 hG hC hW (by norm_num [kappa0, c0])

/-- **Milestone 0.6682 from numbers**: `B₃`, `G ≥ 0.003125` and the phase-1 `M` and `W`. -/
theorem expectedTourLength_ge_06682_of_bounds
    (hJ : J_def kappa0 c0 ≤ (5876787474867239987616910 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20)
    (hT : ∃ C : TCells kappa0 c0, (176846506020797389089154 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, (59144067355547321229862 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, (14543150104607383322329 : ℝ) / 10 ^ 25 ≤ C.value)
    (hG : ∃ A : GapData2 kappa0 c0, (3125 : ℝ) / 10 ^ 6 ≤ A.value)
    (hM : ∃ C : MCells kappa0 c0, (11176631492569958407718 : ℝ) / 10 ^ 25 ≤ C.value)
    (hW : (2438337312914258517187 : ℝ) / 10 ^ 25 ≤ W_def kappa0 c0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6682 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_B5G_of_bounds hJ hT hT2 hT3 hG hM hW (by norm_num [kappa0, c0])

/-- **Milestone 0.6681 from numbers** (gap term without the overlap correction):
`G ≥ 0.003025`. -/
theorem expectedTourLength_ge_06681_of_bounds
    (hJ : J_def kappa0 c0 ≤ (5876787474867239987616910 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20)
    (hT : ∃ C : TCells kappa0 c0, (176846506020797389089154 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, (59144067355547321229862 : ℝ) / 10 ^ 25 ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, (14543150104607383322329 : ℝ) / 10 ^ 25 ≤ C.value)
    (hG : ∃ A : GapData2 kappa0 c0, (3025 : ℝ) / 10 ^ 6 ≤ A.value)
    (hM : ∃ C : MCells kappa0 c0, (11176631492569958407718 : ℝ) / 10 ^ 25 ≤ C.value)
    (hW : (2438337312914258517187 : ℝ) / 10 ^ 25 ≤ W_def kappa0 c0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6681 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_B5G_of_bounds hJ hT hT2 hT3 hG hM hW (by norm_num [kappa0, c0])

end TSPConstantL2
