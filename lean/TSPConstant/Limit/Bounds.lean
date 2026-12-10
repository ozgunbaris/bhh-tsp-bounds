/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Triangle
import TSPConstant.Limit.Gap
import TSPConstant.Limit.Degree
import TSPConstant.Limit.Group

/-!
# The constants `κ₀`, `c₀` and the seven numbers of Stage 3

Frozen definitions of the interface (BLUEPRINT.md Section 5.3, AP:986-1012, with `M_ge` over the
cells of FX:116): the doubles `κ₀`, `c₀` nearest to `0.54` and `-0.08` (paper:1030), the exact
value of `(15/8) κ₀ + c₀` (paper:1031), and the seven verified numbers of the paper
(`PROJECT/paper/bhh_values.tex`, values:7-22) as statements about the explicit objects of
`Limit/*`. Each number is either proved in Stage 3 or kept as a hypothesis whose certificate is
the external program.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

/-- The double nearest to `0.54` (paper:1030). -/
def kappa0 : ℝ := 607985949695017 / 2 ^ 50

/-- The double nearest to `-0.08` (paper:1030). -/
def c0 : ℝ := -5764607523034235 / 2 ^ 56

/-- `(15/8) κ₀ + c₀ - 0.9325 = 117/1801439850948198400` (paper:1031). -/
theorem first_term_bound : 15 / 8 * kappa0 + c0 = 9325 / 10 ^ 4 + 117 / 1801439850948198400 := by
  norm_num [kappa0, c0]

theorem kappa0_pos : 0 < kappa0 := by norm_num [kappa0]

theorem kappa0_lt_one : kappa0 < 1 := by norm_num [kappa0]

theorem c0_neg : c0 < 0 := by norm_num [c0]

/-- **The Stage 3 interface**: the seven verified numbers of the paper (values:7-22) as statements
about the explicit objects of `Limit/*`. Each is either proved in Stage 3 or kept as a hypothesis
whose certificate is the external program. -/
structure Stage3Bounds : Prop where
  J_le : J_def kappa0 c0 ≤ 5876787417 / 10 ^ 10
  T_ge : ∃ C : TCells kappa0 c0, 176846692 / 10 ^ 10 ≤ C.value
  T2_ge : ∃ C : T2Cells kappa0 c0, 59144067 / 10 ^ 10 ≤ C.value
  T3_ge : ∃ C : T3Cells kappa0 c0, 14543150 / 10 ^ 10 ≤ C.value
  A_ge : ∃ A : GapData kappa0 c0, 5335768 / 10 ^ 10 ≤ A.value
  M_ge : ∃ C : MCells kappa0 c0, 11358506 / 10 ^ 10 ≤ C.value
  W_ge : 2438361 / 10 ^ 10 ≤ W_def kappa0 c0

/-- The interface for milestone M1 (Proposition 7.1). -/
structure Stage3BoundsM1 : Prop where
  J_le : J_def kappa0 c0 ≤ 5876787417 / 10 ^ 10
  T_ge : ∃ C : TCells kappa0 c0, 176846692 / 10 ^ 10 ≤ C.value

end

end TSPConstant
