/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Atoms
import TSPConstantL2.Gap2.HarrisBounds

/-!
# G5 for the discs of the gap term: the four marginal identities of `Gap2/HarrisBounds.lean`

`MargX`, `MargB23x`, `MargB1` and `MargB23p` (the targets that `Gap2/HarrisBounds.lean` states
for G5) hold for all configurations, because all sets are closed discs (measurable, of finite
area) and `O` is a closed disc. With them, `pBad23_le_Qf_mul_Jg` and `PE1_mul_Jg_le_pE123` of
`Gap2/HarrisBounds.lean` hold without hypotheses (`pBad23_le_Qf_mul_Jg'`, `PE1_mul_Jg_le_pE123'`).
-/

open MeasureTheory Set

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

theorem measurableSet_three_gdisk (κ c t r3 : ℝ) (a b d : Pt) :
    ∀ j, MeasurableSet (![gdisk κ c t r3 a, gdisk κ c t r3 b, gdisk κ c t r3 d] j) := by
  intro j
  fin_cases j <;> exact measurableSet_gdisk _ _ _ _ _

theorem volume_three_gdisk_ne_top (κ c t r3 : ℝ) (a b d : Pt) :
    ∀ j, volume (![gdisk κ c t r3 a, gdisk κ c t r3 b, gdisk κ c t r3 d] j) ≠ ⊤ := by
  intro j
  fin_cases j <;> exact volume_gdisk_ne_top _ _ _ _ _

/-- **G5, far point**: `#(X \ O)` in the family `(X, B₂, B₃)` is Poisson of mean `A_x`. -/
theorem margX (κ c t : ℝ) (p2 p3 x : Pt) : MargX κ c t p2 p3 x := fun n =>
  atomProb_le_two (measurableSet_three_gdisk κ c t _ x p2 p3) (measurableSet_Od p3)
    (volume_three_gdisk_ne_top κ c t _ x p2 p3) 0 n

/-- **G5, far point**: `(#(B₂ \ O), #(B₃ \ O))` in the family `(X, B₂, B₃)` has the law of the
two-set family `(B₂, B₃)`. -/
theorem margB23x (κ c t : ℝ) (p2 p3 x : Pt) : MargB23x κ c t p2 p3 x := fun n2 n3 =>
  atomProb_drop_first (measurableSet_three_gdisk κ c t _ x p2 p3) (measurableSet_Od p3)
    (volume_three_gdisk_ne_top κ c t _ x p2 p3) fun a b => 3 ≤ a + n2 ∧ 3 ≤ b + n3

/-- **G5, bonus**: `#(B₁ \ O)` in the family `(B₁, B₂, B₃)` is Poisson of mean `A₁`. -/
theorem margB1 (κ c t : ℝ) (p1 p2 p3 : Pt) : MargB1 κ c t p1 p2 p3 := fun n =>
  atomProb_ge_three (measurableSet_three_gdisk κ c t _ p1 p2 p3) (measurableSet_Od p3)
    (volume_three_gdisk_ne_top κ c t _ p1 p2 p3) 0 n

/-- **G5, bonus**: `(#(B₂ \ O), #(B₃ \ O))` in the family `(B₁, B₂, B₃)` has the law of the
two-set family `(B₂, B₃)`. -/
theorem margB23p (κ c t : ℝ) (p1 p2 p3 : Pt) : MargB23p κ c t p1 p2 p3 := fun n2 n3 =>
  atomProb_drop_first (measurableSet_three_gdisk κ c t _ p1 p2 p3) (measurableSet_Od p3)
    (volume_three_gdisk_ne_top κ c t _ p1 p2 p3) fun a b => 3 ≤ a + n2 ∧ 3 ≤ b + n3

/-- **G7(b) closed form without hypotheses**:
`P(x bad, E₂, E₃ | F, x) ≤ Q(k₀ + 1{p₁ ∈ X}, A_x) J(e(x), i(p₁))`. -/
theorem pBad23_le_Qf_mul_Jg' (κ c t : ℝ) (p1 p2 p3 x : Pt) :
    pBad23 κ c t p1 p2 p3 x ≤
      Qf (k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1) (Ax κ c t p3 x) *
        Jg κ c t p2 p3
          (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1) :=
  pBad23_le_Qf_mul_Jg κ c t p1 p2 p3 x (margX κ c t p2 p3 x) (margB23x κ c t p2 p3 x)

/-- **G7(c) closed form without hypotheses**: `P(E₁ | F) J(00, i(p₁)) ≤ P(E₁E₂E₃ | F)`. -/
theorem PE1_mul_Jg_le_pE123' (κ c t : ℝ) (p1 p2 p3 : Pt) :
    PE1 κ c t p1 p2 p3 *
        Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1) ≤ pE123 κ c t p1 p2 p3 :=
  PE1_mul_Jg_le_pE123 κ c t p1 p2 p3 (margB1 κ c t p1 p2 p3) (margB23p κ c t p1 p2 p3)

end Gap2

end

end TSPConstantL2
