import TSPConstant2.Upper.InstU2
import TSPShardsSmall2.Upper.U2Small

/-!
# The checked bound of the CI instance 3 x 4 of the U2 check

Task L3 (8 December 2026), test T7 of `lean_plan/LEAN_PLAN.md` Section 10 (L form): the problem
`problem3x4U2` (every parameter of the U2 problem `TSPConstant2.u2Problem` except the grid,
`3 × 4` classes), the bridge `represents_3x4U2` from the phase-1 `represents_equal` in the form of
`TSPConstant2.represents_U2`, and the bounds of the shard `TSPShardsSmall2.Upper.certifyU2_3x4U2`
through `TSPConstant2.expectedTourLength_le_of_certifyU2` (eventual form, as the phase-1
`TSPMain.expectedTourLength_le_08489`), `TSPConstant2.upper_of_certifyU2` (L form) and
`TSPConstant2.limit_le_of_certifyU2` (limit form). The bound `0.85296646` is weak but true; the
instance tests the chain from a shard to a bound with the strip height, sub-classes and spur
parameters of the 6 x 10 instance. The theorem block is written by `scripts/gen_u2_targets.py`
from the template of the U2 main theorem `TSPMain2/Upper.lean`, so this default target checks that
template on the Mac; the part above it is `scripts/ci_upper_head.lean.txt`.
-/

open MeasureTheory Set Real Filter

namespace TSPMain2

open TSPConstant TSPCheck.Upper TSPCheck2.Upper TSPConstant2

noncomputable section

/-- The classes of the CI instance: `h = hU2`, 3 gap classes of equal probability and 4 height
classes of equal width. -/
def grid3x4U2 : StripGrid := equalStripGrid hU2 hU2_pos 3 4 (by norm_num) (by norm_num)

/-- The spur parameters of the CI instance, those of `u2Params` on the grid `3 × 4`: `d = 2`,
`E = 1`, `k_e = 2` and the `N_θ = 256` thresholds `θ_j = 1/10 + j/100`. -/
def params3x4U2 : SpurParams grid3x4U2 5 where
  d := 2
  d_pos := by norm_num
  d_le := by norm_num
  E := 1
  E_lt := by norm_num
  ke := 2
  ke_le := by decide
  Nθ := 256
  θ := θFinal
  θ_pos := by unfold θFinal; norm_num
  θ_strictMono := by
    intro a _ b _ hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    unfold θFinal
    linarith

/-- The problem of the CI instance: `w = 5`, `h = hU2`, the grid `3 × 4`, `m = 6`, `T = 16`,
`cost := kappaBar` of these sub-classes and the late-decision automaton `lateAut5`. -/
def problem3x4U2 : SpurProblem where
  G := grid3x4U2
  w := 5
  w_pos := by norm_num
  A := lateAut5
  P := params3x4U2
  sound := lateAut5_sound
  cost := kappaBar (equalSubGrid hU2 hU2_pos 3 4 (by norm_num) (by norm_num) 6 16 (by norm_num))

end

set_option maxRecDepth 100000 in
/-- The CI instance `TSPCheck2.Upper.inst3x4U2` describes `problem3x4U2`. -/
theorem represents_3x4U2 : Represents inst3x4U2 problem3x4U2 :=
  represents_equal inst3x4U2 hU2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lateAut5 params3x4U2 lateAut5_sound
    (by unfold hU2; norm_num [inst3x4U2, instU2]) rfl rfl rfl rfl rfl
    (lateAut5_tables_of_eq _ rfl) rfl rfl rfl rfl
    (fun j _ => by simp only [params3x4U2, inst3x4U2, instU2, θFinal]; push_cast; ring)

/-- Eventual form for the CI instance: `E L_n / √n ≤ 0.85296646 + ε` for all large `n`, from the
shard `TSPShardsSmall2.Upper.certifyU2_3x4U2`. -/
theorem expectedTourLength_le_3x4U2 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt n ≤ (85296646 : ℝ) / 10 ^ 8 + ε := by
  have h := TSPConstant2.expectedTourLength_le_of_certifyU2 problem3x4U2 inst3x4U2
    represents_3x4U2 lay3x4U2 30 2 85296646
    TSPShardsSmall2.Upper.certifyU2_3x4U2
  have e : ((85296646 : ℕ) : ℝ) / 10 ^ inst3x4U2.scaleExp = (85296646 : ℝ) / 10 ^ 8 := by
    norm_num [inst3x4U2, instU2]
  rw [e] at h
  exact h

/-- L form for the CI instance: `β ≤ 0.85296646` for every BHH constant, from the shard through
`TSPConstant2.upper_of_certifyU2`. -/
theorem upper_3x4U2 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ (85296646 : ℝ) / 10 ^ 8 := by
  have h := TSPConstant2.upper_of_certifyU2 problem3x4U2 inst3x4U2
    represents_3x4U2 lay3x4U2 30 2 85296646
    TSPShardsSmall2.Upper.certifyU2_3x4U2 β hβ
  have e : ((85296646 : ℕ) : ℝ) / 10 ^ inst3x4U2.scaleExp = (85296646 : ℝ) / 10 ^ 8 := by
    norm_num [inst3x4U2, instU2]
  rw [e] at h
  exact h

/-- Limit form for the CI instance: a limit of `E L_n / √n` is at most `0.85296646`. -/
theorem limit_le_3x4U2 {L : ℝ}
    (hL : Tendsto (fun n : ℕ => BHHBounds.expectedTourLength n / Real.sqrt n) atTop (nhds L)) :
    L ≤ (85296646 : ℝ) / 10 ^ 8 := by
  have h := TSPConstant2.limit_le_of_certifyU2 problem3x4U2 inst3x4U2
    represents_3x4U2 lay3x4U2 30 2 85296646
    TSPShardsSmall2.Upper.certifyU2_3x4U2 hL
  have e : ((85296646 : ℕ) : ℝ) / 10 ^ inst3x4U2.scaleExp = (85296646 : ℝ) / 10 ^ 8 := by
    norm_num [inst3x4U2, instU2]
  rw [e] at h
  exact h

end TSPMain2
