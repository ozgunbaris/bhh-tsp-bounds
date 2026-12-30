/-
Lookahead package (23 December 2026): soundness of the driver `certifyYc`, in which every task works on its own copy
of the loop data (`TSPCheck3/Upper/CopyY.lean`). The table that passes the check passes `checkParY`, so the theorem
`LookData.certOpY_le_of_checkParY` of the package applies unchanged.
-/
import TSPConstant3.Upper.YSound
import TSPCheck3.Upper.CopyY

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck3.Upper

/-- **Soundness of the lookahead check with copies.** -/
theorem certOpY_le_of_certifyYc {D : LookData} {Y : YInst} (hY : RepresentsY Y D) (ly : LayoutY)
    (sweeps tasks gNum : ℕ) (h : certifyYc Y ly sweeps tasks gNum = true) :
    ∃ V : D.toRev.State → ℝ, ∀ s, D.toRev.certOpY V s ≤ V s + (gNum : ℝ) / 10 ^ Y.base.scaleExp := by
  obtain ⟨hok, V, hV⟩ := certifyYc_sound h
  exact LookData.certOpY_le_of_checkParY hY hok ly V gNum tasks hV

end TSPConstant3
