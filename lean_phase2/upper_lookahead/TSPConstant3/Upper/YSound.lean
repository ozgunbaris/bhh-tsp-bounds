/-
Lookahead package (task B1, 16 December 2026): the check `certifyY` and the bound. A passed
`certifyY Y ly sweeps tasks gNum` gives a table with (Y1) at every decision state of `D.toRev` for
every family data `D` that `Y` describes (`certOpY_le_of_certifyY`); with Theorem Y1
(`RevProblem.theoremY1`, proved for every problem in `Y1/MainY.lean`, task B4) and condition (E) of
its costs it gives `β ≤ gNum / 10^E`, the eventual form and the limit form.
The proof of `certOpY_le_of_certifyY` unfolds `certifyY` and never names the sweeps, so a change of
the sweeps needs no change here (FROZEN.md).
-/
import TSPConstant3.Upper.LookSound
import TSPConstant3.Upper.Y1.MainY
import TSPCheck3.Upper.SweepY

open MeasureTheory Set Real Filter

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck3.Upper

/-- **Soundness of the lookahead check.** -/
theorem certOpY_le_of_certifyY {D : LookData} {Y : YInst} (hY : RepresentsY Y D) (ly : LayoutY)
    (sweeps tasks gNum : ℕ) (h : certifyY Y ly sweeps tasks gNum = true) :
    ∃ V : D.toRev.State → ℝ, ∀ s, D.toRev.certOpY V s ≤ V s + (gNum : ℝ) / 10 ^ Y.base.scaleExp := by
  unfold certifyY at h
  split_ifs at h with hok
  exact LookData.certOpY_le_of_checkParY hY hok ly _ gNum tasks h

/-- The eventual form: `E L_n / √n ≤ gNum / 10^E + ε` for all large `n`. -/
theorem expectedTourLength_le_of_certifyY {D : LookData} {Y : YInst} (hY : RepresentsY Y D)
    (hcost : D.toRev.IsCellEdgeBound) (ly : LayoutY)
    (sweeps tasks gNum : ℕ) (h : certifyY Y ly sweeps tasks gNum = true) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ (gNum : ℝ) / 10 ^ Y.base.scaleExp + ε := by
  obtain ⟨V, hV⟩ := certOpY_le_of_certifyY hY ly sweeps tasks gNum h
  exact D.toRev.expectedTourLength_div_sqrt_le_of_certY D.toRev.theoremY1 hcost V _ hV

/-- **`β ≤ gNum / 10^E`** for a passed check, given condition (E). -/
theorem upper_Y_of_certifyY {D : LookData} {Y : YInst} (hY : RepresentsY Y D)
    (hcost : D.toRev.IsCellEdgeBound) (ly : LayoutY)
    (sweeps tasks gNum : ℕ) (h : certifyY Y ly sweeps tasks gNum = true) (β : ℝ)
    (hβ : BHHBounds.IsBHHConstant β) : β ≤ (gNum : ℝ) / 10 ^ Y.base.scaleExp :=
  D.toRev.upper_of_tableY D.toRev.theoremY1 hcost _
    (certOpY_le_of_certifyY hY ly sweeps tasks gNum h) β hβ

/-- The limit form. -/
theorem limit_le_Y_of_certifyY {D : LookData} {Y : YInst} (hY : RepresentsY Y D)
    (hcost : D.toRev.IsCellEdgeBound) (ly : LayoutY)
    (sweeps tasks gNum : ℕ) (h : certifyY Y ly sweeps tasks gNum = true) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ)) atTop (nhds L)) :
    L ≤ (gNum : ℝ) / 10 ^ Y.base.scaleExp :=
  D.toRev.limit_le_of_tableY D.toRev.theoremY1 hcost _
    (certOpY_le_of_certifyY hY ly sweeps tasks gNum h) hL

end TSPConstant3
