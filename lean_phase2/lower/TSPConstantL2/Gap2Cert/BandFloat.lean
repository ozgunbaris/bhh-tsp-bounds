/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandMain
import TSPConstantL2.Gap2Cert.FloatFastEq
import TSPCheckL2.Gap2.BandFloat
import TSPConstant.Num.FloatModel.Fast

/-!
# The band checker on `Float`: soundness

`bandCheckFloat` runs the band check with `FloatDir.instFast`, which is the model instance
`instDirArithFloat` (phase-1 `WP_N11b.instFast_eq`), at `κ₀`, `c₀` (`val_kappa0Fast`,
`val_c0Fast`); `kapOk_kappa0` gives the conditions on `κ₀` of the far tables.
`exists_gapData2_of_bandsFloat` is `exists_gapData2_of_bands_full` for these checks.
-/

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Band

/-- `κ₀ = 607985949695017 / 2^50` satisfies the conditions of the far tables. -/
theorem kapOk_kappa0 : KapOk kappa0 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  refine ⟨by norm_num [kappa0], by norm_num [kappa0], ?_⟩
  have h1 : Real.pi ^ 2 < (315 / 100 : ℝ) ^ 2 := by nlinarith
  have h2 : (315 / 100 : ℝ) ^ 2 / 12 ≤ 1 / kappa0 - 1 := by norm_num [kappa0]
  linarith

/-- **Checked `Float` pieces give a `GapData2 κ₀ c₀`** whose value is at least the sum of their
bounds (no named hypothesis: `TriAGHyp`, `TriHessHyp` are proved). -/
theorem exists_gapData2_of_bandsFloat (C : Cfg Float) (ts : List Float)
    (Ps : List (Piece Float)) (vs : Piece Float → Float)
    (hchk : ∀ P ∈ Ps, bandCheckFloat C ts P (vs P) = true)
    (hsep : piecesSepFloat Ps = true) :
    ∃ A : GapData2 kappa0 c0, (Ps.map fun P => val (vs P)).sum ≤ A.value := by
  have hk : val FloatDir.kappa0Fast = kappa0 := WP_N11b.val_kappa0Fast
  have hc : val FloatDir.c0Fast = c0 := WP_N11b.val_c0Fast
  have hK : KapOk (val FloatDir.kappa0Fast) := hk ▸ kapOk_kappa0
  have h := exists_gapData2_of_bands_proved C FloatDir.kappa0Fast FloatDir.c0Fast ts hK Ps vs
    (fun P hP => by
      have e := hchk P hP
      unfold bandCheckFloat at e
      rw [FloatFastEq.instFastN_eq, WP_N11b.instFast_eq] at e
      exact e)
    (by
      unfold piecesSepFloat at hsep
      rw [FloatFastEq.instFastN_eq, WP_N11b.instFast_eq] at hsep
      exact hsep)
  rw [hk, hc] at h
  exact h

end Band

end Gap2

end

end TSPConstantL2
