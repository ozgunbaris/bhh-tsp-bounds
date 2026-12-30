/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandOvl
import TSPConstantL2.Gap2Cert.MainRefine
import TSPConstantL2.Gap2Cert.TriHyp

/-!
# Band checker: the main-cell rows

`mainRowsHyp_of` derives `MainRowsHyp` (the hypothesis of the band soundness on the rows of
`cellBounds`) from `MainCell.cellBounds_valid` (`MainRefine.lean`, item 7 of `RECORD_S2_main.md`),
whose named hypotheses are `TriAGHyp` and `TriHessHyp` (three-disc areas). A cell that passes
`rowOK` is a `GeomBox` (`CellOK`, with `s^hi ≤ r₃^lo`).

`exists_gapData2_of_bands_full`: checked pieces give a `GapData2` with `TriAGHyp` and
`TriHessHyp` as the only named hypotheses.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Band

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Band
open TSPCheckL2.Gap2.MainCell (cellBounds zeroRow regions)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem loV_eq (B : TSPCheckL2.Gap2.MainCell.Box α) : loV B = MainCell.boxLo B := by
  funext i; fin_cases i <;> rfl

theorem hiV_eq (B : TSPCheckL2.Gap2.MainCell.Box α) : hiV B = MainCell.boxHi B := by
  funext i; fin_cases i <;> rfl

/-- A cell with `CellOK` is a `GeomBox`. -/
theorem CellOK.geomBox {B : TSPCheckL2.Gap2.MainCell.Box α} (h : CellOK B) : MainCell.GeomBox B := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := h.fin
  refine ⟨⟨f0, f1, f2, f3, f4, f5, fun i => ?_⟩, h.s.1, h.sr, h.ph.1, h.ph.2.2⟩
  fin_cases i
  · exact h.r3.2
  · exact h.s.2
  · exact h.ph.2.1

/-- **The main-cell rows** (item 7 of `RECORD_S2_main.md`): `MainRowsHyp` from
`MainCell.cellBounds_valid`, under `TriAGHyp` and `TriHessHyp`. -/
theorem mainRowsHyp_of (hAG : MainCell.TriAGHyp α) (hH : MainCell.TriHessHyp α) {L : LevelC α}
    {κ c t : ℝ} (hL : LevelValid L κ c t) (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) :
    MainRowsHyp L κ c t := by
  intro hz B k hB hok v00 hv
  obtain ⟨hzd, -, hzu, -⟩ := Lens.zeroOK_spec hz
  obtain ⟨g, hg, hokg⟩ := MainCell.cellBounds_valid hzd hzu hAG hH hL hκh hκ1 hB.geomBox
  have e : (cellBounds L B).1.getD (k.val + 1) zeroRow = g k.succ := by
    rw [hg, List.getD_eq_getElem?_getD, List.getElem?_map]
    have h5 : k.val + 1 < 5 := by omega
    rw [List.getElem?_eq_getElem (by simpa using h5)]
    simp [Fin.succ]
  rw [e] at hok ⊢
  have hset : oSet (regions B k.succ) =
      MainCell.obox (MainCell.boxLo (regions B k.succ)) (MainCell.boxHi (regions B k.succ)) := by
    rw [oSet, loV_eq, hiV_eq]
  rw [hset] at hv ⊢
  exact hokg k.succ hok _ subset_rfl (MainCell.obox_subset_cbox _ _) v00 hv

/-- **Checked pieces give a `GapData2`** (Theorem 3.10 with Theorem O9 for box cells): the named
hypotheses are `TriAGHyp` and `TriHessHyp` (three-disc areas). -/
theorem exists_gapData2_of_bands_full (hAG : MainCell.TriAGHyp α) (hH : MainCell.TriHessHyp α)
    (C : Cfg α) (kF cF : α) (ts : List α) (hK : KapOk (val kF)) (Ps : List (Piece α))
    (vs : Piece α → α) (hchk : ∀ P ∈ Ps, bandCheck C kF cF ts P (vs P) = true)
    (hsep : pairwiseB pieceSep Ps = true) :
    ∃ A : GapData2 (val kF) (val cF), (Ps.map fun P => val (vs P)).sum ≤ A.value :=
  exists_gapData2_of_bands_tri hAG C kF cF ts hK
    (fun j _ => mainRowsHyp_of hAG hH (levelOf_valid kF cF (levelT ts j)) hK.half hK.lt1.le)
    Ps vs hchk hsep

/-- **Checked pieces give a `GapData2`**, with no named hypothesis (`TriAGHyp`, `TriHessHyp`
proved as `MainCell.triAGHyp_holds`, `MainCell.triHessHyp_holds`). -/
theorem exists_gapData2_of_bands_proved (C : Cfg α) (kF cF : α) (ts : List α)
    (hK : KapOk (val kF)) (Ps : List (Piece α)) (vs : Piece α → α)
    (hchk : ∀ P ∈ Ps, bandCheck C kF cF ts P (vs P) = true)
    (hsep : pairwiseB pieceSep Ps = true) :
    ∃ A : GapData2 (val kF) (val cF), (Ps.map fun P => val (vs P)).sum ≤ A.value :=
  exists_gapData2_of_bands_full MainCell.triAGHyp_holds MainCell.triHessHyp_holds C kF cF ts hK
    Ps vs hchk hsep

end Band

end Gap2

end

end TSPConstantL2
