/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsFinalU
import TSPConstantL2.Gap2Cert.TriHyp

/-!
# G12 (v): refinement, the rows of `cellBoundsC` and the aligned cells

* `Ctx.refineU_ok`: the row of `refineU` (a `uboxBounds` row with one region, or the sum over the
  eight halves) satisfies `RowOK` against `colIU` of its box (induction on the fuel,
  `colIW_halves`);
* `Ctx.cellBoundsC_row`: the rows `k + 1` of `cellBoundsC` (the four sub-cells, `bestRow` of the
  `uboxBounds` row and the refined row) satisfy `RowOK` against `colIU` of the sub-cell boxes;
* `alignedRowOKHyp_holds`: **`AlignedRowOKHyp` holds** under the flags `UnitOK` and `HalfOK`;
* `alignedCells_sound`: **`AlignedRowsHypC` and `AlignedHullHyp` hold** for every level with
  `LevelValid` and `KapR`, given the checkable flags `UnitOK α` and `halfOK α = true`. These are
  the two statements the band checker consumes for aligned cells: every row `k + 1` with `ok` of a
  cell whose parameters enclose the real ones and whose `badp` is `false` gives `MainC.Valid` on
  `subCellSet … k.succ`, and every point of `subCellSet … k` lies in hull box `k`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox boxLo boxHi SubBox RowOK ColI addRow_ok zeroRow_ok
  bestRow_ok halves_ok filter_one filter_five triAGHyp_holds triHessHyp_holds TriAGHyp
  TriHessHyp)
open TSPCheckL2.Gap2.MainCell (Box MRow halves addRow zeroRow bestRow row0)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP regionsC cellConsts uboxBounds refineU cellBoundsC unitBox noD
  zeroRowsU)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem regOK_one {U : Box α} (hU : UOK U) : RegOK U 1 := by
  intro k hk
  have e : k = 0 := Fin.ext (by omega)
  subst e
  exact ⟨hU, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem regOK_unit (hu : UnitOK α) (hH : HalfOK α) : RegOK (unitBox : Box α) 5 := by
  intro k _
  refine ⟨region_uok hu hH k, ?_⟩
  have e0 := region_lo_hi hu hH 0
  have ek := region_lo_hi hu hH k
  show SubBox (boxLo (regionsC (unitBox : Box α) 0)) (boxHi (regionsC (unitBox : Box α) 0)) _ _
  rw [e0.1, e0.2, ek.1, ek.2, subLo_zero, subHi_zero]
  exact fun i => ⟨subLo_nonneg k i, subHi_le_one k i⟩

omit [DirArithModel α] in
theorem getD_map5 (f : Fin 5 → MRow α) (k : Fin 4) :
    (([0, 1, 2, 3, 4] : List (Fin 5)).map f).getD (k.val + 1) zeroRow = f k.succ := by
  fin_cases k <;> rfl

omit [DirArithModel α] in
theorem getD_zip5 (f : Fin 5 → MRow α) (F : Fin 5 → MRow α × Bool) (s : MRow α)
    (g : MRow α × MRow α → MRow α) (k : Fin 4) :
    (((([0, 1, 2, 3, 4] : List (Fin 5)).map f).zip
        (s :: (([1, 2, 3, 4] : List (Fin 5)).map F).map (fun p => p.1))).map g).getD (k.val + 1) zeroRow =
      g (f k.succ, (F k.succ).1) := by
  fin_cases k <;> rfl

theorem rowOK_get5 {I : ColI} (f : Fin 5 → MRow α) (k : Fin 4) (h : RowOK (f k.succ) I) :
    RowOK ((([0, 1, 2, 3, 4] : List (Fin 5)).map f).getD (k.val + 1) zeroRow) I := by
  rw [getD_map5]; exact h

theorem rowOK_zip5 {I : ColI} (f : Fin 5 → MRow α) (F : Fin 5 → MRow α × Bool) (s : MRow α)
    (g : MRow α × MRow α → MRow α) (k : Fin 4) (h : RowOK (g (f k.succ, (F k.succ).1)) I) :
    RowOK ((((([0, 1, 2, 3, 4] : List (Fin 5)).map f).zip
        (s :: (([1, 2, 3, 4] : List (Fin 5)).map F).map (fun p => p.1))).map g).getD (k.val + 1)
        zeroRow) I := by
  rw [getD_zip5]; exact h

theorem rowOK_zeroRowsU {I : ColI} (k : Fin 4) :
    RowOK ((zeroRowsU (fun _ => (noD : (α × Bool) × (α × Bool))) 5).getD (k.val + 1) zeroRow) I := by
  unfold zeroRowsU
  rw [filter_five]
  refine rowOK_get5 (fun _ => row0 noD) k ?_
  intro h
  simp [row0, noD] at h

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- The row of `uboxBounds` with one region. -/
theorem ubox_one_ok (hz : isFin (zeroDn : α) = true) (hAG : TriAGHyp α) (hH : TriHessHyp α)
    {U : Box α} (hU : UOK U) :
    RowOK ((uboxBounds L P (cellConsts L P) U 1).rows.headD zeroRow)
      (colIU κ c t (alignedMap κ c t X) (boxLo U) (boxHi U)) := by
  obtain ⟨f, hf, hok⟩ := C.ubox_sound hz hAG hH hU (regOK_one hU)
  rw [hf, filter_one]
  exact hok 0 (by decide)

/-- The sum of rows over the eight halves of a `u`-box. -/
theorem refine_fold (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    {U : Box α} (hU : UOK U) (f : Box α → MRow α × Bool) (b : Bool)
    (hf : ∀ H ∈ halves U, RowOK (f H).1 (colIU κ c t (alignedMap κ c t X) (boxLo H) (boxHi H))) :
    RowOK ((halves U).foldl (fun acc H => (addRow acc.1 (f H).1, acc.2 || (f H).2))
      (zeroRow, b)).1 (colIU κ c t (alignedMap κ c t X) (boxLo U) (boxHi U)) := by
  have key : ∀ (l : List (Box α)) (acc : MRow α × Bool) (I : ColI),
      (∀ H ∈ l, RowOK (f H).1 (colIW κ c t (alignedMap κ c t X) (cbox (boxLo H) (boxHi H)))) →
      RowOK acc.1 I →
      RowOK (l.foldl (fun acc H => (addRow acc.1 (f H).1, acc.2 || (f H).2)) acc).1
        (l.foldl (fun I H => I + colIW κ c t (alignedMap κ c t X) (cbox (boxLo H) (boxHi H))) I) := by
    intro l
    induction l with
    | nil => intro acc I _ h; exact h
    | cons x l ih =>
      intro acc I hl h
      exact ih _ _ (fun H hH => hl H (List.mem_cons_of_mem _ hH)) (addRow_ok h (hl x (by simp)))
  have h := key (halves U) (zeroRow, b) 0 (fun H hmem => by
      obtain ⟨hB, hs⟩ := halves_ok hU.ok H hmem
      rw [← C.colIU_eq_W (hU.of_sub hB hs).inUnit]
      exact hf H hmem) (zeroRow_ok hz hzu)
  rw [C.colIW_halves hU.ok] at h
  rw [C.colIU_eq_W hU.inUnit]
  exact h

/-- **The row of `refineU`** on a `u`-box. -/
theorem refineU_ok (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) (fuel : Nat) :
    ∀ (m cc : Nat) {U : Box α}, UOK U →
      RowOK (refineU L P (cellConsts L P) fuel m cc U).1
        (colIU κ c t (alignedMap κ c t X) (boxLo U) (boxHi U)) := by
  induction fuel with
  | zero =>
    intro m cc U hU
    rw [refineU]
    exact C.ubox_one_ok hz hAG hH hU
  | succ fuel ih =>
    intro m cc U hU
    rw [refineU]
    dsimp only
    split_ifs
    all_goals first
      | exact C.ubox_one_ok hz hAG hH hU
      | exact C.refine_fold hz hzu hU _ _ fun H hmem =>
          ih _ _ (hU.of_sub (halves_ok hU.ok H hmem).1 (halves_ok hU.ok H hmem).2)

/-- **The rows of the sub-cells of `cellBoundsC`.** -/
theorem cellBoundsC_row (hz : isFin (zeroDn : α) = true) (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) (hHf : HalfOK α) (k : Fin 4) :
    RowOK ((cellBoundsC L P).rows.getD (k.val + 1) zeroRow)
      (colIU κ c t (alignedMap κ c t X) (subLo k.succ) (subHi k.succ)) := by
  have hu := C.hu
  have hU1 : UOK (unitBox : Box α) := region_uok hu hHf 0
  obtain ⟨f, hf, hok⟩ := C.ubox_sound hz hAG hH hU1 (regOK_unit hu hHf)
  rw [filter_five] at hf
  have hokS : RowOK (f k.succ) (colIU κ c t (alignedMap κ c t X) (subLo k.succ) (subHi k.succ)) := by
    have h := hok k.succ k.succ.isLt
    rwa [(region_lo_hi hu hHf k.succ).1, (region_lo_hi hu hHf k.succ).2] at h
  have hsub : ∀ fuel m cc : Nat, RowOK
      (refineU L P (cellConsts L P) fuel m cc (regionsC (unitBox : Box α) k.succ)).1
      (colIU κ c t (alignedMap κ c t X) (subLo k.succ) (subHi k.succ)) := by
    intro fuel m cc
    have h := C.refineU_ok hz hzu hAG hH fuel m cc (region_uok hu hHf k.succ)
    rwa [(region_lo_hi hu hHf k.succ).1, (region_lo_hi hu hHf k.succ).2] at h
  have IR : InUnit (subLo k.succ) (subHi k.succ) := fun i =>
    ⟨subLo_nonneg _ i, subHi_le_one _ i⟩
  unfold cellBoundsC
  dsimp only
  repeat' split
  all_goals first
    | (rw [hf]; exact rowOK_get5 f k hokS)
    | exact rowOK_zeroRowsU k
    | (rw [hf]
       refine rowOK_zip5 f _ _ _ k ?_
       dsimp only
       split_ifs with ho
       · exact bestRow_ok hz (C.colIU_G_nonneg IR) (C.colIU_D_nonneg IR) (C.colIU_E_le_R IR)
           hokS (hsub _ _ _) ho
       · exact hokS)

end Ctx

/-- **`AlignedRowOKHyp` holds** under the flags `UnitOK` and `HalfOK`. -/
theorem alignedRowOKHyp_holds {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    (hu : UnitOK α) (hHf : HalfOK α) : AlignedRowOKHyp L κ c t := by
  intro P X hR hb k
  have C : Ctx L κ c t P X := ⟨hL, hk, hu, hR, checkStructure_of_badp hb⟩
  obtain ⟨hz, -, hzu, -⟩ := unitOK_spec hu
  exact C.cellBoundsC_row hz hzu triAGHyp_holds triHessHyp_holds hHf k

/-- **G12 (v), the aligned cells**: for a level with `LevelValid L κ c t` and `KapR κ`, and the
checkable flags `UnitOK α` (exact `0` and `1`) and `halfOK α = true` (exact split point `1/2`), the
rows of `cellBoundsC` give `MainC.Valid` on the sub-cell sets (`AlignedRowsHypC`) and the boxes of
`subcellHulls` contain the sub-cell sets (`AlignedHullHyp`). No other hypothesis. -/
theorem alignedCells_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    (hu : UnitOK α) (hH : halfOK α = true) :
    AlignedRowsHypC L κ c t ∧ AlignedHullHyp L κ c t :=
  ⟨alignedRowsHypC_of hL hk hu (alignedRowOKHyp_holds hL hk hu (halfOK_spec hH)),
    alignedHullHyp_holds hL hk hu (halfOK_spec hH)⟩

end Cells

end

end Gap2

end TSPConstantL2
