/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsHull
import TSPConstantL2.Gap2Cert.MainRefine

/-!
# G12 (v): the aligned-cell rows in the form of the band checker

* `colIU`: the column integrals of a parameter box, `∫_{[a, b]} Jac · (ρ h) ∘ x` (the
  analogue of `MainCell.colI` on the `u`-cube).
* `Ctx.validC_of_rowOK`: a row with `RowOK` against `colIU` of the parameter box of sub-cell `k`
  gives `MainC.Valid` (with the columns of `MainCell.mainCOf`) on `subCellSet k`, by the change of
  variables `Ctx.integral_sub_eq`.
* `AlignedRowsHypC`: the form of `Band.MainRowsHyp` for aligned cells (`mainCOf` with any
  `v₀₀ ≥ ∫ ρ Ē v₀₀`, sets `subCellSet`).
* `AlignedRowOKHyp` (open): every row of `cellBoundsC` satisfies `RowOK` against `colIU`;
  `alignedRowsHypC_of` derives `AlignedRowsHypC` from it. What remains of item G12 (v) is the proof
  of `AlignedRowOKHyp` (copies of `MainGeoSem`, `MainStateSem`, `MainRowBox`, `MainRefine` for the
  composed functions; see `RECORD_S2_cells.md`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox ColI RowOK wIdx mainCOf)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (MRow zeroRow mIdx)
open TSPCheckL2.Gap2.Cells (CellP cellConsts cellBoundsC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The column integrals over the parameter box `[a, b]` of the cell map `m`. -/
def colIU (κ c t : ℝ) (m : CMap) (a b : Fin 3 → ℝ) : ColI :=
  (∫ u in cbox a b, m.jac u * (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * GmQ κ c t (m.map u)),
    fun i => ∫ u in cbox a b, m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * DltQ κ c t (m.map u) (wIdx i).1 (wIdx i).2),
    fun v => ∫ u in cbox a b, m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * EvQ κ c t (m.map u) (mIdx v).1 (mIdx v).2),
    ∫ u in cbox a b, m.jac u * rho (m.map u).1 (m.map u).2.1 (m.map u).2.2)

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- **A row bounding `colIU` gives `MainC.Valid` on its sub-cell.** -/
theorem validC_of_rowOK {k : Fin 5} {r : MRow α}
    (h : RowOK r (colIU κ c t (alignedMap κ c t X) (subLo k) (subHi k))) (hok : r.ok = true)
    {v00 : ℝ}
    (hv : ∫ q in subCellSet κ c t X k, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00) :
    (mainCOf r v00).Valid κ c t (subCellSet κ c t X k) := by
  obtain ⟨-, hM, hW, hV, hDp, hDm⟩ := h hok
  have e := fun g => C.integral_sub_eq k g
  refine ⟨?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, ?_, ?_⟩
  · rw [e]; exact hM
  · rw [e]; cases a <;> cases b <;> exact hW _
  · rw [e]; cases a <;> cases b <;> exact hW _
  · cases a <;> cases b
    · exact hv
    · rw [e]; exact hV 1
    · rw [e]; exact hV 0
    · rw [e]; exact hV 2
  · rw [e]; exact hDp
  · rw [e]; exact hDm

end Ctx

/-- **The aligned rows in the form of `Band.MainRowsHyp`**: for a cell whose checker parameters
enclose its real parameters and whose bounds have `badp = false`, the row of sub-cell `k + 1` with
flag `ok` satisfies `MainC.Valid` (columns of `mainCOf`) on `subCellSet`, for every
`v₀₀ ≥ ∫ ρ Ē v₀₀`. -/
def AlignedRowsHypC (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (P : CellP α) (X : CellR), CellRel κ c t P X → (cellBoundsC L P).badp = false → ∀ k : Fin 4,
    ((cellBoundsC L P).rows.getD (k.val + 1) zeroRow).ok = true → ∀ v00 : ℝ,
    ∫ q in subCellSet κ c t X k.succ, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00 →
    (mainCOf ((cellBoundsC L P).rows.getD (k.val + 1) zeroRow) v00).Valid κ c t
      (subCellSet κ c t X k.succ)

/-- **Named hypothesis** (open, the remaining part of G12 (v)): the rows of `cellBoundsC` bound
the column integrals `colIU` of their parameter boxes. -/
def AlignedRowOKHyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (P : CellP α) (X : CellR), CellRel κ c t P X → (cellBoundsC L P).badp = false → ∀ k : Fin 4,
    RowOK ((cellBoundsC L P).rows.getD (k.val + 1) zeroRow)
      (colIU κ c t (alignedMap κ c t X) (subLo k.succ) (subHi k.succ))

/-- `AlignedRowsHypC` from `AlignedRowOKHyp`. -/
theorem alignedRowsHypC_of {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    (hu : UnitOK α) (h : AlignedRowOKHyp L κ c t) : AlignedRowsHypC L κ c t := by
  intro P X hR hb k hok v00 hv
  have C : Ctx L κ c t P X := ⟨hL, hk, hu, hR, checkStructure_of_badp hb⟩
  exact C.validC_of_rowOK (h P X hR hb k) hok hv

end Cells

end

end Gap2

end TSPConstantL2
