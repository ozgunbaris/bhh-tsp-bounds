/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsDU

/-!
# G12 (v): the rows of `uboxBounds` (all branches but the last)

`Ctx.uboxBounds_sound_of`: the rows of `uboxBounds L P K U nreg` are `RowOK` against `colIU` over
the regions `k < nreg`, given `FinalOK` (the same statement for the last branch, `finalU`). Every
other branch returns `row0` rows with the pair `noD` or `dU k` (`dU_ok`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox boxLo boxHi HiB LoB RowOK row0_ok)
open TSPCheckL2.Gap2.MainCell (Box MRow posI hwOf row0)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP St regionsC noD cellConsts uboxBounds boxStates zeroRowsU
  checkStructure)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The statement of soundness for the last branch of `uboxBounds`. -/
def FinalOK (L : LevelC α) (P : CellP α) (κ c t : ℝ) (X : CellR) (U : Box α) (nreg : Nat) :
    Prop :=
  ∀ st : List (ℕ × ℕ), (xpU L P (cellConsts L P) U nreg 0).2 = St.ok →
    (bxU L P (cellConsts L P) U nreg).2 = St.ok →
    (xU L P (cellConsts L P) U nreg).w2.v.ok = true →
    (xU L P (cellConsts L P) U nreg).w3.v.ok = true →
    isPos (xU L P (cellConsts L P) U nreg).w2.v.lo = true →
    isPos (xU L P (cellConsts L P) U nreg).w3.v.lo = true →
    posI (xU L P (cellConsts L P) U nreg).r2.v = true →
    boxStates P (xU L P (cellConsts L P) U nreg) (xpU L P (cellConsts L P) U nreg 0).1.b
      (hwOf U) = some st →
    (st.length = 1 ∨ st.length = 2) →
    ∃ f : Fin 5 → MRow α,
      (finalU L P (cellConsts L P) U nreg st).rows =
        ((List.finRange 5).filter (·.val < nreg)).map f ∧
      ∀ k : Fin 5, k.val < nreg → RowOK (f k)
        (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k)))

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem uboxBounds_sound_of (hz : isFin (zeroDn : α) = true) {U : Box α} (hU : UOK U)
    {nreg : Nat} (hreg : RegOK U nreg) (hfin : FinalOK L P κ c t X U nreg) :
    ∃ f : Fin 5 → MRow α,
      (uboxBounds L P (cellConsts L P) U nreg).rows =
        ((List.finRange 5).filter (·.val < nreg)).map f ∧
      ∀ k : Fin 5, k.val < nreg → RowOK (f k)
        (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))) := by
  have row0D : ∀ (D : (α × Bool) × (α × Bool)) (k : Fin 5), k.val < nreg →
      LoB D.1 (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k))
        (boxHi (regionsC U k))).2.2.2 →
      HiB D.2 (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k))
        (boxHi (regionsC U k))).2.2.2 →
      RowOK (row0 D) (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k))
        (boxHi (regionsC U k))) := fun D k hk hlo hhi =>
    have IR := (hreg k hk).1.inUnit
    row0_ok hz (C.colIU_G_nonneg IR) (C.colIU_D_nonneg IR) (C.colIU_E_le_R IR)
      (C.colIU_R_nonneg IR) hlo hhi
  have zN : ∀ k : Fin 5, k.val < nreg → RowOK (row0 noD) (colIU κ c t (alignedMap κ c t X)
      (boxLo (regionsC U k)) (boxHi (regionsC U k))) := fun k hk =>
    row0D noD k hk (fun h => by simp [noD] at h) (fun h => by simp [noD] at h)
  rw [uboxBounds_eq]
  by_cases h1 : (!checkStructure L P (cellConsts L P)) = true
  · rw [if_pos h1]; exact ⟨_, rfl, zN⟩
  rw [if_neg h1]
  by_cases h2 : (((List.finRange 5).filter (·.val < nreg)).any fun k =>
      (xpU L P (cellConsts L P) U nreg k).2 = St.empty) = true
  · rw [if_pos h2]; exact ⟨_, rfl, zN⟩
  rw [if_neg h2]
  by_cases h3 : ((xpU L P (cellConsts L P) U nreg 0).2 != St.ok) = true
  · rw [if_pos h3]; exact ⟨_, rfl, zN⟩
  rw [if_neg h3]
  have h0 : (xpU L P (cellConsts L P) U nreg 0).2 = St.ok := by simpa using h3
  by_cases h4 : (bxU L P (cellConsts L P) U nreg).2 = St.empty
  · rw [if_pos h4]; exact ⟨_, rfl, zN⟩
  rw [if_neg h4]
  by_cases h5 : ((bxU L P (cellConsts L P) U nreg).2 != St.ok) = true
  · rw [if_pos h5]; exact ⟨_, rfl, zN⟩
  rw [if_neg h5]
  have hbx : (bxU L P (cellConsts L P) U nreg).2 = St.ok := by simpa using h5
  have zD : ∀ k : Fin 5, k.val < nreg → RowOK (row0 (dU L P (cellConsts L P) U nreg k))
      (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))) :=
    fun k hk => row0D _ k hk (C.dU_ok hz hU hreg h0 hbx hk).1 (C.dU_ok hz hU hreg h0 hbx hk).2
  split_ifs with h6 h7
  · exact ⟨_, rfl, zD⟩
  · exact ⟨_, rfl, zD⟩
  obtain ⟨hw2, hw3, -⟩ := TSPConstantL2.Gap2.MainCell.bool_nor3 h6
  obtain ⟨hp2, hp3, hr2⟩ := TSPConstantL2.Gap2.MainCell.bool_nor3 h7
  have hr2' : posI (xU L P (cellConsts L P) U nreg).r2.v = true := by simpa using hr2
  generalize hbs : boxStates P (xU L P (cellConsts L P) U nreg)
    (xpU L P (cellConsts L P) U nreg 0).1.b (hwOf U) = ob
  cases ob with
  | none => exact ⟨_, rfl, zN⟩
  | some st =>
    dsimp only
    split_ifs with h8
    · exact ⟨_, rfl, zD⟩
    · have hl : st.length = 1 ∨ st.length = 2 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h8
        omega
      exact hfin st h0 hbx hw2 hw3 hp2 hp3 hr2' hbs hl

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
