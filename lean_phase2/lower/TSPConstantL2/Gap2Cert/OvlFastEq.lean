/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlFast
import TSPConstantL2.Gap2Cert.MainFastEq
import TSPConstantL2.Gap2Cert.OvlSweepFastEq

/-!
# `corrBoxMF = corrBoxM`

For every `DirArith` instance and every input, the fast overlap box `Ovl.Fast.corrBoxMF` of
`TSPCheckL2/Gap2/OvlFast.lean` returns the same `BoxOut` (value, flag and counts) as
`Ovl.corrBoxM` (**`corrBoxMF_eq`**, function form `corrBoxMF_fun`), so `Ovl.corrBoxM_farCorr`
holds for `corrBoxMF` unchanged.

Method: `mainBoxLF` differs from `mainBoxL` only by `geomFromBaseF` in place of `geomFromBase`
(`MainFastEq.geomFromBaseF_fun`); `spSure`, `spPoss` are the two fields of `spOf`;
`sweepK` is `sweep` (`OvlSweepFastEq.sweepK_fun`);
`subOfF X U (mkSubA X a₀ a₁)` is `subOf X U a₀ a₁` by definition; the list of the piece data is `(List.range nth).map (mkPG X)`, so `List.foldl_map`
turns the loop over it into the loop over `List.range nth` of `corrBox`.
-/

namespace TSPConstantL2

namespace Gap2

namespace OvlFastEq

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPCheckL2.Gap2 TSPCheckL2.Gap2.Ovl

variable {α : Type} [DirArith α]

theorem geomBoxF_eq (L : LevelC α) (B : MainCell.Box α) : Fast.geomBoxF L B = geomBox L B := by
  unfold Fast.geomBoxF geomBox MainCell.geomJets
  rw [MainFastEq.geomFromBaseF_fun]

theorem geomBoxF_fun : (Fast.geomBoxF : LevelC α → MainCell.Box α → MainCell.Geo α) = geomBox :=
  funext fun L => funext fun B => geomBoxF_eq L B

theorem mainBoxLF_eq (L : LevelC α) (r3lo r3hi slo shi phlo phhi : α) (n : Nat) :
    Fast.mainBoxLF L r3lo r3hi slo shi phlo phhi n = mainBoxL L r3lo r3hi slo shi phlo phhi n := by
  unfold Fast.mainBoxLF mainBoxL
  rw [geomBoxF_fun]

theorem distRange_C (rlo1 rhi1 rlo2 rhi2 dlo dhi : α) :
    distRange rlo1 rhi1 rlo2 rhi2 dlo dhi =
      Fast.distRangeC (cosRange dlo dhi) rlo1 rhi1 rlo2 rhi2 := rfl

theorem subOfF_mk (X : Ctx α) (U : UStep α) (a0 a1 : α) :
    Fast.subOfF X U (Fast.mkSubA X a0 a1) = subOf X U a0 a1 := rfl

theorem spSure_eq (rel : RelD α) (q : Nat) : Fast.spSure rel q = (spOf rel q).sure := by
  rcases rel with _ | ⟨R, BE⟩ <;> rfl

theorem spPoss_eq (rel : RelD α) (q : Nat) : Fast.spPoss rel q = (spOf rel q).poss := by
  rcases rel with _ | ⟨R, BE⟩ <;> rfl

theorem sweepStepF_fun :
    (Fast.sweepStepF : Bool → α × Bool → α × Bool → Array α → RelD α → RelD α → RelD α →
      RelD α → RelD α → RelD α → RelD α → Acc α → Nat → Acc α) = sweepStep := by
  funext gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6 A q
  unfold Fast.sweepStepF sweepStep
  simp only [spSure_eq, spPoss_eq]

theorem sweepF_fun :
    (Fast.sweepF : α → α → α × Bool → α × Bool → BoxDiscs α → Array α →
      Array (Ival α × Ival α) → SweepRes α) = sweep := by
  funext x0 y0 gs ge D ang CS
  unfold Fast.sweepF sweep
  rw [sweepStepF_fun]

theorem pieceDataF_fun :
    (Fast.pieceDataF : Ctx α → UStep α → α → α → Option (PieceD α)) = pieceData := by
  funext X U tha thb
  unfold Fast.pieceDataF pieceData
  rw [OvlSweepFastEq.sweepK_fun]

theorem pieceValF_fun :
    (Fast.pieceValF : Ctx α → UStep α → List (Option (Array (Int × Int × Int))) → (Nat → α) →
      α → α → (α × Bool) × Bool) = pieceVal := by
  funext X U subs aAt tha thb
  unfold Fast.pieceValF pieceVal
  rw [pieceDataF_fun]
  rfl

theorem thStepF_mk (X : Ctx α) (U : UStep α) (st : (α × Bool) × Nat × Nat × Nat) (jt : Nat) :
    Fast.thStepF X U st (Fast.mkPG X jt) = thStep X U st jt := by
  unfold Fast.thStepF Fast.mkPG thStep
  simp only [List.map_map, Function.comp_def, subOfF_mk, pieceValF_fun]

theorem uStepF_eq (X : Ctx α) (ugrid : Array α) (st : (α × Bool) × Nat × Nat × Nat × Nat × Bool)
    (qu : Nat) :
    Fast.uStepF X ugrid ((List.range X.nth).map (Fast.mkPG X)) st qu = uStep X ugrid st qu := by
  unfold Fast.uStepF uStep
  simp only [List.foldl_map, thStepF_mk]

theorem uStepF_fun (X : Ctx α) (ugrid : Array α) :
    Fast.uStepF X ugrid ((List.range X.nth).map (Fast.mkPG X)) = uStep X ugrid :=
  funext fun st => funext fun qu => uStepF_eq X ugrid st qu

theorem corrBoxF_eq (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (ugrid : Array α)
    (nth nsub : Nat) (ang : Array α) (CS : Array (Ival α × Ival α)) (MA : MainBox α) :
    Fast.corrBoxF Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA =
      corrBox Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA := by
  unfold Fast.corrBoxF corrBox
  simp only [uStepF_fun]

/-- **`corrBoxMF = corrBoxM`** for every instance and every input. -/
theorem corrBoxMF_eq (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (ugrid : Array α)
    (nth nsub nsplit : Nat) (ang : Array α) (CS : Array (Ival α × Ival α)) :
    Fast.corrBoxMF Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS =
      corrBoxM Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS := by
  unfold Fast.corrBoxMF corrBoxM
  simp only [mainBoxLF_eq, corrBoxF_eq]
  cases mainBoxL Lv.L r3lo r3hi slo shi phlo phhi nsplit <;> rfl

theorem corrBoxMF_fun :
    (Fast.corrBoxMF : OvlLevel α → α → α → α → α → α → α → Array α → Nat → Nat → Nat → Array α →
      Array (Ival α × Ival α) → BoxOut α) = corrBoxM := by
  funext Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS
  exact corrBoxMF_eq Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub nsplit ang CS

end OvlFastEq

end Gap2

end TSPConstantL2
