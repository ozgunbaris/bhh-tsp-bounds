/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsStatesU

/-!
# G12 (v): semantics of the tightened base jets of a `u`-box

`Ctx.base_semU`: where `r₂ ≥ 0` on the `u`-box `U`, the base jets `tighten4 b c (hwOf U)` of
`uboxBounds` (box run `b` with the centre data of the centre run `c`) have first-order and
second-derivative semantics for `F ∘ x` (`x` the aligned map, `ρ` slot `rhoU`) on `U`, and the
centre run has value semantics on the centre box.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox boxLo boxHi cbox_mono JSem1 JDerH centreOK_of centreBox_ok
  jTighten_sem jTighten_g jTighten_h derH_of_rows BaseS1U BaseDHU BaseValU)
open TSPCheckL2.Gap2.MainCell (Box Jet hwOf centreBox jTighten)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP St baseJetsU centreBase cellConsts tighten4 hw0)

variable {α : Type} [DirArith α] [DirArithModel α]

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem base_semU {U : Box α} (hU : UOK U) (hc : (centreBase L P (cellConsts L P) U).2 = St.ok)
    (hb : (baseJetsU L P (cellConsts L P) U (some (centreBase L P (cellConsts L P) U).1.bc)
      (hwOf U)).2 = St.ok)
    (hr2 : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 ≤ r2U κ c t X u) :
    BaseS1U (tighten4 (baseJetsU L P (cellConsts L P) U
        (some (centreBase L P (cellConsts L P) U).1.bc) (hwOf U)).1.b
        (centreBase L P (cellConsts L P) U).1.b (hwOf U)) κ c t (alignedMap κ c t X).map
        (rhoU κ c t X) (boxLo U) (boxHi U) ∧
      BaseDHU (tighten4 (baseJetsU L P (cellConsts L P) U
        (some (centreBase L P (cellConsts L P) U).1.bc) (hwOf U)).1.b
        (centreBase L P (cellConsts L P) U).1.b (hwOf U)) κ c t (alignedMap κ c t X).map
        (rhoU κ c t X) (boxLo U) (boxHi U) ∧
      BaseValU (centreBase L P (cellConsts L P) U).1.b κ c t (alignedMap κ c t X).map
        (rhoU κ c t X) (boxLo (centreBox U)) (boxHi (centreBox U)) := by
  obtain ⟨Fc, bc⟩ := C.centre_run hU hc
  have F := C.front_sem hU (cen := some _) (hw := hwOf U) (fun bc' h => by cases h; exact bc) hb
  have hcU := centreBox_ok hU.ok
  have hcR : UOK (centreBox U) := hU.of_sub hcU.1 hcU.2.2
  have r2c : ∀ u ∈ cbox (boxLo (centreBox U)) (boxHi (centreBox U)), 0 ≤ r2U κ c t X u :=
    fun u hu => hr2 u (cbox_mono hcU.2.2 hu)
  have hc' : (baseJetsU L P (cellConsts L P) (centreBox U) none hw0).2 = St.ok := hc
  have Dc := C.d23_sem hcR (cen := none) (hw := hw0) (fun _ h => by cases h) hc' r2c
  have Db := C.d23_sem hU (cen := some _) (hw := hwOf U) (fun _ h => by cases h; exact bc) hb hr2
  have Rc := Fc.rho r2c
  have Rb := F.rho hr2
  have tt : ∀ {jb jc : Jet α} {G : MainCell.P3 → ℝ}, USem jb G (boxLo U) (boxHi U) →
      USem jc G (boxLo (centreBox U)) (boxHi (centreBox U)) →
      USem (jTighten jb jc.v (hwOf U)) G (boxLo U) (boxHi U) := by
    intro jb jc G Sb Sc
    obtain ⟨m, hm, hcm, hd⟩ := centreOK_of hU.ok (F := G) (fun q hq => Sc.1.1 q hq) _ rfl
    exact ⟨jTighten_sem Sb.1 hm hcm hd,
      derH_of_rows Sb.2 (jTighten_g _ jc.v (hwOf U)) (jTighten_h _ jc.v (hwOf U))⟩
  have T1 := tt F.p2x Fc.p2x
  have T2 := tt F.p2y Fc.p2y
  have T3 := tt Db Dc
  have T4 := tt Rb Rc
  exact ⟨⟨F.r3.1, F.r2.1, F.w2.1, F.w3.1, T1.1, T2.1, T3.1, T4.1⟩,
    ⟨F.r3.2, F.r2.2, F.w2.2, F.w3.2, T1.2, T2.2, T3.2, T4.2⟩,
    ⟨Fc.r3.1.1, Fc.r2.1.1, Fc.w2.1.1, Fc.w3.1.1, Fc.p2x.1.1, Fc.p2y.1.1, Dc.1.1, Rc.1.1⟩⟩

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
