/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsIdentU

/-!
# G12 (v): the integrand bounds of one count state on a region (`u`-space)

`MainCell.bnd_sem` with `F ∘ x` and the `ρ` slot `rhoU`: `Ctx.bnd_semU`. Also the value semantics
of a centre run (`Ctx.centre_valU`), `Good` on a box from the checks of `uboxBounds`
(`Ctx.good_of`) and `ρ_U ≥ 0` (`Ctx.rhoU_nonneg`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox boxLo boxHi SubBox cbox_mono LoB HiB Good r2F
  centreBox_ok l12_lo l12_hi l12_int widths_encl BaseS1U BaseValU BaseDHU state_semU centre_fcU
  fcB hjFB intFU rhoF_nonneg TriAGHyp TriHessHyp)
open TSPCheckL2.Gap2.MainCell (Box Base hwOf centreBox l12Bounds widths)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP St baseJetsU centreBase cellConsts hw0)

variable {α : Type} [DirArith α] [DirArithModel α]

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem centre_valU {R : Box α} (hR : UOK R) (hc : (centreBase L P (cellConsts L P) R).2 = St.ok)
    (hr2 : ∀ u ∈ cbox (boxLo (centreBox R)) (boxHi (centreBox R)), 0 ≤ r2U κ c t X u) :
    BaseValU (centreBase L P (cellConsts L P) R).1.b κ c t (alignedMap κ c t X).map
      (rhoU κ c t X) (boxLo (centreBox R)) (boxHi (centreBox R)) := by
  have Fc := (C.centre_run hR hc).1
  have hcU := centreBox_ok hR.ok
  have hcR : UOK (centreBox R) := hR.of_sub hcU.1 hcU.2.2
  have hc' : (baseJetsU L P (cellConsts L P) (centreBox R) none hw0).2 = St.ok := hc
  have Dc := C.d23_sem hcR (cen := none) (hw := hw0) (fun _ h => by cases h) hc' hr2
  exact ⟨Fc.r3.1.1, Fc.r2.1.1, Fc.w2.1.1, Fc.w3.1.1, Fc.p2x.1.1, Fc.p2y.1.1, Dc.1.1,
    (Fc.rho hr2).1.1⟩

theorem rhoU_nonneg {u : MainCell.P3} (hu : u ∈ cbox (subLo 0) (subHi 0))
    (G : Good κ c t ((alignedMap κ c t X).map u)) : 0 ≤ rhoU κ c t X u := by
  have h1 := G.r2
  unfold r2F at h1
  exact mul_nonneg (rhoF_nonneg G.r3 (by linarith)) (C.jac_nonneg hu)

theorem good_of {U : Box α} (hU : UOK U) {Xb : Base α}
    (hb : BaseValU Xb κ c t (alignedMap κ c t X).map (rhoU κ c t X) (boxLo U) (boxHi U))
    (o2 : Xb.w2.v.ok = true) (o3 : Xb.w3.v.ok = true) (hp2 : isPos Xb.w2.v.lo = true)
    (hp3 : isPos Xb.w3.v.lo = true) (hr : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 < r2U κ c t X u) :
    ∀ u ∈ cbox (boxLo U) (boxHi U), Good κ c t ((alignedMap κ c t X).map u) := by
  intro u hu
  obtain ⟨-, -, -, m1, m2, -⟩ := hU.mem hu
  have hs := C.S_nonneg m1 m2.1
  have h2 := hr u hu
  unfold r2U at h2
  obtain ⟨-, -, l2, -⟩ := hb.w2 u hu o2
  obtain ⟨-, -, l3, -⟩ := hb.w3 u hu o3
  exact ⟨show 0 ≤ r3U X u by unfold sU at h2; linarith, h2,
    ((isPos_sound hp2).2.trans_le l2).le, ((isPos_sound hp3).2.trans_le l3).le⟩

end Ctx

theorem bnd_semU (hAG : TriAGHyp α) (hH : TriHessHyp α) {κ c t : ℝ} {X : CellR} {U R : Box α}
    (hU : UOK U) (hR : UOK R) (hs : SubBox (boxLo U) (boxHi U) (boxLo R) (boxHi R))
    {Xb Xc Xk : Base α}
    (hb : BaseS1U Xb κ c t (alignedMap κ c t X).map (rhoU κ c t X) (boxLo U) (boxHi U))
    (hbd : BaseDHU Xb κ c t (alignedMap κ c t X).map (rhoU κ c t X) (boxLo U) (boxHi U))
    (hc : BaseValU Xc κ c t (alignedMap κ c t X).map (rhoU κ c t X) (boxLo (centreBox U))
      (boxHi (centreBox U)))
    (hk : BaseValU Xk κ c t (alignedMap κ c t X).map (rhoU κ c t X) (boxLo (centreBox R))
      (boxHi (centreBox R)))
    (hG : ∀ u ∈ cbox (boxLo U) (boxHi U), Good κ c t ((alignedMap κ c t X).map u))
    (hR0 : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 ≤ rhoU κ c t X u) (order : Nat) (k : ℕ × ℕ)
    (j : Fin 9) (pe : Bool) :
    LoB (l12Bounds (fcB Xk k j) (hjFB Xb Xc order (hwOf U) k j) (widths R) pe).1
        (∫ u in cbox (boxLo R) (boxHi R),
          intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 j u) ∧
      HiB (l12Bounds (fcB Xk k j) (hjFB Xb Xc order (hwOf U) k j) (widths R) pe).2
        (∫ u in cbox (boxLo R) (boxHi R),
          intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 j u) ∧
      ((l12Bounds (fcB Xk k j) (hjFB Xb Xc order (hwOf U) k j) (widths R) pe).2.2 = true →
        IntegrableOn (intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 j)
          (cbox (boxLo R) (boxHi R))) := by
  have S := state_semU hAG hH hU.ok hb hbd hc hG hR0 order k j
  have hcR := centreBox_ok hR.ok
  have sub : ∀ q ∈ cbox (boxLo (centreBox R)) (boxHi (centreBox R)),
      q ∈ cbox (boxLo U) (boxHi U) := fun q hq => cbox_mono hs (cbox_mono hcR.2.2 hq)
  have hS : (∀ i, boxLo R i < boxHi R i) →
      Encl (fcB Xk k j) (intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 j
        (TSPConstantL2.Gap2.MainCell.ctr (boxLo R) (boxHi R))) ∧
      TSPConstantL2.Gap2.MainCell.JSlopes (hjFB Xb Xc order (hwOf U) k j)
        (intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 j) (boxLo R) (boxHi R) ∧
      (pe = true → TSPConstantL2.Gap2.MainCell.JLine2 (hjFB Xb Xc order (hwOf U) k j)
        (intFU κ c t (alignedMap κ c t X).map (rhoU κ c t X) k.1 k.2 j) (boxLo R) (boxHi R)) :=
    fun _ => ⟨centre_fcU hAG hk (fun q hq => hG q (sub q hq)) (fun q hq => hR0 q (sub q hq)) k j
      hcR.2.1, S.1.2.mono (cbox_mono hs), fun _ => (S.2.mono hs).line2⟩
  exact ⟨l12_lo hR.ok.le (widths_encl hR.ok) hS, l12_hi hR.ok.le (widths_encl hR.ok) hS,
    l12_int hR.ok.le (widths_encl hR.ok) fun hlt => (hS hlt).2.1⟩

end Cells

end

end Gap2

end TSPConstantL2
