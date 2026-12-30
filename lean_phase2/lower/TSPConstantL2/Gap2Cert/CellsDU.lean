/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsRowU

/-!
# G12 (v): the pairs `D` of `uboxBounds`

* `Ctx.centre_run`: the centre run of a region gives the front semantics on its centre box and the
  centre data `BCOK` for the run on the region.
* `Ctx.rho_ident`: where `r₂ > 0`, the `R` entry of `colIU` is `∫ ρ_U` (`rhoU`, the polynomial `ρ`
  times the Jacobian).
* `Ctx.dU_ok`: the pair `dU k` of `uboxBounds` bounds the `R` entry of `colIU` over region `k`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd ctr boxLo boxHi BoxOK SubBox cbox_mono HiB LoB
  JVal JSem1 JDerH JSlopes centreOK_of centreBox_ok jTighten_sem jTighten_g jTighten_h derH_of_rows
  l12_lo l12_hi widths_encl int_obox_congr getD5 obox_subset_cbox gaussF)
open TSPCheckL2.Gap2.MainCell (Box Base posI l12Bounds widths hwOf centreBox)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP CK St BaseU baseJetsU centreBase regionsC noD rhoMaxU cellConsts
  hw0)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The regions `k < nreg` of `U` are `u`-boxes inside `U`. -/
def RegOK (U : Box α) (nreg : Nat) : Prop :=
  ∀ k : Fin 5, k.val < nreg → UOK (regionsC U k) ∧
    SubBox (boxLo U) (boxHi U) (boxLo (regionsC U k)) (boxHi (regionsC U k))

theorem xpU_eq (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) {nreg : Nat} {k : Fin 5}
    (hk : k.val < nreg) : xpU L P K U nreg k = centreBase L P K (regionsC U k) := by
  unfold xpU
  rw [getD5]
  simp only [hk, if_true]

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- The centre run of a region. -/
theorem centre_run {R : Box α} (hR : UOK R)
    (hc : (centreBase L P (cellConsts L P) R).2 = St.ok) :
    FrontOK (centreBase L P (cellConsts L P) R).1 κ c t X (boxLo (centreBox R))
        (boxHi (centreBox R)) ∧
      BCOK (centreBase L P (cellConsts L P) R).1.bc κ c t X (boxLo R) (boxHi R) (hwOf R) := by
  have hc' : (baseJetsU L P (cellConsts L P) (centreBox R) none hw0).2 = St.ok := hc
  have hcR : UOK (centreBox R) := hR.of_sub (centreBox_ok hR.ok).1 (centreBox_ok hR.ok).2.2
  have Fc := C.front_sem hcR (cen := none) (hw := hw0) (fun bc h => by cases h) hc'
  exact ⟨Fc, centreOK_of hR.ok fun q hq => (Fc.bc q hq).1,
    centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.1,
    centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.1,
    centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.2.1,
    centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.2.2.1,
    centreOK_of hR.ok fun q hq => (Fc.bc q hq).2.2.2.2.2⟩

/-- `ρ ∘ x · Jac = ρ_U` where `r₂ > 0`. -/
theorem rho_ident {a b : Fin 3 → ℝ} (hab : InUnit a b)
    (h2 : ∀ u ∈ cbox a b, 0 < r2U κ c t X u) :
    (colIU κ c t (alignedMap κ c t X) a b).2.2.2 = ∫ u in cbox a b, rhoU κ c t X u := by
  show (∫ u in cbox a b, (alignedMap κ c t X).jac u * rho ((alignedMap κ c t X).map u).1
    ((alignedMap κ c t X).map u).2.1 ((alignedMap κ c t X).map u).2.2) = _
  apply int_obox_congr
  intro u hu
  have hu0 := hab.obox_sub hu
  have hr2 := h2 u (obox_subset_cbox _ _ hu)
  obtain ⟨hv, hw', -⟩ := unit_obox hu0
  have hw : 0 < u.2.1 := hw'.1
  have hs : 0 < sU κ c t X u := C.S_pos hv hw
  obtain ⟨p1, p2⟩ := C.phi_between hu0
  have f1 := (C.face_range C.hR.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)).1
  have f2 := (C.face_range C.hR.hi (Rf X u.1, Sf κ c t X u.1 u.2.1)).2
  have hsr : sU κ c t X u < r3U X u := by unfold r2U at hr2; linarith
  rw [rhoU_eq]
  show _ = 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 * gaussF (r3U X u) *
      (alignedMap κ c t X).jac u
  show (alignedMap κ c t X).jac u * (if 0 < sU κ c t X u ∧ sU κ c t X u < r3U X u ∧
      0 < ((alignedMap κ c t X).map u).2.2 ∧ ((alignedMap κ c t X).map u).2.2 < Real.pi
    then 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
      Real.exp (-(Real.pi * r3U X u ^ 2)) else 0) = _
  rw [if_pos ⟨hs, hsr, by linarith, by linarith⟩]
  unfold gaussF
  ring

/-- **The pair `D` of region `k`.** -/
theorem dU_ok (hz : isFin (zeroDn : α) = true) {U : Box α} (hU : UOK U) {nreg : Nat}
    (hreg : RegOK U nreg)
    (h0 : (xpU L P (cellConsts L P) U nreg 0).2 = St.ok)
    (hbx : (bxU L P (cellConsts L P) U nreg).2 = St.ok) {k : Fin 5} (hk : k.val < nreg) :
    LoB (dU L P (cellConsts L P) U nreg k).1
        (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))).2.2.2 ∧
      HiB (dU L P (cellConsts L P) U nreg k).2
        (colIU κ c t (alignedMap κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))).2.2.2 := by
  obtain ⟨hR, hs⟩ := hreg k hk
  have hk0 : (0 : Fin 5).val < nreg := lt_of_le_of_lt (Nat.zero_le _) hk
  have e0 : xpU L P (cellConsts L P) U nreg 0 = centreBase L P (cellConsts L P) U :=
    xpU_eq L P (cellConsts L P) U hk0
  obtain ⟨Fc0, bc0⟩ := C.centre_run hU (by rw [← e0]; exact h0)
  have F := C.front_sem hU (cen := some (xpU L P (cellConsts L P) U nreg 0).1.bc) (hw := hwOf U)
    (fun bc h => by cases h; rw [e0]; exact bc0) hbx
  have IR := hR.inUnit
  unfold dU
  rw [getD5, if_neg (by omega)]
  by_cases hp : posI (xU L P (cellConsts L P) U nreg).r2.v = true
  · rw [if_pos hp]
    have r2pos : ∀ u ∈ cbox (boxLo U) (boxHi U), 0 < r2U κ c t X u := by
      intro u hu
      unfold posI at hp
      simp only [Bool.and_eq_true] at hp
      obtain ⟨-, -, hl, -⟩ := F.r2.1.1 u hu hp.1
      exact lt_of_lt_of_le (isPos_sound hp.2).2 hl
    split_ifs with hck
    · have ek := xpU_eq L P (cellConsts L P) U hk
      obtain ⟨Fck, -⟩ := C.centre_run hR (by rw [← ek]; exact hck)
      rw [C.rho_ident IR (fun u hu => r2pos u (cbox_mono hs hu))]
      have ex : (xU L P (cellConsts L P) U nreg).rho =
          TSPCheckL2.Gap2.MainCell.jTighten (bxU L P (cellConsts L P) U nreg).1.b.rho
            (centreBase L P (cellConsts L P) U).1.b.rho.v (hwOf U) := by
        show TSPCheckL2.Gap2.MainCell.jTighten _ (xpU L P (cellConsts L P) U nreg 0).1.b.rho.v _ = _
        rw [e0]
      have hS : (∀ i, boxLo (regionsC U k) i < boxHi (regionsC U k) i) →
          Encl (xpU L P (cellConsts L P) U nreg k).1.b.rho.v
              (rhoU κ c t X (ctr (boxLo (regionsC U k)) (boxHi (regionsC U k)))) ∧
            JSlopes (xU L P (cellConsts L P) U nreg).rho (rhoU κ c t X) (boxLo (regionsC U k))
              (boxHi (regionsC U k)) ∧
            (true = true → TSPConstantL2.Gap2.MainCell.JLine2 (xU L P (cellConsts L P) U nreg).rho
              (rhoU κ c t X) (boxLo (regionsC U k)) (boxHi (regionsC U k))) := by
        intro _
        have Rc := Fck.rho fun u hu =>
          (r2pos u (cbox_mono hs (cbox_mono (centreBox_ok hR.ok).2.2 hu))).le
        have e1 := Rc.1.1 _ (centreBox_ok hR.ok).2.1
        rw [← ek] at e1
        have RB := F.rho fun u hu => (r2pos u hu).le
        have RcU := Fc0.rho fun u hu => (r2pos u (cbox_mono (centreBox_ok hU.ok).2.2 hu)).le
        obtain ⟨m, hm, hcm, hd⟩ := centreOK_of hU.ok (F := rhoU κ c t X)
          (fun q hq => RcU.1.1 q hq) _ rfl
        have S := jTighten_sem RB.1 hm hcm hd
        have D := derH_of_rows RB.2
          (jTighten_g _ (centreBase L P (cellConsts L P) U).1.b.rho.v (hwOf U))
          (jTighten_h _ (centreBase L P (cellConsts L P) U).1.b.rho.v (hwOf U))
        rw [ex]
        exact ⟨e1, S.2.mono (cbox_mono hs), fun _ => (D.mono hs).line2⟩
      exact ⟨l12_lo hR.ok.le (widths_encl hR.ok) hS, l12_hi hR.ok.le (widths_encl hR.ok) hS⟩
    · exact ⟨fun h => by simp [noD] at h, fun h => by simp [noD] at h⟩
  · rw [if_neg hp]
    refine ⟨fun _ => ⟨hz, (val_zeroDn_le hz).trans (C.colIU_R_nonneg IR)⟩, ?_⟩
    exact C.rhoMaxU_hi (Xb := xU L P (cellConsts L P) U nreg) hz hU hR hs F.r3.1.1 F.r2.1.1

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
