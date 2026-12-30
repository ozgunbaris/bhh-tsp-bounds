/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsColU

/-!
# G12 (v): `D⁺` of a parameter region where `r₂ ≤ 0` may occur (`rhoMaxU`)

`Ctx.rhoMaxU_hi`: for a region `R` of a `u`-box `U` in the unit cube and base jets whose `r₃` and
`r₂` rows enclose `r₃(u)`, `r₂(u)` on `U`, the value of `rhoMaxU` bounds
`∫_R Jac · ρ ∘ x` from above. Pointwise, `ρ(x) = 0` outside `0 < s < r₃`, `0 < φ < π`, and there
`Jac · ρ(x) ≤ (r₃b - r₃a) sw^hi df π · 4π² (r₂^hi)³ r₃^hi e^{-π r3l²}` (`0 ≤ pw ≤ π`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd boxLo boxHi BoxOK SubBox cbox_mono HiB JVal
  measurableSet_cbox isCompact_cbox integral_cbox_const vol_encl vol_nonneg' widths_encl
  fourPi2_encl piI_encl gaussF)
open TSPCheckL2.Gap2.MainCell (Box Base widths fourPi2 piI)
open TSPCheckL2.Gap2 (LevelC expNegIv)
open TSPCheckL2.Gap2.Cells (CellP cellConsts rhoMaxU linK)

variable {α : Type} [DirArith α] [DirArithModel α]

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- **`D⁺` from `rhoMaxU`.** -/
theorem rhoMaxU_hi (hz : isFin (zeroDn : α) = true) {U R : Box α} (hU : UOK U) (hR : UOK R)
    (hs : SubBox (boxLo U) (boxHi U) (boxLo R) (boxHi R)) {Xb : Base α}
    (h3 : JVal Xb.r3 (r3U X) (boxLo U) (boxHi U)) (h2 : JVal Xb.r2 (r2U κ c t X) (boxLo U) (boxHi U)) :
    HiB (rhoMaxU (cellConsts L P) Xb (widths R))
      (colIU κ c t (alignedMap κ c t X) (boxLo R) (boxHi R)).2.2.2 := by
  intro hf
  have hle : ∀ i, boxLo R i ≤ boxHi R i := hR.ok.le
  have hsub : ∀ u ∈ cbox (boxLo R) (boxHi R), u ∈ cbox (boxLo U) (boxHi U) :=
    fun u hu => cbox_mono hs hu
  have rhoE : ∀ u, rho ((alignedMap κ c t X).map u).1 ((alignedMap κ c t X).map u).2.1
      ((alignedMap κ c t X).map u).2.2 =
      if 0 < sU κ c t X u ∧ sU κ c t X u < r3U X u ∧ 0 < phU κ c t X u ∧ phU κ c t X u < Real.pi
      then 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
        Real.exp (-(Real.pi * r3U X u ^ 2)) else 0 := fun u => rfl
  show isFin _ = true ∧ (∫ u in cbox (boxLo R) (boxHi R), (alignedMap κ c t X).jac u *
    rho ((alignedMap κ c t X).map u).1 ((alignedMap κ c t X).map u).2.1
      ((alignedMap κ c t X).map u).2.2) ≤ _
  unfold rhoMaxU at hf ⊢
  dsimp only at hf ⊢
  by_cases h0 : (Xb.r2.v.ok && le Xb.r2.v.hi zeroDn) = true
  · rw [if_pos h0] at hf ⊢
    simp only [Bool.and_eq_true] at h0
    have e : ∀ u ∈ cbox (boxLo R) (boxHi R), (alignedMap κ c t X).jac u *
        rho ((alignedMap κ c t X).map u).1 ((alignedMap κ c t X).map u).2.1
          ((alignedMap κ c t X).map u).2.2 = 0 := by
      intro u hu
      obtain ⟨-, fh, -, hh⟩ := h2 u (hsub u hu) h0.1
      have k1 := le_sound _ _ fh hz h0.2
      have k2 := val_zeroDn_le hz
      rw [rhoE, if_neg, mul_zero]
      rintro ⟨-, hs', -, -⟩
      unfold r2U at hh
      linarith
    rw [setIntegral_congr_fun (measurableSet_cbox _ _) e, integral_zero]
    exact isNonneg_sound hf
  · rw [if_neg h0] at hf ⊢
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨hUo, hmo⟩, h2o⟩, h3o⟩, hq1⟩, hlo⟩, hhi⟩, hsw⟩ := hf
    have Kr := C.ck
    generalize hr3l : (if isNonneg Xb.r3.v.lo = true then Xb.r3.v.lo else zeroDn) = r3l
      at hlo hmo hUo ⊢
    obtain ⟨fq1, vq1⟩ := isNonneg_sound hq1
    obtain ⟨flo, vlo⟩ := isNonneg_sound hlo
    obtain ⟨fr3h, vr3h⟩ := isNonneg_sound hhi
    have hdf := C.df_pos
    have hh := C.h_pos'
    set swh := (linK (cellConsts L P).sw0 (cellConsts L P).sw1 Xb.r3.v).hi with hswh
    set Mv := 4 * Real.pi ^ 2 * (val Xb.r2.v.hi ^ 3 * val Xb.r3.v.hi * gaussF (val r3l)) *
      ((X.r3b - X.r3a) * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld) * val swh * Real.pi) with hMv
    have em : Encl ((fourPi2.mul ((((Ival.point Xb.r2.v.hi).npow 3).mul
        (Ival.point Xb.r3.v.hi)).mul (expNegIv (piI.mul (Ival.point r3l).sqr)))).mul
        ((((cellConsts L P).h1.mul (cellConsts L P).df).mul (Ival.point swh)).mul piI)) Mv := by
      refine ((fourPi2_encl.mul ((((Encl.point _).npow 3).mul (Encl.point _)).mul
        (expNegIv_encl (piI_encl.mul (Encl.point r3l).sqr) (by positivity)))).mul
        (((Kr.h1.mul Kr.df).mul (Encl.point swh)).mul piI_encl)).congr ?_
      rw [hMv]; unfold gaussF; ring
    obtain ⟨-, -, -, mh⟩ := em hmo
    -- the pointwise bound
    have hb : ∀ u ∈ cbox (boxLo R) (boxHi R), (alignedMap κ c t X).jac u *
        rho ((alignedMap κ c t X).map u).1 ((alignedMap κ c t X).map u).2.1
          ((alignedMap κ c t X).map u).2.2 ≤ Mv := by
      intro u hu
      have huU := hsub u hu
      obtain ⟨-, -, -, m1, m2, -⟩ := hU.mem huU
      have sw0 : 0 ≤ swU κ c t X u := C.sw_unit m1
      have esw : Encl (linK (cellConsts L P).sw0 (cellConsts L P).sw1 Xb.r3.v) (swU κ c t X u) :=
        (Kr.sw0.add (Kr.sw1.mul (h3 u huU))).congr (by
          unfold swU swF r3U; rw [sStar_eq]; ring)
      obtain ⟨-, -, -, swle⟩ := esw hsw
      have pw0 : 0 ≤ pwU κ c t X u := C.pwU_nonneg hU huU
      have pwle : pwU κ c t X u ≤ Real.pi := by
        have l := C.face_range C.hR.lo (r3U X u, sU κ c t X u)
        have h' := C.face_range C.hR.hi (r3U X u, sU κ c t X u)
        unfold pwU faceU
        linarith [l.1, h'.2]
      have gpos : 0 ≤ gaussF (val r3l) := (Real.exp_pos _).le
      have jac0 : 0 ≤ (X.r3b - X.r3a) * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld) * val swh *
          Real.pi := by
        have := sw0.trans swle
        positivity
      have M0 : 0 ≤ Mv := by
        rw [hMv]
        have := pow_nonneg vq1 3
        positivity
      have ejac : (alignedMap κ c t X).jac u =
          (X.r3b - X.r3a) * swU κ c t X u * (((X.fhn / X.fhd : ℝ) - X.fln / X.fld) * pwU κ c t X u) :=
        rfl
      rw [rhoE]
      split_ifs with hsupp
      · obtain ⟨hs0, hsr, -, -⟩ := hsupp
        obtain ⟨-, -, -, hq⟩ := h2 u huU h2o
        obtain ⟨-, -, l3, u3⟩ := h3 u huU h3o
        have hr3 : 0 < r3U X u := hs0.trans hsr
        have hr2 : 0 < r3U X u - sU κ c t X u := by linarith
        have hr2' : r3U X u - sU κ c t X u ≤ val Xb.r2.v.hi := by unfold r2U at hq; linarith
        have hl : val r3l ≤ r3U X u := by
          rw [← hr3l]
          split_ifs
          · exact l3
          · exact (val_zeroDn_le hz).trans hr3.le
        have hg : Real.exp (-(Real.pi * r3U X u ^ 2)) ≤ gaussF (val r3l) := by
          unfold gaussF
          apply Real.exp_le_exp.2
          have : val r3l ^ 2 ≤ r3U X u ^ 2 := by nlinarith
          nlinarith [Real.pi_pos]
        have p3 : (r3U X u - sU κ c t X u) ^ 3 ≤ val Xb.r2.v.hi ^ 3 :=
          pow_le_pow_left₀ hr2.le hr2' 3
        have e1 : 0 ≤ Real.exp (-(Real.pi * r3U X u ^ 2)) := (Real.exp_pos _).le
        have k1 : r3U X u * (r3U X u - sU κ c t X u) ^ 3 ≤ val Xb.r3.v.hi * val Xb.r2.v.hi ^ 3 :=
          mul_le_mul u3 p3 (pow_nonneg hr2.le 3) vr3h
        have k2 : r3U X u * (r3U X u - sU κ c t X u) ^ 3 * Real.exp (-(Real.pi * r3U X u ^ 2)) ≤
            val Xb.r3.v.hi * val Xb.r2.v.hi ^ 3 * gaussF (val r3l) :=
          mul_le_mul k1 hg e1 (mul_nonneg vr3h (pow_nonneg vq1 3))
        have kj : (alignedMap κ c t X).jac u ≤
            (X.r3b - X.r3a) * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld) * val swh * Real.pi := by
          rw [ejac]
          have a1 : swU κ c t X u * pwU κ c t X u ≤ val swh * Real.pi :=
            mul_le_mul swle pwle pw0 (sw0.trans swle)
          calc (X.r3b - X.r3a) * swU κ c t X u * (((X.fhn / X.fhd : ℝ) - X.fln / X.fld) *
                pwU κ c t X u)
              = ((X.r3b - X.r3a) * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) *
                (swU κ c t X u * pwU κ c t X u) := by ring
            _ ≤ ((X.r3b - X.r3a) * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) * (val swh * Real.pi) :=
                mul_le_mul_of_nonneg_left a1 (mul_nonneg hh.le hdf.le)
            _ = _ := by ring
        have j0 : 0 ≤ (alignedMap κ c t X).jac u := by
          rw [ejac]; positivity
        have r0 : 0 ≤ 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
            Real.exp (-(Real.pi * r3U X u ^ 2)) := by
          have := pow_nonneg hr2.le 3
          positivity
        have rle : 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
            Real.exp (-(Real.pi * r3U X u ^ 2)) ≤
            4 * Real.pi ^ 2 * (val Xb.r2.v.hi ^ 3 * val Xb.r3.v.hi * gaussF (val r3l)) := by
          have hp : 0 ≤ 4 * Real.pi ^ 2 := by positivity
          calc 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
                Real.exp (-(Real.pi * r3U X u ^ 2))
              = 4 * Real.pi ^ 2 * (r3U X u * (r3U X u - sU κ c t X u) ^ 3 *
                Real.exp (-(Real.pi * r3U X u ^ 2))) := by ring
            _ ≤ 4 * Real.pi ^ 2 * (val Xb.r3.v.hi * val Xb.r2.v.hi ^ 3 * gaussF (val r3l)) :=
                mul_le_mul_of_nonneg_left k2 hp
            _ = _ := by ring
        rw [hMv]
        calc (alignedMap κ c t X).jac u * (4 * Real.pi ^ 2 * r3U X u *
              (r3U X u - sU κ c t X u) ^ 3 * Real.exp (-(Real.pi * r3U X u ^ 2)))
            ≤ ((X.r3b - X.r3a) * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld) * val swh * Real.pi) *
              (4 * Real.pi ^ 2 * (val Xb.r2.v.hi ^ 3 * val Xb.r3.v.hi * gaussF (val r3l))) :=
              mul_le_mul kj rle r0 jac0
          _ = _ := by ring
      · rw [mul_zero]; exact M0
    have hint : IntegrableOn (fun u => (alignedMap κ c t X).jac u *
        rho ((alignedMap κ c t X).map u).1 ((alignedMap κ c t X).map u).2.1
          ((alignedMap κ c t X).map u).2.2) (cbox (boxLo R) (boxHi R)) :=
      (C.integrableOn_u integrable_rho).mono_set hR.inUnit.cbox_sub
    have hI := setIntegral_mono_on hint (continuousOn_const.integrableOn_compact (isCompact_cbox _ _))
      (measurableSet_cbox _ _) hb
    rw [integral_cbox_const hle] at hI
    have eV := ((vol_encl (widths_encl hR.ok)).mul (Encl.point _)) hUo
    obtain ⟨fU, -, -, uh⟩ := eV
    have hv := vol_nonneg' hle
    refine ⟨?_, hI.trans ((mul_le_mul_of_nonneg_left mh hv).trans uh)⟩
    exact (((vol_encl (widths_encl hR.ok)).mul (Encl.point _)) hUo).2.1

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
