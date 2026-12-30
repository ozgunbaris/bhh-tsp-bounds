/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.AreaSound
import TSPCheckL2.Gap2.Fc
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Prob.Plane.Four

/-!
# Soundness of `fcLoBox` (`TSPCheckL2/Gap2/Fc.lean`)

`fcx_eq_lens`: `fc = Λ(r₂, g(|x|), |x|)/(π r₂²)` (the open disc `D₁` and the closed disc of radius
`r₂` differ by a null circle). `fcLoBox_sound`: for every configuration `r₃ ∈ [r₃^{lo}, r₃^{hi}]`,
`s ∈ [s^{lo}, s^{hi}]` with `r₂ = r₃ - s > 0`, `1 ≤ 1/κ` and every `x` with `|x| = r₃ + u`,
`fcLoBox ≤ fc`.
-/

open Set MeasureTheory

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC gPt rhoPt fcLoBox)
open TSPConstant.DirArithModel (val)
open BHHBounds (Pt euclidDist)
open TSPCheck.Elem (mulHi piHi)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `fc = Λ(r₂, g(|x|), |x|)/(π r₂²)`. -/
theorem fcx_eq_lens (κ c t : ℝ) (p2 p3 x : Pt) :
    fcx κ c t p2 p3 x = (Real.pi * nrm p2 ^ 2)⁻¹ *
      lens (nrm p2) (wR κ c t (nrm x) (nrm p3)) (nrm x) := by
  unfold fcx
  congr 1
  have h1 : (D1d p2 : Set Pt) =ᵐ[volume] (cdisk (0, 0) (nrm p2) : Set Pt) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 (D1d_subset p2), measure_empty]
    · refine WP_P7b.sphere_sub (0, 0) (nrm p2) fun z hz => ?_
      have h1 : euclidDist z (0, 0) ≤ nrm p2 := hz.1
      have h2 : ¬ nrm z < nrm p2 := hz.2
      exact le_antisymm h1 (not_lt.1 h2)
  have h2 : (gdisk κ c t (nrm p3) x : Set Pt) =ᵐ[volume] (gdisk κ c t (nrm p3) x : Set Pt) :=
    Filter.Eventually.of_forall fun _ => Iff.rfl
  have hae := ae_eq_set_inter h1 h2
  unfold area
  rw [measure_congr hae]
  have := area_cdisk_inter (0, 0) x (nrm p2) (wR κ c t (nrm x) (nrm p3))
  unfold area at this
  rw [show gdisk κ c t (nrm p3) x = cdisk x (wR κ c t (nrm x) (nrm p3)) from rfl, this,
    BHHBounds.euclidDist_symm]
  rfl

/-- **`fcLoBox`** is a lower bound of `fc` over the box at the radius `r₃ + u`. -/
theorem fcLoBox_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hk : 1 ≤ 1 / κ) {u r3lo r3hi slo shi : α} {r3 s φ : ℝ}
    (hr3 : r3 ∈ Icc (val r3lo) (val r3hi)) (hs : s ∈ Icc (val slo) (val shi)) (hs0 : 0 ≤ s) (hr2 : 0 < r3 - s)
    (hu : 0 ≤ val u) {x : Pt} (hx : nrm x = r3 + val u) :
    Lo (fcLoBox L u r3lo r3hi slo shi) (fcx κ c t (pt2 r3 s φ) (pt3 r3) x) := by
  have hr3' : nrm (pt3 r3) = r3 := nrm_pt3' (by linarith)
  have hr2' : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hr2.le
  rw [fcx_eq_lens, hr2', hr3', hx]
  unfold fcLoBox
  dsimp only
  rw [AF.lensLoF_fun]
  refine lo_max ?_ (lo_zLo (mul_nonneg (inv_nonneg.2 (by positivity)) (lens_nonneg _ _ _)))
  rw [mul_comm, ← div_eq_mul_inv]
  have hρ0 : 0 ≤ r3 + val u := by linarith
  have hr2l : Lo (subDn r3lo shi, isFin r3lo && isFin shi && isFin (subDn r3lo shi)) (r3 - s) :=
    fun hf => by
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨f1, f2⟩, f3⟩ := hf
      have := DirArithModel.subDn_le r3lo shi f1 f2 f3
      exact ⟨f3, by linarith [hr3.1, hs.2]⟩
  have hr2h : Hi (subUp r3hi slo, isFin r3hi && isFin slo && isFin (subUp r3hi slo)) (r3 - s) :=
    fun hf => by
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨f1, f2⟩, f3⟩ := hf
      have := DirArithModel.le_subUp r3hi slo f1 f2 f3
      exact ⟨f3, by linarith [hr3.2, hs.1]⟩
  have hg : Lo ((gPt L u r3lo).lo, (gPt L u r3lo).ok) (wR κ c t (r3 + val u) r3) := by
    refine (lo_of_encl (gPt_encl hL u r3lo)).mono ?_
    unfold Overlap.gR wR
    have h1 : 0 ≤ (r3 - val r3lo) * (1 / κ - 1) := mul_nonneg (by linarith [hr3.1]) (by linarith)
    have e : (r3 + val u - c - t) / κ - r3 - ((val r3lo + val u - c - t) / κ - val r3lo) =
        (r3 - val r3lo) * (1 / κ - 1) := by ring
    linarith
  have hρ : Hi ((rhoPt u r3hi).hi, (rhoPt u r3hi).ok) (r3 + val u) :=
    (hi_of_encl (rhoPt_encl u r3hi)).mono (by linarith [hr3.2])
  have hll := Lens.lensLo_sound hr2l hg hρ hρ0
  have hden : Hi (mulHi piHi (mulHi (subUp r3hi slo, isFin r3hi && isFin slo &&
      isFin (subUp r3hi slo)) (subUp r3hi slo, isFin r3hi && isFin slo && isFin (subUp r3hi slo))))
      (Real.pi * (r3 - s) ^ 2) :=
    (hi_mul piHi_sound (hi_mul hr2h hr2h hr2.le hr2.le) Real.pi_pos.le
      (mul_nonneg hr2.le hr2.le)).mono (le_of_eq (by ring))
  exact lo_div hll hden (lens_nonneg _ _ _) (by positivity)

end Gap2

end

end TSPConstantL2
