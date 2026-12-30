/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainCount

/-!
# G12 (iv): `l12Bounds` on boxes of any widths

`midIn` may return an end of its interval, so a region of a cell can have zero width in one
coordinate. Then the box has volume `0`, `∫_{[a,b]} F = 0`, and a certified end of `l12Bounds`
is `vol · mean = 0` up to its rounding direction. `l12Bounds_lo_gen`, `l12Bounds_hi_gen` need the
slopes, the centre value and the Peano hypothesis only for boxes of positive widths;
`rhoBounds_lo_gen`, `rhoBounds_hi_gen` are the `D^±` bounds for such regions.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Jet Box baseJets centreBox widths rhoBounds l12Mean l12Bounds)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem volume_cbox_zero {a b : Fin 3 → ℝ} {i : Fin 3} (h : a i = b i) : volume (cbox a b) = 0 := by
  simp only [cbox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  fin_cases i <;> simp_all

theorem vol_zero {a b : Fin 3 → ℝ} {i : Fin 3} (h : a i = b i) : vol a b = 0 := by
  unfold vol
  fin_cases i <;> simp_all

theorem degenerate {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) (hlt : ¬ ∀ i, a i < b i) :
    vol a b = 0 ∧ ∀ F : P3 → ℝ, ∫ q in cbox a b, F q = 0 := by
  push_neg at hlt
  obtain ⟨i, hi⟩ := hlt
  have e : a i = b i := le_antisymm (hab i) hi
  refine ⟨vol_zero e, fun F => ?_⟩
  rw [Measure.restrict_eq_zero.2 (volume_cbox_zero e), integral_zero_measure]

/-- **`l12Bounds`, lower end, any widths.** -/
theorem l12Bounds_lo_gen {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool} (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : (∀ i, a i < b i) →
      Encl fc (F (ctr a b)) ∧ JSlopes J F a b ∧ (pe = true → JLine2 J F a b))
    (h : (l12Bounds fc J w pe).1.2 = true) :
    val (l12Bounds fc J w pe).1.1 ≤ ∫ q in cbox a b, F q := by
  by_cases hlt : ∀ i, a i < b i
  · obtain ⟨hfc, hJ, hL⟩ := hS hlt
    exact l12Bounds_lo hab hfc hw hJ (fun hp => ⟨hlt, hL hp⟩) h
  · obtain ⟨hv, hI⟩ := degenerate hab hlt
    rw [hI]
    unfold l12Bounds at h ⊢
    dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hL, -⟩, -⟩ := h
    have E := (vol_encl hw).mul (Encl.point (l12Mean fc J w pe).1.1)
    have k := (E hL).2.2.1
    rw [hv, zero_mul] at k
    exact k

/-- **`l12Bounds`, upper end, any widths.** -/
theorem l12Bounds_hi_gen {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ} {J : Jet α}
    {fc : Ival α} {w : TSPCheckL2.Gap2.MainCell.T3 (Ival α)} {pe : Bool} (hw : ∀ i, Encl (w.get i) (b i - a i))
    (hS : (∀ i, a i < b i) →
      Encl fc (F (ctr a b)) ∧ JSlopes J F a b ∧ (pe = true → JLine2 J F a b))
    (h : (l12Bounds fc J w pe).2.2 = true) :
    ∫ q in cbox a b, F q ≤ val (l12Bounds fc J w pe).2.1 := by
  by_cases hlt : ∀ i, a i < b i
  · obtain ⟨hfc, hJ, hL⟩ := hS hlt
    exact l12Bounds_hi hab hfc hw hJ (fun hp => ⟨hlt, hL hp⟩) h
  · obtain ⟨hv, hI⟩ := degenerate hab hlt
    rw [hI]
    unfold l12Bounds at h ⊢
    dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hU, -⟩, -⟩ := h
    have E := (vol_encl hw).mul (Encl.point (l12Mean fc J w pe).2.1)
    have k := (E hU).2.2.2
    rw [hv, zero_mul] at k
    exact k

/-- **`D⁻` of a region of any widths.** -/
theorem rhoBounds_lo_gen {L : LevelC α} {B R : Box α} (okB : BoxOK B) (okR : BoxOK R)
    (sub : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R))
    (pos : ∀ q ∈ cbox (boxLo B) (boxHi B), 0 ≤ crd q 0 ∧ crd q 1 ≤ crd q 0)
    (hf : (rhoBounds L (baseJets L B).rho R).1.2 = true) :
    val (rhoBounds L (baseJets L B).rho R).1.1 ≤ ∫ q in cbox (boxLo R) (boxHi R), rhoF q :=
  l12Bounds_lo_gen okR.le (widths_encl okR) (fun hlt =>
    have h := rhoBounds_args (L := L) ⟨okB, okR, sub, hlt, pos⟩
    ⟨h.1, (h.2.sem1 hlt).2, fun _ => h.2.line2⟩) hf

/-- **`D⁺` of a region of any widths.** -/
theorem rhoBounds_hi_gen {L : LevelC α} {B R : Box α} (okB : BoxOK B) (okR : BoxOK R)
    (sub : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R))
    (pos : ∀ q ∈ cbox (boxLo B) (boxHi B), 0 ≤ crd q 0 ∧ crd q 1 ≤ crd q 0)
    (hf : (rhoBounds L (baseJets L B).rho R).2.2 = true) :
    ∫ q in cbox (boxLo R) (boxHi R), rhoF q ≤ val (rhoBounds L (baseJets L B).rho R).2.1 :=
  l12Bounds_hi_gen okR.le (widths_encl okR) (fun hlt =>
    have h := rhoBounds_args (L := L) ⟨okB, okR, sub, hlt, pos⟩
    ⟨h.1, (h.2.sem1 hlt).2, fun _ => h.2.line2⟩) hf

end MainCell

end

end Gap2

end TSPConstantL2
