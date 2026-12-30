/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsFace

/-!
# G12 (v): the trigonometric ranges `trigR` of the aligned cells

`trigR_sound`: for an angle `x ∈ [lo, hi] ∩ [0, π]` the four ranges of `trigR lo hi` enclose
`cos x`, `sin x`, `sin (x/2)` and `σ(x) = sin² (x/2)`. When `hi` is not certified below `π_lo`
(`top`), the ranges of `[lo, π_lo]` are widened to `[lo, π]` by monotonicity from the point `lo`:
`cos x ≤ cos lo`, `sin (lo/2) ≤ sin (x/2)`, `σ(lo) ≤ σ(x)`, `sin x ≥ 0`, and `sin x ≤ sin lo` when
`lo ≥ π/2` (the case `[lo, π_lo] ⊆ [0, π/2]` uses the upper end `1`, checker change of 10:15).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (sigF sigF_mono sigF_le_one sin_half_nonneg cut0_encl pm1_encl
  inPi_spec cosIvP_sound sinIvP_sound sinHalfIvP_sound sigRangeP_sound sc2_lo sc2_hi)
open TSPCheckL2.Gap2.MainCell (cosIvP sinIvP sinHalfIvP sigRangeP sc2 inPi pm1)
open TSPCheckL2.Gap2.Cells (trigR)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem pm1_lo_le (hu : UnitOK α) {x : ℝ} (h : -1 ≤ x) : val (pm1 : Ival α).lo ≤ x := by
  obtain ⟨-, -, -, -, -, -, f1, v1⟩ := unitOK_spec hu
  obtain ⟨-, vn⟩ := val_neg (oneUp : α) f1
  show val (neg (oneUp : α)) ≤ x
  rw [vn, v1]; exact h

theorem pm1_hi_ge (hu : UnitOK α) {x : ℝ} (h : x ≤ 1) : x ≤ val (pm1 : Ival α).hi := by
  obtain ⟨-, -, -, -, -, -, -, v1⟩ := unitOK_spec hu
  show x ≤ val (oneUp : α)
  rw [v1]; exact h

/-- **The trigonometric ranges** of `trigR`. -/
theorem trigR_sound (hu : UnitOK α) {lo hi : α} {x : ℝ} (hx : val lo ≤ x) (hx' : x ≤ val hi)
    (h0 : 0 ≤ x) (hp : x ≤ Real.pi) :
    Encl (trigR lo hi).C (Real.cos x) ∧ Encl (trigR lo hi).S (Real.sin x) ∧
      Encl (trigR lo hi).hs (Real.sin (x / 2)) ∧ Encl (trigR lo hi).sg (sigF x) := by
  obtain ⟨fz, vz, -, -, -, -, f1, v1⟩ := unitOK_spec hu
  have hpi := Real.pi_pos
  unfold trigR
  by_cases htop : (le hi (piLo : α × Bool).1 && (piLo : α × Bool).2) = true
  · simp only [htop, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact ⟨cosIvP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx',
      sinIvP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx',
      sinHalfIvP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx',
      sigRangeP_sound (sc2_lo lo hi) (sc2_hi lo hi) hx hx' h0 hp⟩
  have htop' : (le hi (piLo : α × Bool).1 && (piLo : α × Bool).2) = false :=
    Bool.eq_false_iff.2 htop
  simp only [htop', Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  set hi1 : α := (piLo : α × Bool).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `cos`
    apply Encl.mkChk
    intro hok _ _
    obtain ⟨-, vn⟩ := val_neg (oneUp : α) f1
    refine ⟨by rw [vn, v1]; exact Real.neg_one_le_cos x, ?_⟩
    by_cases hp' : inPi lo hi1 = true
    · obtain ⟨-, -, l0, lh, -⟩ := inPi_spec hp'
      have E := cosIvP_sound (sc2_lo lo hi1) (sc2_hi lo hi1) le_rfl lh
      exact (Real.cos_le_cos_of_nonneg_of_le_pi l0 hp hx).trans (E.le_hi hok)
    · have e : cosIvP lo hi1 (sc2 lo hi1) = pm1 := by unfold cosIvP; simp [hp']
      rw [e]; exact pm1_hi_ge hu (Real.cos_le_one x)
  · -- `sin`
    apply Encl.mkChk
    intro hok _ _
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hS, hm⟩ := hok
    obtain ⟨-, -, -, vm⟩ := minChk_spec hm
    refine ⟨?_, ?_⟩
    · rw [vm]
      exact (min_le_right _ _).trans ((val_zeroDn_le fz).trans
        (Real.sin_nonneg_of_nonneg_of_le_pi h0 hp))
    split_ifs with hc
    · rw [v1]; exact Real.sin_le_one x
    by_cases hp' : inPi lo hi1 = true
    · obtain ⟨-, -, l0, lh, -⟩ := inPi_spec hp'
      have ha : ¬ ((leFin hi1 (piHalfLo : α × Bool).1 && (piHalfLo : α × Bool).2) = true) := by
        intro h
        apply hc
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨⟨hp', h.1⟩, h.2⟩
      by_cases hb : (leFin (piHalfHi : α × Bool).1 lo && (piHalfHi : α × Bool).2) = true
      · simp only [Bool.and_eq_true] at hb
        obtain ⟨-, -, k⟩ := leFin_sound hb.1
        have kp := (Elem.piHalfHi_sound (α := α) hb.2).2
        have E := sinIvP_sound (sc2_lo lo hi1) (sc2_hi lo hi1) le_rfl lh
        refine le_trans ?_ (E.le_hi hS)
        rw [← Real.sin_pi_sub (val lo), ← Real.sin_pi_sub x]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      · have e : (sinIvP lo hi1 (sc2 lo hi1)).hi = oneUp := by
          unfold sinIvP; simp only [hp', ↓reduceIte, ha, hb]; rfl
        rw [e, v1]; exact Real.sin_le_one x
    · have e : sinIvP lo hi1 (sc2 lo hi1) = pm1 := by unfold sinIvP; simp [hp']
      rw [e]; exact pm1_hi_ge hu (Real.sin_le_one x)
  · -- `sin (x/2)`
    apply Encl.mkChk
    intro hok _ _
    refine ⟨?_, by rw [v1]; exact Real.sin_le_one _⟩
    by_cases hp' : inPi lo hi1 = true
    · obtain ⟨-, -, l0, lh, -⟩ := inPi_spec hp'
      have E := sinHalfIvP_sound (sc2_lo lo hi1) (sc2_hi lo hi1) le_rfl lh
      exact (E.lo_le hok).trans
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
    · have e : sinHalfIvP lo hi1 (sc2 lo hi1) = pm1 := by unfold sinHalfIvP; simp [hp']
      rw [e]; exact pm1_lo_le hu (Real.neg_one_le_sin _)
  · -- `σ`
    apply Encl.mkChk
    intro hok _ _
    refine ⟨?_, by rw [v1]; exact sigF_le_one x⟩
    by_cases hp' : inPi lo hi1 = true
    · obtain ⟨-, -, l0, lh, lpi⟩ := inPi_spec hp'
      have E := sigRangeP_sound (sc2_lo lo hi1) (sc2_hi lo hi1) le_rfl lh l0 (lh.trans lpi)
      exact (E.lo_le hok).trans (sigF_mono l0 hx hp)
    · have e : sinHalfIvP lo hi1 (sc2 lo hi1) = pm1 := by unfold sinHalfIvP; simp [hp']
      have hs : Encl (sinHalfIvP lo hi1 (sc2 lo hi1)) (Real.sin (x / 2)) := by
        rw [e]; exact pm1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)
      have E : Encl (sigRangeP lo hi1 (sc2 lo hi1)) (sigF x) := by
        unfold sigRangeP; dsimp only
        exact (cut0_encl hs (sin_half_nonneg h0 hp)).sqr
      exact E.lo_le hok

end Cells

end

end Gap2

end TSPConstantL2
