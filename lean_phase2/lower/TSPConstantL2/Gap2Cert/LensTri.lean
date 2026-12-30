/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.LensReal

/-!
# Lens jets: the triangle of a crossing point, the half chord and the Hessian entries

For the lens `A = lens a b d` (`a, b` the radii, `d` the distance) with the angles
`α = lensAng a b d` (at the centre of radius `a`), `β = lensAng b a d` and `γ = lensAng a d b` (at
a crossing point):

* `angH_eq_lensAng`: the half-angles of `LensReal.lean` are these angles;
* `halfChord_eq`: `a √(1 - cos² α) = √P/(2d)` for `a, d > 0` (the clamped `∂_d A = -√P/d`);
* `lensP_nonpos_*`: `P ≤ 0` off the crossing set, so the half chord is `0` there;
* the six entries `hAA … hBD` of `lensHq` (`lensHq_eq`) and their forms through `α, β, γ`
  (`hAA_eq` … `hBD_eq`);
* `hsq_sub_a`, `hsq_sub_b`, `hsq_sub_d`, `pa_sub_d`: the differences of `h² = P/(4d²)` and of
  `p_a = (d² + a² - b²)/(2d)` along one coordinate, whose signs give the corner rules of
  `half_chord_iv`.
-/

open Set

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

namespace Lens

theorem angH_eq_lensAng {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (ht : 0 ≤ t) :
    angH s ρ t = lensAng s t ρ := by
  rw [angH_eq_arccos hs hρ ht]
  unfold lensAng lensCos cC
  congr 1
  ring

theorem lensP_swap (s t ρ : ℝ) : lensP s ρ t = lensP s t ρ := by unfold lensP; ring

theorem LensCross.swap {s t ρ : ℝ} (h : LensCross s t ρ) : LensCross s ρ t := by
  obtain ⟨hs, ht, h1, h2⟩ := h
  have h1' := abs_lt.mp h1
  refine ⟨hs, lt_of_le_of_lt (abs_nonneg _) h1, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- The half chord: `s √(1 - cos² θ_s) = √P/(2ρ)` for `s, ρ > 0`. -/
theorem halfChord_eq {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    s * √(1 - lensCos s t ρ ^ 2) = √(lensP s t ρ) / (2 * ρ) := by
  rw [show lensCos s t ρ = (ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s) from rfl,
    sqrt_one_sub_lensCos_sq hs hρ]
  field_simp

theorem lensP_nonpos_of_add_le {s t ρ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t ≤ ρ) :
    lensP s t ρ ≤ 0 := by
  unfold lensP
  have e1 : (s + t - ρ) * (ρ + s - t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have e2 := mul_nonpos_of_nonpos_of_nonneg e1 (show 0 ≤ ρ - s + t by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg e2 (by linarith)

theorem lensP_nonpos_of_le_sub {s t ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (h : ρ ≤ t - s) :
    lensP s t ρ ≤ 0 := by
  unfold lensP
  have e1 : (s + t - ρ) * (ρ + s - t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have e2 := mul_nonpos_of_nonpos_of_nonneg e1 (show 0 ≤ ρ - s + t by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg e2 (by linarith)

theorem lensP_nonpos_of_le_sub' {s t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (h : ρ ≤ s - t) :
    lensP s t ρ ≤ 0 := by
  rw [← lensP_comm]; exact lensP_nonpos_of_le_sub ht hρ h

/-- One factor of `P` at most `0` (positive radii and distance) gives `P ≤ 0`. -/
theorem lensP_nonpos_of_factor {s t ρ : ℝ} (hs : 0 < s) (ht : 0 < t) (hρ : 0 < ρ)
    (h : s + t - ρ ≤ 0 ∨ ρ + s - t ≤ 0 ∨ ρ - s + t ≤ 0) : lensP s t ρ ≤ 0 := by
  rcases h with h | h | h
  · exact lensP_nonpos_of_add_le hs.le ht.le (by linarith)
  · exact lensP_nonpos_of_le_sub hs.le hρ.le (by linarith)
  · exact lensP_nonpos_of_le_sub' ht.le hρ.le (by linarith)

/-- `P/(4ρ²) = s² - p_s²` with `p_s = (ρ² + s² - t²)/(2ρ)`. -/
theorem lensP_div_eq {s t ρ : ℝ} (hρ : 0 < ρ) :
    lensP s t ρ / (2 * ρ) ^ 2 = s ^ 2 - ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ)) ^ 2 := by
  rw [lensP_eq]; field_simp; ring

/-- The half chord is at most each radius. -/
theorem halfChord_le {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    √(lensP s t ρ) / (2 * ρ) ≤ s := by
  rw [← halfChord_eq (t := t) hs hρ]
  have : √(1 - lensCos s t ρ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (lensCos s t ρ)]
  nlinarith [Real.sqrt_nonneg (1 - lensCos s t ρ ^ 2)]

/-! ## The six entries of the Hessian -/

def hAA (a b d : ℝ) : ℝ := 2 * lensAng a b d - 2 * (a ^ 2 + b ^ 2 - d ^ 2) / √(lensP a b d)
def hBB (a b d : ℝ) : ℝ := 2 * lensAng b a d - 2 * (a ^ 2 + b ^ 2 - d ^ 2) / √(lensP a b d)
def hDD (a b d : ℝ) : ℝ := (d ^ 4 - (a ^ 2 - b ^ 2) ^ 2) / (d ^ 2 * √(lensP a b d))
def hAB (a b d : ℝ) : ℝ := 4 * a * b / √(lensP a b d)
def hAD (a b d : ℝ) : ℝ := -2 * a * (d ^ 2 - a ^ 2 + b ^ 2) / (d * √(lensP a b d))
def hBD (a b d : ℝ) : ℝ := -2 * b * (d ^ 2 + a ^ 2 - b ^ 2) / (d * √(lensP a b d))

/-- `lensHq` through the six entries. -/
theorem lensHq_eq (a b d x y z : ℝ) :
    lensHq a b d x y z = hAA a b d * x ^ 2 + hBB a b d * y ^ 2 + hDD a b d * z ^ 2 +
      2 * hAB a b d * x * y + 2 * hAD a b d * x * z + 2 * hBD a b d * y * z := by
  unfold lensHq hAA hBB hDD hAB hAD hBD; ring

/-- `sin γ = √P/(2ab)` at a crossing point. -/
theorem sin_gam {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sin (lensAng a d b) = √(lensP a b d) / (2 * a * b) := by
  rw [sin_lensAng ha hb, lensP_swap]; ring

theorem cos_gam {a b d : ℝ} (h : LensCross a b d) :
    Real.cos (lensAng a d b) = (a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b) := by
  rw [cos_lensAng (LensCross.swap h)]; unfold lensCos; ring_nf

theorem cos_alp {a b d : ℝ} (h : LensCross a b d) :
    Real.cos (lensAng a b d) = (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d * a) := cos_lensAng h

theorem cos_bet {a b d : ℝ} (h : LensCross a b d) :
    Real.cos (lensAng b a d) = (d ^ 2 + b ^ 2 - a ^ 2) / (2 * d * b) := cos_lensAng h.symm

section Entries

variable {a b d : ℝ} (h : LensCross a b d)
include h

theorem sqrtP_pos : 0 < √(lensP a b d) := Real.sqrt_pos.2 h.lensP_pos

theorem inv_sin_gam : 1 / Real.sin (lensAng a d b) = 2 * a * b / √(lensP a b d) := by
  rw [sin_gam h.1 h.2.1]
  have := sqrtP_pos h
  have := h.1; have := h.2.1
  field_simp

theorem cot_gam :
    Real.cos (lensAng a d b) / Real.sin (lensAng a d b) =
      (a ^ 2 + b ^ 2 - d ^ 2) / √(lensP a b d) := by
  rw [div_eq_mul_one_div (Real.cos _), inv_sin_gam h, cos_gam h]
  have := sqrtP_pos h
  have := h.1; have := h.2.1
  field_simp

theorem hAA_eq : hAA a b d =
    2 * lensAng a b d - 2 * (Real.cos (lensAng a d b) / Real.sin (lensAng a d b)) := by
  rw [cot_gam h]; unfold hAA; ring

theorem hBB_eq : hBB a b d =
    2 * lensAng b a d - 2 * (Real.cos (lensAng a d b) / Real.sin (lensAng a d b)) := by
  rw [cot_gam h]; unfold hBB; ring

theorem hAB_eq : hAB a b d = 2 * (1 / Real.sin (lensAng a d b)) := by
  rw [inv_sin_gam h]; unfold hAB; ring

theorem hDD_eq : hDD a b d = 2 * ((Real.cos (lensAng a b d) * Real.cos (lensAng b a d)) *
    (1 / Real.sin (lensAng a d b))) := by
  rw [inv_sin_gam h, cos_alp h, cos_bet h]
  have := sqrtP_pos h
  have := h.1; have := h.2.1; have := h.rho_pos
  unfold hDD
  field_simp
  ring

theorem hAD_eq : hAD a b d = -2 * (Real.cos (lensAng b a d) * (1 / Real.sin (lensAng a d b))) := by
  rw [inv_sin_gam h, cos_bet h]
  have := sqrtP_pos h
  have := h.1; have := h.2.1; have := h.rho_pos
  unfold hAD
  field_simp
  ring

theorem hBD_eq : hBD a b d = -2 * (Real.cos (lensAng a b d) * (1 / Real.sin (lensAng a d b))) := by
  rw [inv_sin_gam h, cos_alp h]
  have := sqrtP_pos h
  have := h.1; have := h.2.1; have := h.rho_pos
  unfold hBD
  field_simp

end Entries

/-! ## Differences along one coordinate (corner rules of the half chord) -/

/-- `h² = s² - p_s²` along `s`. -/
theorem hsq_sub_a {a1 a2 b d : ℝ} (hd : 0 < d) :
    lensP a2 b d / (2 * d) ^ 2 - lensP a1 b d / (2 * d) ^ 2 =
      (a2 ^ 2 - a1 ^ 2) * ((d ^ 2 + b ^ 2 - a1 ^ 2) + (d ^ 2 + b ^ 2 - a2 ^ 2)) / (4 * d ^ 2) := by
  rw [lensP_eq, lensP_eq]; field_simp; ring

/-- Along `d`. -/
theorem hsq_sub_d {a b d1 d2 : ℝ} (h1 : 0 < d1) (h2 : 0 < d2) :
    lensP a b d2 / (2 * d2) ^ 2 - lensP a b d1 / (2 * d1) ^ 2 =
      (d2 ^ 2 - d1 ^ 2) * ((a ^ 2 - b ^ 2) ^ 2 - d1 ^ 2 * d2 ^ 2) / (4 * d1 ^ 2 * d2 ^ 2) := by
  rw [lensP_eq, lensP_eq]; field_simp; ring

/-- `p_a = (d² + a² - b²)/(2d)` along `d`. -/
theorem pa_sub_d {a b d1 d2 : ℝ} (h1 : 0 < d1) (h2 : 0 < d2) :
    (d2 ^ 2 + a ^ 2 - b ^ 2) / (2 * d2) - (d1 ^ 2 + a ^ 2 - b ^ 2) / (2 * d1) =
      (d2 - d1) * (d1 * d2 - (a ^ 2 - b ^ 2)) / (2 * d1 * d2) := by
  field_simp; ring

/-- `h²` is monotone in `a` where `S₂ = d² + b² - a²` has a sign. -/
theorem hsq_mono_a {a1 a2 b d : ℝ} (hd : 0 < d) (ha1 : 0 ≤ a1) (h12 : a1 ≤ a2)
    (hs : (0 ≤ d ^ 2 + b ^ 2 - a1 ^ 2 ∧ 0 ≤ d ^ 2 + b ^ 2 - a2 ^ 2)) :
    lensP a1 b d / (2 * d) ^ 2 ≤ lensP a2 b d / (2 * d) ^ 2 := by
  rw [← sub_nonneg, hsq_sub_a hd]
  have : 0 ≤ a2 ^ 2 - a1 ^ 2 := by nlinarith
  exact div_nonneg (mul_nonneg this (by linarith [hs.1, hs.2])) (by positivity)

theorem hsq_anti_a {a1 a2 b d : ℝ} (hd : 0 < d) (ha1 : 0 ≤ a1) (h12 : a1 ≤ a2)
    (hs : (d ^ 2 + b ^ 2 - a1 ^ 2 ≤ 0 ∧ d ^ 2 + b ^ 2 - a2 ^ 2 ≤ 0)) :
    lensP a2 b d / (2 * d) ^ 2 ≤ lensP a1 b d / (2 * d) ^ 2 := by
  rw [← sub_nonneg]
  have e := hsq_sub_a (a1 := a1) (a2 := a2) (b := b) hd
  have : lensP a1 b d / (2 * d) ^ 2 - lensP a2 b d / (2 * d) ^ 2 =
      (a2 ^ 2 - a1 ^ 2) * (-((d ^ 2 + b ^ 2 - a1 ^ 2) + (d ^ 2 + b ^ 2 - a2 ^ 2))) / (4 * d ^ 2) := by
    rw [← neg_sub, e]; ring
  rw [this]
  have : 0 ≤ a2 ^ 2 - a1 ^ 2 := by nlinarith
  have h' : 0 ≤ -((d ^ 2 + b ^ 2 - a1 ^ 2) + (d ^ 2 + b ^ 2 - a2 ^ 2)) := by linarith
  exact div_nonneg (mul_nonneg this h') (by positivity)

/-- `h²` is antitone in `d` where `S₁ S₂ = d⁴ - (a² - b²)² ≥ 0`. -/
theorem hsq_anti_d {a b d1 d2 : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2)
    (hs : (a ^ 2 - b ^ 2) ^ 2 ≤ d1 ^ 4 ∧ (a ^ 2 - b ^ 2) ^ 2 ≤ d2 ^ 4) :
    lensP a b d2 / (2 * d2) ^ 2 ≤ lensP a b d1 / (2 * d1) ^ 2 := by
  have h2 : 0 < d2 := h1.trans_le h12
  rw [← sub_nonneg]
  have e := hsq_sub_d (a := a) (b := b) h1 h2
  rw [← neg_sub, e, neg_nonneg]
  have k1 : |a ^ 2 - b ^ 2| ≤ d1 ^ 2 := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (sq_nonneg d1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have k2 : |a ^ 2 - b ^ 2| ≤ d2 ^ 2 := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (sq_nonneg d2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have k3 : (a ^ 2 - b ^ 2) ^ 2 ≤ d1 ^ 2 * d2 ^ 2 := by
    have := mul_le_mul k1 k2 (abs_nonneg _) (sq_nonneg _)
    rw [abs_mul_abs_self] at this
    nlinarith
  have : 0 ≤ d2 ^ 2 - d1 ^ 2 := by nlinarith
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos this (by linarith)

/-- `h²` is monotone in `d` where `S₁ S₂ ≤ 0`. -/
theorem hsq_mono_d {a b d1 d2 : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2)
    (hs : d1 ^ 4 ≤ (a ^ 2 - b ^ 2) ^ 2 ∧ d2 ^ 4 ≤ (a ^ 2 - b ^ 2) ^ 2) :
    lensP a b d1 / (2 * d1) ^ 2 ≤ lensP a b d2 / (2 * d2) ^ 2 := by
  have h2 : 0 < d2 := h1.trans_le h12
  rw [← sub_nonneg, hsq_sub_d h1 h2]
  have k1 : d1 ^ 2 ≤ |a ^ 2 - b ^ 2| := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (sq_nonneg d1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have k2 : d2 ^ 2 ≤ |a ^ 2 - b ^ 2| := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (sq_nonneg d2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have k3 : d1 ^ 2 * d2 ^ 2 ≤ (a ^ 2 - b ^ 2) ^ 2 := by
    have := mul_le_mul k1 k2 (sq_nonneg _) (abs_nonneg _)
    rw [abs_mul_abs_self] at this
    nlinarith
  have : 0 ≤ d2 ^ 2 - d1 ^ 2 := by nlinarith
  apply div_nonneg _ (by positivity)
  exact mul_nonneg this (by linarith)

end Lens

end Gap2

end

end TSPConstantL2
