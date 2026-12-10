/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Triangle

/-!
# Angles of plane triangles

Helper module of WP-N3b (BLUEPRINT.md Sections 4.2 and 5.6): the real side of the cell geometry
of Proposition 6.7 (`prop:Tcells`, paper:961-1000) and of Lemma 6.6 (`lem:ring`, paper:928-957).
Mathlib's norm on `Pt = ℝ × ℝ` is the maximum norm, so the angles are measured in `ℂ`, where
`InnerProductGeometry.angle` is the Euclidean angle and the triangle inequality for angles
(`InnerProductGeometry.angle_le_angle_add_angle`) is available.

* `ptC p`: the complex number with the coordinates of `p`; `norm_ptC_sub` turns `‖ptC p - ptC q‖`
  into `euclidDist p q`.
* `vAngle v p q`: the angle at `v` between the directions to `p` and `q`, in `[0, π]`;
  `triAngle z i`: the interior angle at the vertex `i` of the triangle `(0, 0), (1, 0), z`
  (`triV z`), with the forms `triAngle_zero`, `triAngle_one`, `triAngle_two`.
* `angle_le_arcsin`: the direction from a point changes by at most `arcsin (δ / |ẑ - p|)` when
  the end point moves within `δ` of `ẑ` (paper:4238-4239).

Helpers are in the namespace `TSPConstant.WP_N3b`.
-/

open MeasureTheory Set InnerProductGeometry

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist)

/-- The complex number with the coordinates of a plane point. -/
def ptC (p : Pt) : ℂ := ⟨p.1, p.2⟩

/-- The angle at `v` between the directions to `p` and `q`, in `[0, π]`; it is `π/2` when `p = v`
or `q = v` (Mathlib's convention for `InnerProductGeometry.angle`). -/
def vAngle (v p q : Pt) : ℝ := angle (ptC p - ptC v) (ptC q - ptC v)

/-- The interior angle at the vertex `i` of the triangle `(0, 0), (1, 0), z` (`triV z`), the angle
`ω_i` of Lemma 6.6 and Proposition 6.7 (iii). -/
def triAngle (z : Pt) (i : Fin 3) : ℝ := vAngle (triV z i) (triV z (i + 1)) (triV z (i + 2))

namespace WP_N3b

@[simp] theorem ptC_re (p : Pt) : (ptC p).re = p.1 := rfl

@[simp] theorem ptC_im (p : Pt) : (ptC p).im = p.2 := rfl

@[simp] theorem ptC_zero : ptC ((0 : ℝ), (0 : ℝ)) = 0 := Complex.ext rfl rfl

@[simp] theorem ptC_one : ptC ((1 : ℝ), (0 : ℝ)) = 1 := Complex.ext rfl rfl

/-- The norm of a complex number from its coordinates. -/
theorem norm_eq_sqrt (w : ℂ) : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  ring

/-- The real inner product on `ℂ` from coordinates. -/
theorem inner_eq (w u : ℂ) : inner ℝ w u = w.re * u.re + w.im * u.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `‖ptC p - ptC q‖` is the Euclidean distance. -/
theorem norm_ptC_sub (p q : Pt) : ‖ptC p - ptC q‖ = euclidDist p q := by
  rw [norm_eq_sqrt]
  simp [euclidDist, sqDist]

/-- A point of `[a, b]` is at most `max (|a - c|, |b - c|)` away from `c`. -/
theorem abs_sub_le_max {a b t c : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) :
    |t - c| ≤ max |a - c| |b - c| := by
  rw [abs_le]
  constructor
  · have := neg_abs_le (a - c)
    have := le_max_left |a - c| |b - c|
    linarith
  · have := le_abs_self (b - c)
    have := le_max_right |a - c| |b - c|
    linarith

/-- `|d(z, p) - d(w, p)| ≤ d(z, w)`. -/
theorem abs_euclidDist_sub_le (z w p : Pt) :
    |euclidDist z p - euclidDist w p| ≤ euclidDist z w := by
  rw [abs_le]
  have h1 := BHHBounds.euclidDist_triangle z w p
  have h2 := BHHBounds.euclidDist_triangle w z p
  rw [BHHBounds.euclidDist_symm w z] at h2
  constructor <;> linarith

/-- The angle at `(0, 0)` of `triV z`. -/
theorem triAngle_zero (z : Pt) : triAngle z 0 = angle (1 : ℂ) (ptC z) := by
  simp [triAngle, vAngle, triV]

/-- The angle at `(1, 0)` of `triV z`. -/
theorem triAngle_one (z : Pt) : triAngle z 1 = angle (ptC z - 1) (-1 : ℂ) := by
  simp [triAngle, vAngle, triV]

/-- The angle at `z` of `triV z`. -/
theorem triAngle_two (z : Pt) : triAngle z 2 = angle (-ptC z) (1 - ptC z) := by
  simp [triAngle, vAngle, triV]

/-- **The change of direction toward a disk** (paper:4238-4239): if `|w - c| ≤ δ ≤ |c|`, the
angle between `c` and `w` is at most `arcsin (δ / |c|)`. -/
theorem angle_le_arcsin {c w : ℂ} {δ : ℝ} (hc : 0 < ‖c‖) (hw : ‖w - c‖ ≤ δ) (hδ : δ ≤ ‖c‖) :
    angle c w ≤ Real.arcsin (δ / ‖c‖) := by
  set a := ‖c‖ with ha
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hw
  have hr0 : 0 ≤ δ / a := div_nonneg hδ0 hc.le
  rcases eq_or_ne w 0 with rfl | hw0
  · have : δ = a := le_antisymm hδ (by simpa using hw)
    rw [angle_zero_right, this, div_self hc.ne', Real.arcsin_one]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [Real.arcsin_eq_arccos hr0, angle]
  apply Real.arccos_le_arccos
  set t := inner ℝ c (w - c)
  set n := ‖w - c‖
  have hcw : inner ℝ c w = a ^ 2 + t := by
    have : w = c + (w - c) := by ring
    conv_lhs => rw [this]
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hww : ‖w‖ ^ 2 = a ^ 2 + 2 * t + n ^ 2 := by
    have : w = c + (w - c) := by ring
    conv_lhs => rw [this]
    rw [norm_add_sq_real]
  have ht : |t| ≤ a * n := abs_real_inner_le_norm c (w - c)
  have htlo : -(a * δ) ≤ t := by
    have := neg_abs_le t
    nlinarith [mul_le_mul_of_nonneg_left hw hc.le]
  have hpos : 0 ≤ a ^ 2 + t := by nlinarith
  have hsq : ‖w‖ ^ 2 * (a ^ 2 - δ ^ 2) ≤ (a ^ 2 + t) ^ 2 := by
    rw [hww]
    have h1 : 0 ≤ δ ^ 2 - n ^ 2 := by nlinarith [norm_nonneg (w - c)]
    have h2 : 0 ≤ a ^ 2 - δ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t + δ ^ 2), mul_nonneg h1 h2]
  have hkey : ‖w‖ * Real.sqrt (a ^ 2 - δ ^ 2) ≤ a ^ 2 + t := by
    rw [← Real.sqrt_sq hwn.le, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq hpos]
    exact Real.sqrt_le_sqrt hsq
  have hs : Real.sqrt (1 - (δ / a) ^ 2) = Real.sqrt (a ^ 2 - δ ^ 2) / a := by
    rw [div_pow, one_sub_div (by positivity), Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hc.le]
  rw [hs, hcw, div_le_div_iff₀ hc (mul_pos hc hwn)]
  nlinarith

end WP_N3b

end

end TSPConstant
