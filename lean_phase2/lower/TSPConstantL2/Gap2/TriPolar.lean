/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriDisc

/-!
# G12, three discs: the radial form of an intersection area

For a point `z` strictly inside the closed disc `B(c, r)`, the ray `z + ρ e(φ)` leaves the disc at
`ρ = radR (z - c) r φ = -(w·e) + √(r² - (w×e)²)`, `w = z - c` (`mem_cdisk_ray_iff`). A set that
meets every ray from `z` in the segment `[0, R(φ)]` has area `∫_{-π}^{π} R(φ)²/2 dφ`
(`area_eq_integral_radial`); for an intersection of discs that all contain `z` in their interior,
`R = min_i radR` (`area_inter3_eq_integral`). On an angular interval on which one disc gives the
minimum, the integral is `secG w r φ₂ - secG w r φ₁` with the explicit antiderivative
`secG w r φ = ps/2 + r²φ/2 - (s√(r² - s²) + r² arcsin(s/r))/2`, `p = w·e`, `s = w×e`
(`hasDerivAt_secG`, `integral_radR_sq`). These are the pieces of the polygon-plus-segments form of
the three-disc area (code 4 of Lemma G1a(ii)).
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## The exit distance of a ray -/

/-- `w · e(φ)`. -/
def rayP (w : Pt) (φ : ℝ) : ℝ := w.1 * Real.cos φ + w.2 * Real.sin φ

/-- `w × e(φ)`. -/
def rayS (w : Pt) (φ : ℝ) : ℝ := w.1 * Real.sin φ - w.2 * Real.cos φ

/-- The distance from `z` to the circle `|q - c| = r` along `e(φ)`, `w = z - c`. -/
def radR (w : Pt) (r φ : ℝ) : ℝ := -rayP w φ + √(r ^ 2 - rayS w φ ^ 2)

/-- The point `z + ρ e(φ)`. -/
def rayPt (z : Pt) (ρ φ : ℝ) : Pt := (z.1 + ρ * Real.cos φ, z.2 + ρ * Real.sin φ)

theorem rayP_sq_add_rayS_sq (w : Pt) (φ : ℝ) : rayP w φ ^ 2 + rayS w φ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  unfold rayP rayS
  have := Real.sin_sq_add_cos_sq φ
  linear_combination (w.1 ^ 2 + w.2 ^ 2) * this

theorem rayS_sq_lt {w : Pt} {r : ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2) (φ : ℝ) :
    rayS w φ ^ 2 < r ^ 2 := by
  have := rayP_sq_add_rayS_sq w φ
  nlinarith [sq_nonneg (rayP w φ)]

theorem abs_rayP_lt {w : Pt} {r : ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2) (φ : ℝ) :
    |rayP w φ| < √(r ^ 2 - rayS w φ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have := rayP_sq_add_rayS_sq w φ
  linarith

theorem radR_pos {w : Pt} {r : ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2) (φ : ℝ) : 0 < radR w r φ := by
  have := abs_rayP_lt hw φ
  unfold radR
  linarith [le_abs_self (rayP w φ)]

theorem continuous_radR (w : Pt) (r : ℝ) : Continuous (radR w r) := by
  unfold radR rayP rayS
  fun_prop

/-- **The ray section of a disc**: for `z` strictly inside `B(c, r)` and `ρ ≥ 0`,
`z + ρ e(φ) ∈ B(c, r) ↔ ρ ≤ radR (z - c) r φ`. -/
theorem mem_cdisk_ray_iff {z c : Pt} {r : ℝ} (hr : 0 < r)
    (hw : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < r ^ 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    rayPt z ρ φ ∈ cdisk c r ↔ ρ ≤ radR (z.1 - c.1, z.2 - c.2) r φ := by
  set w : Pt := (z.1 - c.1, z.2 - c.2) with hwdef
  have hw' : w.1 ^ 2 + w.2 ^ 2 < r ^ 2 := hw
  have hsq : BHHBounds.sqDist (rayPt z ρ φ) c = ρ ^ 2 + 2 * ρ * rayP w φ + (w.1 ^ 2 + w.2 ^ 2) := by
    unfold BHHBounds.sqDist rayPt rayP
    simp only [hwdef]
    have := Real.sin_sq_add_cos_sq φ
    linear_combination ρ ^ 2 * this
  have hP := abs_rayP_lt hw' φ
  have hS := rayP_sq_add_rayS_sq w φ
  have hq : 0 ≤ r ^ 2 - rayS w φ ^ 2 := by nlinarith [sq_nonneg (rayP w φ)]
  have hsqrt := Real.sq_sqrt hq
  show euclidDist (rayPt z ρ φ) c ≤ r ↔ _
  unfold BHHBounds.euclidDist
  rw [Real.sqrt_le_left hr.le, hsq]
  unfold radR
  have habs := abs_lt.mp hP
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h1 : √(r ^ 2 - rayS w φ ^ 2) < ρ + rayP w φ := by linarith
    have h2 : 0 ≤ √(r ^ 2 - rayS w φ ^ 2) := Real.sqrt_nonneg _
    nlinarith
  · intro h
    have h1 : ρ + rayP w φ ≤ √(r ^ 2 - rayS w φ ^ 2) := by linarith
    have h2 : -√(r ^ 2 - rayS w φ ^ 2) ≤ ρ + rayP w φ := by linarith
    nlinarith

/-! ## The antiderivative of `R²/2` -/

/-- `∫ R(φ)²/2 dφ`: `ps/2 + r²φ/2 - (s√(r² - s²) + r² arcsin(s/r))/2`. -/
def secG (w : Pt) (r φ : ℝ) : ℝ :=
  rayP w φ * rayS w φ / 2 + r ^ 2 * φ / 2 -
    (rayS w φ * √(r ^ 2 - rayS w φ ^ 2) + r ^ 2 * Real.arcsin (rayS w φ / r)) / 2

theorem hasDerivAt_rayP (w : Pt) (φ : ℝ) : HasDerivAt (rayP w) (-rayS w φ) φ := by
  have h := ((Real.hasDerivAt_cos φ).const_mul w.1).add ((Real.hasDerivAt_sin φ).const_mul w.2)
  unfold rayP rayS
  convert h using 1
  ring

theorem hasDerivAt_rayS (w : Pt) (φ : ℝ) : HasDerivAt (rayS w) (rayP w φ) φ := by
  have h := ((Real.hasDerivAt_sin φ).const_mul w.1).sub ((Real.hasDerivAt_cos φ).const_mul w.2)
  unfold rayP rayS
  convert h using 1
  ring

/-- **The antiderivative**: `d/dφ secG = R(φ)²/2` for `|w| < r`. -/
theorem hasDerivAt_secG {w : Pt} {r : ℝ} (hr : 0 < r) (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2) (φ : ℝ) :
    HasDerivAt (secG w r) (radR w r φ ^ 2 / 2) φ := by
  have hsr := rayS_sq_lt hw φ
  have hq : 0 < r ^ 2 - rayS w φ ^ 2 := by linarith
  have hP := hasDerivAt_rayP w φ
  have hS := hasDerivAt_rayS w φ
  have hroot := ((hS.pow 2).const_sub (r ^ 2)).sqrt hq.ne'
  have hx : |rayS w φ / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsr
  have hx' := abs_lt.mp hx
  have hasin := HasDerivAt.comp (h₂ := Real.arcsin) (h := fun y => rayS w y / r) φ
    (Real.hasDerivAt_arcsin (ne_of_gt hx'.1) (ne_of_lt hx'.2)) (hS.div_const r)
  have h : HasDerivAt (secG w r) _ φ :=
    ((((hP.mul hS).div_const 2).add (((hasDerivAt_id' φ).const_mul (r ^ 2)).div_const 2)).sub
      (((hS.mul hroot).add (hasin.const_mul (r ^ 2))).div_const 2))
  refine h.congr_deriv ?_
  have h1 : √(1 - (rayS w φ / r) ^ 2) = √(r ^ 2 - rayS w φ ^ 2) / r := by
    rw [show 1 - (rayS w φ / r) ^ 2 = (r ^ 2 - rayS w φ ^ 2) / r ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [h1]
  have hrt : 0 < √(r ^ 2 - rayS w φ ^ 2) := Real.sqrt_pos.mpr hq
  have hsq := Real.sq_sqrt hq.le
  unfold radR
  generalize √(r ^ 2 - rayS w φ ^ 2) = Q at hrt hsq ⊢
  field_simp
  norm_num
  linear_combination (2 * rayP w φ - 2 * Q) * hsq

/-- `∫_{φ₁}^{φ₂} R(φ)²/2 dφ = secG φ₂ - secG φ₁`. -/
theorem integral_radR_sq {w : Pt} {r : ℝ} (hr : 0 < r) (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2)
    (φ₁ φ₂ : ℝ) : ∫ φ in φ₁..φ₂, radR w r φ ^ 2 / 2 = secG w r φ₂ - secG w r φ₁ := by
  have hc : Continuous fun φ => radR w r φ ^ 2 / 2 := ((continuous_radR w r).pow 2).div_const 2
  exact integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_secG hr hw φ)
    (hc.intervalIntegrable φ₁ φ₂)

end Gap2

end

end TSPConstantL2
