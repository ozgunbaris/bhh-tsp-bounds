/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Discs
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition O8: the area of a polar piece

The area step of Proposition O8 (`lean_lower2/PLAN.md` Section 3.3, Section 4.10 of the proof note).
Angles are the argument `argPt x = arg(x₁ + i x₂) ∈ (-π, π]`, measured from the direction of `p₃`.
A piece is half-open in both coordinates,

`polarPiece ρ₀ ρ₁ θ₀ θ₁ = {x : ρ₀ < |x| ≤ ρ₁, θ₀ < arg x ≤ θ₁}`,

so pieces with disjoint radial or angular index intervals are disjoint sets (`polarPiece_disjoint_rad`,
`polarPiece_disjoint_ang`), as `integral_ge_pieces` requires, and the pieces `(θ_j, θ_{j+1}]` of
`[-π, π]` cover every angle. `volume_real_openPiece` computes the area of the open piece by
`integral_comp_polarCoord_symm`; `polarPiece_area_ge` is the bound used by Proposition O8:

`|P'|_θ (u_{q+1} - u_q)(r₃^lo + (u_q + u_{q+1})/2) ≤ |{(r₃ + u) e(θ) : u ∈ (u_q, u_{q+1}], θ ∈ P'}|`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-- The argument of a point of the plane, in `(-π, π]`. -/
def argPt (x : ℝ × ℝ) : ℝ := Complex.arg (toC x)

/-- The half-open polar piece `{x : ρ₀ < |x| ≤ ρ₁, θ₀ < arg x ≤ θ₁}`. -/
def polarPiece (ρ0 ρ1 θ0 θ1 : ℝ) : Set (ℝ × ℝ) :=
  {x | ρ0 < ed x (0, 0) ∧ ed x (0, 0) ≤ ρ1 ∧ θ0 < argPt x ∧ argPt x ≤ θ1}

/-- The open polar piece. -/
def openPiece (ρ0 ρ1 θ0 θ1 : ℝ) : Set (ℝ × ℝ) :=
  {x | ρ0 < ed x (0, 0) ∧ ed x (0, 0) < ρ1 ∧ θ0 < argPt x ∧ argPt x < θ1}

theorem continuous_ed0 : Continuous fun x : ℝ × ℝ => ed x (0, 0) := by
  unfold ed; fun_prop

theorem measurable_toC : Measurable toC := Complex.measurableEquivRealProd.symm.measurable

theorem measurable_argPt : Measurable argPt := Complex.measurable_arg.comp measurable_toC

theorem measurableSet_polarPiece (ρ0 ρ1 θ0 θ1 : ℝ) : MeasurableSet (polarPiece ρ0 ρ1 θ0 θ1) := by
  have h0 := continuous_ed0.measurable
  have h1 := measurable_argPt
  exact (measurableSet_lt measurable_const h0).inter ((measurableSet_le h0 measurable_const).inter
    ((measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const)))

theorem measurableSet_openPiece (ρ0 ρ1 θ0 θ1 : ℝ) : MeasurableSet (openPiece ρ0 ρ1 θ0 θ1) := by
  have h0 := continuous_ed0.measurable
  have h1 := measurable_argPt
  exact (measurableSet_lt measurable_const h0).inter ((measurableSet_lt h0 measurable_const).inter
    ((measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_const)))

theorem openPiece_subset (ρ0 ρ1 θ0 θ1 : ℝ) : openPiece ρ0 ρ1 θ0 θ1 ⊆ polarPiece ρ0 ρ1 θ0 θ1 :=
  fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.1, hx.2.2.2.le⟩

theorem polarPiece_disjoint_rad {ρ0 ρ1 ρ0' ρ1' θ0 θ1 θ0' θ1' : ℝ} (h : ρ1 ≤ ρ0') :
    Disjoint (polarPiece ρ0 ρ1 θ0 θ1) (polarPiece ρ0' ρ1' θ0' θ1') :=
  Set.disjoint_left.2 fun _ hx hy => absurd (hx.2.1.trans h) (not_le.2 hy.1)

theorem polarPiece_disjoint_ang {ρ0 ρ1 ρ0' ρ1' θ0 θ1 θ0' θ1' : ℝ} (h : θ1 ≤ θ0') :
    Disjoint (polarPiece ρ0 ρ1 θ0 θ1) (polarPiece ρ0' ρ1' θ0' θ1') :=
  Set.disjoint_left.2 fun _ hx hy => absurd (hx.2.2.2.trans h) (not_le.2 hy.2.2.1)

/-- A set in the closed disc `|x| ≤ r` lies in the square `[-r, r]²` and so has finite area. -/
theorem volume_ne_top_of_ed_le {S : Set (ℝ × ℝ)} {ρ1 : ℝ} (hS : ∀ x ∈ S, ed x (0, 0) ≤ ρ1) :
    volume S ≠ ∞ := by
  have hK : IsCompact (Icc (-ρ1) ρ1 ×ˢ Icc (-ρ1) ρ1) := isCompact_Icc.prod isCompact_Icc
  refine ne_top_of_le_ne_top (hK.measure_lt_top (μ := volume)).ne (measure_mono fun x hx => ?_)
  have hr := hS x hx
  unfold ed at hr
  simp only [sub_zero] at hr
  have h1 := Real.abs_le_sqrt (show x.1 ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 by nlinarith [sq_nonneg x.2])
  have h2 := Real.abs_le_sqrt (show x.2 ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 by nlinarith [sq_nonneg x.1])
  exact ⟨abs_le.1 (h1.trans hr), abs_le.1 (h2.trans hr)⟩

theorem volume_polarPiece_ne_top (ρ0 ρ1 θ0 θ1 : ℝ) : volume (polarPiece ρ0 ρ1 θ0 θ1) ≠ ∞ :=
  volume_ne_top_of_ed_le fun _ hx => hx.2.1

/-- The polar map at a point of `polarCoord.target`: radius and argument are recovered. -/
theorem ed_polarCoord_symm {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    ed (polarCoord.symm p) (0, 0) = p.1 := by
  have h1 : 0 < p.1 := hp.1
  simp only [polarCoord_symm_apply, ed, sub_zero]
  rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by
    nlinarith [Real.cos_sq_add_sin_sq p.2], Real.sqrt_sq h1.le]

theorem argPt_polarCoord_symm {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    argPt (polarCoord.symm p) = p.2 := by
  have h1 : 0 < p.1 := hp.1
  have h2 : p.2 ∈ Ioo (-π) π := hp.2
  have e : toC (polarCoord.symm p) =
      (p.1 : ℂ) * (Complex.cos (p.2 : ℂ) + Complex.sin (p.2 : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [toC, polarCoord_symm_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold argPt
  rw [e, Complex.arg_mul_cos_add_sin_mul_I h1 ⟨h2.1, h2.2.le⟩]

/-- **Area of an open polar piece**: for `0 ≤ ρ₀ ≤ ρ₁` and `-π ≤ θ₀ ≤ θ₁ ≤ π`,
`|{ρ₀ < |x| < ρ₁, θ₀ < arg x < θ₁}| = (θ₁ - θ₀)(ρ₁² - ρ₀²)/2`. -/
theorem volume_real_openPiece {ρ0 ρ1 θ0 θ1 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ : ρ0 ≤ ρ1) (hθ0 : -π ≤ θ0)
    (hθ : θ0 ≤ θ1) (hθ1 : θ1 ≤ π) :
    volume.real (openPiece ρ0 ρ1 θ0 θ1) = (θ1 - θ0) * ((ρ1 ^ 2 - ρ0 ^ 2) / 2) := by
  set E := openPiece ρ0 ρ1 θ0 θ1
  set box : Set (ℝ × ℝ) := Ioo ρ0 ρ1 ×ˢ Ioo θ0 θ1
  have hbox : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : box ⊆ polarCoord.target := fun p hp =>
    ⟨lt_of_le_of_lt hρ0 hp.1.1, ⟨lt_of_le_of_lt hθ0 hp.2.1, lt_of_lt_of_le hp.2.2 hθ1⟩⟩
  have hmem : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ E ↔ p ∈ box := by
    intro p hp
    simp only [E, box, openPiece, mem_setOf_eq, ed_polarCoord_symm hp, argPt_polarCoord_symm hp,
      mem_prod, mem_Ioo, and_assoc]
  rw [← integral_indicator_one (measurableSet_openPiece ρ0 ρ1 θ0 θ1),
    ← integral_comp_polarCoord_symm]
  have h1 : ∫ p in polarCoord.target, p.1 • E.indicator (1 : ℝ × ℝ → ℝ) (polarCoord.symm p) =
      ∫ p in polarCoord.target, box.indicator (fun q : ℝ × ℝ => q.1 * (1 : ℝ)) p := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    by_cases h : p ∈ box
    · rw [indicator_of_mem ((hmem p hp).2 h), indicator_of_mem h, smul_eq_mul, Pi.one_apply]
    · rw [indicator_of_notMem (fun h' => h ((hmem p hp).1 h')), indicator_of_notMem h, smul_zero]
  have hpm := setIntegral_prod_mul (μ := volume) (ν := volume) (fun x : ℝ => x)
    (fun _ : ℝ => (1 : ℝ)) (Ioo ρ0 ρ1) (Ioo θ0 θ1)

  rw [h1, setIntegral_indicator hbox, inter_eq_right.2 hsub, Measure.volume_eq_prod]
  change ∫ x in Ioo ρ0 ρ1 ×ˢ Ioo θ0 θ1, x.1 * 1 ∂(volume.prod volume) = _
  rw [hpm, setIntegral_const, volume_real_Ioo_of_le hθ, smul_eq_mul, mul_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ, integral_id]
  ring

/-- **Proposition O8, area of a piece**: `|P| ≥ (θ₁ - θ₀)(ρ₁ - ρ₀)(ρ₀ + ρ₁)/2`. -/
theorem polarPiece_area {ρ0 ρ1 θ0 θ1 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ : ρ0 ≤ ρ1) (hθ0 : -π ≤ θ0)
    (hθ : θ0 ≤ θ1) (hθ1 : θ1 ≤ π) :
    (θ1 - θ0) * (ρ1 - ρ0) * ((ρ0 + ρ1) / 2) ≤ volume.real (polarPiece ρ0 ρ1 θ0 θ1) := by
  have h := volume_real_openPiece hρ0 hρ hθ0 hθ hθ1
  have hm := measureReal_mono (μ := volume) (openPiece_subset ρ0 ρ1 θ0 θ1)
    (volume_polarPiece_ne_top ρ0 ρ1 θ0 θ1)
  have e : (θ1 - θ0) * ((ρ1 ^ 2 - ρ0 ^ 2) / 2) = (θ1 - θ0) * (ρ1 - ρ0) * ((ρ0 + ρ1) / 2) := by ring
  linarith

/-- **Proposition O8, the bound used**: for `r₃ ≥ r₃^lo`, `r₃^lo + u_q ≥ 0`, `u_q ≤ u_{q+1}` and an
angular piece `(θ₀, θ₁] ⊆ [-π, π]`,
`(θ₁ - θ₀)(u_{q+1} - u_q)(r₃^lo + (u_q + u_{q+1})/2) ≤ |polarPiece (r₃ + u_q) (r₃ + u_{q+1}) θ₀ θ₁|`. -/
theorem polarPiece_area_ge {r3lo r3 uq uq1 θ0 θ1 : ℝ} (hr : r3lo ≤ r3) (h0 : 0 ≤ r3lo + uq)
    (hu : uq ≤ uq1) (hθ0 : -π ≤ θ0) (hθ : θ0 ≤ θ1) (hθ1 : θ1 ≤ π) :
    (θ1 - θ0) * (uq1 - uq) * (r3lo + (uq + uq1) / 2) ≤
      volume.real (polarPiece (r3 + uq) (r3 + uq1) θ0 θ1) := by
  refine le_trans ?_ (polarPiece_area (by linarith) (by linarith) hθ0 hθ hθ1)
  have e1 : r3 + uq1 - (r3 + uq) = uq1 - uq := by ring
  have e2 : (r3 + uq + (r3 + uq1)) / 2 = r3 + (uq + uq1) / 2 := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (by linarith) (by linarith))

end

end TSPConstantL2.Overlap
