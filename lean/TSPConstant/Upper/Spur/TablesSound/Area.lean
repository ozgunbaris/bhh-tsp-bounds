/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# The area of a piece from below (Lemma 9.14)

Helper module of WP-U6b (BLUEPRINT.md Section 4.3): the primitive
`F(u) = (u √(r² - u²) + r² arcsin(u/r))/2` of `√(r² - u²)` of Lemma 9.14 (`ub:lem:area`,
paper:3550-3568), and `area_ge`: the set of (9.5) contains the region below the circle over
`(0, u - x₁]`, whose area is `F(u) - F(x₁) - y₁ (u - x₁)`.
-/

open MeasureTheory Set Real

namespace TSPConstant.WP_U6b

/-- The primitive `F(u) = (u √(R2 - u²) + R2 arcsin(u / √R2)) / 2` of `√(R2 - u²)`
(Lemma 9.14, `ub:lem:area`). -/
noncomputable def spurF (R2 u : ℝ) : ℝ := (u * √(R2 - u ^ 2) + R2 * arcsin (u / √R2)) / 2

theorem continuous_spurF (R2 : ℝ) : Continuous (spurF R2) := by
  unfold spurF
  have : Continuous fun u : ℝ => arcsin (u / √R2) :=
    continuous_arcsin.comp (continuous_id.div_const _)
  fun_prop

/-- `F' = √(R2 - u²)` on `(-√R2, √R2)`. -/
theorem hasDerivAt_spurF {R2 x : ℝ} (hR : 0 < R2) (hx1 : -√R2 < x) (hx2 : x < √R2) :
    HasDerivAt (spurF R2) (√(R2 - x ^ 2)) x := by
  set r := √R2 with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hR
  have hrr : r ^ 2 = R2 := Real.sq_sqrt hR.le
  have hs : 0 < R2 - x ^ 2 := by nlinarith
  set S := √(R2 - x ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.mpr hs
  have hSS : S ^ 2 = R2 - x ^ 2 := Real.sq_sqrt hs.le
  have h1 : HasDerivAt (fun y : ℝ => R2 - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub R2
    simpa using this
  have h2 := h1.sqrt hs.ne'
  have h3 := (hasDerivAt_id x).mul h2
  have hxr1 : x / r ≠ -1 := by
    intro h; rw [div_eq_iff hr0.ne'] at h; linarith
  have hxr2 : x / r ≠ 1 := by
    intro h; rw [div_eq_iff hr0.ne'] at h; linarith
  have h4 := (hasDerivAt_arcsin hxr1 hxr2).comp x ((hasDerivAt_id x).div_const r)
  have h5 := ((h3.add (h4.const_mul R2)).div_const 2)
  have key : √(1 - (x / r) ^ 2) = S / r := by
    rw [hS, div_pow, show 1 - x ^ 2 / r ^ 2 = (R2 - x ^ 2) / r ^ 2 by
      rw [hrr]; field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr0.le]
  convert h5 using 1
  · ext y; simp [spurF, Function.comp, hr]
  · rw [key]
    simp only [id]
    field_simp
    nlinarith [hSS, hrr]

/-- **Area of a piece from below** (Lemma 9.14 for the region below the circle): for
`x1 ≤ u ≤ min(x1 + q, √(R2 - y1²))`, the set of (9.5) with `R2 + v + τ ≤ θ²/4`, `R2 ≤ h²`,
`mp ≤ x1` and `o ≤ y1` has at least the area `F(u) - F(x1) - y1 (u - x1)`. -/
theorem area_ge {q h θ mp vp o τ x1 u y1 R2 : ℝ}
    (hθ : 0 < θ) (hmp0 : 0 ≤ mp) (hmp : mp ≤ x1) (hR : R2 + vp + τ ≤ θ ^ 2 / 4)
    (hR0 : 0 < R2) (hRh : R2 ≤ h ^ 2) (hh : 0 < h) (ho0 : 0 ≤ o) (hoy : o ≤ y1)
    (hx1u : x1 ≤ u) (huq : u ≤ x1 + q) (huv : u ≤ √(R2 - y1 ^ 2)) :
    spurF R2 u - spurF R2 x1 - y1 * (u - x1) ≤
      (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 q ∧ z.2 ∈ Icc 0 h ∧
        2 * √((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + τ) ≤ θ}).toReal := by
  have hx10 : 0 ≤ x1 := hmp0.trans hmp
  set Sset := {z : ℝ × ℝ | z.1 ∈ Ioc 0 q ∧ z.2 ∈ Icc 0 h ∧
        2 * √((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + τ) ≤ θ} with hSset
  have hfin : volume Sset ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Ioc 0 q ×ˢ Icc 0 h)) ?_ (measure_mono ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [ENNReal.mul_eq_top]
    · intro z hz; exact ⟨hz.1, hz.2.1⟩
  rcases eq_or_lt_of_le hx1u with heq | hlt
  · rw [heq]; simp
  have hy0 : 0 ≤ y1 := ho0.trans hoy
  have hRy : 0 ≤ R2 - y1 ^ 2 := by
    by_contra hneg
    push Not at hneg
    rw [Real.sqrt_eq_zero'.mpr hneg.le] at huv
    linarith
  set w := u - x1 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  set φ : ℝ → ℝ := fun t => √(R2 - (x1 + t) ^ 2) - y1 with hφ
  -- φ ≥ 0 on the interval
  have hφ0 : ∀ t ∈ Icc 0 w, 0 ≤ φ t := by
    intro t ht
    have h1 : (x1 + t) ^ 2 ≤ R2 - y1 ^ 2 := by
      have : x1 + t ≤ √(R2 - y1 ^ 2) := by rw [hw] at ht; linarith [ht.2]
      have h2 : 0 ≤ x1 + t := by linarith [ht.1]
      calc (x1 + t) ^ 2 ≤ (√(R2 - y1 ^ 2)) ^ 2 := by gcongr
        _ = R2 - y1 ^ 2 := Real.sq_sqrt hRy
    simp only [hφ, sub_nonneg]
    calc y1 = √(y1 ^ 2) := (Real.sqrt_sq hy0).symm
      _ ≤ √(R2 - (x1 + t) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hφc : Continuous φ := by
    simp only [hφ]; fun_prop
  -- the region below the graph
  have hsub : regionBetween (fun _ => (0 : ℝ)) φ (Ioc 0 w) ⊆ Sset := by
    rintro ⟨z1, z2⟩ ⟨hz1, hz2⟩
    simp only [mem_Ioo] at hz2
    have hz1' : z1 ∈ Icc 0 w := ⟨hz1.1.le, hz1.2⟩
    have hq : z1 ≤ q := by rw [hw] at hz1; linarith [hz1.2]
    have hxz : 0 ≤ x1 + z1 := by linarith [hz1.1]
    have hA : (x1 + z1) ^ 2 ≤ R2 - y1 ^ 2 := by
      have : x1 + z1 ≤ √(R2 - y1 ^ 2) := by rw [hw] at hz1; linarith [hz1.2]
      calc (x1 + z1) ^ 2 ≤ (√(R2 - y1 ^ 2)) ^ 2 := by gcongr
        _ = R2 - y1 ^ 2 := Real.sq_sqrt hRy
    have hB : 0 ≤ R2 - (x1 + z1) ^ 2 := by nlinarith
    have hsq := Real.sq_sqrt hB
    have hsqle : √(R2 - (x1 + z1) ^ 2) ≤ √R2 := Real.sqrt_le_sqrt (by nlinarith)
    have hRle : √R2 ≤ h := by
      rw [show h = √(h ^ 2) from (Real.sqrt_sq hh.le).symm]; exact Real.sqrt_le_sqrt hRh
    have hoz : 0 ≤ o + z2 := by linarith [hz2.1]
    have hoz2 : o + z2 ≤ √(R2 - (x1 + z1) ^ 2) := by
      simp only [hφ] at hz2; linarith [hz2.2]
    refine ⟨⟨hz1.1, hq⟩, ⟨hz2.1.le, by linarith⟩, ?_⟩
    have hX : (mp + z1) ^ 2 + vp + (o + z2) ^ 2 + τ ≤ θ ^ 2 / 4 := by
      have e1 : (mp + z1) ^ 2 ≤ (x1 + z1) ^ 2 := by nlinarith [hz1.1]
      have e2 : (o + z2) ^ 2 ≤ R2 - (x1 + z1) ^ 2 := by
        calc (o + z2) ^ 2 ≤ (√(R2 - (x1 + z1) ^ 2)) ^ 2 := by gcongr
          _ = _ := hsq
      linarith
    have : √((mp + z1) ^ 2 + vp + (o + z2) ^ 2 + τ) ≤ θ / 2 := by
      calc √((mp + z1) ^ 2 + vp + (o + z2) ^ 2 + τ) ≤ √(θ ^ 2 / 4) := Real.sqrt_le_sqrt hX
        _ = θ / 2 := by
          rw [show θ ^ 2 / 4 = (θ / 2) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
    linarith
  -- its volume
  have hvol : volume (regionBetween (fun _ => (0 : ℝ)) φ (Ioc 0 w)) =
      ENNReal.ofReal (∫ t in Ioc 0 w, φ t) := by
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral (integrableOn_const ?_)
      (hφc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun t ht => hφ0 t ⟨ht.1.le, ht.2⟩)]
    · simp
    · simp
  -- the integral by the primitive
  have hint : ∫ t in Ioc 0 w, φ t = spurF R2 u - spurF R2 x1 - y1 * (u - x1) := by
    rw [← intervalIntegral.integral_of_le hw0.le]
    have hder : ∀ t ∈ Ioo 0 w, HasDerivAt (fun t => spurF R2 (x1 + t) - y1 * t) (φ t) t := by
      intro t ht
      have hlt' : x1 + t < √R2 := by
        have : x1 + t < u := by rw [hw] at ht; linarith [ht.2]
        have h3 : √(R2 - y1 ^ 2) ≤ √R2 := Real.sqrt_le_sqrt (by nlinarith)
        linarith
      have hgt : -√R2 < x1 + t := by
        have := Real.sqrt_nonneg R2; linarith [ht.1]
      have h1 := (hasDerivAt_spurF hR0 hgt hlt').comp_const_add x1 t
      have h2 := (hasDerivAt_id' t).const_mul y1
      have h3 := h1.sub h2
      rw [mul_one] at h3
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw0.le
      (by
        have := continuous_spurF R2
        fun_prop) hder (hφc.intervalIntegrable 0 w)]
    simp only [add_zero, mul_zero, sub_zero, hw]
    ring_nf
  have hnn : 0 ≤ ∫ t in Ioc 0 w, φ t :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => hφ0 t ⟨ht.1.le, ht.2⟩)
  calc spurF R2 u - spurF R2 x1 - y1 * (u - x1) = ∫ t in Ioc 0 w, φ t := hint.symm
    _ = (volume (regionBetween (fun _ => (0 : ℝ)) φ (Ioc 0 w))).toReal := by
      rw [hvol, ENNReal.toReal_ofReal hnn]
    _ ≤ (volume Sset).toReal := ENNReal.toReal_mono hfin (measure_mono hsub)

end TSPConstant.WP_U6b
