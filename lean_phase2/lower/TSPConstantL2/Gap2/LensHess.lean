/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.LensDeriv

/-!
# G12, second part: second derivatives of the lens area along a curve

For a curve `τ ↦ (s, t, ρ)` through crossing discs, `f(τ) = lens(s, t, ρ)` has
`f' = lensD1 s t ρ s' t' ρ' = 2sθ_s s' + 2tθ_t t' - (√P/ρ) ρ'` (`hasDerivAt_lens_comp`) and
`f'' = lensHq s t ρ s' t' ρ' + lensD1 s t ρ s'' t'' ρ''` (`hasDerivAt_lensD1_comp`), where
`lensHq` is the quadratic form of the Hessian of the lens area,
`H_ss = 2θ_s - 2(s² + t² - ρ²)/√P`, `H_tt = 2θ_t - 2(s² + t² - ρ²)/√P`, `H_st = 4st/√P`,
`H_sρ = -2s(ρ² - s² + t²)/(ρ√P)`, `H_tρ = -2t(ρ² + s² - t²)/(ρ√P)`,
`H_ρρ = (ρ⁴ - (s² - t²)²)/(ρ²√P)`. This is the form the Peano bound of a cell uses along one
coordinate of the cell map: the checker encloses the six entries and the first and second
derivatives of the cell map.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The derivative of the lens area along a curve with velocity `(a, b, c)`. -/
def lensD1 (s t ρ a b c : ℝ) : ℝ :=
  2 * s * lensAng s t ρ * a + 2 * t * lensAng t s ρ * b - √(lensP s t ρ) / ρ * c

/-- The quadratic form of the Hessian of the lens area at a crossing point. -/
def lensHq (s t ρ a b c : ℝ) : ℝ :=
  (2 * lensAng s t ρ - 2 * (s ^ 2 + t ^ 2 - ρ ^ 2) / √(lensP s t ρ)) * a ^ 2 +
    (2 * lensAng t s ρ - 2 * (s ^ 2 + t ^ 2 - ρ ^ 2) / √(lensP s t ρ)) * b ^ 2 +
    (ρ ^ 4 - (s ^ 2 - t ^ 2) ^ 2) / (ρ ^ 2 * √(lensP s t ρ)) * c ^ 2 +
    2 * (4 * s * t / √(lensP s t ρ)) * a * b +
    2 * (-2 * s * (ρ ^ 2 - s ^ 2 + t ^ 2) / (ρ * √(lensP s t ρ))) * a * c +
    2 * (-2 * t * (ρ ^ 2 + s ^ 2 - t ^ 2) / (ρ * √(lensP s t ρ))) * b * c

/-- The derivative of the half-angle `θ_s` along a curve through a crossing point. -/
theorem hasDerivAt_lensAng_comp {s t ρ : ℝ → ℝ} {s' t' ρ' τ : ℝ} (hs : HasDerivAt s s' τ)
    (ht : HasDerivAt t t' τ) (hρ : HasDerivAt ρ ρ' τ) (hc : LensCross (s τ) (t τ) (ρ τ)) :
    HasDerivAt (fun y => lensAng (s y) (t y) (ρ y))
      ((-(s τ ^ 2 + t τ ^ 2 - ρ τ ^ 2) / s τ * s' + 2 * t τ * t' -
        (ρ τ ^ 2 - s τ ^ 2 + t τ ^ 2) / ρ τ * ρ') / √(lensP (s τ) (t τ) (ρ τ))) τ := by
  have hs0 := hc.1
  have hρ0 := hc.rho_pos
  have hP := hc.lensP_pos
  have hc1 := abs_lt.mp hc.lensCos_lt_one
  unfold lensCos at hc1
  have d1 : 2 * ρ τ * s τ ≠ 0 := by positivity
  have k1 : HasDerivAt (fun y => (ρ y ^ 2 + s y ^ 2 - t y ^ 2) / (2 * ρ y * s y)) _ τ :=
    (((hρ.pow 2).add (hs.pow 2)).sub (ht.pow 2)).div ((hρ.const_mul 2).mul hs) d1
  have a1 := HasDerivAt.comp (h₂ := Real.arccos)
    (h := fun y => (ρ y ^ 2 + s y ^ 2 - t y ^ 2) / (2 * ρ y * s y)) τ
    (Real.hasDerivAt_arccos (ne_of_gt hc1.1) (ne_of_lt hc1.2)) k1
  have a1' : HasDerivAt (fun y => lensAng (s y) (t y) (ρ y)) _ τ := a1
  refine a1'.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  rw [sqrt_one_sub_lensCos_sq hs0 hρ0]
  have hq : 0 < √(lensP (s τ) (t τ) (ρ τ)) := Real.sqrt_pos.mpr hP
  generalize √(lensP (s τ) (t τ) (ρ τ)) = Q at hq ⊢
  field_simp
  ring

/-- The derivative of the chord `√P / ρ` along a curve through a crossing point. -/
theorem hasDerivAt_lensChord_comp {s t ρ : ℝ → ℝ} {s' t' ρ' τ : ℝ} (hs : HasDerivAt s s' τ)
    (ht : HasDerivAt t t' τ) (hρ : HasDerivAt ρ ρ' τ) (hc : LensCross (s τ) (t τ) (ρ τ)) :
    HasDerivAt (fun y => √(lensP (s y) (t y) (ρ y)) / ρ y)
      ((2 * s τ * ρ τ * (ρ τ ^ 2 - s τ ^ 2 + t τ ^ 2) * s' +
          2 * t τ * ρ τ * (ρ τ ^ 2 + s τ ^ 2 - t τ ^ 2) * t' +
          ((s τ ^ 2 - t τ ^ 2) ^ 2 - ρ τ ^ 4) * ρ') /
        (ρ τ ^ 2 * √(lensP (s τ) (t τ) (ρ τ)))) τ := by
  have hρ0 := hc.rho_pos
  have hP := hc.lensP_pos
  have kP : HasDerivAt (fun y => lensP (s y) (t y) (ρ y)) _ τ :=
    ((((hs.add ht).sub hρ).mul ((hρ.add hs).sub ht)).mul ((hρ.sub hs).add ht)).mul
      ((hρ.add hs).add ht)
  have kQ := kP.div (hρ.pow 2) (pow_pos hρ0 2).ne'
  have hQ : 0 < lensP (s τ) (t τ) (ρ τ) / ρ τ ^ 2 := by positivity
  have sQ := kQ.sqrt hQ.ne'
  have sQ' : HasDerivAt (fun y => √(lensP (s y) (t y) (ρ y) / ρ y ^ 2)) _ τ := sQ
  have hev : (fun y => √(lensP (s y) (t y) (ρ y)) / ρ y) =ᶠ[𝓝 τ]
      fun y => √(lensP (s y) (t y) (ρ y) / ρ y ^ 2) := by
    filter_upwards [continuousAt_const.eventually_lt hρ.continuousAt hρ0] with y hy
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hy.le]
  refine (sQ'.congr_deriv ?_).congr_of_eventuallyEq hev
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hρ0.le]
  have hq : 0 < √(lensP (s τ) (t τ) (ρ τ)) := Real.sqrt_pos.mpr hP
  generalize √(lensP (s τ) (t τ) (ρ τ)) = Q at hq ⊢
  unfold lensP
  field_simp
  ring

/-- **The second derivative of the lens area along a curve**: the derivative of
`τ ↦ lensD1 (s, t, ρ, s', t', ρ')` at a crossing point is `lensHq(s', t', ρ') + lensD1(s'', t'', ρ'')`. -/
theorem hasDerivAt_lensD1_comp {s t ρ s1 t1 ρ1 : ℝ → ℝ} {s2 t2 ρ2 τ : ℝ}
    (hs : HasDerivAt s (s1 τ) τ) (ht : HasDerivAt t (t1 τ) τ) (hρ : HasDerivAt ρ (ρ1 τ) τ)
    (hs1 : HasDerivAt s1 s2 τ) (ht1 : HasDerivAt t1 t2 τ) (hρ1 : HasDerivAt ρ1 ρ2 τ)
    (hc : LensCross (s τ) (t τ) (ρ τ)) :
    HasDerivAt (fun y => lensD1 (s y) (t y) (ρ y) (s1 y) (t1 y) (ρ1 y))
      (lensHq (s τ) (t τ) (ρ τ) (s1 τ) (t1 τ) (ρ1 τ) +
        lensD1 (s τ) (t τ) (ρ τ) s2 t2 ρ2) τ := by
  have hs0 := hc.1
  have ht0 := hc.2.1
  have hρ0 := hc.rho_pos
  have hP := hc.lensP_pos
  have g1 := hasDerivAt_lensAng_comp hs ht hρ hc
  have g2 := hasDerivAt_lensAng_comp ht hs hρ hc.symm
  have g3 := hasDerivAt_lensChord_comp hs ht hρ hc
  have h : HasDerivAt (fun y => lensD1 (s y) (t y) (ρ y) (s1 y) (t1 y) (ρ1 y)) _ τ :=
    ((((hs.const_mul 2).mul g1).mul hs1).add (((ht.const_mul 2).mul g2).mul ht1)).sub
      (g3.mul hρ1)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [lensP_comm (s τ) (t τ) (ρ τ)]
  unfold lensHq lensD1
  have hq : 0 < √(lensP (s τ) (t τ) (ρ τ)) := Real.sqrt_pos.mpr hP
  generalize √(lensP (s τ) (t τ) (ρ τ)) = Q at hq ⊢
  generalize lensAng (s τ) (t τ) (ρ τ) = A1
  generalize lensAng (t τ) (s τ) (ρ τ) = A2
  field_simp
  ring

/-- **The lens area along a curve is twice differentiable at crossing points**, with
`f' = lensD1` and `f'' = lensHq + lensD1` of the second derivatives: the form used by the
one-variable Peano bound of a cell. The first statement holds at every crossing point of the
curve, the second at every crossing point where the curve is twice differentiable. -/
theorem hasDerivAt_lens_comp_two {s t ρ s1 t1 ρ1 : ℝ → ℝ} {s2 t2 ρ2 τ : ℝ}
    (hs : ∀ᶠ y in 𝓝 τ, HasDerivAt s (s1 y) y) (ht : ∀ᶠ y in 𝓝 τ, HasDerivAt t (t1 y) y)
    (hρ : ∀ᶠ y in 𝓝 τ, HasDerivAt ρ (ρ1 y) y)
    (hs1 : HasDerivAt s1 s2 τ) (ht1 : HasDerivAt t1 t2 τ) (hρ1 : HasDerivAt ρ1 ρ2 τ)
    (hc : LensCross (s τ) (t τ) (ρ τ)) :
    (∀ᶠ y in 𝓝 τ, HasDerivAt (fun z => lens (s z) (t z) (ρ z))
      (lensD1 (s y) (t y) (ρ y) (s1 y) (t1 y) (ρ1 y)) y) ∧
    HasDerivAt (fun y => lensD1 (s y) (t y) (ρ y) (s1 y) (t1 y) (ρ1 y))
      (lensHq (s τ) (t τ) (ρ τ) (s1 τ) (t1 τ) (ρ1 τ) + lensD1 (s τ) (t τ) (ρ τ) s2 t2 ρ2) τ := by
  refine ⟨?_, hasDerivAt_lensD1_comp hs.self_of_nhds ht.self_of_nhds hρ.self_of_nhds hs1 ht1
    hρ1 hc⟩
  have hcr := eventually_lensCross hs.self_of_nhds.continuousAt ht.self_of_nhds.continuousAt
    hρ.self_of_nhds.continuousAt hc
  filter_upwards [hs, ht, hρ, hcr] with y hsy hty hρy hcy
  exact hasDerivAt_lens_comp hsy hty hρy hcy

end Gap2

end

end TSPConstantL2
