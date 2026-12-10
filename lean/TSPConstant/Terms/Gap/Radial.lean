/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.GapDeg
import TSPConstant.Prob.Tail

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_T6

/-- `P(Poi(πs²) ≤ 2) = e^{-πs²}(1 + πs² + π²s⁴/2)`, the limit of `tendsto_binTail_ballProb`. -/
def poiTail (s : ℝ) : ℝ :=
  Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2 + Real.pi ^ 2 * s ^ 4 / 2)

theorem poiTail_nonneg (s : ℝ) : 0 ≤ poiTail s := by
  unfold poiTail
  positivity

theorem continuous_poiTail : Continuous poiTail := by
  unfold poiTail
  fun_prop

/-- The area of a ring: `∫_{r₁}^{r₂} 2πr dr = π(r₂² - r₁²)`. -/
theorem lintegral_Ioo_two_pi_mul {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (2 * Real.pi * r) =
      ENNReal.ofReal (Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
  have hcont : Continuous fun r : ℝ => 2 * Real.pi * r := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc (a := r₁) (b := r₂)).mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
      mul_nonneg (by positivity) (by linarith [hr.1]))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h12,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **The tail term of (8.14)** (paper:2104-2108): for `g = (ρ̄ - c - ξ)/κ - s' > 0`,
`∫_{ρ̄}^∞ 2πρ P(Poi(π g(ρ)²) ≤ 2) dρ ≤ κ max(κ, ρ̄/g) e^{-πg²}(π²g⁴/2 + 2πg² + 3)` with
`g(ρ) = (ρ - c - ξ)/κ - s'`. -/
theorem lintegral_tail_le {κ c ξ s' ρb : ℝ} (hκ : 0 < κ) (hρb : 0 ≤ ρb)
    (hg : 0 < (ρb - c - ξ) / κ - s') :
    ∫⁻ r in Ioi ρb, ENNReal.ofReal (2 * Real.pi * r) *
        ENNReal.ofReal (poiTail ((r - c - ξ) / κ - s')) ≤
      ENNReal.ofReal (κ * max κ (ρb / ((ρb - c - ξ) / κ - s')) *
        Real.exp (-(Real.pi * ((ρb - c - ξ) / κ - s') ^ 2)) *
        (Real.pi ^ 2 * ((ρb - c - ξ) / κ - s') ^ 4 / 2 +
          2 * Real.pi * ((ρb - c - ξ) / κ - s') ^ 2 + 3)) := by
  set g := (ρb - c - ξ) / κ - s' with hgdef
  set M := max κ (ρb / g) with hM
  have hMpos : 0 < M := lt_of_lt_of_le hκ (le_max_left _ _)
  set G : ℝ → ℝ := fun r => (r - c - ξ) / κ - s' with hG
  have hGmono : ∀ r, ρb ≤ r → g ≤ G r := fun r hr => by
    simp only [hG, hgdef]
    have := div_le_div_of_nonneg_right (by linarith : ρb - c - ξ ≤ r - c - ξ) hκ.le
    linarith
  -- `r ≤ M g(r)` for `r ≥ ρ̄` (paper:2106-2107)
  have hrM : ∀ r, ρb ≤ r → r ≤ M * G r := by
    intro r hr
    have hGr : 0 < G r := lt_of_lt_of_le hg (hGmono r hr)
    have hκG : κ * G r = r - (c + ξ + κ * s') := by
      simp only [hG]
      field_simp
      ring
    have hκg : κ * g = ρb - (c + ξ + κ * s') := by
      simp only [hgdef]
      field_simp
      ring
    rcases le_or_gt (c + ξ + κ * s') 0 with hD | hD
    · calc r ≤ κ * G r := by linarith
        _ ≤ M * G r := mul_le_mul_of_nonneg_right (le_max_left _ _) hGr.le
    · have h1 : r * g ≤ ρb * G r := by
        have h0 : κ * (r * g - ρb * G r) = (c + ξ + κ * s') * (ρb - r) := by
          linear_combination r * hκg - ρb * hκG
        have hX : (c + ξ + κ * s') * (ρb - r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
        by_contra hcon
        push Not at hcon
        have : 0 < κ * (r * g - ρb * G r) := mul_pos hκ (by linarith)
        linarith
      have h2 : r ≤ ρb / g * G r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hg]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hGr.le)
  -- the antiderivative
  set E : ℝ → ℝ := fun x => Real.exp (-x) * (x ^ 2 / 2 + 2 * x + 3) with hE
  set F : ℝ → ℝ := fun r => -(κ * M) * E (Real.pi * G r ^ 2) with hF
  set F' : ℝ → ℝ := fun r => 2 * Real.pi * M * G r * poiTail (G r) with hF'
  have hderiv : ∀ r ∈ Ici ρb, HasDerivAt F (F' r) r := by
    intro r _
    have hGd : HasDerivAt G (1 / κ) r := by
      have := (((hasDerivAt_id r).sub_const c).sub_const ξ).div_const κ
      simpa [hG] using this.sub_const s'
    have hx : HasDerivAt (fun r => Real.pi * G r ^ 2) (Real.pi * (2 * G r * (1 / κ))) r := by
      have := (hGd.pow 2).const_mul Real.pi
      convert this using 1
      simp
    have hexp : HasDerivAt (fun r => Real.exp (-(Real.pi * G r ^ 2)))
        (Real.exp (-(Real.pi * G r ^ 2)) * -(Real.pi * (2 * G r * (1 / κ)))) r :=
      hx.neg.exp
    have hpoly : HasDerivAt (fun r => (Real.pi * G r ^ 2) ^ 2 / 2 + 2 * (Real.pi * G r ^ 2) + 3)
        ((2 * (Real.pi * G r ^ 2) * (Real.pi * (2 * G r * (1 / κ)))) / 2 +
          2 * (Real.pi * (2 * G r * (1 / κ)))) r := by
      have h2 := ((hx.pow 2).div_const 2).add (hx.const_mul 2)
      have h3 := h2.add_const 3
      convert h3 using 1
      norm_num
    have hprod := (hexp.mul hpoly).const_mul (-(κ * M))
    have hκ0 := hκ.ne'
    convert hprod using 1
    simp only [hF', poiTail]
    field_simp
    ring
  have hF'pos : ∀ r ∈ Ioi ρb, 0 ≤ F' r := by
    intro r hr
    have hGr : 0 < G r := lt_of_lt_of_le hg (hGmono r (le_of_lt hr))
    simp only [hF']
    have := poiTail_nonneg (G r)
    positivity
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hGt : Tendsto G atTop atTop := by
      have h1 : Tendsto (fun r : ℝ => (1 / κ) * r) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_id
      have h2 := tendsto_atTop_add_const_right atTop (-(c + ξ) / κ - s') h1
      refine h2.congr fun r => ?_
      simp only [hG]
      field_simp
      ring
    have hxt : Tendsto (fun r => Real.pi * G r ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos ((tendsto_pow_atTop two_ne_zero).comp hGt)
    have hEt : Tendsto E atTop (𝓝 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have := ((h2.div_const 2).add (h1.const_mul 2)).add (h0.const_mul 3)
      simp only [zero_div, mul_zero, add_zero] at this
      refine this.congr fun x => ?_
      simp only [hE]
      ring
    have := (hEt.comp hxt).const_mul (-(κ * M))
    rw [mul_zero] at this
    exact this
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hF'pos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hF'pos hlim
  calc ∫⁻ r in Ioi ρb, ENNReal.ofReal (2 * Real.pi * r) *
        ENNReal.ofReal (poiTail ((r - c - ξ) / κ - s'))
      ≤ ∫⁻ r in Ioi ρb, ENNReal.ofReal (F' r) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hr' : ρb ≤ r := le_of_lt hr
        have hr0 : 0 ≤ r := hρb.trans hr'
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hT := poiTail_nonneg (G r)
        have h1 := hrM r hr'
        simp only [hF']
        change 2 * Real.pi * r * poiTail (G r) ≤ 2 * Real.pi * M * G r * poiTail (G r)
        have hpi := Real.pi_pos
        have h2 := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (mul_nonneg zero_le_two hpi.le) hT)
        linarith
    _ = ENNReal.ofReal (∫ r in Ioi ρb, F' r) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi hF'pos)).symm
    _ = _ := by
        rw [hval]
        congr 1
        simp only [hF, hE, hG]
        rw [← hgdef]
        ring

end WP_T6

end

end TSPConstant
