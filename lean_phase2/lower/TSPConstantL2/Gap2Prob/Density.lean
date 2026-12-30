/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Integrable

/-!
# G15, first part: the density `ρ` of `(r₃, s, φ)` integrates to `1`

`ρ(r₃, s, φ) = 4π² r₃ (r₃ - s)³ e^{-π r₃²}` on `0 < s < r₃`, `0 < φ < π` (`Limit/Gap2.lean`,
Lemma 3.3 of the proof note). By Fubini's theorem (`ρ` is integrable, `integrable_rho`):

* `∫ φ ρ = π · 4π² r₃ (r₃ - s)³ e^{-π r₃²}` on `0 < s < r₃` (`integral_rho_phi`);
* `∫ s ∫ φ ρ = π³ r₃⁵ e^{-π r₃²}` on `r₃ > 0` (`integral_rho_s_phi`), since
  `∫_0^{r₃} (r₃ - s)³ ds = r₃⁴/4`;
* `∫ ρ = π³ ∫_0^∞ r⁵ e^{-π r²} dr = π³ · I₆(π, 0)/2 = 1` (`integral_rho`), with the phase-1
  recursion `Ip_add_two` for `I_p(U, 0) = 2 ∫_0^∞ r^{p-1} e^{-U r²} dr`: `I₂ = 1/U`, `I₄ = 1/U²`,
  `I₆ = 2/U³`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

/-- The value of `ρ` on its support. -/
def rhoVal (r3 s : ℝ) : ℝ := 4 * Real.pi ^ 2 * r3 * (r3 - s) ^ 3 * Real.exp (-(Real.pi * r3 ^ 2))

theorem rho_eq_indicator {r3 s : ℝ} (h : 0 < s ∧ s < r3) (φ : ℝ) :
    rho r3 s φ = (Ioo (0 : ℝ) Real.pi).indicator (fun _ => rhoVal r3 s) φ := by
  unfold rho rhoVal
  by_cases hφ : φ ∈ Ioo (0 : ℝ) Real.pi
  · rw [indicator_of_mem hφ, if_pos ⟨h.1, h.2, hφ.1, hφ.2⟩]
  · rw [indicator_of_notMem hφ, if_neg fun h' => hφ ⟨h'.2.2.1, h'.2.2.2⟩]

/-- `∫ ρ dφ = π ρ` on `0 < s < r₃`, and `0` elsewhere. -/
theorem integral_rho_phi (r3 s : ℝ) :
    ∫ φ, rho r3 s φ = (Ioo (0 : ℝ) r3).indicator (fun s => Real.pi * rhoVal r3 s) s := by
  by_cases h : 0 < s ∧ s < r3
  · rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) r3 from h),
      integral_congr_ae (ae_of_all _ fun φ => rho_eq_indicator h φ),
      integral_indicator_const _ measurableSet_Ioo, smul_eq_mul,
      Real.volume_real_Ioo_of_le Real.pi_pos.le, sub_zero]
  · rw [indicator_of_notMem (show s ∉ Ioo (0 : ℝ) r3 from h),
      integral_congr_ae (ae_of_all _ fun φ => rho_eq_zero_of_not (r3 := r3) (s := s) (φ := φ)
        fun h' => h ⟨h'.1, h'.2.1⟩), integral_zero]

/-- `∫_0^{r₃} (r₃ - s)³ ds = r₃⁴/4`. -/
theorem integral_Ioo_cube {r3 : ℝ} (hr : 0 < r3) :
    ∫ s in Ioo (0 : ℝ) r3, (r3 - s) ^ 3 = r3 ^ 4 / 4 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ 3) r3, sub_self, sub_zero, integral_pow]
  norm_num

/-- `∫ s ∫ φ ρ = π³ r₃⁵ e^{-π r₃²}` on `r₃ > 0`, and `0` elsewhere. -/
theorem integral_rho_s_phi (r3 : ℝ) :
    ∫ s, ∫ φ, rho r3 s φ = (Ioi (0 : ℝ)).indicator
      (fun r => Real.pi ^ 3 * (r ^ (6 - 1) * Real.exp (-(r ^ 2 * Real.pi)))) r3 := by
  simp_rw [integral_rho_phi]
  rw [integral_indicator measurableSet_Ioo]
  by_cases hr : 0 < r3
  · rw [indicator_of_mem (show r3 ∈ Ioi (0 : ℝ) from hr)]
    have he : ∀ s, Real.pi * rhoVal r3 s =
        (4 * Real.pi ^ 3 * r3 * Real.exp (-(Real.pi * r3 ^ 2))) * (r3 - s) ^ 3 := fun s => by
      unfold rhoVal; ring
    simp_rw [he]
    rw [integral_const_mul, integral_Ioo_cube hr]
    have hexp : Real.exp (-(Real.pi * r3 ^ 2)) = Real.exp (-(r3 ^ 2 * Real.pi)) := by
      rw [mul_comm]
    rw [hexp]
    norm_num
    ring
  · rw [indicator_of_notMem (show r3 ∉ Ioi (0 : ℝ) from hr)]
    have he : Ioo (0 : ℝ) r3 = ∅ := Ioo_eq_empty hr
    rw [he, Measure.restrict_empty, integral_zero_measure]

/-- `I₆(U, 0) = 2/U³`. -/
theorem Ip_six_zero {U : ℝ} (hU : 0 < U) : Ip 6 U 0 = 2 / U ^ 3 := by
  have h6 := Ip_add_two 4 hU 0
  have h4 := Ip_add_two 2 hU 0
  have h2 := Ip_two hU 0
  norm_num at h6 h4 h2
  rw [h6, h4, h2]
  field_simp
  ring

/-- **G15: `∫ ρ = 1`.** -/
theorem integral_rho : ∫ q : ℝ × ℝ × ℝ, rho q.1 q.2.1 q.2.2 = 1 := by
  have h1 : ∫ q : ℝ × ℝ × ℝ, rho q.1 q.2.1 q.2.2 =
      ∫ r3, ∫ y : ℝ × ℝ, rho r3 y.1 y.2 :=
    integral_prod (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2) integrable_rho
  have h2 : ∀ᵐ r3 : ℝ, ∫ y : ℝ × ℝ, rho r3 y.1 y.2 = ∫ s, ∫ φ, rho r3 s φ := by
    filter_upwards [integrable_rho.prod_right_ae] with r3 hr3
    exact integral_prod (fun y : ℝ × ℝ => rho r3 y.1 y.2) hr3
  rw [h1, integral_congr_ae h2]
  simp_rw [integral_rho_s_phi]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  have hI : ∫ r in Ioi (0 : ℝ), r ^ (6 - 1) * Real.exp (-(r ^ 2 * Real.pi)) = Ip 6 Real.pi 0 / 2 := by
    unfold Ip
    ring
  rw [hI, Ip_six_zero Real.pi_pos]
  field_simp

end Gap2

end

end TSPConstantL2
