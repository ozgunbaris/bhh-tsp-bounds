/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.PairFacts
import TSPConstant.Limit.Bounds
import TSPConstant.Num.ElemSound.GaussReal

/-!
# The part `ρ > 6` of the pair integral

Helper module of WP-N4 (BLUEPRINT.md Section 4.2, `Cert/JSound`): Lemma 5.2 (`lem:tail`,
paper:644-670) for `κ₀`, `c₀`, in the form that Proposition 5.3 needs: the part `ρ > 6` of the
integral (5.4) is at most `10^-20` (`tail_le`).

The route is the paper's with other constants. WP-T2's `Ew_le_tail` (frozen) gives
`E^{o,u}[w(o,u)] ≤ 2κ ∫_{a/2}^∞ P(Poi(π s²) ≤ 2) ds`; here `P(Poi(π s²) ≤ 2) ≤ 9 e^{-(2π/3) s²}`
(`tail2_le_nine`, in place of the paper's `30 e^{-0.9 π s²}`), the Gaussian tail bound
`∫_y^∞ e^{-t²} dt ≤ e^{-y²}/(2y)` of WP-N2a (`Elem.gaussTail_le_div`) gives
`2πρ E^{o,u}[w(o,u)] ≤ 54 κ² e^{-γρ²}` with `γ = π/(6κ²)` (`integrand_le_gauss`), and the part
`ρ > 6` is at most `54 κ² e^{-36γ}/(12γ) ≤ e^{-64} < 10^-20` for `κ₀² ≤ 0.2917`
(`exp_neg_64_lt`).
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N4

/-- `P(Poi(π s²) ≤ 2) ≤ 9 e^{-(2π/3) s²}`, from `1 + u + u²/2 ≤ 9 (1 + u/3 + u²/18) ≤ 9 e^{u/3}`
(the paper uses `30 e^{-0.9 π s²}`, paper:657-659). -/
theorem tail2_le_nine (s : ℝ) :
    WP_T2.tail2 s ≤ 9 * Real.exp (-(2 * Real.pi / 3 * s ^ 2)) := by
  unfold WP_T2.tail2
  set u := Real.pi * s ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 3 by positivity)
  have h2 : 1 + u + Real.pi ^ 2 * s ^ 4 / 2 ≤ 9 * Real.exp (u / 3) := by
    have : Real.pi ^ 2 * s ^ 4 = u ^ 2 := by rw [hu]; ring
    rw [this]
    nlinarith
  have e : Real.exp (-(2 * Real.pi / 3 * s ^ 2)) = Real.exp (-u) * Real.exp (u / 3) := by
    rw [← Real.exp_add, hu]
    ring_nf
  rw [e]
  have := Real.exp_pos (-u)
  nlinarith

/-- The tail integral `∫_B^∞ P(Poi(π s²) ≤ 2) ds ≤ 9 e^{-β B²}/(2 β B)` with `β = 2π/3`, for
`B > 0` (paper:659-660). -/
theorem setIntegral_tail2_le_nine {B : ℝ} (hB : 0 < B) :
    ∫ s in Ioi B, WP_T2.tail2 s ≤
      9 * (Real.exp (-(2 * Real.pi / 3 * B ^ 2)) / (2 * (2 * Real.pi / 3) * B)) := by
  set β := 2 * Real.pi / 3 with hβ
  have hβ0 : 0 < β := by positivity
  have hint : IntegrableOn (fun s => 9 * Real.exp (-(β * s ^ 2))) (Ioi B) := by
    have h := ((integrable_exp_neg_mul_sq hβ0).const_mul 9).integrableOn (s := Ioi B)
    simpa only [neg_mul] using h
  refine (setIntegral_mono_on WP_T2.integrable_tail2.integrableOn hint measurableSet_Ioi
    fun s _ => tail2_le_nine s).trans ?_
  rw [integral_const_mul, Elem.integral_exp_neg_mul_sq_Ioi hβ0]
  have hsb : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hg := Elem.gaussTail_le_div (mul_pos hsb hB)
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc 1 / Real.sqrt β * Elem.gaussTail (Real.sqrt β * B)
      ≤ 1 / Real.sqrt β * (Real.exp (-(Real.sqrt β * B) ^ 2) / (2 * (Real.sqrt β * B))) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = Real.exp (-(β * B ^ 2)) / (2 * β * B) := by
        rw [show -(Real.sqrt β * B) ^ 2 = -(β * B ^ 2) by rw [mul_pow, hsq]]
        field_simp
        rw [hsq]

/-- **The integrand of (5.4) for large `ρ`** (Lemma 5.2, paper:652-664): for `ρ > 0`,
`2πρ E^{o,u}[w(o,u)] ≤ 54 κ² e^{-γρ²}` with `γ = π/(6κ²)`. -/
theorem integrand_le_gauss {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    2 * Real.pi * ρ * Ew κ c ρ ≤ 54 * κ ^ 2 * Real.exp (-(Real.pi / (6 * κ ^ 2) * ρ ^ 2)) := by
  set a := aJ κ c ρ with ha
  have ha0 : 0 < a := WP_T2.aJ_pos hκ hc hρ.le
  have hρa : ρ ≤ κ * a := by
    rw [ha]
    unfold aJ
    field_simp
    linarith
  have hEw := Ew_le_tail hκ hκ1 hc hρ
  have htail := setIntegral_tail2_le_nine (B := a / 2) (by positivity)
  have hexp : Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2)) ≤
      Real.exp (-(Real.pi / (6 * κ ^ 2) * ρ ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : ρ ^ 2 ≤ κ ^ 2 * a ^ 2 := by
      have := pow_le_pow_left₀ hρ.le hρa 2
      linarith [show (κ * a) ^ 2 = κ ^ 2 * a ^ 2 by ring]
    have h2 : Real.pi / (6 * κ ^ 2) * ρ ^ 2 ≤ Real.pi / (6 * κ ^ 2) * (κ ^ 2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : Real.pi / (6 * κ ^ 2) * (κ ^ 2 * a ^ 2) = 2 * Real.pi / 3 * (a / 2) ^ 2 := by
      field_simp
      ring
    linarith
  have hEw' : Ew κ c ρ ≤ 2 * κ *
      (9 * (Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2)) / (2 * (2 * Real.pi / 3) * (a / 2)))) :=
    hEw.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have hE0 : 0 ≤ Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2)) := (Real.exp_pos _).le
  calc 2 * Real.pi * ρ * Ew κ c ρ
      ≤ 2 * Real.pi * ρ * (2 * κ *
          (9 * (Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2)) /
            (2 * (2 * Real.pi / 3) * (a / 2))))) :=
        mul_le_mul_of_nonneg_left hEw' (by positivity)
    _ = 54 * κ * (ρ / a) * Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2)) := by
        field_simp
        ring
    _ ≤ 54 * κ * κ * Real.exp (-(Real.pi / (6 * κ ^ 2) * ρ ^ 2)) := by
        have hra : ρ / a ≤ κ := (div_le_iff₀ ha0).mpr (by linarith)
        have := mul_le_mul hra hexp hE0 hκ.le
        have h54 : 0 ≤ 54 * κ := by positivity
        calc 54 * κ * (ρ / a) * Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2))
            = 54 * κ * ((ρ / a) * Real.exp (-(2 * Real.pi / 3 * (a / 2) ^ 2))) := by ring
          _ ≤ 54 * κ * (κ * Real.exp (-(Real.pi / (6 * κ ^ 2) * ρ ^ 2))) :=
              mul_le_mul_of_nonneg_left this h54
          _ = 54 * κ * κ * Real.exp (-(Real.pi / (6 * κ ^ 2) * ρ ^ 2)) := by ring
    _ = 54 * κ ^ 2 * Real.exp (-(Real.pi / (6 * κ ^ 2) * ρ ^ 2)) := by ring

/-- `e^{-64} < 10^-20`, from `e² > 7`. -/
theorem exp_neg_64_lt : Real.exp (-64) < 1 / 10 ^ 20 := by
  have he := Real.exp_one_gt_d9
  have h2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h64 : Real.exp 64 = Real.exp 2 ^ 32 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (10 : ℝ) ^ 20 < Real.exp 64 := by
    rw [h64]
    have h7 : (7 : ℝ) ^ 32 < Real.exp 2 ^ 32 :=
      pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
    refine lt_trans ?_ h7
    norm_num
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) h3

/-- **The part `ρ > 6` of (5.4)** (Lemma 5.2, paper:664-670): at most `10^-20` for `κ₀`, `c₀`. -/
theorem tail_le : ∫ ρ in Ioi (6 : ℝ), 2 * Real.pi * ρ * Ew kappa0 c0 ρ ≤ 1 / 10 ^ 20 := by
  have hκ := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hc := c0_neg
  set γ := Real.pi / (6 * kappa0 ^ 2) with hγ
  have hγ0 : 0 < γ := by positivity
  have hFint : IntegrableOn (fun ρ => 2 * Real.pi * ρ * Ew kappa0 c0 ρ) (Ioi 6) :=
    (integrableOn_Ew hκ hκ1 hc).mono_set (Ioi_subset_Ioi (by norm_num))
  have hGint : IntegrableOn (fun ρ => 54 * kappa0 ^ 2 * Real.exp (-(γ * ρ ^ 2))) (Ioi 6) := by
    have h := ((integrable_exp_neg_mul_sq hγ0).const_mul (54 * kappa0 ^ 2)).integrableOn
      (s := Ioi 6)
    simpa only [neg_mul] using h
  refine (setIntegral_mono_on hFint hGint measurableSet_Ioi fun ρ hρ =>
    integrand_le_gauss hκ hκ1 hc (lt_trans (by norm_num : (0 : ℝ) < 6) hρ)).trans ?_
  rw [integral_const_mul, Elem.integral_exp_neg_mul_sq_Ioi hγ0]
  have hsg : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hg := Elem.gaussTail_le_div (mul_pos hsg (show (0 : ℝ) < 6 by norm_num))
  have hb : 54 * kappa0 ^ 2 * (1 / Real.sqrt γ * Elem.gaussTail (Real.sqrt γ * 6)) ≤
      54 * kappa0 ^ 2 * (Real.exp (-(36 * γ)) / (12 * γ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc 1 / Real.sqrt γ * Elem.gaussTail (Real.sqrt γ * 6)
        ≤ 1 / Real.sqrt γ * (Real.exp (-(Real.sqrt γ * 6) ^ 2) / (2 * (Real.sqrt γ * 6))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = Real.exp (-(36 * γ)) / (12 * γ) := by
          rw [show -(Real.sqrt γ * 6) ^ 2 = -(36 * γ) by rw [mul_pow, hsq]; ring]
          field_simp
          rw [hsq]
          ring
  refine hb.trans ?_
  -- numerics: `κ₀² ≤ 0.2917`, `γ ≥ 1.79`, `36 γ ≥ 64`
  have hk2 : kappa0 ^ 2 ≤ 2917 / 10000 := by norm_num [kappa0]
  have hpi := Real.pi_gt_d2
  have hγ1 : (179 : ℝ) / 100 ≤ γ := by
    rw [hγ, le_div_iff₀ (by positivity)]
    nlinarith
  have h36 : Real.exp (-(36 * γ)) ≤ Real.exp (-64) := Real.exp_le_exp.mpr (by linarith)
  have hE := (h36.trans exp_neg_64_lt.le)
  have hc1 : 54 * kappa0 ^ 2 / (12 * γ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  calc 54 * kappa0 ^ 2 * (Real.exp (-(36 * γ)) / (12 * γ))
      = 54 * kappa0 ^ 2 / (12 * γ) * Real.exp (-(36 * γ)) := by ring
    _ ≤ 1 * (1 / 10 ^ 20) :=
        mul_le_mul hc1 hE (Real.exp_pos _).le (by norm_num)
    _ = 1 / 10 ^ 20 := one_mul _

end WP_N4

end TSPConstant
