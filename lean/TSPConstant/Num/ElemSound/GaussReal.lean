/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.Limit.Pair

/-!
# The Gaussian tail, `Θ` and `I_5`

Helper module of WP-N2a (BLUEPRINT.md Section 5.6): the real analysis behind the enclosures of
`TSPCheck/Elem/Gauss.lean`. Mathlib has no error function, so the module defines the Gaussian tail
`gaussTail y = ∫_y^∞ e^{-t²} dt` and `erfc y = (2/√π) gaussTail y`, and proves:

* `gaussTail_eq`: `gaussTail y = √π/2 - ∫_0^y e^{-t²} dt` for `y ≥ 0` (from
  `integral_gaussian_Ioi`); `gaussTail_anti`, `gaussTail_nonneg`, `gaussTail_zero`;
* `erf_lower`, `erf_upper`: the series of the error function (Appendix A of the paper, paragraph
  "Error function", paper:4213-4217, and the rule "twice the first omitted term" of paper:4233),
  `e^{-y²} ∑_{n<N} t_n ≤ ∫_0^y e^{-t²} dt ≤ e^{-y²} (∑_{n<N} t_n + 2 t_N)` with
  `t_n = 2^n y^{2n+1} / (1·3⋯(2n+1))`, the upper bound when `4y² ≤ 2N + 1`; both by the
  derivative of `e^{-x²} ∑_{n<N} t_n(x)`, which is `e^{-x²}` minus a nonnegative term;
* `gaussTail_le_div`: `gaussTail y ≤ e^{-y²}/(2y)` for `y > 0`;
* `Theta_eq`: `Θ(a) = (3/(2√π)) gaussTail(√π a) + (a/2) e^{-πa²}`, the closed form (5.2)
  (paper:601-603); `Theta_anti`, `Theta_nonneg`;
* `Ip_five_eq`: `Ip 5 U r = e^{-r²U}(r³/U + 3r/(2U²)) + (3/(2U²√U)) gaussTail(√U r)` for `U > 0`,
  which is `U^{-5/2} Γ(5/2, U r²)` of (6.4) (paper:848-851; Appendix A, paragraph "Incomplete
  gamma function", paper:4220-4224); `Ip_five_anti`: `Ip 5` does not increase in `U > 0` and
  in `r`;
* `Ip_add_two`: `Ip (p + 2) U r = r^p e^{-r²U}/U + (p/(2U)) Ip p U r`, and `Ip_one_eq`:
  `Ip 1 U r = (2/√U) gaussTail(√U r)`, for `U > 0` (for the size integrals `I_7` to `I_19` of
  WP-N2b; the recursion `Γ(s+1, x) = s Γ(s, x) + x^s e^{-x}` of paper:4225 and :4232). The
  arguments of `Ip_add_two` come in the order `(p : ℕ) {U : ℝ} (hU : 0 < U) (r : ℝ)` of WP-P7a's
  `TSPConstant.Ip_add_two` (`Prob/Plane/Polar.lean`), which states the same recursion, so a call
  `Ip_add_two p hU r` elaborates with whichever of the two lemmas a namespace selects.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TSPConstant

namespace Elem

/-- The Gaussian tail `∫_y^∞ e^{-t²} dt`, which is `(√π / 2) erfc y`. -/
noncomputable def gaussTail (y : ℝ) : ℝ := ∫ t in Ioi y, Real.exp (-t ^ 2)

/-- The complementary error function `erfc y = (2/√π) ∫_y^∞ e^{-t²} dt` (Mathlib has none). -/
noncomputable def erfc (y : ℝ) : ℝ := 2 / Real.sqrt Real.pi * gaussTail y

namespace WP_N2a

theorem integrable_exp_neg_sq : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

/-- `t^k e^{-b t²}` is integrable on `ℝ` for `b > 0`. -/
theorem integrable_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-b * t ^ 2)) := by
  have hk : (-1 : ℝ) < k := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hk

/-- `t^k e^{-t² U} → 0` as `t → ∞`, for `U > 0`. -/
theorem tendsto_pow_mul_exp_neg_sq_mul (k : ℕ) {U : ℝ} (hU : 0 < U) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2 * U))) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (max 0 (1 / U))] with t ht
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 / U ≤ t := le_trans (le_max_right _ _) ht
    have htU : 1 ≤ t * U := by rwa [div_le_iff₀ hU] at ht1
    have : t ≤ t ^ 2 * U := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end WP_N2a

open WP_N2a

/-! ## The Gaussian tail -/

theorem gaussTail_nonneg (y : ℝ) : 0 ≤ gaussTail y :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => (Real.exp_pos _).le)

theorem gaussTail_anti {x y : ℝ} (h : x ≤ y) : gaussTail y ≤ gaussTail x :=
  setIntegral_mono_set integrable_exp_neg_sq.integrableOn
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) (ae_of_all _ (Ioi_subset_Ioi h))

theorem gaussTail_eq {y : ℝ} (hy : 0 ≤ y) :
    gaussTail y = Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) := by
  have hg := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at hg
  rw [← Ioc_union_Ioi_eq_Ioi hy, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn] at hg
  rw [intervalIntegral.integral_of_le hy, gaussTail]
  linarith

theorem gaussTail_zero : gaussTail 0 = Real.sqrt Real.pi / 2 := by
  rw [gaussTail_eq le_rfl, intervalIntegral.integral_same, sub_zero]

/-- The bound `∫_y^∞ e^{-t²} dt ≤ e^{-y²} / (2y)` for `y > 0` (from `e^{-t²} ≤ (t/y) e^{-t²}`). -/
theorem gaussTail_le_div {y : ℝ} (hy : 0 < y) :
    gaussTail y ≤ Real.exp (-y ^ 2) / (2 * y) := by
  have hint : Integrable (fun t : ℝ => t * Real.exp (-t ^ 2)) := by
    simpa using integrable_mul_exp_neg_mul_sq (b := 1) one_pos
  have h1 : ∫ t in Ioi y, t * Real.exp (-t ^ 2) = Real.exp (-y ^ 2) / 2 := by
    have hd : ∀ x ∈ Ici y, HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2) / 2)
        (x * Real.exp (-x ^ 2)) x := by
      intro x _
      have := ((hasDerivAt_pow 2 x).fun_neg.exp.fun_neg).div_const 2
      convert this using 1
      push_cast
      ring
    have hl : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2) / 2) atTop (𝓝 0) := by
      have := (tendsto_pow_mul_exp_neg_sq_mul 0 one_pos).neg.div_const 2
      simpa using this
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.integrableOn hl]
    ring
  have h2 : gaussTail y ≤ ∫ t in Ioi y, (1 / y) * (t * Real.exp (-t ^ 2)) := by
    apply setIntegral_mono_on integrable_exp_neg_sq.integrableOn
      (hint.const_mul (1 / y)).integrableOn measurableSet_Ioi
    intro t ht
    have ht' : y < t := ht
    have : 1 ≤ 1 / y * t := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hy]; linarith
    calc Real.exp (-t ^ 2) = 1 * Real.exp (-t ^ 2) := by ring
      _ ≤ 1 / y * t * Real.exp (-t ^ 2) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 / y * (t * Real.exp (-t ^ 2)) := by ring
  rw [integral_const_mul, h1] at h2
  calc gaussTail y ≤ 1 / y * (Real.exp (-y ^ 2) / 2) := h2
    _ = Real.exp (-y ^ 2) / (2 * y) := by field_simp

/-! ## The series of the error function -/

/-- `erfCoef n = 2^n / (1 · 3 ⋯ (2n + 1))`. -/
noncomputable def erfCoef : ℕ → ℝ
  | 0 => 1
  | n + 1 => erfCoef n * 2 / (2 * n + 3)

theorem erfCoef_pos (n : ℕ) : 0 < erfCoef n := by
  induction n with
  | zero => simp [erfCoef]
  | succ n ih => simp only [erfCoef]; positivity

/-- The term `2^n y^{2n+1} / (1 · 3 ⋯ (2n + 1))` of the series of the error function
(paper:4213-4216). -/
noncomputable def erfTerm (y : ℝ) (n : ℕ) : ℝ := erfCoef n * y ^ (2 * n + 1)

/-- The partial sum `∑_{n < N}` of the terms `erfTerm y n`. -/
noncomputable def erfSum (y : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, erfTerm y n

theorem erfTerm_succ (y : ℝ) (n : ℕ) :
    erfTerm y (n + 1) = erfTerm y n * (y * y + y * y) / (2 * n + 3) := by
  simp only [erfTerm, erfCoef]
  ring

theorem erfTerm_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : 0 ≤ erfTerm y n :=
  mul_nonneg (erfCoef_pos n).le (pow_nonneg hy _)

namespace WP_N2a

/-- The derivative `erfCoef n (2n + 1) t^{2n}` of `erfTerm t n`. -/
noncomputable def erfD (t : ℝ) (n : ℕ) : ℝ := erfCoef n * (2 * n + 1) * t ^ (2 * n)

theorem erfD_nonneg (t : ℝ) (n : ℕ) : 0 ≤ erfD t n := by
  unfold erfD
  have : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) n
  have := erfCoef_pos n
  positivity

theorem erfD_succ (t : ℝ) (n : ℕ) : erfD t (n + 1) = 2 * t * erfTerm t n := by
  simp only [erfD, erfTerm, erfCoef]
  have h : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem hasDerivAt_erfTerm (t : ℝ) (n : ℕ) :
    HasDerivAt (fun x => erfTerm x n) (erfD t n) t := by
  have h := (hasDerivAt_pow (2 * n + 1) t).const_mul (erfCoef n)
  have he : erfD t n = erfCoef n * (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n + 1 - 1)) := by
    simp only [erfD, Nat.add_sub_cancel]
    push_cast
    ring
  rw [he]
  exact h

theorem hasDerivAt_erfSum (t : ℝ) (N : ℕ) :
    HasDerivAt (fun x => erfSum x N) (∑ n ∈ Finset.range N, erfD t n) t := by
  unfold erfSum
  exact HasDerivAt.fun_sum fun n _ => hasDerivAt_erfTerm t n

theorem sum_erfD_sub (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, erfD t n) - 2 * t * erfSum t N = 1 - erfD t N := by
  induction N with
  | zero => simp [erfSum, erfD, erfCoef]
  | succ N ih =>
    rw [Finset.sum_range_succ, erfSum, Finset.sum_range_succ, ← erfSum, erfD_succ]
    linarith

theorem hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
  have := (hasDerivAt_pow 2 x).fun_neg.exp
  convert this using 1
  push_cast
  ring

end WP_N2a

open WP_N2a

/-- Lower bound by the partial sums: `e^{-y²} ∑_{n<N} erfTerm y n ≤ ∫_0^y e^{-t²} dt`
(paper:4213-4216). -/
theorem erf_lower {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    Real.exp (-y ^ 2) * erfSum y N ≤ ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) := by
  have hd : ∀ x ∈ uIcc 0 y, HasDerivAt (fun t => Real.exp (-t ^ 2) * erfSum t N)
      (Real.exp (-x ^ 2) * (1 - erfD x N)) x := by
    intro x _
    have := (hasDerivAt_exp_neg_sq x).fun_mul (hasDerivAt_erfSum x N)
    convert this using 1
    have := sum_erfD_sub x N
    linear_combination (-Real.exp (-x ^ 2)) * this
  have hc1 : Continuous fun x : ℝ => Real.exp (-x ^ 2) * (1 - erfD x N) := by
    unfold erfD; fun_prop
  have hc2 : Continuous fun x : ℝ => Real.exp (-x ^ 2) := by fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable 0 y)
  have h0 : Real.exp (-(0 : ℝ) ^ 2) * erfSum 0 N = 0 := by
    simp [erfSum, erfTerm]
  have hsub : (∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2)) -
      ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) * (1 - erfD t N) =
      ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) * erfD t N := by
    rw [← intervalIntegral.integral_sub (hc2.intervalIntegrable 0 y) (hc1.intervalIntegrable 0 y)]
    congr 1
    ext t
    ring
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) * erfD t N :=
    intervalIntegral.integral_nonneg hy
      (fun t _ => mul_nonneg (Real.exp_pos _).le (erfD_nonneg _ _))
  linarith

/-- Upper bound with the remainder at most twice the first omitted term, valid when the ratio of
the later terms is at most `1/2`, that is `4 y² ≤ 2N + 1` (the series of paper:4215; the rule
"twice the first omitted term" of paper:4233; paper:4217 uses 1.36 times it for the ratio 0.26). -/
theorem erf_upper {y : ℝ} (hy : 0 ≤ y) (N : ℕ) (hN : 4 * y ^ 2 ≤ 2 * N + 1) :
    ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) ≤
      Real.exp (-y ^ 2) * (erfSum y N + 2 * erfTerm y N) := by
  have hd : ∀ x ∈ uIcc 0 y, HasDerivAt (fun t => Real.exp (-t ^ 2) * (erfSum t N + 2 * erfTerm t N))
      (Real.exp (-x ^ 2) * (1 + erfD x N - 2 * erfD x (N + 1))) x := by
    intro x _
    have hT := hasDerivAt_erfTerm x N
    have := (hasDerivAt_exp_neg_sq x).fun_mul ((hasDerivAt_erfSum x N).fun_add (hT.const_mul 2))
    convert this using 1
    have h1 := sum_erfD_sub x N
    have h2 := erfD_succ x N
    linear_combination (-Real.exp (-x ^ 2)) * h1 - 2 * Real.exp (-x ^ 2) * h2
  have hc1 : Continuous fun x : ℝ => Real.exp (-x ^ 2) * (1 + erfD x N - 2 * erfD x (N + 1)) := by
    unfold erfD; fun_prop
  have hc2 : Continuous fun x : ℝ => Real.exp (-x ^ 2) := by fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable 0 y)
  have h0 : Real.exp (-(0 : ℝ) ^ 2) * (erfSum 0 N + 2 * erfTerm 0 N) = 0 := by
    simp [erfSum, erfTerm]
  have hsub : (∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) * (1 + erfD t N - 2 * erfD t (N + 1))) -
      ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) =
      ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) * (erfD t N - 2 * erfD t (N + 1)) := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 y) (hc2.intervalIntegrable 0 y)]
    congr 1
    ext t
    ring
  have hpos : 0 ≤ ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) * (erfD t N - 2 * erfD t (N + 1)) := by
    apply intervalIntegral.integral_nonneg hy
    intro t ht
    apply mul_nonneg (Real.exp_pos _).le
    have ht0 : 0 ≤ t := ht.1
    have ht2 : 4 * t ^ 2 ≤ 2 * N + 1 := by nlinarith [ht.2]
    have he : erfD t N - 2 * erfD t (N + 1) =
        erfCoef N * t ^ (2 * N) * ((2 * N + 1) - 4 * t ^ 2) := by
      rw [erfD_succ]
      simp only [erfD, erfTerm]
      ring
    rw [he]
    have : 0 ≤ t ^ (2 * N) := pow_nonneg ht0 _
    have := erfCoef_pos N
    apply mul_nonneg (by positivity)
    linarith
  linarith

/-! ## `Θ` -/

theorem integral_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ s in Ioi a, Real.exp (-(b * s ^ 2)) =
      1 / Real.sqrt b * gaussTail (Real.sqrt b * a) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t ^ 2)) a hsb
  simp only [smul_eq_mul] at this
  rw [gaussTail, ← one_div] at *
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [mul_pow, Real.sq_sqrt hb.le]

/-- **The closed form of `Θ`** (5.2): `Θ(a) = (3/(2√π)) ∫_{√π a}^∞ e^{-t²} dt + (a/2) e^{-πa²}`,
that is `(3/4) erfc(√π a) + (a/2) e^{-πa²}` (paper:601-603). -/
theorem Theta_eq (a : ℝ) :
    Theta a = 3 / (2 * Real.sqrt Real.pi) * gaussTail (Real.sqrt Real.pi * a) +
      a / 2 * Real.exp (-(Real.pi * a ^ 2)) := by
  have hpi := Real.pi_pos
  have hI1 : Integrable (fun s : ℝ => Real.exp (-(Real.pi * s ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq hpi
  have hI2 : Integrable (fun s : ℝ => s ^ 2 * Real.exp (-(Real.pi * s ^ 2))) := by
    simpa using integrable_pow_mul_exp_neg_mul_sq 2 hpi
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun s : ℝ => -(s / 2) * Real.exp (-(Real.pi * s ^ 2)))
      (Real.pi * (x ^ 2 * Real.exp (-(Real.pi * x ^ 2))) -
        1 / 2 * Real.exp (-(Real.pi * x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => -(s / 2)) (-(1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).fun_neg
    have h2 := ((hasDerivAt_pow 2 x).const_mul Real.pi).fun_neg.exp
    convert h1.fun_mul h2 using 1
    push_cast
    ring
  have hl : Tendsto (fun s : ℝ => -(s / 2) * Real.exp (-(Real.pi * s ^ 2))) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_sq_mul 1 hpi).div_const 2).neg
    simp only [neg_zero, zero_div] at this
    refine this.congr fun s => ?_
    ring_nf
  have hint : IntegrableOn (fun x : ℝ => Real.pi * (x ^ 2 * Real.exp (-(Real.pi * x ^ 2))) -
      1 / 2 * Real.exp (-(Real.pi * x ^ 2))) (Ioi a) :=
    ((hI2.const_mul Real.pi).sub (hI1.const_mul (1 / 2))).integrableOn
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl
  have hsplit : Theta a = 3 / 2 * (∫ s in Ioi a, Real.exp (-(Real.pi * s ^ 2))) +
      ∫ s in Ioi a, (Real.pi * (s ^ 2 * Real.exp (-(Real.pi * s ^ 2))) -
        1 / 2 * Real.exp (-(Real.pi * s ^ 2))) := by
    rw [← integral_const_mul, ← integral_add (hI1.const_mul _).integrableOn hint, Theta]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring
  rw [hsplit, hF, integral_exp_neg_mul_sq_Ioi hpi]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  field_simp
  ring

theorem Theta_anti {x y : ℝ} (h : x ≤ y) : Theta y ≤ Theta x := by
  have hpi := Real.pi_pos
  have hI1 : Integrable (fun s : ℝ => Real.exp (-(Real.pi * s ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq hpi
  have hI2 : Integrable (fun s : ℝ => s ^ 2 * Real.exp (-(Real.pi * s ^ 2))) := by
    simpa using integrable_pow_mul_exp_neg_mul_sq 2 hpi
  have hI : Integrable (fun s : ℝ => Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2)) := by
    have := hI1.add (hI2.const_mul Real.pi)
    refine this.congr (ae_of_all _ fun s => ?_)
    simp only [Pi.add_apply]
    ring
  exact setIntegral_mono_set hI.integrableOn
    (ae_of_all _ (fun s => by positivity)) (ae_of_all _ (Ioi_subset_Ioi h))

theorem Theta_nonneg (a : ℝ) : 0 ≤ Theta a :=
  setIntegral_nonneg measurableSet_Ioi (fun s _ => by positivity)

/-! ## `I_5` -/

theorem integrable_pow_mul_exp_neg_sq_mul (k : ℕ) {U : ℝ} (hU : 0 < U) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2 * U))) := by
  have := integrable_pow_mul_exp_neg_mul_sq k hU
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only
  ring_nf

/-- **The closed form of `I_5`** (paper:848-851, :4220-4224): for `U > 0`,
`Ip 5 U r = e^{-r²U} (r³/U + 3r/(2U²)) + (3/(2U²√U)) ∫_{√U r}^∞ e^{-t²} dt`, that is
`U^{-5/2} Γ(5/2, U r²)` with `Γ(5/2, x) = (3/4)√π erfc(√x) + e^{-x} √x (x + 3/2)`. -/
theorem Ip_five_eq {U : ℝ} (hU : 0 < U) (r : ℝ) :
    Ip 5 U r = Real.exp (-(r ^ 2 * U)) * (r ^ 3 / U + 3 * r / (2 * U ^ 2)) +
      3 / (2 * U ^ 2 * Real.sqrt U) * gaussTail (Real.sqrt U * r) := by
  have hI0 : Integrable (fun t : ℝ => Real.exp (-(t ^ 2 * U))) := by
    simpa using integrable_pow_mul_exp_neg_sq_mul 0 hU
  have hI4 := integrable_pow_mul_exp_neg_sq_mul 4 hU
  set F : ℝ → ℝ := fun t => -(Real.exp (-(t ^ 2 * U)) * (t ^ 3 / (2 * U) + 3 * t / (4 * U ^ 2)))
  set F' : ℝ → ℝ := fun t => t ^ 4 * Real.exp (-(t ^ 2 * U)) -
    3 / (4 * U ^ 2) * Real.exp (-(t ^ 2 * U))
  have hd : ∀ x ∈ Ici r, HasDerivAt F (F' x) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 2 x).mul_const U).fun_neg.exp
    have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / (2 * U) + 3 * t / (4 * U ^ 2))
        (3 * x ^ 2 / (2 * U) + 3 / (4 * U ^ 2)) x := by
      have := ((hasDerivAt_pow 3 x).div_const (2 * U)).fun_add
        (((hasDerivAt_id' x).const_mul 3).div_const (4 * U ^ 2))
      convert this using 1
      push_cast
      ring
    have := (h1.fun_mul h2).fun_neg
    convert this using 1
    simp only [F']
    push_cast
    field_simp
    ring
  have hl : Tendsto F atTop (𝓝 0) := by
    have h3 := (tendsto_pow_mul_exp_neg_sq_mul 3 hU).div_const (2 * U)
    have h1 := ((tendsto_pow_mul_exp_neg_sq_mul 1 hU).const_mul 3).div_const (4 * U ^ 2)
    have := (h3.add h1).neg
    simp only [zero_div, mul_zero, add_zero, neg_zero] at this
    refine this.congr fun t => ?_
    simp only [F]
    ring
  have hint : IntegrableOn F' (Ioi r) := (hI4.sub (hI0.const_mul _)).integrableOn
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl
  have hsplit : ∫ t in Ioi r, t ^ (5 - 1) * Real.exp (-(t ^ 2 * U)) =
      (∫ t in Ioi r, F' t) + 3 / (4 * U ^ 2) * ∫ t in Ioi r, Real.exp (-(t ^ 2 * U)) := by
    rw [← integral_const_mul, ← integral_add hint (hI0.const_mul _).integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [F']
    norm_num
  have hG : ∫ t in Ioi r, Real.exp (-(t ^ 2 * U)) =
      1 / Real.sqrt U * gaussTail (Real.sqrt U * r) := by
    rw [← integral_exp_neg_mul_sq_Ioi hU r]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring_nf
  rw [Ip, hsplit, hFTC, hG]
  simp only [F]
  have hs : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  field_simp
  ring

theorem Ip_five_anti {U V r R : ℝ} (hV : 0 < V) (hVU : V ≤ U) (hrR : r ≤ R) :
    Ip 5 U R ≤ Ip 5 V r := by
  have hU : 0 < U := hV.trans_le hVU
  have hIU := integrable_pow_mul_exp_neg_sq_mul 4 hU
  have hIV := integrable_pow_mul_exp_neg_sq_mul 4 hV
  unfold Ip
  norm_num
  calc ∫ t in Ioi R, t ^ 4 * Real.exp (-(t ^ 2 * U))
      ≤ ∫ t in Ioi r, t ^ 4 * Real.exp (-(t ^ 2 * U)) :=
        setIntegral_mono_set hIU.integrableOn (ae_of_all _ (fun t => by positivity))
          (ae_of_all _ (Ioi_subset_Ioi hrR))
    _ ≤ ∫ t in Ioi r, t ^ 4 * Real.exp (-(t ^ 2 * V)) := by
        apply setIntegral_mono_on hIU.integrableOn hIV.integrableOn measurableSet_Ioi
        intro t _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have := sq_nonneg t
        nlinarith

/-! ## The recursion of the size integrals -/

/-- **The recursion of the size integrals**: for `U > 0`,
`Ip (p + 2) U r = r^p e^{-r²U} / U + (p / (2U)) Ip p U r` (one integration by parts; with
`Ip_one_eq` it gives `I_{2n+1}` and the incomplete gamma recursion
`Γ(s+1, x) = s Γ(s, x) + x^s e^{-x}` of paper:4225 and :4232). The arguments come in the order of
WP-P7a's `TSPConstant.Ip_add_two`. -/
theorem Ip_add_two (p : ℕ) {U : ℝ} (hU : 0 < U) (r : ℝ) :
    Ip (p + 2) U r = r ^ p * Real.exp (-(r ^ 2 * U)) / U + p / (2 * U) * Ip p U r := by
  have hIp1 := integrable_pow_mul_exp_neg_sq_mul (p + 1) hU
  have hIpm := integrable_pow_mul_exp_neg_sq_mul (p - 1) hU
  set F : ℝ → ℝ := fun t => -(t ^ p * Real.exp (-(t ^ 2 * U))) / (2 * U)
  set F' : ℝ → ℝ := fun t => t ^ (p + 1) * Real.exp (-(t ^ 2 * U)) -
    p / (2 * U) * (t ^ (p - 1) * Real.exp (-(t ^ 2 * U)))
  have hd : ∀ x ∈ Ici r, HasDerivAt F (F' x) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 2 x).mul_const U).fun_neg.exp
    have h2 := ((hasDerivAt_pow p x).fun_mul h1).fun_neg.div_const (2 * U)
    convert h2 using 1
    simp only [F']
    cases p with
    | zero =>
      push_cast
      field_simp
      ring
    | succ q =>
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  have hl : Tendsto F atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_sq_mul p hU).neg).div_const (2 * U)
    simpa [F] using this
  have hint : IntegrableOn F' (Ioi r) := (hIp1.sub (hIpm.const_mul _)).integrableOn
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl
  have hsplit : ∫ t in Ioi r, t ^ (p + 2 - 1) * Real.exp (-(t ^ 2 * U)) =
      (∫ t in Ioi r, F' t) + p / (2 * U) * ∫ t in Ioi r, t ^ (p - 1) * Real.exp (-(t ^ 2 * U)) := by
    rw [← integral_const_mul, ← integral_add hint (hIpm.const_mul _).integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [F']
    have : p + 2 - 1 = p + 1 := by omega
    rw [this]
    ring
  rw [Ip, Ip, hsplit, hFTC]
  simp only [F]
  field_simp
  ring

/-- `Ip 1 U r = (2/√U) ∫_{√U r}^∞ e^{-t²} dt` for `U > 0`. -/
theorem Ip_one_eq {U : ℝ} (hU : 0 < U) (r : ℝ) :
    Ip 1 U r = 2 / Real.sqrt U * gaussTail (Real.sqrt U * r) := by
  have h : ∫ t in Ioi r, t ^ (1 - 1) * Real.exp (-(t ^ 2 * U)) =
      1 / Real.sqrt U * gaussTail (Real.sqrt U * r) := by
    rw [← integral_exp_neg_mul_sq_Ioi hU r]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring_nf
  rw [Ip, h]
  ring

end Elem

end TSPConstant
