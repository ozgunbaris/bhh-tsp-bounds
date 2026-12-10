/-
Copied from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d),
file BHHBounds/Cert/ArithSound.lean. Copyright (c) 2026 Devin O'Keefe. Released under the MIT
license; the license text is in the file LICENSE-OKeefe at the root of this Lean project.
Changes: only the seven declarations that use no constant of `BHHBounds/Cert/Kernel.lean` or
`BHHBounds/Cert/Data.lean` are copied, unchanged (source lines 71-91, 276-306, 564-616 and
642-763); the imports of those two files are dropped; the module docstring and the section
headings are new; the style lints of the Mathlib standard set are off (comment marked port).
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

-- port: style lints of the Mathlib standard set are off for this copied file
set_option linter.style.longLine false
set_option linter.style.multiGoal false

/-!
# Real lemmas of O'Keefe's arithmetic soundness file

These are the lemmas of O'Keefe's `Cert/ArithSound.lean` that do not mention his integer kernel
(fixed point at scale `10 ^ 6`):

* `int_ediv_le_real_div`, `real_div_le_int_cdiv`: integer division by `b > 0` rounds down, and
  `(a + b - 1) / b` rounds up, compared with the real quotient `a / b`;
* `exp_neg_taylor_lo`, `exp_neg_taylor_hi`: Taylor bounds of degrees 5 and 6 for `exp (-t)` on
  `0 ≤ t ≤ 1/4`;
* `integral_d_pos_eq`: the closed form of `∫ d in a..b, d * max 0 (c - d)`;
* `cos_sin_taylor6`: Taylor bounds of degrees 6 and 8 for `cos x` and of degrees 7 and 9 for
  `sin x` for `x ≥ 0`;
* `cos_sin_interval_of_le`: `cos` decreases and `sin` increases on `[0, π/2]`.

The other declarations of `Cert/ArithSound.lean` bound the kernel's integer functions (`toR`,
`natSqrt`, `mulLo`, `mulHi`, `divHi`, `fdiv`, `cdiv`, `expNegLo`, `expNegHi`, `intDPosNum`,
`angleTable40`); the checkers of `TSPCheck` replace that kernel, so they are not copied.
-/

open Real Set MeasureTheory

namespace BHHBounds.Cert

/-! ## Rounding of integer division -/

lemma int_ediv_le_real_div {a b : Int} (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : (a / b) * b ≤ a := by
    have hmod := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod a b
    have hmul : b * (a / b) ≤ a := by omega
    linarith [mul_comm b (a / b)]
  exact_mod_cast h1

lemma real_div_le_int_cdiv {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Int) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
    have hlt := Int.emod_lt_of_pos (a + b - 1) hb
    have hmul : a ≤ b * ((a + b - 1) / b) := by omega
    linarith [mul_comm b ((a + b - 1) / b)]
  exact_mod_cast h1

/-! ## Taylor bounds for `exp (-t)` on `[0, 1/4]` -/

/-- Exact alternating-series lower & upper bounds on `exp(-t)` for `t ∈ [0, 1/4]` using `n = 8`. -/
lemma exp_neg_taylor_lo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
  have habs : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; linarith
  have hb := Real.exp_bound (x := -t) (n := 7) habs (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  rw [abs_le] at hb
  rw [abs_neg, abs_of_nonneg ht0] at hb
  have h1 := hb.1
  -- `t^6 / 720 - t^7 * (8 / (5040 * 7)) ≥ 0` since `t ≤ 1/4`
  have hrem : t ^ 7 * ((7 + 1 : ℝ) / ((5040 : ℝ) * 7)) ≤ t ^ 6 / 720 := by
    have ht6 : 0 ≤ t ^ 6 := by positivity
    rw [pow_succ]
    nlinarith
  norm_num at h1 ⊢
  linarith

lemma exp_neg_taylor_hi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720 := by
  have habs : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; linarith
  have hb := Real.exp_bound (x := -t) (n := 8) habs (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  rw [abs_le] at hb
  rw [abs_neg, abs_of_nonneg ht0] at hb
  have h2 := hb.2
  have hrem : t ^ 8 * ((8 + 1 : ℝ) / ((40320 : ℝ) * 8)) ≤ t ^ 7 / 5040 := by
    have ht7 : 0 ≤ t ^ 7 := by positivity
    rw [pow_succ]
    nlinarith
  norm_num at h2 ⊢
  linarith

/-! ## Exact Cubic Radial Integral Formula -/

/-- Exact evaluation of `∫ d in a..b, d * max 0 (c - d)` for `a ≤ b`. -/
lemma integral_d_pos_eq {a b c : ℝ} (hab : a ≤ b) :
    ∫ d in a..b, d * max 0 (c - d) =
      if c ≤ a then 0
      else
        let u := min b c
        (u - a) * (3 * c * (u + a) - 2 * (u ^ 2 + u * a + a ^ 2)) / 6 := by
  split_ifs with hca
  · have hz : ∫ d in a..b, d * max 0 (c - d) = ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun d hd => ?_
      rw [Set.uIcc_of_le hab] at hd
      rw [max_eq_left (by linarith [hd.1]), mul_zero]
    rw [hz]; simp
  · push Not at hca
    set u := min b c
    have hau : a ≤ u := le_min hab (le_of_lt hca)
    have hub : u ≤ b := min_le_left b c
    have huc : u ≤ c := min_le_right b c
    have hint : ∀ x y : ℝ, IntervalIntegrable (fun d : ℝ => d * max 0 (c - d)) volume x y :=
      fun x y => (by fun_prop : Continuous fun d : ℝ => d * max 0 (c - d)).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a u) (hint u b)]
    have hzero : ∫ d in u..b, d * max 0 (c - d) = 0 := by
      rcases le_total b c with hbc | hcb
      · have hu_eq : u = b := min_eq_left hbc
        rw [hu_eq, intervalIntegral.integral_same]
      · have hu_eq : u = c := min_eq_right hcb
        have hz : ∫ d in u..b, d * max 0 (c - d) = ∫ _ in u..b, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun d hd => ?_
          rw [Set.uIcc_of_le hub, hu_eq] at hd
          rw [max_eq_left (by linarith [hd.1]), mul_zero]
        rw [hz]; simp
    rw [hzero, add_zero]
    have hcongr : ∫ d in a..u, d * max 0 (c - d) = ∫ d in a..u, (c * d - d ^ 2) := by
      refine intervalIntegral.integral_congr fun d hd => ?_
      rw [Set.uIcc_of_le hau] at hd
      rw [max_eq_right (by linarith [hd.2, huc])]; ring
    rw [hcongr]
    let F : ℝ → ℝ := fun d => c * d ^ 2 / 2 - d ^ 3 / 3
    have hderiv : ∀ d ∈ Set.uIcc a u, HasDerivAt F (c * d - d ^ 2) d := fun d _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * x ^ 2 / 2) (c * d) d := by
        have := ((hasDerivAt_pow 2 d).const_mul c).div_const 2
        refine this.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (d ^ 2) d := by
        have := (hasDerivAt_pow 3 d).div_const 3
        refine this.congr_deriv ?_; ring
      exact h1.sub h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun d : ℝ => c * d - d ^ 2).intervalIntegrable a u)
    rw [hftc]
    dsimp only [F]
    ring

/-! ## Elementary Degree-6/7 Taylor Bounds for `cos` and `sin` -/

/-- Elementary iterated-integral Taylor bounds for `cos x` and `sin x` on `x ≥ 0`:
starting from `cos t ≤ 1`, `-1 ≤ cos t`, integrating 7 times yields degree-6/7 bounds. -/
lemma cos_sin_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
     Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) ∧
    (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
     Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) := by
  -- If `f 0 = 0` and `f' ≥ 0` on `[0, x]`, then `f x ≥ 0`
  have nonneg_of_deriv : ∀ (f f' : ℝ → ℝ), f 0 = 0 →
      (∀ t, HasDerivAt f (f' t) t) → (∀ t ≥ 0, 0 ≤ f' t) → ∀ t ≥ 0, 0 ≤ f t := by
    intro f f' h0 hd hnn t ht
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hd y).deriv]; exact hnn y (le_of_lt (by simpa [interior_Ici] using hy)))
    linarith [hmono (Set.self_mem_Ici) ht ht]
  have h1 : ∀ t ≥ 0, 0 ≤ t - Real.sin t :=
    nonneg_of_deriv (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t])
  have h2 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_deriv (fun t => Real.cos t - (1 - t ^ 2 / 2)) (fun t => t - Real.sin t) (by simp)
      (fun t => by
        have hd1 := Real.hasDerivAt_cos t
        have hd2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
          have := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
          refine this.congr_deriv ?_; ring
        refine (hd1.sub hd2).congr_deriv ?_; ring)
      h1
  have h3 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_deriv (fun t => Real.sin t - (t - t ^ 3 / 6))
      (fun t => Real.cos t - (1 - t ^ 2 / 2)) (by simp)
      (fun t => by
        have hd1 := Real.hasDerivAt_sin t
        have hd2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
          refine this.congr_deriv ?_; ring
        exact hd1.sub hd2)
      h2
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_of_deriv (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t => Real.sin t - (t - t ^ 3 / 6)) (by simp)
      (fun t => by
        have hd1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          have := (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 t).div_const 24)
          refine this.congr_deriv ?_; ring
        refine (hd1.sub (Real.hasDerivAt_cos t)).congr_deriv ?_; ring)
      h3
  have h5 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_deriv (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by simp)
      (fun t => by
        have hd1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
            (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
          have := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)
          refine this.congr_deriv ?_; ring
        exact hd1.sub (Real.hasDerivAt_sin t))
      h4
  have h6 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    nonneg_of_deriv (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by simp)
      (fun t => by
        have hd1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
            (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
          have := ((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
          refine this.congr_deriv ?_; ring
        refine ((Real.hasDerivAt_cos t).sub hd1).congr_deriv ?_; ring)
      h5
  have h7 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    nonneg_of_deriv (fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by simp)
      (fun t => by
        have hd1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
            (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
          have := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
          refine this.congr_deriv ?_; ring
        exact (Real.hasDerivAt_sin t).sub hd1)
      h6
  have h8 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    nonneg_of_deriv (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by simp)
      (fun t => by
        have hd1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320)
            (-t + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040) t := by
          have := (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)
          refine this.congr_deriv ?_; ring
        refine (hd1.sub (Real.hasDerivAt_cos t)).congr_deriv ?_; ring)
      h7
  have h9 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    nonneg_of_deriv (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
      (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t) (by simp)
      (fun t => by
        have hd1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)
            (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) t := by
          have := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
            ((hasDerivAt_pow 9 t).div_const 362880)
          refine this.congr_deriv ?_; ring
        exact hd1.sub (Real.hasDerivAt_sin t))
      h8
  exact ⟨⟨by linarith [h6 x hx], by linarith [h8 x hx]⟩,
         ⟨by linarith [h7 x hx], by linarith [h9 x hx]⟩⟩

/-- Monotonicity helper: if `0 ≤ a ≤ θ ≤ b ≤ π / 2`, then
`cos b ≤ cos θ ≤ cos a` and `sin a ≤ sin θ ≤ sin b`. -/
lemma cos_sin_interval_of_le {a θ b : ℝ} (ha : 0 ≤ a) (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hb : b ≤ Real.pi / 2) :
    (Real.cos b ≤ Real.cos θ ∧ Real.cos θ ≤ Real.cos a) ∧
    (Real.sin a ≤ Real.sin θ ∧ Real.sin θ ≤ Real.sin b) := by
  have hb0 : 0 ≤ b := ha.trans (haθ.trans hθb)
  have hθ0 : 0 ≤ θ := ha.trans haθ
  have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  exact ⟨⟨Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (hb.trans hpi) hθb,
          Real.cos_le_cos_of_nonneg_of_le_pi ha ((hθb.trans hb).trans hpi) haθ⟩,
         ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hθb.trans hb) haθ,
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb hθb⟩⟩

end BHHBounds.Cert
