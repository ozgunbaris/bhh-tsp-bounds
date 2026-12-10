/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.Num.ElemSound.GaussReal
import TSPConstant.Limit.Degree

/-!
# The size integrals `I_p` and the incomplete gamma function

Helper module of WP-N2b (BLUEPRINT.md Sections 4.2 and 5.6): the real analysis behind the
enclosures of `TSPCheck/Gamma.lean`, for the size integral
`Ip p U r = 2 ∫_r^∞ t^{p-1} e^{-t²U} dt` of `Limit/Pair`, which is `U^{-p/2} Γ(p/2, U r²)`
(paper:848-851, :1410, :1673-1678, :2307), and the bins `IpBin` of `Limit/Degree`
(Proposition 8.32, paper:2307-2333). Mathlib has no upper incomplete gamma function, so
`Γ(p/2, X)` is written `Ip p 1 (√X)` (`Ip_scale`; WP-P7a's `Ip_eq_upperGamma` gives the integral
`∫_X^∞ q^{p/2-1} e^{-q} dq`).

* `WP_N2b.rLoop`, `WP_N2b.rLoop_Ip`: the recursion `Γ(s+1, x) = s Γ(s, x) + x^s e^{-x}` of
  Appendix A, paragraph "Incomplete gamma function" (paper:4225, :4232), in the variables of `Ip`
  (`Elem.Ip_add_two`), unrolled: `Ip (p₀ + 2n) U R = e^{-R²U} A_n + B_n Ip p₀ U R` with
  coefficients `A_n, B_n ≥ 0` computed from `1/U` and `R²`.
* `Ip_two_eq`, `Ip_one_le`: the start values `Ip 2 U R = e^{-R²U}/U` and the tail bound
  `Ip 1 U R ≤ e^{-R²U}/(U R)` (with `Elem.Ip_one_eq`, `Ip 1 = (2/√U) ∫_{√U R}^∞ e^{-t²} dt`).
* `Ip_six_eq`, `Ip_six_one_sqrt`: `Γ(3, x) = (x² + 2x + 2) e^{-x}` and `I_6` of Lemma 8.42
  (`lem:size4`, paper:2699).
* `Ip_nonneg_of_nonneg`, `Ip_anti_UR`: `Ip p U R ≥ 0` and its monotonicity in `U > 0` and
  `R ≥ 0` (paper:1412, :1678).
* `IpBin_none`, `IpBin_some`, `IpBin_eq_integral`, `IpBin_anti`, `IpBin_nonneg`,
  `Ip_sub_eq_integral`: a bin `I_p(U, D') - I_p(U, D'')` is `2 ∫_{D'}^{D''} D^{p-1} e^{-D²U} dD`
  (paper:2308), nonnegative and decreasing in `U`.
* `Ip_scale`: `Ip p U R = Ip p 1 (√U R) / (√U)^p`, that is `I_p(U, r) = U^{-p/2} Γ(p/2, U r²)`.
* `exp_le_sum_add_two`: `e^x ≤ ∑_{m<N} x^m/m! + 2x^N/N!` for `0 ≤ x`, `2x ≤ N + 1` (from
  Mathlib's `Complex.exp_bound'`), for the exponential with relative precision of the code.
* `le_gaussTail`, `le_Ip_one`: `∫_y^∞ e^{-t²} dt ≥ e^{-y²}(1/(2y) - 1/(4y³))` for `y > 0`, so
  `Ip 1 U R ≥ e^{-R²U}/(U R) · (1 - 1/(2R²U))` for `U, R > 0`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace TSPConstant

open Elem

namespace WP_N2b

/-- The coefficient recursion on real numbers: the state `(A, B, P)` at the exponent `q` goes to
`(P V + (q/2) V A, (q/2) V B, P R2)` at `q + 2`. With `V = 1/U` and `R2 = R²` it carries
`Ip q U R = e^{-R²U} A + B Ip p₀ U R` and `P = R^q` from `q` to `q + 2` (`rLoop_Ip`). -/
noncomputable def rLoop (V R2 : ℝ) : ℕ → ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | 0, _, s => s
  | n + 1, q, s =>
    rLoop V R2 n (q + 2) (s.2.2 * V + (q / 2 * V) * s.1, (q / 2 * V) * s.2.1, s.2.2 * R2)

theorem rLoop_nonneg {V R2 : ℝ} (hV : 0 ≤ V) (hR2 : 0 ≤ R2) :
    ∀ (n q : ℕ) (s : ℝ × ℝ × ℝ), 0 ≤ s.1 → 0 ≤ s.2.1 → 0 ≤ s.2.2 →
      0 ≤ (rLoop V R2 n q s).1 ∧ 0 ≤ (rLoop V R2 n q s).2.1 ∧ 0 ≤ (rLoop V R2 n q s).2.2 := by
  intro n
  induction n with
  | zero => intro q s h1 h2 h3; exact ⟨h1, h2, h3⟩
  | succ n ih =>
    intro q s h1 h2 h3
    simp only [rLoop]
    exact ih (q + 2) _ (by positivity) (by positivity) (by positivity)

theorem rLoop_Ip {U R : ℝ} (hU : 0 < U) (p0 : ℕ) :
    ∀ (n q : ℕ) (s : ℝ × ℝ × ℝ),
      Ip q U R = Real.exp (-(R ^ 2 * U)) * s.1 + s.2.1 * Ip p0 U R → s.2.2 = R ^ q →
      Ip (q + 2 * n) U R = Real.exp (-(R ^ 2 * U)) * (rLoop (1 / U) (R ^ 2) n q s).1 +
          (rLoop (1 / U) (R ^ 2) n q s).2.1 * Ip p0 U R ∧
        (rLoop (1 / U) (R ^ 2) n q s).2.2 = R ^ (q + 2 * n) := by
  intro n
  induction n with
  | zero => intro q s h1 h2; simpa using ⟨h1, h2⟩
  | succ n ih =>
    intro q s h1 h2
    simp only [rLoop]
    have hq : q + 2 * (n + 1) = (q + 2) + 2 * n := by ring
    rw [hq]
    apply ih
    · rw [Ip_add_two q hU R, h1, h2]
      field_simp
      ring
    · rw [h2]
      ring

end WP_N2b

namespace Gamma

open WP_N2b

/-- `Ip 0 = Ip 1`: the exponent `p - 1` of the integrand is a natural number. -/
theorem Ip_zero_eq_one (U R : ℝ) : Ip 0 U R = Ip 1 U R := by
  simp [Ip]

/-- `Ip 2 U R = e^{-R²U}/U` for `U > 0`. -/
theorem Ip_two_eq {U : ℝ} (hU : 0 < U) (R : ℝ) : Ip 2 U R = Real.exp (-(R ^ 2 * U)) / U := by
  have h := Ip_add_two 0 hU R
  simpa using h

/-- `Ip 6 U R = e^{-R²U} (R⁴/U + 2R²/U² + 2/U³)` for `U > 0`: `I_6(U, r) = U^{-3} Γ(3, U r²)`
with `Γ(3, x) = (x² + 2x + 2) e^{-x}` (Lemma 8.42, paper:2699). -/
theorem Ip_six_eq {U : ℝ} (hU : 0 < U) (R : ℝ) :
    Ip 6 U R = Real.exp (-(R ^ 2 * U)) * (R ^ 4 / U + 2 * R ^ 2 / U ^ 2 + 2 / U ^ 3) := by
  have h4 := Ip_add_two 4 hU R
  have h2 := Ip_add_two 2 hU R
  have h0 := Ip_two_eq hU R
  rw [show (6 : ℕ) = 4 + 2 from rfl, h4, show (4 : ℕ) = 2 + 2 from rfl, h2, h0]
  field_simp
  ring

/-- **`Γ(3, X) = (X² + 2X + 2) e^{-X}`** in the form `Ip 6 1 (√X)` of `Limit/Pair` (paper:2699),
for `X ≥ 0`. -/
theorem Ip_six_one_sqrt {X : ℝ} (hX : 0 ≤ X) :
    Ip 6 1 (Real.sqrt X) = (X ^ 2 + 2 * X + 2) * Real.exp (-X) := by
  rw [Ip_six_eq one_pos]
  have h2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX
  have h4 : Real.sqrt X ^ 4 = X ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]
  rw [h2, h4]
  ring_nf

/-- `Ip 1 U R ≤ e^{-R²U}/(U R)` for `U > 0` and `R > 0` (the tail bound
`∫_y^∞ e^{-t²} dt ≤ e^{-y²}/(2y)` at `y = √U R`). -/
theorem Ip_one_le {U R : ℝ} (hU : 0 < U) (hR : 0 < R) :
    Ip 1 U R ≤ Real.exp (-(R ^ 2 * U)) / (U * R) := by
  have hs : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hy : 0 < Real.sqrt U * R := mul_pos hs hR
  rw [Ip_one_eq hU]
  have h := gaussTail_le_div hy
  have hsq : (Real.sqrt U * R) ^ 2 = R ^ 2 * U := by
    rw [mul_pow, Real.sq_sqrt hU.le]
    ring
  rw [hsq] at h
  calc 2 / Real.sqrt U * gaussTail (Real.sqrt U * R)
      ≤ 2 / Real.sqrt U * (Real.exp (-(R ^ 2 * U)) / (2 * (Real.sqrt U * R))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.exp (-(R ^ 2 * U)) / (Real.sqrt U * Real.sqrt U * R) := by
        field_simp
    _ = Real.exp (-(R ^ 2 * U)) / (U * R) := by
        rw [Real.mul_self_sqrt hU.le]

/-- `Ip p U R ≥ 0` for `R ≥ 0`. -/
theorem Ip_nonneg_of_nonneg (p : ℕ) (U : ℝ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ Ip p U R := by
  unfold Ip
  apply mul_nonneg (by norm_num)
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have : 0 ≤ t := hR.trans (le_of_lt ht)
  positivity

/-- **Monotonicity**: `Ip p U R` does not increase in `U > 0` and in `R ≥ 0`. -/
theorem Ip_anti_UR (p : ℕ) {U U' R R' : ℝ} (hU : 0 < U) (hUU : U ≤ U') (hR : 0 ≤ R)
    (hRR : R ≤ R') : Ip p U' R' ≤ Ip p U R := by
  have hU' : 0 < U' := hU.trans_le hUU
  have hIU := integrable_pow_mul_exp_neg_sq_mul (p - 1) hU
  have hIU' := integrable_pow_mul_exp_neg_sq_mul (p - 1) hU'
  unfold Ip
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∫ t in Ioi R', t ^ (p - 1) * Real.exp (-(t ^ 2 * U'))
      ≤ ∫ t in Ioi R, t ^ (p - 1) * Real.exp (-(t ^ 2 * U')) := by
        apply setIntegral_mono_set hIU'.integrableOn
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have : 0 ≤ t := hR.trans (le_of_lt ht)
          positivity
        · exact ae_of_all _ (Ioi_subset_Ioi hRR)
    _ ≤ ∫ t in Ioi R, t ^ (p - 1) * Real.exp (-(t ^ 2 * U)) := by
        apply setIntegral_mono_on hIU'.integrableOn hIU.integrableOn measurableSet_Ioi
        intro t ht
        have : 0 ≤ t := hR.trans (le_of_lt ht)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg t]

/-- `Ip p U a - Ip p U b = 2 ∫_a^b t^{p-1} e^{-t²U} dt` for `U > 0` and `a ≤ b`. -/
theorem Ip_sub_eq_integral (p : ℕ) {U a b : ℝ} (hU : 0 < U) (hab : a ≤ b) :
    Ip p U a - Ip p U b = 2 * ∫ t in a..b, t ^ (p - 1) * Real.exp (-(t ^ 2 * U)) := by
  unfold Ip
  rw [← mul_sub, intervalIntegral.integral_Ioi_sub_Ioi
    (integrable_pow_mul_exp_neg_sq_mul (p - 1) hU).integrableOn hab]

theorem IpBin_none (p : ℕ) (U a : ℝ) : IpBin p U a none = Ip p U a := by
  simp [IpBin]

theorem IpBin_some (p : ℕ) (U a b : ℝ) : IpBin p U a (some b) = Ip p U a - Ip p U b := by
  simp [IpBin]

/-- A bin of `M̄` as an integral (paper:2307-2308): for `U > 0` and `D' ≤ D''`,
`∫_{D'}^{D''} 2 D^{p-1} e^{-D²U} dD = I_p(U, D') - I_p(U, D'')`. -/
theorem IpBin_eq_integral (p : ℕ) {U a b : ℝ} (hU : 0 < U) (hab : a ≤ b) :
    IpBin p U a (some b) = 2 * ∫ t in a..b, t ^ (p - 1) * Real.exp (-(t ^ 2 * U)) := by
  rw [IpBin_some, Ip_sub_eq_integral p hU hab]

/-- A bin with `0 ≤ D' ≤ D''` decreases in `U > 0`. -/
theorem IpBin_anti (p : ℕ) {U U' a b : ℝ} (hU : 0 < U) (hUU : U ≤ U') (ha : 0 ≤ a)
    (hab : a ≤ b) : IpBin p U' a (some b) ≤ IpBin p U a (some b) := by
  have hU' : 0 < U' := hU.trans_le hUU
  rw [IpBin_eq_integral p hU' hab, IpBin_eq_integral p hU hab]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on hab
    (integrable_pow_mul_exp_neg_sq_mul (p - 1) hU').intervalIntegrable
    (integrable_pow_mul_exp_neg_sq_mul (p - 1) hU).intervalIntegrable
  intro t ht
  have : 0 ≤ t := ha.trans ht.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg t]

/-- A bin with `0 ≤ D' ≤ D''` (or `D'' = ∞`) is nonnegative. -/
theorem IpBin_nonneg (p : ℕ) {U a : ℝ} (hU : 0 < U) (ha : 0 ≤ a) {b : Option ℝ}
    (hb : ∀ d ∈ b, a ≤ d) : 0 ≤ IpBin p U a b := by
  cases b with
  | none => rw [IpBin_none]; exact Ip_nonneg_of_nonneg p U ha
  | some d =>
    rw [IpBin_some]
    exact sub_nonneg.mpr (Ip_anti_UR p hU le_rfl ha (hb d rfl))

/-- **Scaling**: `Ip p U R = Ip p 1 (√U R) / (√U)^p` for `U > 0` and `p ≥ 1`, that is
`I_p(U, r) = U^{-p/2} Γ(p/2, U r²)` with `Γ(p/2, X) = Ip p 1 (√X)` (paper:2307). -/
theorem Ip_scale (p : ℕ) (hp : 1 ≤ p) {U : ℝ} (hU : 0 < U) (R : ℝ) :
    Ip p U R = Ip p 1 (Real.sqrt U * R) / Real.sqrt U ^ p := by
  have hs : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hsU : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU.le
  set g : ℝ → ℝ := fun s => (s / Real.sqrt U) ^ (p - 1) * Real.exp (-(s ^ 2 * 1))
  have hg : ∀ t, g (Real.sqrt U * t) = t ^ (p - 1) * Real.exp (-(t ^ 2 * U)) := by
    intro t
    simp only [g]
    congr 1
    · congr 1
      field_simp
    · congr 1
      rw [mul_pow, hsU]
      ring
  have hsub := integral_comp_mul_left_Ioi g R hs
  simp only [hg, smul_eq_mul] at hsub
  have hint : ∫ s in Ioi (Real.sqrt U * R), g s =
      (1 / Real.sqrt U ^ (p - 1)) * ∫ s in Ioi (Real.sqrt U * R), s ^ (p - 1) *
        Real.exp (-(s ^ 2 * 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [g, div_pow]
    ring
  unfold Ip
  rw [hsub, hint]
  have hp' : Real.sqrt U ^ p = Real.sqrt U ^ (p - 1) * Real.sqrt U := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp']
  field_simp

/-- **Tail of the exponential series**: for `x ≥ 0` and `2x ≤ N + 1`,
`e^x ≤ ∑_{m<N} x^m/m! + 2 x^N/N!` (Mathlib's `Complex.exp_bound'`). -/
theorem exp_le_sum_add_two {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 2 * x ≤ N + 1) :
    Real.exp x ≤ ∑ m ∈ Finset.range N, x ^ m / m.factorial + 2 * (x ^ N / N.factorial) := by
  have hc : ‖(x : ℂ)‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have h := Complex.exp_bound' hc
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, ← Complex.ofReal_exp] at h
  have hsum : (∑ m ∈ Finset.range N, (x : ℂ) ^ m / (m.factorial : ℂ)) =
      ((∑ m ∈ Finset.range N, x ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have := (abs_sub_le_iff.mp h).1
  linarith

/-- **Lower tail bound of the Gaussian**: `e^{-y²} (1/(2y) - 1/(4y³)) ≤ ∫_y^∞ e^{-t²} dt` for
`y > 0` (the derivative of `-e^{-t²}(1/(2t) - 1/(4t³))` is `e^{-t²}(1 - 3/(4t⁴)) ≤ e^{-t²}`). -/
theorem le_gaussTail {y : ℝ} (hy : 0 < y) :
    Real.exp (-y ^ 2) * (1 / (2 * y) - 1 / (4 * y ^ 3)) ≤ gaussTail y := by
  set F : ℝ → ℝ := fun t => -(Real.exp (-t ^ 2) * (1 / (2 * t) - 1 / (4 * t ^ 3)))
  set F' : ℝ → ℝ := fun t => Real.exp (-t ^ 2) * (1 - 3 / (4 * t ^ 4))
  have hd : ∀ t ∈ Ici y, HasDerivAt F (F' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hy ht
    have h1 := ((hasDerivAt_pow 2 t).fun_neg).exp
    have h2 : HasDerivAt (fun t : ℝ => 1 / (2 * t) - 1 / (4 * t ^ 3))
        (-(1 / (2 * t ^ 2)) + 3 / (4 * t ^ 4)) t := by
      have ha : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-(1 / (2 * t ^ 2))) t := by
        have := ((hasDerivAt_id' t).const_mul 2).inv (by positivity)
        convert this using 1
        · ext s; simp [one_div]
        · field_simp
      have hb : HasDerivAt (fun t : ℝ => 1 / (4 * t ^ 3)) (-(3 / (4 * t ^ 4))) t := by
        have := ((hasDerivAt_pow 3 t).const_mul 4).inv (by positivity)
        convert this using 1
        · ext s; simp [one_div]
        · field_simp
          ring
      convert ha.sub hb using 1
      ring
    have := (h1.mul h2).neg
    convert this using 1
    simp only [F']
    field_simp
    ring
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi y) :=
    WP_N2a.integrable_exp_neg_sq.integrableOn
  have hint : IntegrableOn F' (Ioi y) := by
    refine Integrable.mono' (hint1.const_mul (1 + 3 / (4 * y ^ 4))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht0 : t ≠ 0 := (lt_trans hy ht).ne'
      apply ContinuousAt.continuousWithinAt
      simp only [F']
      fun_prop (disch := positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hy ht
      have hty : y ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hy.le (le_of_lt ht) 4
      have hq : 3 / (4 * t ^ 4) ≤ 3 / (4 * y ^ 4) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
      have hq0 : 0 ≤ 3 / (4 * t ^ 4) := by positivity
      simp only [F', Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [abs_le]
      constructor <;> linarith
  have hl : Tendsto F atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      simp
    have h1 : Tendsto (fun t : ℝ => 1 / (2 * t)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
      simpa [one_div, Function.comp_def] using this
    have h3 : Tendsto (fun t : ℝ => 1 / (4 * t ^ 3)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ) < 4)))
      simpa [one_div, Function.comp_def] using this
    have := (he.mul (h1.sub h3)).neg
    simpa [F] using this
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hl
  have hle : ∫ t in Ioi y, F' t ≤ ∫ t in Ioi y, Real.exp (-t ^ 2) := by
    apply setIntegral_mono_on hint hint1 measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := lt_trans hy ht
    simp only [F']
    have : 0 ≤ 3 / (4 * t ^ 4) := by positivity
    calc Real.exp (-t ^ 2) * (1 - 3 / (4 * t ^ 4)) ≤ Real.exp (-t ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2) := mul_one _
  rw [hFTC] at hle
  simp only [F, zero_sub, neg_neg] at hle
  exact hle

/-- `Ip 1 U R ≥ e^{-R²U}/(U R) · (1 - 1/(2R²U))` for `U > 0` and `R > 0`. -/
theorem le_Ip_one {U R : ℝ} (hU : 0 < U) (hR : 0 < R) :
    Real.exp (-(R ^ 2 * U)) * (1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U)))) ≤ Ip 1 U R := by
  have hs : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hy : 0 < Real.sqrt U * R := mul_pos hs hR
  rw [Ip_one_eq hU]
  have h := le_gaussTail hy
  have hsq : (Real.sqrt U * R) ^ 2 = R ^ 2 * U := by
    rw [mul_pow, Real.sq_sqrt hU.le]
    ring
  rw [hsq] at h
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt U))
  set s := Real.sqrt U with hs_def
  have hU' : U = s ^ 2 := (Real.sq_sqrt hU.le).symm
  have hs0 : s ≠ 0 := hs.ne'
  have hR0 : R ≠ 0 := hR.ne'
  rw [hU']
  field_simp
  ring

end Gamma

end TSPConstant
