/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

The proof of `expectedTourLength_div_sqrt_le_of_cert_noSpur` and the lemmas `termA_le`,
`termB_le`, `termC_le`, `final_le` are adapted from D. O'Keefe, BHHBounds version 2.0.0
(repository https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d),
file BHHBounds/Upper/PoissonCoupling.lean, Section 4 (`expectedTourLength_div_sqrt_le_of_dp`).
Copyright (c) 2026 Devin O'Keefe. Released under the MIT license; the license text is in the file
LICENSE-OKeefe at the root of this Lean project. Changes: the hypothesis is the certificate (9.1)
of a `SpurProblem` without spurs, and the finite bound is `WP_U4.expectedTourLength_finite_bound`;
the strip height `11/5` is the height `h > 0` of `Q.G`, so the thresholds on `r ≈ n^(1/8)` depend
on `h` (`2h + 1`, `4/h²`, `1/h`) and on `w`, and the error constants of the three terms are
`c_A = |g| (2h + 2/h) + |C|/h`, `c_B = (6/h)(√(4/h² + (1 + 2/h)/h) + (w - 1)/h) + 4` and
`c_C = 2048 · 720 · 32⁶ h⁵` in place of O'Keefe's `3 |uBound| + |C_strip|`, `10` and `10¹⁵`; the
number of gaps of a strip is `K = ⌊μ⌋ + q r + 1` (O'Keefe's `4 + m` with `m = ⌊μ⌋ + q r`); the
three error terms and the last step are separate lemmas over real numbers; O'Keefe's
`pow_div_factorial_le_exp` is Mathlib's `Real.pow_div_factorial_le_exp`; the conclusion is stated
with `Filter.Eventually`; docstrings and line breaks are new.
-/
import TSPConstant.Upper.Coupling.Finite

/-!
# From the strips to `n` points

Frozen statement (BLUEPRINT.md Section 5.7, PU:449-456), owned by WP-U4: Theorem 9.1(a)
(`ub:thm:main`) in O'Keefe's fixed-n form. The proof follows O'Keefe's `PoissonRenewal`,
`PoissonSuperposition` and `PoissonCoupling`, generalised to `SpurProblem` (BLUEPRINT.md
Section 4.3): `Upper/Superposition` (the renewal identity of the strips),
`Upper/Coupling/Serpentine` (the serpentine walk), `Upper/Coupling/Finite` (the bound for fixed
parameters) and this file (the choice of the parameters as functions of `n`).

* `WP_U4.termA_le`, `WP_U4.termB_le`, `WP_U4.termC_le`, `WP_U4.final_le`: the three error terms of
  the finite bound divided by `√n` are at most constants over `r ≈ n^(1/8)`, and the Poisson
  probability of `[n, R]` is removed.
* `expectedTourLength_div_sqrt_le_of_cert_noSpur`: **Theorem 9.1(a)**.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

namespace TSPConstant

namespace WP_U4

/-! ## The error terms -/

/-- The strip paths: `(K g + C)/h/√n ≤ g + c_A/r` (O'Keefe's `htermA`, for any `h`). -/
theorem termA_le {h g C S q r K M : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (hrq : r ≤ q)
    (hrq2 : r ^ 2 ≤ q) (hqS : q ^ 2 ≤ S) (hrS : r ≤ S) (ha1 : S + h * q ≤ M * h)
    (ha2 : M * h ≤ S + h * q + h) (hK1 : M * h ^ 2 + q * r ≤ K)
    (hK2 : K ≤ M * h ^ 2 + q * r + 1) :
    (K * g + C) / h / S ≤ g + (|g| * (2 * h + 2 / h) + |C| / h) / r := by
  have hS : 0 < S := lt_of_lt_of_le (by linarith) hrS
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hMh : (S + h * q) * h ≤ M * h ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right ha1 hh.le]
  have hMh2 : M * h ^ 2 ≤ (S + h * q + h) * h := by
    nlinarith [mul_le_mul_of_nonneg_right ha2 hh.le]
  set t := K / (h * S) - 1 with ht
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_pos hq0 hr0, mul_pos hh hq0]
  have ht1 : t ≤ (2 * h + 2 / h) / r := by
    rw [ht, div_sub_one (by positivity : h * S ≠ 0), div_le_div_iff₀ (by positivity) hr0]
    have h1 : K - h * S ≤ h ^ 2 * q + h ^ 2 + q * r + 1 := by nlinarith
    have e1 : q * r ≤ S := le_trans (mul_le_mul_of_nonneg_left hrq hq0.le) (by nlinarith)
    have e3 : q * r * r ≤ S := by
      have : q * r ^ 2 ≤ q * q := mul_le_mul_of_nonneg_left hrq2 hq0.le
      nlinarith
    have h2 : (h ^ 2 * q + h ^ 2 + q * r + 1) * r ≤ (2 * h ^ 2 + 2) * S := by
      have e4 : h ^ 2 * (q * r) ≤ h ^ 2 * S := mul_le_mul_of_nonneg_left e1 (by positivity)
      have e5 : h ^ 2 * r ≤ h ^ 2 * S := mul_le_mul_of_nonneg_left hrS (by positivity)
      nlinarith
    have h3 : (2 * h + 2 / h) * (h * S) = (2 * h ^ 2 + 2) * S := by
      field_simp
    rw [h3]
    have h4 : (K - h * S) * r ≤ (h ^ 2 * q + h ^ 2 + q * r + 1) * r :=
      mul_le_mul_of_nonneg_right h1 hr0.le
    linarith
  have hsplit : (K * g + C) / h / S = g + t * g + C / (h * S) := by
    rw [ht]
    field_simp
    ring
  rw [hsplit]
  have h1 : t * g ≤ |g| * (2 * h + 2 / h) / r := by
    calc t * g ≤ |t * g| := le_abs_self _
      _ = t * |g| := by rw [abs_mul, abs_of_nonneg ht0]
      _ ≤ (2 * h + 2 / h) / r * |g| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      _ = |g| * (2 * h + 2 / h) / r := by ring
  have h2 : C / (h * S) ≤ |C| / h / r := by
    calc C / (h * S) ≤ |C| / (h * S) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| / (h * r) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hrS hh.le)
      _ = |C| / h / r := by rw [div_div]
  have : (|g| * (2 * h + 2 / h) + |C| / h) / r = |g| * (2 * h + 2 / h) / r + |C| / h / r := by
    ring
  linarith

/-- The connections between the strips: the deviations of the right ends and the constant `4`
divided by `√n` are at most `c_B/r` (O'Keefe's `htermB`, with the window term). -/
theorem termB_le {h S q r K M w : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (hrq : r ≤ q)
    (hrq2 : r ^ 2 ≤ q) (hqS : q ^ 2 ≤ S) (hrS : r ≤ S) (hC1 : h * q + h ≤ S)
    (ha1 : S + h * q ≤ M * h) (ha2 : M * h ≤ S + h * q + h) (hK1 : M * h ^ 2 + q * r ≤ K)
    (hK2 : K ≤ M * h ^ 2 + q * r + 1) (hw : 1 ≤ w) :
    (3 * M * (Real.sqrt ((K / (M * h ^ 2) - 1) ^ 2 + K / (M * h ^ 2) ^ 2) +
        (w - 1) / (M * h ^ 2)) + 4) / S ≤
      ((6 / h) * (Real.sqrt (4 / h ^ 2 + (1 + 2 / h) / h) + (w - 1) / h) + 4) / r := by
  have hS : 0 < S := lt_of_lt_of_le (by linarith) hrS
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := le_trans hr hrq
  have hMh : (S + h * q) * h ≤ M * h ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right ha1 hh.le]
  have hμS : h * S ≤ M * h ^ 2 := by nlinarith [mul_pos hh hq0]
  have hμ : 0 < M * h ^ 2 := lt_of_lt_of_le (by positivity) hμS
  have hM0 : 0 < M := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg h]
  have hM2 : M ≤ 2 * S / h := by
    rw [le_div_iff₀ hh]
    linarith
  have hr2S : r ^ 2 ≤ S := le_trans hrq2 (le_trans (by nlinarith) hqS)
  -- the deviation of the vertex `K`
  set u := K / (M * h ^ 2) - 1 with hu
  have hu0 : 0 ≤ u := by
    rw [hu, sub_nonneg, le_div_iff₀ hμ, one_mul]
    nlinarith [mul_pos hq0 hr0]
  have hu1 : u ≤ 2 / (h * r) := by
    rw [hu, div_sub_one hμ.ne', div_le_div_iff₀ hμ (by positivity)]
    have e1 : K - M * h ^ 2 ≤ q * r + 1 := by linarith
    have e3 : q * r * r ≤ S := by
      have : q * r ^ 2 ≤ q * q := mul_le_mul_of_nonneg_left hrq2 hq0.le
      nlinarith
    have e4 : (q * r + 1) * (h * r) ≤ 2 * (h * S) := by nlinarith
    have e5 : 2 * (h * S) ≤ 2 * (M * h ^ 2) := by linarith
    have e6 : (K - M * h ^ 2) * (h * r) ≤ (q * r + 1) * (h * r) :=
      mul_le_mul_of_nonneg_right e1 (by positivity)
    linarith
  have hKμ : K / (M * h ^ 2) ^ 2 ≤ (1 + 2 / h) / h / r ^ 2 := by
    have e1 : K / (M * h ^ 2) ^ 2 = (1 + u) / (M * h ^ 2) := by
      rw [hu]
      field_simp
      ring
    have e2 : 1 + u ≤ 1 + 2 / h := by
      have : 2 / (h * r) ≤ 2 / h := div_le_div_of_nonneg_left (by norm_num) hh
        (by nlinarith)
      linarith
    have e3 : (1 + u) / (M * h ^ 2) ≤ (1 + 2 / h) / (h * S) := by
      rw [div_le_div_iff₀ hμ (by positivity)]
      have h1 : (1 + u) * (h * S) ≤ (1 + 2 / h) * (h * S) :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
      have h2 : (1 + 2 / h) * (h * S) ≤ (1 + 2 / h) * (M * h ^ 2) :=
        mul_le_mul_of_nonneg_left hμS (by positivity)
      linarith
    have e4 : (1 + 2 / h) / (h * S) ≤ (1 + 2 / h) / h / r ^ 2 := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hr2S hh.le)
    rw [e1]
    linarith
  have hD : Real.sqrt (u ^ 2 + K / (M * h ^ 2) ^ 2) ≤
      Real.sqrt (4 / h ^ 2 + (1 + 2 / h) / h) / r := by
    have e1 : u ^ 2 ≤ 4 / h ^ 2 / r ^ 2 := by
      have := pow_le_pow_left₀ hu0 hu1 2
      calc u ^ 2 ≤ (2 / (h * r)) ^ 2 := this
        _ = 4 / h ^ 2 / r ^ 2 := by field_simp; ring
    have e2 : u ^ 2 + K / (M * h ^ 2) ^ 2 ≤ (4 / h ^ 2 + (1 + 2 / h) / h) / r ^ 2 := by
      have : (4 / h ^ 2 + (1 + 2 / h) / h) / r ^ 2 = 4 / h ^ 2 / r ^ 2 + (1 + 2 / h) / h / r ^ 2 :=
          by
        ring
      linarith
    calc Real.sqrt (u ^ 2 + K / (M * h ^ 2) ^ 2)
        ≤ Real.sqrt ((4 / h ^ 2 + (1 + 2 / h) / h) / r ^ 2) := Real.sqrt_le_sqrt e2
      _ = Real.sqrt (4 / h ^ 2 + (1 + 2 / h) / h) / r := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hr0.le]
  have hW : (w - 1) / (M * h ^ 2) ≤ (w - 1) / h / r := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (le_trans (mul_le_mul_of_nonneg_left hrS hh.le) hμS)
  -- assemble
  set cD := Real.sqrt (4 / h ^ 2 + (1 + 2 / h) / h) with hcD
  have hsum : Real.sqrt (u ^ 2 + K / (M * h ^ 2) ^ 2) + (w - 1) / (M * h ^ 2) ≤
      (cD + (w - 1) / h) / r := by
    have : (cD + (w - 1) / h) / r = cD / r + (w - 1) / h / r := by ring
    linarith
  have hsum0 : 0 ≤ Real.sqrt (u ^ 2 + K / (M * h ^ 2) ^ 2) + (w - 1) / (M * h ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith) hμ.le)
  have h3M : 3 * M * (Real.sqrt (u ^ 2 + K / (M * h ^ 2) ^ 2) + (w - 1) / (M * h ^ 2)) ≤
      3 * (2 * S / h) * ((cD + (w - 1) / h) / r) := by
    have := mul_le_mul hM2 hsum hsum0 (by positivity)
    nlinarith
  have h4 : 4 / S ≤ 4 / r := div_le_div_of_nonneg_left (by norm_num) hr0 hrS
  rw [add_div]
  have e : 3 * (2 * S / h) * ((cD + (w - 1) / h) / r) / S = (6 / h) * (cD + (w - 1) / h) / r := by
    field_simp
    ring
  have h5 : 3 * M * (Real.sqrt (u ^ 2 + K / (M * h ^ 2) ^ 2) + (w - 1) / (M * h ^ 2)) / S ≤
      (6 / h) * (cD + (w - 1) / h) / r := by
    rw [← e]
    exact div_le_div_of_nonneg_right h3M hS.le
  have : ((6 / h) * (cD + (w - 1) / h) + 4) / r = (6 / h) * (cD + (w - 1) / h) / r + 4 / r := by
    ring
  linarith

/-- The strips with at least `K` points: the tour bound times the Chernoff bound is at most
`c_C/r` (O'Keefe's `htermC`, for any `h`). -/
theorem termC_le {h S q r M R μ T : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (hq : 2 ≤ q)
    (hqr : q ≤ (r + 1) ^ 2) (hS1 : 1 ≤ S) (hSq : S ≤ 4 * q ^ 2) (hμ0 : 0 < μ)
    (hμ : μ ≤ 8 * h * q ^ 2) (hR : R ≤ 9 * S ^ 2) (hM0 : 0 ≤ M)
    (hM : M ≤ 2 * S / h) (hT0 : 0 ≤ T) (hT : T ≤ Real.exp (-((q * r) ^ 2 / (4 * μ)))) :
    (4 * Real.sqrt R + 4) * M * T / S ≤ 2048 * 720 * 32 ^ 6 * h ^ 5 / r := by
  have hr0 : 0 < r := by linarith
  have hS0 : 0 < S := by linarith
  have hq0 : 0 < q := by linarith
  -- the prefactor
  have hsR : Real.sqrt R ≤ 3 * S := by
    rw [show (3 : ℝ) * S = Real.sqrt ((3 * S) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpre : (4 * Real.sqrt R + 4) * M / S ≤ 2048 * r ^ 4 / h := by
    have h1 : 4 * Real.sqrt R + 4 ≤ 16 * S := by linarith
    have h2 : (4 * Real.sqrt R + 4) * M ≤ 16 * S * (2 * S / h) :=
      mul_le_mul h1 hM hM0 (by positivity)
    have h3 : 16 * S * (2 * S / h) / S = 32 * S / h := by
      field_simp
      ring
    have h4 : 32 * S / h ≤ 2048 * r ^ 4 / h := by
      apply div_le_div_of_nonneg_right _ hh.le
      have hq2 : q ^ 2 ≤ ((r + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hq0.le hqr 2
      have hr4 : ((r + 1) ^ 2) ^ 2 ≤ 16 * r ^ 4 := by
        have e1 : (r + 1) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have e2 : ((r + 1) ^ 2) ^ 2 ≤ ((2 * r) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
        nlinarith
      nlinarith
    calc (4 * Real.sqrt R + 4) * M / S ≤ 16 * S * (2 * S / h) / S :=
          div_le_div_of_nonneg_right h2 hS0.le
      _ = 32 * S / h := h3
      _ ≤ 2048 * r ^ 4 / h := h4
  -- the Chernoff bound
  set x := (q * r) ^ 2 / (4 * μ) with hx
  have hx_lo : r ^ 2 / (32 * h) ≤ x := by
    rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (q * r) ^ 2 * (32 * h) = r ^ 2 * (4 * (8 * h * q ^ 2)) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hμ (by positivity : (0 : ℝ) ≤ 4 * r ^ 2)]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hexp : Real.exp (-x) ≤ 720 / x ^ 6 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx0 6)]
    have h6 := Real.pow_div_factorial_le_exp x hx0.le 6
    have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hf, div_le_iff₀ (by norm_num)] at h6
    linarith
  have hexp_r : Real.exp (-x) ≤ 720 * 32 ^ 6 * h ^ 6 / r ^ 12 := by
    refine hexp.trans ?_
    have hx6 : (r ^ 2 / (32 * h)) ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by positivity) hx_lo 6
    have heq6 : (r ^ 2 / (32 * h)) ^ 6 = r ^ 12 / (32 ^ 6 * h ^ 6) := by
      field_simp
    rw [heq6] at hx6
    rw [div_le_div_iff₀ (pow_pos hx0 6) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hx6
    nlinarith
  have hT' : T ≤ 720 * 32 ^ 6 * h ^ 6 / r ^ 12 := hT.trans hexp_r
  have hr12 : r ^ 4 / r ^ 12 ≤ 1 / r := by
    rw [div_le_div_iff₀ (by positivity) hr0, one_mul]
    have : r ^ 4 * r ≤ r ^ 12 := by
      have h1 : r ^ 5 ≤ r ^ 12 := pow_le_pow_right₀ hr (by norm_num)
      calc r ^ 4 * r = r ^ 5 := by ring
        _ ≤ r ^ 12 := h1
    linarith
  calc (4 * Real.sqrt R + 4) * M * T / S = (4 * Real.sqrt R + 4) * M / S * T := by ring
    _ ≤ 2048 * r ^ 4 / h * (720 * 32 ^ 6 * h ^ 6 / r ^ 12) :=
        mul_le_mul hpre hT' hT0 (by positivity)
    _ = 2048 * 720 * 32 ^ 6 * h ^ 5 * (r ^ 4 / r ^ 12) := by
        field_simp
    _ ≤ 2048 * 720 * 32 ^ 6 * h ^ 5 * (1 / r) :=
        mul_le_mul_of_nonneg_left hr12 (by positivity)
    _ = 2048 * 720 * 32 ^ 6 * h ^ 5 / r := by ring

/-- From `P L ≤ g + Γ/r` with `P ≥ 1 - 1/r` and `L ≥ 0` (O'Keefe's last step). -/
theorem final_le {P L g Γ r : ℝ} (hr : 2 ≤ r) (hΓ : 0 ≤ Γ) (hL : 0 ≤ L) (hP : 1 - 1 / r ≤ P)
    (hPL : P * L ≤ g + Γ / r) : L ≤ g + (3 * Γ + 2 * |g|) / r := by
  have hr0 : 0 < r := by linarith
  have hP0 : 1 / 2 ≤ P := by
    have : 1 / r ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
    linarith
  set U := g + Γ / r with hU
  have hU0 : 0 ≤ U := le_trans (mul_nonneg (by linarith) hL) hPL
  have h1 : L ≤ U / P := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h2 : U / P ≤ U + 2 * U / r := by
    rw [div_le_iff₀ (by linarith)]
    have hr2 : 2 / r ≤ 1 := by rw [div_le_one hr0]; linarith
    have hmul := mul_le_mul_of_nonneg_left hP (show 0 ≤ U + 2 * U / r by positivity)
    have : (U + 2 * U / r) * (1 - 1 / r) - U = U / r * (1 - 2 / r) := by
      field_simp
      ring
    nlinarith [div_nonneg hU0 hr0.le]
  have h3 : 2 * U / r ≤ (2 * Γ + 2 * |g|) / r := by
    apply div_le_div_of_nonneg_right _ hr0.le
    have : Γ / r ≤ Γ := div_le_self hΓ (by linarith)
    have := le_abs_self g
    rw [hU]
    linarith
  have : g + (3 * Γ + 2 * |g|) / r = g + Γ / r + (2 * Γ + 2 * |g|) / r := by ring
  linarith

end WP_U4

set_option maxHeartbeats 400000 in
-- the proof is long: many inequalities between the parameters as functions of `n`
/-- Theorem 9.1(a): without spurs (`k_e = 0`) `certOp` is the left side of (9.1) minimised
over the choices, and a table that satisfies it bounds `E L_n / √n` asymptotically by `g`. -/
theorem expectedTourLength_div_sqrt_le_of_cert_noSpur (Q : SpurProblem) (hke : Q.P.ke = 0)
    (hcost : IsEdgeBound Q.G Q.cost) (V : Q.State → ℝ) (g : ℝ)
    (hcert : ∀ s, ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny,
      Q.G.pGap a * Q.G.pHeight b * Q.bestValue V s.1 s.2 a b ≤ V s + g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ g + ε := by
  -- the spur parameters do not enter: a rule without spurs never uses them
  have _hke : Q.P.ke = 0 := hke
  obtain ⟨C, hfin⟩ := WP_U4.expectedTourLength_finite_bound Q hcost V g hcert
  intro ε hε
  have hh : 0 < Q.G.h := Q.G.h_pos
  have hw1 : (1 : ℝ) ≤ Q.w := by exact_mod_cast Q.w_pos
  -- the constants of the three error terms
  set cA : ℝ := |g| * (2 * Q.G.h + 2 / Q.G.h) + |C| / Q.G.h with hcA
  set cB : ℝ := (6 / Q.G.h) * (Real.sqrt (4 / Q.G.h ^ 2 + (1 + 2 / Q.G.h) / Q.G.h) +
    ((Q.w : ℝ) - 1) / Q.G.h) + 4 with hcB
  set cC : ℝ := 2048 * 720 * 32 ^ 6 * Q.G.h ^ 5 with hcC
  set Γ : ℝ := cA + cB + cC with hΓdef
  have hcA0 : 0 ≤ cA := by positivity
  have hcB0 : 0 ≤ cB := by
    have : 0 ≤ ((Q.w : ℝ) - 1) / Q.G.h := div_nonneg (by linarith) hh.le
    positivity
  have hΓ : 0 ≤ Γ := by positivity
  set r₀ : ℕ := max 100 (Nat.ceil (max (2 * Q.G.h + 1) (max (4 / Q.G.h ^ 2)
    (max (1 / Q.G.h) (max (Q.w : ℝ) ((3 * Γ + 2 * |g|) / ε)))))) with hr₀
  rw [Filter.eventually_atTop]
  refine ⟨r₀ ^ 8, fun n hn => ?_⟩
  have hr₀_ge : 100 ≤ r₀ := le_max_left _ _
  have hr₀_c : max (2 * Q.G.h + 1) (max (4 / Q.G.h ^ 2) (max (1 / Q.G.h)
      (max (Q.w : ℝ) ((3 * Γ + 2 * |g|) / ε)))) ≤ (r₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  -- the scales `s ≈ n^(1/2)`, `q ≈ n^(1/4)`, `r ≈ n^(1/8)` (O'Keefe's)
  set s : ℕ := Nat.sqrt n with hs
  set q : ℕ := Nat.sqrt s with hq
  set r : ℕ := Nat.sqrt q with hr
  have hs_ge : r₀ ^ 4 ≤ s := by
    rw [hs, Nat.le_sqrt]
    calc r₀ ^ 4 * r₀ ^ 4 = r₀ ^ 8 := by ring
      _ ≤ n := hn
  have hq_ge : r₀ ^ 2 ≤ q := by
    rw [hq, Nat.le_sqrt]
    calc r₀ ^ 2 * r₀ ^ 2 = r₀ ^ 4 := by ring
      _ ≤ s := hs_ge
  have hr_ge : r₀ ≤ r := by
    rw [hr, Nat.le_sqrt]
    calc r₀ * r₀ = r₀ ^ 2 := by ring
      _ ≤ q := hq_ge
  have hrR : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
  have hr_100 : (100 : ℝ) ≤ (r : ℝ) := le_trans (by exact_mod_cast hr₀_ge) hrR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_c : max (2 * Q.G.h + 1) (max (4 / Q.G.h ^ 2) (max (1 / Q.G.h)
      (max (Q.w : ℝ) ((3 * Γ + 2 * |g|) / ε)))) ≤ (r : ℝ) := le_trans hr₀_c hrR
  have hr_h1 : 2 * Q.G.h + 1 ≤ (r : ℝ) := le_trans (le_max_left _ _) hr_c
  have hr_h2 : 4 / Q.G.h ^ 2 ≤ (r : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr_c
  have hr_h3 : 1 / Q.G.h ≤ (r : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hr_c
  have hr_w : (Q.w : ℝ) ≤ (r : ℝ) :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hr_c
  have hr_eps : (3 * Γ + 2 * |g|) / ε ≤ (r : ℝ) :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hr_c
  have hq_lo : (r : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast Nat.sqrt_le' q
  have hq_hi : (q : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have hlt : q < (r + 1) * (r + 1) := Nat.lt_succ_sqrt q
    exact_mod_cast (by nlinarith only [hlt] : q ≤ (r + 1) ^ 2)
  have hs_lo : (q : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast Nat.sqrt_le' s
  have hs_hi : (s : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by
    have hlt : s < (q + 1) * (q + 1) := Nat.lt_succ_sqrt s
    exact_mod_cast (by nlinarith only [hlt] : s ≤ (q + 1) ^ 2)
  have hn_lo : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hn_hi : (n : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
    have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    exact_mod_cast (by nlinarith only [hlt] : n ≤ (s + 1) ^ 2)
  set S : ℝ := Real.sqrt (n : ℝ) with hS
  have hSn : S ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsS : (s : ℝ) ≤ S := by
    rw [hS, Real.le_sqrt (by positivity) (by positivity)]
    exact hn_lo
  have hSs : S ≤ (s : ℝ) + 1 := by
    rw [hS, Real.sqrt_le_left (by positivity)]
    exact hn_hi
  have hrq : (r : ℝ) ≤ (q : ℝ) := by nlinarith only [hq_lo, hr_100]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by linarith
  have hqS : (q : ℝ) ^ 2 ≤ S := le_trans hs_lo hsS
  have hrS : (r : ℝ) ≤ S := le_trans hrq (le_trans (by nlinarith only [hq1]) hqS)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hSq : S ≤ 4 * (q : ℝ) ^ 2 := by nlinarith only [hSs, hs_hi, hq2]
  have hC1 : Q.G.h * q + Q.G.h ≤ S := by
    have hq_h : 2 * Q.G.h + 1 ≤ (q : ℝ) := le_trans hr_h1 hrq
    have e1 := mul_le_mul_of_nonneg_right hq_h (show (0 : ℝ) ≤ q by linarith)
    have e2 := mul_nonneg hh.le (sub_nonneg.mpr hq1)
    nlinarith only [e1, e2, hqS]
  -- the number of strips `M`, the number of gaps `K` and the cap `R`
  set M : ℕ := Nat.ceil (S / Q.G.h) + q with hM
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  have hM_pos : 0 < M := by omega
  have hMcast : (M : ℝ) = (Nat.ceil (S / Q.G.h) : ℝ) + (q : ℝ) := by
    rw [hM]
    push_cast
    rfl
  have ha1 : S + Q.G.h * q ≤ (M : ℝ) * Q.G.h := by
    have h1 : S / Q.G.h ≤ (Nat.ceil (S / Q.G.h) : ℝ) := Nat.le_ceil _
    rw [hMcast, add_mul]
    have : S / Q.G.h * Q.G.h = S := by field_simp
    have e1 := mul_le_mul_of_nonneg_right h1 hh.le
    linarith
  have ha2 : (M : ℝ) * Q.G.h ≤ S + Q.G.h * q + Q.G.h := by
    have h1 : (Nat.ceil (S / Q.G.h) : ℝ) < S / Q.G.h + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hMcast, add_mul]
    have : S / Q.G.h * Q.G.h = S := by field_simp
    have e1 := mul_lt_mul_of_pos_right h1 hh
    linarith
  set μ : ℝ := (M : ℝ) * Q.G.h ^ 2 with hμ
  have hμS : Q.G.h * S ≤ μ := by
    have e1 := mul_le_mul_of_nonneg_right ha1 hh.le
    have e2 : 0 ≤ Q.G.h * (q : ℝ) * Q.G.h := by positivity
    rw [hμ]
    nlinarith only [e1, e2]
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμS
  have hμ_hi : μ ≤ 8 * Q.G.h * (q : ℝ) ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right ha2 hh.le
    have e2 : (S + Q.G.h * q + Q.G.h) * Q.G.h ≤ (2 * S) * Q.G.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh.le
    have e3 : (2 * S) * Q.G.h ≤ (2 * (4 * (q : ℝ) ^ 2)) * Q.G.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh.le
    rw [hμ]
    nlinarith only [e1, e2, e3]
  set K : ℕ := Nat.floor μ + q * r + 1 with hK
  have hKcast : (K : ℝ) = (Nat.floor μ : ℝ) + (q : ℝ) * (r : ℝ) + 1 := by
    rw [hK]
    push_cast
    ring
  have hK1 : (M : ℝ) * Q.G.h ^ 2 + q * r ≤ K := by
    have := Nat.sub_one_lt_floor μ
    rw [hKcast]
    linarith
  have hK2 : (K : ℝ) ≤ (M : ℝ) * Q.G.h ^ 2 + q * r + 1 := by
    have := Nat.floor_le hμ_pos.le
    rw [hKcast]
    linarith
  have hKw : Q.w - 1 ≤ K := by
    have h1 : (Q.w : ℝ) ≤ (K : ℝ) := by
      have e1 : (r : ℝ) ≤ (q : ℝ) * r := by nlinarith only [hq1, hr_pos]
      have e2 : 0 ≤ (M : ℝ) * Q.G.h ^ 2 := by positivity
      linarith
    have h2 : Q.w ≤ K := by exact_mod_cast h1
    omega
  set lam : ℝ := (M : ℝ) * μ with hlam
  have hlam_eq : lam = ((M : ℝ) * Q.G.h) ^ 2 := by
    rw [hlam, hμ]
    ring
  set R : ℕ := Nat.ceil (2 * lam) with hR
  have hlam_lo : (n : ℝ) + 2 * (Q.G.h * S * q) ≤ lam := by
    rw [hlam_eq, ← hSn]
    have e1 := pow_le_pow_left₀ (by positivity) ha1 2
    have e2 : 0 ≤ (Q.G.h * (q : ℝ)) ^ 2 := sq_nonneg _
    nlinarith only [e1, e2]
  have hlam_hi : lam ≤ 4 * S ^ 2 := by
    rw [hlam_eq]
    have e1 : (M : ℝ) * Q.G.h ≤ 2 * S := by linarith
    have e2 := pow_le_pow_left₀ (by positivity) e1 2
    nlinarith only [e2]
  have hR_lo : 2 * lam ≤ (R : ℝ) := Nat.le_ceil _
  have hR_hi : (R : ℝ) ≤ 9 * S ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * lam by positivity)
    have e1 : (1 : ℝ) ≤ S ^ 2 := by nlinarith only [hS1]
    linarith
  have hnR : n ≤ R := by
    have : (n : ℝ) ≤ (R : ℝ) := by
      have e1 : 0 < Q.G.h * S * q := mul_pos (mul_pos hh hS0) (show (0 : ℝ) < q by linarith)
      linarith
    exact_mod_cast this
  have hmain := hfin M K n R hM_pos hKw hnR
  -- Chebyshev: the Poisson number of points lies in `[n, R]` with probability at least `1 - 1/r`
  set P : ℝ := ∑ k ∈ Finset.Icc n R, BHHBounds.Upper.poissonProb ((M : ℝ) * μ) k with hP
  have hd_pos : 0 < Q.G.h * S * q := by positivity
  have hcheb : 1 - P ≤ lam / (Q.G.h * S * q) ^ 2 :=
    BHHBounds.Upper.poisson_chebyshev (by positivity) hd_pos (by linarith)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hcheb_r : 1 - P ≤ 1 / (r : ℝ) := by
    refine hcheb.trans ?_
    rw [div_le_div_iff₀ (by positivity) hr_pos, one_mul]
    have h1 : lam * (r : ℝ) ≤ 4 * S ^ 2 * (r : ℝ) := mul_le_mul_of_nonneg_right hlam_hi hr_pos.le
    have h2 : 4 * (r : ℝ) ≤ Q.G.h ^ 2 * (q : ℝ) ^ 2 := by
      have e1 : Q.G.h ^ 2 * (4 / Q.G.h ^ 2) = 4 := by field_simp
      have e2 : 4 ≤ Q.G.h ^ 2 * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hr_h2 (sq_nonneg Q.G.h)
        linarith
      have e5 : 4 * (r : ℝ) ≤ Q.G.h ^ 2 * (r : ℝ) * r := by
        nlinarith only [mul_le_mul_of_nonneg_right e2 hr_pos.le]
      have e6 : (r : ℝ) * r ≤ (q : ℝ) ^ 2 := by nlinarith only [hq_lo, hq1]
      have e7 := mul_le_mul_of_nonneg_left e6 (sq_nonneg Q.G.h)
      nlinarith only [e5, e7]
    have h3 : (Q.G.h * S * q) ^ 2 = Q.G.h ^ 2 * q ^ 2 * S ^ 2 := by ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg S)
    nlinarith only [h1, h4]
  -- the three error terms
  have hA := WP_U4.termA_le (g := g) (C := C) hh (by linarith) hrq hq_lo hqS hrS ha1 ha2 hK1 hK2
  have hB := WP_U4.termB_le hh (by linarith) hrq hq_lo hqS hrS hC1 ha1 ha2 hK1 hK2 hw1
  have hδ_le : (q : ℝ) * r ≤ μ := by
    have e1 : (r : ℝ) ≤ Q.G.h * (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hr_h3 hh.le
      have e : Q.G.h * (1 / Q.G.h) = 1 := by field_simp
      have h2 := mul_le_mul_of_nonneg_left hq_lo hh.le
      have h3 : (r : ℝ) ≤ Q.G.h * r * r := by nlinarith only [h1, e, hr_pos]
      nlinarith only [h2, h3]
    have e2 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ q by linarith)
    have e3 := mul_le_mul_of_nonneg_left hqS hh.le
    nlinarith only [e2, e3, hμS]
  have hch := BHHBounds.Upper.poisson_chernoff_upper hμ_pos
    (show 0 < (q : ℝ) * r / μ by positivity) ((div_le_one hμ_pos).mpr hδ_le) (R := R)
    (show (1 + (q : ℝ) * r / μ) * μ ≤ (K : ℝ) by
      have : (1 + (q : ℝ) * r / μ) * μ = μ + q * r := by field_simp
      rw [this]
      linarith)
  have hexp_eq : -μ * ((q : ℝ) * r / μ) ^ 2 / 4 = -(((q : ℝ) * r) ^ 2 / (4 * μ)) := by
    field_simp
  rw [hexp_eq] at hch
  have hT0 : 0 ≤ ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb μ j :=
    Finset.sum_nonneg fun j _ => BHHBounds.Upper.poissonProb_nonneg hμ_pos.le j
  have hM2 : (M : ℝ) ≤ 2 * S / Q.G.h := by
    rw [le_div_iff₀ hh]
    linarith
  have hCt := WP_U4.termC_le hh (by linarith) hq2 hq_hi hS1 hSq hμ_pos hμ_hi hR_hi (Nat.cast_nonneg
      M)
    hM2 hT0 hch
  -- combine
  have hL0 : 0 ≤ BHHBounds.expectedTourLength n / S :=
    div_nonneg (integral_nonneg fun x => BHHBounds.tourLength_nonneg x) hS0.le
  have hPL : P * (BHHBounds.expectedTourLength n / S) ≤ g + Γ / (r : ℝ) := by
    have h1 : P * BHHBounds.expectedTourLength n / S ≤
        (((K : ℝ) * g + C) / Q.G.h + 3 * (M : ℝ) * (Real.sqrt (((K : ℝ) / (M * Q.G.h ^ 2) - 1) ^ 2 +
          (K : ℝ) / (M * Q.G.h ^ 2) ^ 2) + ((Q.w : ℝ) - 1) / (M * Q.G.h ^ 2)) + 4 +
        (4 * Real.sqrt (R : ℝ) + 4) * (M : ℝ) *
          ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb ((M : ℝ) * Q.G.h ^ 2) j) / S :=
      div_le_div_of_nonneg_right hmain hS0.le
    have h2 : P * (BHHBounds.expectedTourLength n / S) = P * BHHBounds.expectedTourLength n / S :=
        by
      ring
    rw [h2]
    refine h1.trans ?_
    have h3 : (((K : ℝ) * g + C) / Q.G.h + 3 * (M : ℝ) * (Real.sqrt (((K : ℝ) / (M * Q.G.h ^ 2) - 1)
        ^ 2 +
          (K : ℝ) / (M * Q.G.h ^ 2) ^ 2) + ((Q.w : ℝ) - 1) / (M * Q.G.h ^ 2)) + 4 +
        (4 * Real.sqrt (R : ℝ) + 4) * (M : ℝ) *
          ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb ((M : ℝ) * Q.G.h ^ 2) j) / S =
        ((K : ℝ) * g + C) / Q.G.h / S + (3 * (M : ℝ) * (Real.sqrt (((K : ℝ) / (M * Q.G.h ^ 2) - 1) ^
            2 +
          (K : ℝ) / (M * Q.G.h ^ 2) ^ 2) + ((Q.w : ℝ) - 1) / (M * Q.G.h ^ 2)) + 4) / S +
        (4 * Real.sqrt (R : ℝ) + 4) * (M : ℝ) *
          (∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb ((M : ℝ) * Q.G.h ^ 2) j) / S := by
      ring
    rw [h3]
    have : g + Γ / (r : ℝ) = g + cA / r + cB / r + cC / r := by
      rw [hΓdef]
      ring
    rw [this]
    have hA' : ((K : ℝ) * g + C) / Q.G.h / S ≤ g + cA / (r : ℝ) := by
      rw [hcA]
      exact hA
    have hB' : (3 * (M : ℝ) * (Real.sqrt (((K : ℝ) / (M * Q.G.h ^ 2) - 1) ^ 2 +
        (K : ℝ) / (M * Q.G.h ^ 2) ^ 2) + ((Q.w : ℝ) - 1) / (M * Q.G.h ^ 2)) + 4) / S ≤
        cB / (r : ℝ) := by
      rw [hcB]
      exact hB
    have hC' : (4 * Real.sqrt (R : ℝ) + 4) * (M : ℝ) *
        (∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb ((M : ℝ) * Q.G.h ^ 2) j) / S ≤
        cC / (r : ℝ) := by
      rw [hcC]
      exact hCt
    linarith
  have hfinal := WP_U4.final_le (by linarith) hΓ hL0 (by linarith) hPL
  have heps : (3 * Γ + 2 * |g|) / (r : ℝ) ≤ ε := by
    rw [div_le_iff₀ hr_pos]
    have := (div_le_iff₀ hε).mp hr_eps
    linarith
  linarith

end TSPConstant
