/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.CouplingSpur.Finite
import TSPConstant.Upper.Spur.Rule

/-!
# Theorem 9.11 from Proposition 9.16 with spurs

Owned by WP-U6d (items 4 and 5 of WP-U6a's remaining work; `lean_work/wp/WP-U6s.md`,
Section 5, items 4 to 7). The finite bound of `CouplingSpur/Finite.lean`, with the expected cost
of an interior strip from Step 6 of the proof of Proposition 9.16 (`lintegral_sum_len_le`, horizon
`M' = ⌈(1 + ε') h T⌉`) and the expected distance from the right end of the window from Step 5
(`lintegral_back_le`, vertex `m = ⌊(1 - ε') h T⌋`), gives
`P(Poisson(T²) ≥ n) E L_n ≤ a T + b √T + c` with `a = (1 + ε') g + (w + 2) ε' / h`; with
`M = ⌈√n / h⌉ + ⌈n^(1/4)⌉` strips (`T = M h`) and Chebyshev's inequality for the Poisson weight,
`E L_n / √n ≤ g + ε` for large `n`, where `ε'` is chosen with `a ≤ g + ε / 4`.

* `tail_le`, `sqrt_dev_le`: real-number bounds of the two error terms.
* `sb_div_le`, `dbd_le`, `rhs_eq`: the expected costs of Steps 6 and 5 and the right side of
  `finite_bound` as functions of `T = M h`.
* `step_bound`: `P(Poisson(T²) ∈ [n, R]) E L_n ≤ a T + b √T + c₀` for `M ≥ 2` strips.
* `exists_eps`, `eventually_le_sqrt`, `exists_strips`, `weight_ge`, `final_le`: the choice of
  `ε'`, of `n` and of `M`, Chebyshev's inequality for the Poisson weight and the comparison with
  `(g + ε) √n`.
* `expectedTourLength_div_sqrt_le_of_cert'`: **Theorem 9.11** (`ub:thm:spur`) in O'Keefe's
  fixed-n form, the statement of the frozen `expectedTourLength_div_sqrt_le_of_cert`
  (`Upper/Spur/Forest.lean`).

All declarations are in the namespace `TSPConstant.WP_U6d`.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

namespace TSPConstant.WP_U6d

noncomputable section

open BHHBounds.Upper (poissonProb poissonProb_nonneg)
open WP_U6a (iStrip iPoint)
open WP_U6s (StripSpurBound triStrip)

/-- The tail term of Step 6 with `d = ε μ`: at most `8 / (ε⁴ μ)`. -/
theorem tail_le {ε μ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : 1 ≤ μ) :
    (3 * μ ^ 2 + μ) * (μ / (ε * μ) ^ 4 + 1 / (ε * μ) ^ 3) ≤ 8 / (ε ^ 4 * μ) := by
  have hμ0 : 0 < μ := by linarith
  have h1 := hμ0.ne'
  have h2 := hε.ne'
  have e : (3 * μ ^ 2 + μ) * (μ / (ε * μ) ^ 4 + 1 / (ε * μ) ^ 3) =
      (3 + 1 / μ) * (1 + ε) / (ε ^ 4 * μ) := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : 1 / μ ≤ 1 := by
    rw [div_le_one hμ0]
    exact hμ
  have h4 : 3 + 1 / μ ≤ 4 := by linarith
  have h5 : 1 + ε ≤ 2 := by linarith
  calc (3 + 1 / μ) * (1 + ε) ≤ 4 * 2 := mul_le_mul h4 h5 (by linarith) (by norm_num)
    _ = 8 := by norm_num

/-- The deviation term of Step 5 for `m` between `(1 - ε) μ - 1` and `(1 - ε) μ`. -/
theorem sqrt_dev_le {ε μ m : ℝ} (hε : 0 ≤ ε) (hμ : 1 ≤ μ) (hm1 : (1 - ε) * μ - 1 ≤ m)
    (hm2 : m ≤ (1 - ε) * μ) :
    Real.sqrt ((m / μ - 1) ^ 2 + m / μ ^ 2) ≤ ε + 1 / μ + 1 / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have hsq : (1 / Real.sqrt μ) ^ 2 = 1 / μ := by
    rw [div_pow, one_pow, Real.sq_sqrt hμ0.le]
  have hmμ : m ≤ μ := by nlinarith
  rw [Real.sqrt_le_left (by positivity)]
  have ha : 0 ≤ 1 - m / μ := by
    rw [sub_nonneg, div_le_one hμ0]
    exact hmμ
  have hb : 1 - m / μ ≤ ε + 1 / μ := by
    have e1 : 1 - m / μ = (μ - m) / μ := by field_simp
    have e2 : (ε + 1 / μ) * μ = ε * μ + 1 := by field_simp
    rw [e1, div_le_iff₀ hμ0, e2]
    linarith
  have h1 : (m / μ - 1) ^ 2 ≤ (ε + 1 / μ) ^ 2 := by
    rw [show (m / μ - 1) ^ 2 = (1 - m / μ) ^ 2 by ring]
    exact pow_le_pow_left₀ ha hb 2
  have h2 : m / μ ^ 2 ≤ 1 / μ := by
    rw [div_le_div_iff₀ (by positivity) hμ0]
    nlinarith
  have h3 : 0 ≤ (ε + 1 / μ) * (1 / Real.sqrt μ) := by positivity
  have e3 : (ε + 1 / μ + 1 / Real.sqrt μ) ^ 2 =
      (ε + 1 / μ) ^ 2 + 2 * ((ε + 1 / μ) * (1 / Real.sqrt μ)) + (1 / Real.sqrt μ) ^ 2 := by
    ring
  rw [e3, hsq]
  linarith

/-- The expected cost of an interior strip (Step 6 of the proof of Proposition 9.16) divided by
`h`, for `M' < (1 + ε') h T + 1` and the tail term at most `8 / (ε'⁴ h T)`. -/
theorem sb_div_le {g h ε' T C L tl Sb : ℝ} {M' : ℕ} (hh : 0 < h) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (hε' : 0 < ε') (hTh : h ≤ T) (hM' : (M' : ℝ) < (1 + ε') * (h * T) + 1)
    (htl : tl ≤ 8 / (ε' ^ 4 * (h * T))) (hSb : Sb = M' * g + C + L * (T + h) * tl) :
    Sb / h ≤ (1 + ε') * g * T + g / h + C / h + 16 * L / (ε' ^ 4 * h ^ 2) := by
  have hT : 0 < T := lt_of_lt_of_le hh hTh
  have hne := hh.ne'
  have hεne := hε'.ne'
  have e1 : (M' : ℝ) * g ≤ ((1 + ε') * (h * T) + 1) * g := mul_le_mul_of_nonneg_right hM'.le hg
  have e2 : L * (T + h) * tl ≤ L * (T + h) * (8 / (ε' ^ 4 * (h * T))) :=
    mul_le_mul_of_nonneg_left htl (by positivity)
  have e3 : L * (T + h) * (8 / (ε' ^ 4 * (h * T))) = 8 * L / (ε' ^ 4 * h) * ((T + h) / T) := by
    ring
  have e4 : (T + h) / T ≤ 2 := by
    rw [div_le_iff₀ hT]
    linarith
  have e5 : 8 * L / (ε' ^ 4 * h) * ((T + h) / T) ≤ 8 * L / (ε' ^ 4 * h) * 2 :=
    mul_le_mul_of_nonneg_left e4 (by positivity)
  have e6 : Sb ≤ ((1 + ε') * (h * T) + 1) * g + C + 8 * L / (ε' ^ 4 * h) * 2 := by
    rw [hSb]
    linarith
  have e7 := div_le_div_of_nonneg_right e6 hh.le
  have e8 : (((1 + ε') * (h * T) + 1) * g + C + 8 * L / (ε' ^ 4 * h) * 2) / h =
      (1 + ε') * g * T + g / h + C / h + 16 * L / (ε' ^ 4 * h ^ 2) := by
    field_simp
    ring
  linarith

/-- The expected distance from the right end of the window (Step 5 of the proof of
Proposition 9.16, `lintegral_back_le` with `d = ε' h T / 2`) for `m` between `(1 - ε') h T - 1`
and `(1 - ε') h T`: at most `ε' T + √T / √h + (1 + 4 / ε'²) / h`. -/
theorem dbd_le {h ε' m T : ℝ} (hh : 0 < h) (hε' : 0 < ε') (hμ1 : 1 ≤ h * T)
    (hm1 : (1 - ε') * (h * T) - 1 ≤ m) (hm2 : m ≤ (1 - ε') * (h * T)) :
    T * (Real.sqrt ((m / (h * T) - 1) ^ 2 + m / (h * T) ^ 2) + h * T / (ε' * (h * T) / 2) ^ 2) ≤
      ε' * T + Real.sqrt T / Real.sqrt h + (1 + 4 / ε' ^ 2) / h := by
  have hT0 : 0 < T := by nlinarith
  have hμ0 : 0 < h * T := by linarith
  have hsqrt := sqrt_dev_le hε'.le hμ1 hm1 hm2
  have e1 : h * T / (ε' * (h * T) / 2) ^ 2 = 4 / (ε' ^ 2 * (h * T)) := by
    have := hμ0.ne'
    have := hε'.ne'
    field_simp
    ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left (add_le_add hsqrt le_rfl) hT0.le).trans (le_of_eq ?_)
  obtain ⟨u, hu0, rfl⟩ : ∃ u : ℝ, 0 < u ∧ T = u ^ 2 :=
    ⟨Real.sqrt T, Real.sqrt_pos.mpr hT0, (Real.sq_sqrt hT0.le).symm⟩
  rw [Real.sqrt_mul hh.le, Real.sqrt_sq hu0.le]
  have := hh.ne'
  have := hu0.ne'
  have := hε'.ne'
  have := (Real.sqrt_pos.mpr hh).ne'
  field_simp
  ring

/-- The right side of `finite_bound` in terms of `Sb / h` and `Dbd / h`. -/
theorem rhs_eq {M h w Sb Dbd : ℝ} (hM : 0 < M) (hh : 0 < h) :
    M * ((Sb + (w - 1) * (Dbd + h)) / (M * h)) + 2 * ((M * h + h * (h * (M * h))) / (M * h)) +
        3 * (M * (Dbd / (M * h))) + 4 =
      Sb / h + (w + 2) * Dbd / h + (w - 1) + 2 * (1 + h ^ 2) + 4 := by
  have := hM.ne'
  have := hh.ne'
  field_simp
  ring

/-- The finite bound of `finite_bound` with the expected costs of Steps 5 and 6 of the proof of
Proposition 9.16 inserted (horizon `M' = ⌈(1 + ε') h T⌉`, vertex `m = ⌊(1 - ε') h T⌋`):
`P(Poisson(T²) ∈ [n, R]) E L_n ≤ a T + b √T + c₀` for `T = M h`, with
`a = (1 + ε') g + (w + 2) ε' / h` and `b = (w + 2) / (h √h)`. -/
theorem step_bound (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) (hg : 0 ≤ g) {M : ℕ}
    (hM : 2 ≤ M) {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    (hμ1 : 1 ≤ Q.G.h * (M * Q.G.h))
    (hμw : 2 * ((Q.w : ℝ) - 1) ≤ ε' * (Q.G.h * (M * Q.G.h))) {a b c₀ : ℝ}
    (ha : a = (1 + ε') * g + ((Q.w : ℝ) + 2) * ε' / Q.G.h)
    (hb : b = ((Q.w : ℝ) + 2) / (Q.G.h * Real.sqrt Q.G.h))
    (hc : c₀ = g / Q.G.h + B.C / Q.G.h + 16 * B.L / (ε' ^ 4 * Q.G.h ^ 2) +
      ((Q.w : ℝ) + 2) * (1 + 4 / ε' ^ 2) / Q.G.h ^ 2 + ((Q.w : ℝ) - 1) +
      2 * (1 + Q.G.h ^ 2) + 4)
    (n R : ℕ) :
    (∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r) *
        BHHBounds.expectedTourLength n ≤ a * (M * Q.G.h) + b * Real.sqrt (M * Q.G.h) + c₀ := by
  subst ha hb hc
  have hh : 0 < Q.G.h := Q.G.h_pos
  have hC := B.C_nonneg
  have hL := B.L_nonneg
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hT0 : (0 : ℝ) < M * Q.G.h := mul_pos hM0 hh
  have hTh : Q.G.h ≤ M * Q.G.h := by nlinarith
  have hμ0 : (0 : ℝ) < Q.G.h * (M * Q.G.h) := by linarith
  -- Step 6: the expected cost of an interior strip, horizon `M'`
  obtain ⟨M', hM'a, hM'b⟩ : ∃ M' : ℕ, (1 + ε') * (Q.G.h * (M * Q.G.h)) ≤ M' ∧
      (M' : ℝ) < (1 + ε') * (Q.G.h * (M * Q.G.h)) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by linarith) hμ0.le)⟩
  have hSint := lintegral_sum_len_le Q B hT0 (d := ε' * (Q.G.h * (M * Q.G.h)))
    (mul_pos hε'0 hμ0) (M' := M') (by linarith)
  obtain ⟨tl, htl⟩ : ∃ tl : ℝ, tl = (3 * (Q.G.h * (M * Q.G.h)) ^ 2 + Q.G.h * (M * Q.G.h)) *
      (Q.G.h * (M * Q.G.h) / (ε' * (Q.G.h * (M * Q.G.h))) ^ 4 +
        1 / (ε' * (Q.G.h * (M * Q.G.h))) ^ 3) := ⟨_, rfl⟩
  have htl0 : 0 ≤ tl := by
    rw [htl]
    positivity
  have htail : tl ≤ 8 / (ε' ^ 4 * (Q.G.h * (M * Q.G.h))) := by
    rw [htl]
    exact tail_le hε'0 (by linarith) hμ1
  obtain ⟨Sb, hSb⟩ : ∃ Sb : ℝ, Sb = M' * g + B.C + B.L * (M * Q.G.h + Q.G.h) * tl := ⟨_, rfl⟩
  have hSb0 : 0 ≤ Sb := by
    rw [hSb]
    positivity
  have hS : ∫⁻ ω, ENNReal.ofReal (sumLen Q B (M * Q.G.h) ω) ∂(triStrip Q.G) ≤
      ENNReal.ofReal Sb := by
    unfold sumLen
    refine hSint.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), hSb, htl]
  -- Step 5: the expected distance from the right end of the window, vertex `m`
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, (1 - ε') * (Q.G.h * (M * Q.G.h)) - 1 < m ∧
      (m : ℝ) ≤ (1 - ε') * (Q.G.h * (M * Q.G.h)) :=
    ⟨_, Nat.sub_one_lt_floor _, Nat.floor_le (mul_nonneg (by linarith) hμ0.le)⟩
  have hmcond : ((m + Q.w - 1 : ℕ) : ℝ) ≤
      Q.G.h * (M * Q.G.h) - ε' * (Q.G.h * (M * Q.G.h)) / 2 := by
    have hc : ((m + Q.w - 1 : ℕ) : ℝ) = (m : ℝ) + Q.w - 1 := by
      rw [Nat.cast_sub (by have := Q.w_pos; omega), Nat.cast_add, Nat.cast_one]
    rw [hc]
    linarith
  have hD := lintegral_back_le Q.G (M := M) (by omega) Q.w m
    (d := ε' * (Q.G.h * (M * Q.G.h)) / 2) (by linarith [mul_pos hε'0 hμ0]) hmcond
  have hMh : (M : ℝ) * Q.G.h ^ 2 = Q.G.h * (M * Q.G.h) := by ring
  rw [hMh] at hD
  obtain ⟨Dbd, hDbd⟩ : ∃ Dbd : ℝ, Dbd = (M : ℝ) * Q.G.h *
      (Real.sqrt (((m : ℝ) / (Q.G.h * (M * Q.G.h)) - 1) ^ 2 +
        (m : ℝ) / (Q.G.h * (M * Q.G.h)) ^ 2) +
        Q.G.h * (M * Q.G.h) / (ε' * (Q.G.h * (M * Q.G.h)) / 2) ^ 2) := ⟨_, rfl⟩
  have hDbd0 : 0 ≤ Dbd := by
    rw [hDbd]
    positivity
  have hD' : ∫⁻ p, ENNReal.ofReal (back (M * Q.G.h) Q.w p) ∂(iStrip Q.G) ≤
      ENNReal.ofReal Dbd := by
    rw [hDbd]
    unfold back
    exact hD
  -- the finite bound and the real-number estimates
  have hfin := finite_bound Q B hM hSb0 hDbd0 hS hD' n R
  rw [rhs_eq hM0 hh] at hfin
  have hSbh := sb_div_le hh hg hL hε'0 hTh hM'b htail hSb
  have hDle : Dbd ≤ ε' * (M * Q.G.h) + Real.sqrt (M * Q.G.h) / Real.sqrt Q.G.h +
      (1 + 4 / ε' ^ 2) / Q.G.h := by
    rw [hDbd]
    exact dbd_le hh hε'0 hμ1 hm1.le hm2
  have hDh : ((Q.w : ℝ) + 2) * Dbd / Q.G.h ≤ ((Q.w : ℝ) + 2) * ε' / Q.G.h * (M * Q.G.h) +
      ((Q.w : ℝ) + 2) / (Q.G.h * Real.sqrt Q.G.h) * Real.sqrt (M * Q.G.h) +
      ((Q.w : ℝ) + 2) * (1 + 4 / ε' ^ 2) / Q.G.h ^ 2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDle (by positivity))
      hh.le).trans (le_of_eq ?_)
    ring
  linarith

/-- The fraction `ε'` of the horizons: `0 < ε' ≤ 1 / 2` with `4 ε' K ≤ ε`. -/
theorem exists_eps {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 / 2 ∧ 4 * (ε' * K) ≤ ε := by
  refine ⟨min (1 / 2) (ε / (4 * (K + 1))), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  have h1 : min (1 / 2) (ε / (4 * (K + 1))) ≤ ε / (4 * (K + 1)) := min_le_right _ _
  have h2 : ε / (4 * (K + 1)) * (4 * (K + 1)) = ε := div_mul_cancel₀ ε (by positivity)
  have h3 : min (1 / 2) (ε / (4 * (K + 1))) * K ≤ ε / (4 * (K + 1)) * K :=
    mul_le_mul_of_nonneg_right h1 hK
  have h4 : 0 ≤ ε / (4 * (K + 1)) := by positivity
  linarith

/-- Every real number is eventually at most `√n`. -/
theorem eventually_le_sqrt (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.sqrt n := by
  filter_upwards [eventually_ge_atTop ⌈c ^ 2⌉₊] with n hn
  have h1 : c ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  calc c ≤ |c| := le_abs_self c
    _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h1

/-- The number of strips `M = ⌈S / h⌉ + ⌈s⌉`: at least 2, with `S + h s ≤ M h ≤ S + h s + 2 h`. -/
theorem exists_strips {h S s : ℝ} (hh : 0 < h) (hS : 0 < S) (hs : 1 ≤ s) :
    ∃ M : ℕ, 2 ≤ M ∧ S + h * s ≤ M * h ∧ (M : ℝ) * h ≤ S + h * s + 2 * h := by
  refine ⟨⌈S / h⌉₊ + ⌈s⌉₊, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ ⌈S / h⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
    have h2 : 1 ≤ ⌈s⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    omega
  · have e1 : S / h ≤ ⌈S / h⌉₊ := Nat.le_ceil _
    have e2 : s ≤ ⌈s⌉₊ := Nat.le_ceil _
    have e3 := mul_le_mul_of_nonneg_right e1 hh.le
    have e4 := mul_le_mul_of_nonneg_right e2 hh.le
    rw [div_mul_cancel₀ S hh.ne'] at e3
    push_cast
    linarith
  · have e1 : (⌈S / h⌉₊ : ℝ) < S / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have e2 : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
    have e3 := mul_le_mul_of_nonneg_right e1.le hh.le
    have e4 := mul_le_mul_of_nonneg_right e2.le hh.le
    rw [add_mul, div_mul_cancel₀ S hh.ne'] at e3
    push_cast
    linarith

/-- Chebyshev's inequality for the Poisson weight of `[n, R]` with mean `T²`, for
`S = √n`, `s = √S` and `S + h s ≤ T ≤ 2 S`: the weight is at least `1 - 1 / (h² S)` and
positive. -/
theorem weight_ge {h S s T : ℝ} {M n R : ℕ} (hh : 0 < h) (hS1 : 1 ≤ S) (hss : s ^ 2 = S)
    (hs1 : 1 ≤ s) (hSn : S ^ 2 = n) (hT : T = M * h) (hT_lo : S + h * s ≤ T)
    (hT2 : T ≤ 2 * S) (hR : 2 * T ^ 2 ≤ R) (hS5 : 2 ≤ S * h ^ 2) :
    1 - 1 / (h ^ 2 * S) ≤ ∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * ((M : ℝ) * h ^ 2)) r ∧
      0 < ∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * ((M : ℝ) * h ^ 2)) r := by
  have hlam : (M : ℝ) * ((M : ℝ) * h ^ 2) = T ^ 2 := by
    rw [hT]
    ring
  rw [hlam]
  have hS0 : 0 < S := by linarith
  have hhs : 0 ≤ h * s := mul_nonneg hh.le (by linarith)
  have hT0 : 0 < T := by linarith
  have hpos : 0 < 2 * h * S * s := mul_pos (mul_pos (mul_pos two_pos hh) hS0) (by linarith)
  have hgap : 2 * h * S * s ≤ T ^ 2 - n := by
    have e1 : (S + h * s) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) hT_lo 2
    rw [← hSn]
    linarith [sq_nonneg (h * s)]
  have hgap0 : 0 < T ^ 2 - n := by linarith
  have hcheb := BHHBounds.Upper.poisson_chebyshev (lam := T ^ 2) (d := T ^ 2 - n) (n := n)
    (R := R) (by positivity) hgap0 (by linarith)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hb : T ^ 2 / (T ^ 2 - n) ^ 2 ≤ 1 / (h ^ 2 * S) := by
    rw [div_le_div_iff₀ (pow_pos hgap0 2) (by positivity)]
    have e1 : T ^ 2 ≤ (2 * S) ^ 2 := pow_le_pow_left₀ hT0.le hT2 2
    have e2 : (2 * h * S * s) ^ 2 ≤ (T ^ 2 - n) ^ 2 := pow_le_pow_left₀ hpos.le hgap 2
    have e3 : (2 * h * S * s) ^ 2 = 4 * h ^ 2 * S ^ 3 := by
      have e : (2 * h * S * s) ^ 2 = 4 * h ^ 2 * S ^ 2 * s ^ 2 := by ring
      rw [e, hss]
      ring
    have e4 : T ^ 2 * (h ^ 2 * S) ≤ (2 * S) ^ 2 * (h ^ 2 * S) :=
      mul_le_mul_of_nonneg_right e1 (by positivity)
    linarith
  have hq : 1 / (h ^ 2 * S) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- The comparison of `a T + b u + c₀` with `(g + ε) S P` (end of the proof of Theorem 9.11):
`P E ≤ a T + b u + c₀` gives `E ≤ (g + ε) S`. -/
theorem final_le {g ε a b c₀ h S s T u P E : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hgε : 0 ≤ g + ε) (ha : 4 * a ≤ 4 * g + ε) (hs0 : 0 ≤ s) (hss : s ^ 2 = S) (hS0 : 0 < S)
    (hT : T ≤ S + h * s + 2 * h) (hu : u ≤ Real.sqrt 2 * s)
    (hP : 1 - 1 / (h ^ 2 * S) ≤ P) (hP0 : 0 < P) (hE : P * E ≤ a * T + b * u + c₀)
    (hK₁ : 8 * (a * h + b * Real.sqrt 2) ≤ 3 * ε * s)
    (hK₀ : 8 * (2 * a * h + c₀ + (g + ε) / h ^ 2) ≤ 3 * ε * S) :
    E ≤ (g + ε) * S := by
  have e1 : a * T ≤ a * (S + h * s + 2 * h) := mul_le_mul_of_nonneg_left hT ha0
  have e2 : b * u ≤ b * (Real.sqrt 2 * s) := mul_le_mul_of_nonneg_left hu hb0
  have e3 : 8 * (a * h + b * Real.sqrt 2) * s ≤ 3 * ε * s * s :=
    mul_le_mul_of_nonneg_right hK₁ hs0
  have e4 : 4 * a * S ≤ (4 * g + ε) * S := mul_le_mul_of_nonneg_right ha hS0.le
  have e5 : (g + ε) * S * (1 - 1 / (h ^ 2 * S)) ≤ (g + ε) * S * P :=
    mul_le_mul_of_nonneg_left hP (mul_nonneg hgε hS0.le)
  have e6 : (g + ε) * S * (1 - 1 / (h ^ 2 * S)) = (g + ε) * S - (g + ε) / h ^ 2 := by
    rw [mul_sub, mul_one, mul_one_div, mul_div_mul_right _ _ hS0.ne']
  have e7 : 3 * ε * s * s = 3 * ε * S := by
    rw [← hss]
    ring
  have e8 : P * E ≤ P * ((g + ε) * S) := by linarith
  exact le_of_mul_le_mul_left e8 hP0

/-- **Theorem 9.11** (`ub:thm:spur`) in O'Keefe's fixed-n form: the statement of the frozen
`expectedTourLength_div_sqrt_le_of_cert`. A table `V` with the certificate inequality (9.3) for
every state bounds `E L_n / √n` asymptotically by `g`. The proof uses WP-U6s's interface
`stripSpur_bound` (Proposition 9.16 with spurs, proved by WP-U6c). -/
theorem expectedTourLength_div_sqrt_le_of_cert' (Q : SpurProblem)
    (hcost : IsEdgeBound Q.G Q.cost) (V : Q.State → ℝ) (g : ℝ)
    (hcert : ∀ s, Q.certOp V s ≤ V s + g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ g + ε := by
  obtain ⟨B⟩ := WP_U6s.stripSpur_bound Q hcost V g hcert
  have hg : 0 ≤ g := WP_U6a.g_nonneg Q V hcost hcert
  intro ε hε
  have hh : 0 < Q.G.h := Q.G.h_pos
  obtain ⟨ε', hε'0, hε'1, hε'2⟩ :=
    exists_eps (K := g + ((Q.w : ℝ) + 2) / Q.G.h) (by positivity) hε
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 + ε') * g + ((Q.w : ℝ) + 2) * ε' / Q.G.h := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = ((Q.w : ℝ) + 2) / (Q.G.h * Real.sqrt Q.G.h) := ⟨_, rfl⟩
  obtain ⟨c₀, hc_def⟩ : ∃ c₀ : ℝ, c₀ = g / Q.G.h + B.C / Q.G.h +
      16 * B.L / (ε' ^ 4 * Q.G.h ^ 2) + ((Q.w : ℝ) + 2) * (1 + 4 / ε' ^ 2) / Q.G.h ^ 2 +
      ((Q.w : ℝ) - 1) + 2 * (1 + Q.G.h ^ 2) + 4 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha_def]
    positivity
  have hb0 : 0 ≤ b := by
    rw [hb_def]
    positivity
  have ha : 4 * a ≤ 4 * g + ε := by
    have e : a = g + ε' * (g + ((Q.w : ℝ) + 2) / Q.G.h) := by
      rw [ha_def]
      ring
    rw [e]
    linarith
  filter_upwards [eventually_le_sqrt 1, eventually_le_sqrt ((2 * Q.G.h + 2) ^ 2),
    eventually_le_sqrt (1 / Q.G.h), eventually_le_sqrt (2 * ((Q.w : ℝ) - 1) / (ε' * Q.G.h)),
    eventually_le_sqrt (2 / Q.G.h ^ 2),
    eventually_le_sqrt ((8 * (a * Q.G.h + b * Real.sqrt 2) / (3 * ε)) ^ 2),
    eventually_le_sqrt (8 * (2 * a * Q.G.h + c₀ + (g + ε) / Q.G.h ^ 2) / (3 * ε))]
    with n hS1 hS2 hS3 hS4 hS5 hS7 hS8
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt n := ⟨_, rfl⟩
  rw [← hS] at hS1 hS2 hS3 hS4 hS5 hS7 hS8 ⊢
  have hS0 : 0 < S := by linarith
  have hSn : S ^ 2 = n := by
    rw [hS]
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  -- the quarter power `s = n^(1/4)`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt S := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg S
  have hss : s ^ 2 = S := by
    rw [hs]
    exact Real.sq_sqrt hS0.le
  have hs1 : 1 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hS0.le]
    linarith
  have hs2 : 2 * Q.G.h + 2 ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) hS0.le]
    exact hS2
  have hs7 : 8 * (a * Q.G.h + b * Real.sqrt 2) ≤ 3 * ε * s := by
    have e : 8 * (a * Q.G.h + b * Real.sqrt 2) / (3 * ε) ≤ s := by
      rw [hs, Real.le_sqrt (by positivity) hS0.le]
      exact hS7
    rw [div_le_iff₀ (by positivity)] at e
    linarith
  have hS8' : 8 * (2 * a * Q.G.h + c₀ + (g + ε) / Q.G.h ^ 2) ≤ 3 * ε * S := by
    rw [div_le_iff₀ (by positivity)] at hS8
    linarith
  -- the number of strips `M` and the window `T = M h`
  obtain ⟨M, hM2, hT_lo, hT_hi⟩ := exists_strips hh hS0 hs1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = M * Q.G.h := ⟨_, rfl⟩
  rw [← hT] at hT_lo hT_hi
  have hhs : 0 ≤ Q.G.h * s := mul_nonneg hh.le hs0
  have hT2 : T ≤ 2 * S := by
    have e := mul_le_mul_of_nonneg_right hs2 hs0
    linarith
  have hST : S ≤ T := by linarith
  have hμ1 : 1 ≤ Q.G.h * T := by
    have e1 := (div_le_iff₀ hh).mp hS3
    have e2 := mul_le_mul_of_nonneg_left hST hh.le
    linarith
  have hμw : 2 * ((Q.w : ℝ) - 1) ≤ ε' * (Q.G.h * T) := by
    have e1 := (div_le_iff₀ (mul_pos hε'0 hh)).mp hS4
    have e2 := mul_le_mul_of_nonneg_left hST (mul_pos hε'0 hh).le
    linarith
  have hstep := step_bound Q B hg hM2 hε'0 hε'1 (by rw [← hT]; exact hμ1)
    (by rw [← hT]; exact hμw) ha_def hb_def hc_def n ⌈2 * T ^ 2⌉₊
  rw [← hT] at hstep
  have hwt := weight_ge (M := M) (n := n) (R := ⌈2 * T ^ 2⌉₊) hh hS1 hss hs1 hSn hT hT_lo hT2
    (Nat.le_ceil _) ((div_le_iff₀ (pow_pos hh 2)).mp hS5)
  have hu : Real.sqrt T ≤ Real.sqrt 2 * s := by
    rw [hs, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hT2
  rw [div_le_iff₀ hS0]
  exact final_le ha0 hb0 (by linarith) ha hs0 hss hS0 hT_hi hu hwt.1 hwt.2 hstep hs7 hS8'

end

end TSPConstant.WP_U6d
