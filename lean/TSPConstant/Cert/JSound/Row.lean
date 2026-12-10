/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.PairFacts

/-!
# The bound of one row of Proposition 5.3

Helper module of WP-N4 (BLUEPRINT.md Section 4.2, `Cert/JSound`): the real-number part of the
proof of Proposition 5.3 (`prop:Jcells`, paper:686-701) for one row `x < ρ ≤ y` of the grid.

* `integral_GJ_le_cells`: if `G(s, a - s; ρ) ≤ g_j` on the column `[a j/K, a (j + 1)/K]` of
  `[0, a]`, then `∫_0^a G(s, a - s; ρ) ds ≤ (a/K) ∑_j g_j`; this is the substitution `s = a σ`
  of (5.4) followed by the cells in `σ`.
* `row_integral_le`: with `Θ(a(ρ)) ≤ θ` and the column bounds for all `ρ` of the row, the part
  `x < ρ ≤ y` of (5.4) is at most `2πκ (y² - x²) θ + 2π ((y³ - x³)/3 - c (y² - x²)/2) ∑_j g_j/K`,
  the row term of Proposition 5.3. The weights are the integrals of `4πκρ` and `2πρ(ρ - c)`
  over the row (paper:690-691), computed by the fundamental theorem of calculus.

Both use only the frozen definitions of `Limit/Pair` and WP-T2's facts of `Limit/PairFacts`
(`Ew_eq`, `intervalIntegrable_GJ`, `integrableOn_Ew`), so the module imports no torus module.
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N4

/-- The inner integral of (5.3) over the columns of a row: if `G(s, a - s; ρ) ≤ g_j` on the
column `[a j/K, a (j + 1)/K]`, the integral over `[0, a]` is at most `(a/K) ∑_j g_j`. -/
theorem integral_GJ_le_cells {a ρ : ℝ} (ha : 0 ≤ a) {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ)
    (hg : ∀ jj < K, ∀ s ∈ Icc (a * jj / K) (a * (jj + 1) / K), GJ s (a - s) ρ ≤ g jj) :
    ∫ s in (0 : ℝ)..a, GJ s (a - s) ρ ≤ a / K * ∑ jj ∈ Finset.range K, g jj := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set p : ℕ → ℝ := fun jj => a * jj / K with hp
  have hp0 : p 0 = 0 := by simp [p]
  have hpK : p K = a := by
    simp only [p]
    field_simp
  have hmono : ∀ jj, p jj ≤ p (jj + 1) := by
    intro jj
    simp only [p]
    gcongr
    linarith
  have hint : ∀ jj < K,
      IntervalIntegrable (fun s => GJ s (a - s) ρ) volume (p jj) (p (jj + 1)) := by
    intro jj hjj
    refine (WP_T2.intervalIntegrable_GJ ha ρ).mono_set ?_
    rw [uIcc_of_le (hmono jj), uIcc_of_le ha]
    refine Icc_subset_Icc ?_ ?_
    · simp only [p]
      positivity
    · simp only [p]
      rw [div_le_iff₀ hKr]
      have : ((jj + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hjj
      nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hp0, hpK] at hsum
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun jj hjj => ?_
  have hjj' : jj < K := Finset.mem_range.mp hjj
  calc ∫ s in p jj..p (jj + 1), GJ s (a - s) ρ ≤ ∫ _ in p jj..p (jj + 1), g jj := by
        refine intervalIntegral.integral_mono_on (hmono jj) (hint jj hjj')
          intervalIntegrable_const fun s hs => hg jj hjj' s ?_
        simpa [p] using hs
    _ = a / K * g jj := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, p]
        push_cast
        ring

/-- **The bound of one row of Proposition 5.3** (paper:686-695): if `Θ(a(ρ)) ≤ θ` and the column
bounds `g_j` hold for all `ρ ∈ [x, y]`, the part `x < ρ ≤ y` of (5.4) is at most
`2πκ (y² - x²) θ + 2π ((y³ - x³)/3 - c (y² - x²)/2) (∑_j g_j)/K`. -/
theorem row_integral_le {κ c x y θ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (hx : 0 ≤ x)
    (hxy : x ≤ y) {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ)
    (hθ : ∀ ρ ∈ Icc x y, Theta (aJ κ c ρ) ≤ θ)
    (hg : ∀ ρ ∈ Icc x y, ∀ jj < K, ∀ s ∈ Icc (aJ κ c ρ * jj / K) (aJ κ c ρ * (jj + 1) / K),
      GJ s (aJ κ c ρ - s) ρ ≤ g jj) :
    ∫ ρ in Ioc x y, 2 * Real.pi * ρ * Ew κ c ρ ≤
      2 * Real.pi * κ * (y ^ 2 - x ^ 2) * θ +
        2 * Real.pi * ((y ^ 3 - x ^ 3) / 3 - c * (y ^ 2 - x ^ 2) / 2) *
          ((∑ jj ∈ Finset.range K, g jj) / K) := by
  set S := (∑ jj ∈ Finset.range K, g jj) / K with hS
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  -- the pointwise bound
  have hpt : ∀ ρ ∈ Ioc x y, 2 * Real.pi * ρ * Ew κ c ρ ≤
      4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ ^ 2 - c * ρ) := by
    intro ρ hρ
    have hρ' : ρ ∈ Icc x y := Ioc_subset_Icc_self hρ
    have hρ0 : 0 ≤ ρ := hx.trans hρ'.1
    have ha : 0 ≤ aJ κ c ρ := (WP_T2.aJ_pos hκ hc hρ0).le
    have hin := integral_GJ_le_cells (ρ := ρ) ha hK g (hg ρ hρ')
    have hka : κ * aJ κ c ρ = ρ - c := by
      unfold aJ
      field_simp
    rw [WP_T2.Ew_eq]
    have h1 := hθ ρ hρ'
    have h2 : 0 ≤ 2 * Real.pi * ρ * κ := by positivity
    calc 2 * Real.pi * ρ * (κ * (2 * Theta (aJ κ c ρ) +
          ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ))
        = 2 * Real.pi * ρ * κ * (2 * Theta (aJ κ c ρ) +
          ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ) := by ring
      _ ≤ 2 * Real.pi * ρ * κ * (2 * θ +
          aJ κ c ρ / K * ∑ jj ∈ Finset.range K, g jj) := by
          refine mul_le_mul_of_nonneg_left ?_ h2
          linarith
      _ = 4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ * (κ * aJ κ c ρ)) := by
          rw [hS]
          ring
      _ = 4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ ^ 2 - c * ρ) := by
          rw [hka]
          ring
  have hFint : IntegrableOn (fun ρ => 2 * Real.pi * ρ * Ew κ c ρ) (Ioc x y) :=
    (integrableOn_Ew hκ hκ1 hc).mono_set fun ρ hρ => lt_of_le_of_lt hx hρ.1
  have hPint : IntegrableOn
      (fun ρ => 4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ ^ 2 - c * ρ)) (Ioc x y) :=
    (by fun_prop : Continuous fun ρ : ℝ =>
      4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ ^ 2 - c * ρ)).integrableOn_Ioc
  refine (setIntegral_mono_on hFint hPint measurableSet_Ioc hpt).trans_eq ?_
  rw [← intervalIntegral.integral_of_le hxy]
  have hd : ∀ ρ ∈ uIcc x y, HasDerivAt
      (fun ρ : ℝ => 4 * Real.pi * κ * θ * (ρ ^ 2 / 2) +
        2 * Real.pi * S * (ρ ^ 3 / 3 - c * (ρ ^ 2 / 2)))
      (4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ ^ 2 - c * ρ)) ρ := by
    intro ρ _
    have h2 := hasDerivAt_pow 2 ρ
    have h3 := hasDerivAt_pow 3 ρ
    convert ((h2.div_const 2).const_mul (4 * Real.pi * κ * θ)).add
      (((h3.div_const 3).sub ((h2.div_const 2).const_mul c)).const_mul (2 * Real.pi * S))
      using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun ρ : ℝ =>
      4 * Real.pi * κ * θ * ρ + 2 * Real.pi * S * (ρ ^ 2 - c * ρ)).intervalIntegrable _ _)]
  ring

end WP_N4

end TSPConstant
