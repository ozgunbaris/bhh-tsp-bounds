/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.OKeefe.Upper.PoissonRenewal

/-!
# Factorial moments, the fourth central moment and tails of a Poisson variable

Owned by WP-U6a, helper of `Upper/Spur/Pieces` (item 4 of the route of Theorem 9.11 in
`lean_work/wp/WP-U6a.md`; Step 6 of the proof of Proposition 9.16): the number `N` of arrivals of
a strip is Poisson with mean `μ`, and the part of the path beyond a deterministic horizon
`μ + d` is paid by the fourth central moment `E (N - μ)^4 = 3 μ^2 + μ`.

* `hasSum_fallProd_poissonProb`: `E [N (N - 1) ... (N - j + 1)] = μ^j`.
* `hasSum_pow_four_sub_poissonProb`: `E (N - μ)^4 = 3 μ^2 + μ`.
* `sum_poissonProb_le_of_ge`, `sum_mul_poissonProb_le_of_ge`: `P(N ≥ μ + d)` and
  `E [N 1{N ≥ μ + d}]` are at most `(3 μ^2 + μ) / d^4` and
  `(3 μ^2 + μ) (μ / d^4 + 1 / d^3)`.
* `hasSum_poissonProb_mul_binom`: thinning of a Poisson count, `Σ_k P(N = k) C(k, j) p^j
  (1 - p)^(k - j) = P(Poisson(μ p) = j)` (the counting part of Lemma 9.12).
-/

namespace TSPConstant.WP_U6a

open BHHBounds.Upper (poissonProb poissonProb_nonneg hasSum_poissonProb)

/-- The factorial moments of a Poisson variable: `E [N (N - 1) ... (N - j + 1)] = μ^j`. -/
theorem hasSum_fallProd_poissonProb (lam : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => (∏ i ∈ Finset.range j, ((k : ℝ) - i)) * poissonProb lam k)
      (lam ^ j) := by
  induction j with
  | zero => simpa using hasSum_poissonProb lam
  | succ j ih =>
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ Finset.range 1,
        (∏ l ∈ Finset.range (j + 1), (((i : ℕ) : ℝ) - l)) * poissonProb lam i = 0 := by
      simp [Finset.prod_range_succ']
    rw [h0, sub_zero]
    have h : (fun k : ℕ => (∏ l ∈ Finset.range (j + 1), (((k + 1 : ℕ) : ℝ) - l)) *
        poissonProb lam (k + 1)) =
        fun k : ℕ => lam * ((∏ l ∈ Finset.range j, ((k : ℝ) - l)) * poissonProb lam k) := by
      funext k
      rw [Finset.prod_range_succ']
      have hp : ∏ l ∈ Finset.range j, (((k + 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ)) =
          ∏ l ∈ Finset.range j, ((k : ℝ) - l) :=
        Finset.prod_congr rfl fun l _ => by push_cast; ring
      rw [hp]
      unfold poissonProb
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast at hne ⊢
      field_simp
      ring
    rw [h, pow_succ, mul_comm _ lam]
    exact ih.mul_left lam

/-- The fourth central moment of a Poisson variable: `E (N - μ)^4 = 3 μ^2 + μ`. -/
theorem hasSum_pow_four_sub_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ => ((k : ℝ) - lam) ^ 4 * poissonProb lam k) (3 * lam ^ 2 + lam) := by
  have h4 := hasSum_fallProd_poissonProb lam 4
  have h3 := (hasSum_fallProd_poissonProb lam 3).mul_left (6 - 4 * lam)
  have h2 := (hasSum_fallProd_poissonProb lam 2).mul_left (7 - 12 * lam + 6 * lam ^ 2)
  have h1 := (hasSum_fallProd_poissonProb lam 1).mul_left
    (1 - 4 * lam + 6 * lam ^ 2 - 4 * lam ^ 3)
  have h0 := (hasSum_fallProd_poissonProb lam 0).mul_left (lam ^ 4)
  have hc := (((h4.add h3).add h2).add h1).add h0
  convert hc using 1
  · funext k
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  · ring

/-- A pointwise bound behind the tail estimates: for `k ≥ μ + d` with `d > 0`, both `1` and `k`
are bounded by multiples of `(k - μ)^4`. -/
private theorem le_pow_four_aux {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) :
    1 ≤ t ^ 4 / d ^ 4 ∧ t ≤ t ^ 4 / d ^ 3 := by
  have ht0 : 0 ≤ t := hd.le.trans ht
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hd.le ht 4
  · rw [le_div_iff₀ (by positivity)]
    have h3 : d ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hd.le ht 3
    calc t * d ^ 3 ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h3 ht0
      _ = t ^ 4 := by ring

/-- Tail of a Poisson variable by its fourth central moment:
`P(N ≥ μ + d) ≤ (3 μ^2 + μ) / d^4`. -/
theorem sum_poissonProb_le_of_ge {lam d : ℝ} (hlam : 0 ≤ lam) (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ k ∈ s, lam + d ≤ (k : ℝ)) :
    ∑ k ∈ s, poissonProb lam k ≤ (3 * lam ^ 2 + lam) / d ^ 4 := by
  have hsum := (hasSum_pow_four_sub_poissonProb lam).div_const (d ^ 4)
  have hle : ∑ k ∈ s, poissonProb lam k ≤
      ∑ k ∈ s, ((k : ℝ) - lam) ^ 4 * poissonProb lam k / d ^ 4 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := (le_pow_four_aux (t := (k : ℝ) - lam) hd (by linarith [hs k hk])).1
    rw [mul_div_right_comm]
    exact le_mul_of_one_le_left (poissonProb_nonneg hlam k) h1
  refine hle.trans (sum_le_hasSum s (fun k _ => ?_) hsum)
  have := poissonProb_nonneg hlam k
  positivity

/-- The mean of a Poisson variable beyond `μ + d`:
`E [N 1{N ≥ μ + d}] ≤ (3 μ^2 + μ) (μ / d^4 + 1 / d^3)`. -/
theorem sum_mul_poissonProb_le_of_ge {lam d : ℝ} (hlam : 0 ≤ lam) (hd : 0 < d)
    (s : Finset ℕ) (hs : ∀ k ∈ s, lam + d ≤ (k : ℝ)) :
    ∑ k ∈ s, (k : ℝ) * poissonProb lam k ≤ (3 * lam ^ 2 + lam) * (lam / d ^ 4 + 1 / d ^ 3) := by
  have hsum := (hasSum_pow_four_sub_poissonProb lam).mul_right (lam / d ^ 4 + 1 / d ^ 3)
  have hle : ∑ k ∈ s, (k : ℝ) * poissonProb lam k ≤
      ∑ k ∈ s, ((k : ℝ) - lam) ^ 4 * poissonProb lam k * (lam / d ^ 4 + 1 / d ^ 3) := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨h1, h2⟩ := le_pow_four_aux (t := (k : ℝ) - lam) hd (by linarith [hs k hk])
    have hp := poissonProb_nonneg hlam k
    have hk : (k : ℝ) ≤ ((k : ℝ) - lam) ^ 4 * (lam / d ^ 4 + 1 / d ^ 3) := by
      have e : ((k : ℝ) - lam) ^ 4 * (lam / d ^ 4 + 1 / d ^ 3) =
          lam * (((k : ℝ) - lam) ^ 4 / d ^ 4) + ((k : ℝ) - lam) ^ 4 / d ^ 3 := by ring
      rw [e]
      nlinarith
    calc (k : ℝ) * poissonProb lam k
        ≤ ((k : ℝ) - lam) ^ 4 * (lam / d ^ 4 + 1 / d ^ 3) * poissonProb lam k :=
          mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  refine hle.trans (sum_le_hasSum s (fun k _ => ?_) hsum)
  have := poissonProb_nonneg hlam k
  positivity

/-- Thinning of a Poisson count (the counting part of Lemma 9.12 `ub:lem:pieces`): if `N` is
Poisson with mean `lam` and each of the `N` points is kept with probability `p`, the number of
kept points is Poisson with mean `lam * p`. -/
theorem hasSum_poissonProb_mul_binom (lam p : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => poissonProb lam k * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)))
      (poissonProb (lam * p) j) := by
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ Finset.range j,
      poissonProb lam i * ((i.choose j : ℝ) * p ^ j * (1 - p) ^ (i - j)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
  rw [h0, sub_zero]
  have hexp : HasSum (fun m : ℕ => (lam * (1 - p)) ^ m / (m.factorial : ℝ))
      (Real.exp (lam * (1 - p))) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (lam * (1 - p))
  have h := hexp.mul_left (Real.exp (-lam) * (lam * p) ^ j / (j.factorial : ℝ))
  have hval : Real.exp (-lam) * (lam * p) ^ j / (j.factorial : ℝ) *
      Real.exp (lam * (1 - p)) = poissonProb (lam * p) j := by
    unfold poissonProb
    have he : Real.exp (-lam) * Real.exp (lam * (1 - p)) = Real.exp (-(lam * p)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [← he]
    ring
  rw [hval] at h
  refine h.congr_fun fun m => ?_
  have hc : ((m + j).choose j : ℝ) =
      ((m + j).factorial : ℝ) / ((m.factorial : ℝ) * (j.factorial : ℝ)) :=
    Nat.cast_add_choose (K := ℝ) (a := m) (b := j) ▸ by rw [Nat.choose_symm_add]
  rw [hc, Nat.add_sub_cancel]
  unfold poissonProb
  have h1 : ((m + j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [mul_pow, mul_pow, pow_add]
  ring

end TSPConstant.WP_U6a
