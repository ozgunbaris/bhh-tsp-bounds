/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.PairFacts

/-!
# The sum (5.1) as a function of the areas

Helper module of WP-N4 (BLUEPRINT.md Section 4.2, `Cert/JSound`): the facts about the sum (5.1)
(paper:596-599) that the cell bound of Proposition 5.3 (`prop:Jcells`, paper:672-702) uses.
`Gfun z x y n₁ n₂` is the sum with the areas `z = A₁₂`, `x = A₁`, `y = A₂` and the limits
`n₁`, `n₂`, so `GJ s t ρ` is `Gfun` at its own areas and limits (`GJ_eq_Gfun`, by definition).

* `Gfun_le`: the sum does not increase when an area grows and does not decrease when a limit
  grows (paper:695-698), for nonnegative areas and limits at most `2`. The proof sums by parts in
  the count of the common region (`Gfun_abel`) and uses that `Q(k, ·)` decreases for `k ≤ 2`
  (`poiCdf_anti`, from WP-T2's Poisson convolution `WP_T2.sum_pw_mul_poiCdf`).
* `Gfun_eq_polyR`: for limits in `{1, 2}` the sum is `e^{-(x + y + z)}` times a polynomial with
  nonnegative coefficients, `polyR`, written in the order of evaluation of the checker
  `TSPCheck.J.polyHi`.
* `Gfun_le_one`: the sum is at most `1`.
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N4

/-- The sum (5.1) (paper:596-599) as a function of the three areas `z = A₁₂`, `x = A₁`,
`y = A₂` and the two limits. -/
noncomputable def Gfun (z x y : ℝ) (n1 n2 : ℤ) : ℝ :=
  ∑ m ∈ Finset.range 3, pw z m * poiCdf (n1 - m) x * poiCdf (n2 - m) y

/-- `GJ` is the sum (5.1) at its areas and limits. -/
theorem GJ_eq_Gfun (s t ρ : ℝ) : GJ s t ρ = Gfun (lens s t ρ) (Real.pi * s ^ 2 - lens s t ρ)
    (Real.pi * t ^ 2 - lens s t ρ) (if ρ ≤ s then 1 else 2) (if ρ ≤ t then 1 else 2) := rfl

/-- `Q(k, A)` does not increase in `A ≥ 0` for `k ≤ 2` (paper:697-698): by the Poisson
convolution, `Q(k, A + d) = ∑_m pw d m · Q(k - m, A) ≤ Q(2, d) Q(k, A)`. -/
theorem poiCdf_anti {k : ℤ} (hk : k ≤ 2) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    poiCdf k B ≤ poiCdf k A := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ B = A + d := ⟨B - A, by linarith, by ring⟩
  rcases lt_trichotomy k 0 with h | h | h
  · have h0 : (k + 1).toNat = 0 := by omega
    simp [poiCdf, h0]
  · subst h
    rw [WP_T2.poiCdf_zero, WP_T2.poiCdf_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hk' : k = 1 ∨ k = 2 := by omega
    rw [← WP_T2.sum_pw_mul_poiCdf hk' A d]
    have h2 : poiCdf 2 d = ∑ m ∈ Finset.range 3, pw d m := by
      simp [poiCdf]
    calc ∑ m ∈ Finset.range 3, pw d m * poiCdf (k - m) A
        ≤ ∑ m ∈ Finset.range 3, pw d m * poiCdf k A := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact mul_le_mul_of_nonneg_left (WP_T2.poiCdf_mono hA (by omega))
            (WP_T2.pw_nonneg hd m)
      _ = poiCdf 2 d * poiCdf k A := by rw [h2, Finset.sum_mul]
      _ ≤ 1 * poiCdf k A :=
          mul_le_mul_of_nonneg_right (WP_T2.poiCdf_le_one hd 2) (WP_T2.poiCdf_nonneg hA k)
      _ = poiCdf k A := one_mul _

/-- Summation by parts of (5.1) in the count of the common region: with
`F_m = Q(n₁ - m, x) Q(n₂ - m, y)`, the sum is
`(F₀ - F₁) Q(0, z) + (F₁ - F₂) Q(1, z) + F₂ Q(2, z)`. -/
theorem Gfun_abel (z x y : ℝ) (n1 n2 : ℤ) :
    Gfun z x y n1 n2 =
      (poiCdf n1 x * poiCdf n2 y - poiCdf (n1 - 1) x * poiCdf (n2 - 1) y) * poiCdf 0 z +
      (poiCdf (n1 - 1) x * poiCdf (n2 - 1) y - poiCdf (n1 - 2) x * poiCdf (n2 - 2) y) *
        poiCdf 1 z +
      poiCdf (n1 - 2) x * poiCdf (n2 - 2) y * poiCdf 2 z := by
  have h0 : poiCdf 0 z = pw z 0 := by simp [poiCdf]
  have h1 : poiCdf 1 z = pw z 0 + pw z 1 := by simp [poiCdf, Finset.sum_range_succ]
  have h2 : poiCdf 2 z = pw z 0 + pw z 1 + pw z 2 := by simp [poiCdf, Finset.sum_range_succ]
  rw [h0, h1, h2, Gfun]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, sub_zero, zero_add]
  ring

/-- **Monotonicity of (5.1)** (proof of Proposition 5.3, paper:695-701): the sum does not
increase when one of the three areas grows and does not decrease when a limit grows, for limits
at most `2`. -/
theorem Gfun_le {z z' x x' y y' : ℝ} {n1 n1' n2 n2' : ℤ}
    (hz' : 0 ≤ z') (hz : z' ≤ z) (hx' : 0 ≤ x') (hx : x' ≤ x) (hy' : 0 ≤ y') (hy : y' ≤ y)
    (hn1 : n1 ≤ n1') (hn2 : n2 ≤ n2') (h1 : n1' ≤ 2) (h2 : n2' ≤ 2) :
    Gfun z x y n1 n2 ≤ Gfun z' x' y' n1' n2' := by
  have hz0 : 0 ≤ z := hz'.trans hz
  have hx0 : 0 ≤ x := hx'.trans hx
  have hy0 : 0 ≤ y := hy'.trans hy
  -- the limits
  have s1 : Gfun z x y n1 n2 ≤ Gfun z x y n1' n2' := by
    refine Finset.sum_le_sum fun m _ => ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (WP_T2.poiCdf_mono hx0 (by omega))
      (WP_T2.pw_nonneg hz0 m)) (WP_T2.poiCdf_mono hy0 (by omega)) (WP_T2.poiCdf_nonneg hy0 _)
      (mul_nonneg (WP_T2.pw_nonneg hz0 m) (WP_T2.poiCdf_nonneg hx0 _))
  -- the common area
  have s2 : Gfun z x y n1' n2' ≤ Gfun z' x y n1' n2' := by
    rw [Gfun_abel, Gfun_abel]
    have m1 := WP_T2.poiCdf_mono hx0 (show n1' - 1 ≤ n1' by omega)
    have m2 := WP_T2.poiCdf_mono hy0 (show n2' - 1 ≤ n2' by omega)
    have m3 := WP_T2.poiCdf_mono hx0 (show n1' - 2 ≤ n1' - 1 by omega)
    have m4 := WP_T2.poiCdf_mono hy0 (show n2' - 2 ≤ n2' - 1 by omega)
    have p1 := WP_T2.poiCdf_nonneg hx0 (n1' - 1)
    have p2 := WP_T2.poiCdf_nonneg hy0 (n2' - 1)
    have p3 := WP_T2.poiCdf_nonneg hx0 (n1' - 2)
    have p4 := WP_T2.poiCdf_nonneg hy0 (n2' - 2)
    have c1 : 0 ≤ poiCdf n1' x * poiCdf n2' y - poiCdf (n1' - 1) x * poiCdf (n2' - 1) y := by
      nlinarith [mul_le_mul m1 m2 p2 (p1.trans m1)]
    have c2 : 0 ≤ poiCdf (n1' - 1) x * poiCdf (n2' - 1) y -
        poiCdf (n1' - 2) x * poiCdf (n2' - 2) y := by
      nlinarith [mul_le_mul m3 m4 p4 (p3.trans m3)]
    have c3 : 0 ≤ poiCdf (n1' - 2) x * poiCdf (n2' - 2) y := mul_nonneg p3 p4
    have q0 := poiCdf_anti (k := 0) (by norm_num) hz' hz
    have q1 := poiCdf_anti (k := 1) (by norm_num) hz' hz
    have q2 := poiCdf_anti (k := 2) (by norm_num) hz' hz
    have := mul_le_mul_of_nonneg_left q0 c1
    have := mul_le_mul_of_nonneg_left q1 c2
    have := mul_le_mul_of_nonneg_left q2 c3
    linarith
  -- the two other areas
  have s3 : Gfun z' x y n1' n2' ≤ Gfun z' x' y' n1' n2' := by
    refine Finset.sum_le_sum fun m _ => ?_
    have a1 := poiCdf_anti (k := n1' - m) (by omega) hx' hx
    have a2 := poiCdf_anti (k := n2' - m) (by omega) hy' hy
    refine mul_le_mul (mul_le_mul_of_nonneg_left a1 (WP_T2.pw_nonneg hz' m)) a2
      (WP_T2.poiCdf_nonneg hy0 _)
      (mul_nonneg (WP_T2.pw_nonneg hz' m) (WP_T2.poiCdf_nonneg hx' _))
  exact s1.trans (s2.trans s3)

/-- The sum (5.1) is at most `1` for nonnegative areas and limits at most `2`. -/
theorem Gfun_le_one {z x y : ℝ} {n1 n2 : ℤ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : n1 ≤ 2) (h2 : n2 ≤ 2) : Gfun z x y n1 n2 ≤ 1 := by
  refine (Gfun_le le_rfl hz le_rfl hx le_rfl hy h1 h2 le_rfl le_rfl).trans ?_
  have e : Gfun 0 0 0 2 2 = 1 := by
    simp [Gfun, Finset.sum_range_succ, pw, poiCdf]
  exact e.le

/-- The polynomial factor of (5.1) for the limits `n₁ = 1` (`o1`) or `2` and `n₂ = 1` (`o2`) or
`2`, in the order of evaluation of `TSPCheck.J.polyHi`. -/
noncomputable def polyR (z x y : ℝ) (o1 o2 : Bool) : ℝ :=
  if o1 then
    if o2 then (1 + x) * (1 + y) + z
    else (1 + x) * (1 + y + y * y * (1 / 2)) + z * (1 + y)
  else
    if o2 then (1 + x + x * x * (1 / 2)) * (1 + y) + z * (1 + x)
    else (1 + x + x * x * (1 / 2)) * (1 + y + y * y * (1 / 2)) + z * ((1 + x) * (1 + y)) +
      z * z * (1 / 2)

/-- The polynomial factor is nonnegative for nonnegative areas. -/
theorem polyR_nonneg {z x y : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (o1 o2 : Bool) :
    0 ≤ polyR z x y o1 o2 := by
  cases o1 <;> cases o2 <;> simp only [polyR, Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- **The closed form of (5.1)** for the limits `1` and `2`: `e^{-(x + y + z)}` times the
polynomial factor. -/
theorem Gfun_eq_polyR (z x y : ℝ) (o1 o2 : Bool) :
    Gfun z x y (if o1 then 1 else 2) (if o2 then 1 else 2) =
      Real.exp (-(x + y + z)) * polyR z x y o1 o2 := by
  have e : Real.exp (-(x + y + z)) = Real.exp (-z) * Real.exp (-x) * Real.exp (-y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e]
  cases o1 <;> cases o2 <;>
    simp only [Gfun, polyR, Finset.sum_range_succ, Finset.sum_range_zero, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, sub_zero, sub_self,
      WP_T2.pw_zero, WP_T2.pw_one, WP_T2.pw_two] <;>
    norm_num [WP_T2.poiCdf_zero, WP_T2.poiCdf_one, WP_T2.poiCdf_two, WP_T2.poiCdf_neg_one] <;>
    ring

end WP_N4

end TSPConstant
