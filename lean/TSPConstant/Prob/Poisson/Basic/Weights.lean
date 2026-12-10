/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Triangle

/-!
# Poisson weights: closed forms, bounds and monotonicity in the means

Helper module of WP-P5a (`Prob/Poisson/Basic`, BLUEPRINT.md Section 4.1). It imports only the
torus-free interface modules `Limit/Pair` and `Limit/Triangle`, so that Stage 3 soundness proofs
(Proposition 5.3 `prop:Jcells` in `Cert/JSound`) can use it. It proves the facts about the frozen
Poisson weights `pw` and the cumulative function `poiCdf` of `Limit/Pair` (paper:594) that the
probability packages WP-P5b, WP-P5c and the term packages need:

* closed forms of `pw A k` and `poiCdf k A` for `k ≤ 3`, the product form `prod_pw`
  (`e^{-∑ a} ∏ a^c/c!`, the form of Lemmas 8.23 `lem:Gform` and 8.29 `lem:threedisks`) and its
  scaled form `prod_pw_mul_left`;
* bounds in `[0, 1]` and the law `hasSum_pw` of `Poi(A)`;
* the Poisson convolution `pw_add`, `poiCdf_add` (superposition of independent counts) and the
  two-region identities of Lemma 8.13(e),(f) (`lem:law3`): `sum_range_pw_mul_pw` and its cases
  `sum_range_two_pw_mul_pw`, `sum_range_three_pw_mul_pw` with `ups`, `ups3` of Proposition 8.15,
  and the monotonicity `ups_le_ups`, `ups3_le_ups3` of these factors;
* monotonicity in the mean: `sum_pw_mul_le_of_le` (the sum `∑_{m < N} P(Poi(A) = m) g(m)` of a
  nonnegative nonincreasing `g` does not increase in the mean), `poiCdf_anti`;
* the trinomial sum `poiTri` of (5.1) (Proposition 5.1 `prop:Jformula`) with `GJ_eq_poiTri`, its
  bounds and `poiTri_le_poiTri`: it does not increase in the three means and does not decrease in
  the two limits (paper:697-698), as Proposition 5.3 needs;
* Mathlib's Poisson law `poissonMeasure` on `ℕ` in terms of `pw` and `poiCdf`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

/-! ### The weights `pw` -/

/-- The Poisson weight `e^{-A} A^k / k!` is nonnegative for `A ≥ 0`. -/
theorem pw_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : 0 ≤ pw A k := by
  unfold pw
  positivity

/-- The Poisson weight is positive for `A > 0`. -/
theorem pw_pos {A : ℝ} (hA : 0 < A) (k : ℕ) : 0 < pw A k := by
  unfold pw
  positivity

/-- The Poisson weight of no point: `P(Poi(A) = 0) = e^{-A}`. -/
theorem pw_zero (A : ℝ) : pw A 0 = Real.exp (-A) := by
  simp [pw]

/-- The Poisson weight of one point. -/
theorem pw_one (A : ℝ) : pw A 1 = Real.exp (-A) * A := by
  simp [pw]

/-- The Poisson weight of two points. -/
theorem pw_two (A : ℝ) : pw A 2 = Real.exp (-A) * A ^ 2 / 2 := by
  simp [pw]

/-- The Poisson weight of three points. -/
theorem pw_three (A : ℝ) : pw A 3 = Real.exp (-A) * A ^ 3 / 6 := by
  simp [pw, Nat.factorial]

/-- The weights of the mean `0`: `1` for no point and `0` otherwise. -/
theorem pw_zero_left (k : ℕ) : pw 0 k = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp [pw]

/-- One more point: `pw A (k + 1) = pw A k · A / (k + 1)`. -/
theorem pw_succ (A : ℝ) (k : ℕ) : pw A (k + 1) = pw A k * A / (k + 1) := by
  unfold pw
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  have h' : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The weights of a nonnegative mean sum to `1` (the law of `Poi(A)`). -/
theorem hasSum_pw {A : ℝ} (hA : 0 ≤ A) : HasSum (fun k => pw A k) 1 := by
  exact ProbabilityTheory.hasSum_one_poissonMeasure ⟨A, hA⟩

/-- The weights of a nonnegative mean are summable. -/
theorem summable_pw {A : ℝ} (hA : 0 ≤ A) : Summable fun k => pw A k :=
  (hasSum_pw hA).summable

/-- The weights of a nonnegative mean have the sum `1`. -/
theorem tsum_pw {A : ℝ} (hA : 0 ≤ A) : ∑' k, pw A k = 1 :=
  (hasSum_pw hA).tsum_eq

/-- A finite sum of the weights of a nonnegative mean is at most `1`. -/
theorem sum_pw_le_one {A : ℝ} (hA : 0 ≤ A) (s : Finset ℕ) : ∑ k ∈ s, pw A k ≤ 1 :=
  sum_le_hasSum s (fun k _ => pw_nonneg hA k) (hasSum_pw hA)

/-- The Poisson weight of a nonnegative mean is at most `1`. -/
theorem pw_le_one {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : pw A k ≤ 1 := by
  simpa using sum_pw_le_one hA {k}

/-- The Poisson weight is continuous in the mean. -/
theorem continuous_pw (k : ℕ) : Continuous fun A : ℝ => pw A k := by
  unfold pw
  fun_prop

/-- **Poisson convolution** (the binomial theorem): `P(Poi(A + B) = k)` is the sum over `i ≤ k`
of `P(Poi(A) = i) P(Poi(B) = k - i)`. The identity holds for all real `A`, `B`. -/
theorem pw_add (A B : ℝ) (k : ℕ) :
    pw (A + B) k = ∑ i ∈ Finset.range (k + 1), pw A i * pw B (k - i) := by
  unfold pw
  rw [add_pow, neg_add, Real.exp_add, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℝ hik]
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The product of the weights of independent counts:
`∏ e^{-a_i} a_i^{c_i}/c_i! = e^{-∑ a_i} ∏ a_i^{c_i}/c_i!`. -/
theorem prod_pw {ι : Type*} (s : Finset ι) (a : ι → ℝ) (c : ι → ℕ) :
    ∏ i ∈ s, pw (a i) (c i) =
      Real.exp (-∑ i ∈ s, a i) * ∏ i ∈ s, a i ^ c i / ((c i).factorial : ℝ) := by
  unfold pw
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-- The product of the weights after scaling all means by `t` (the scaling `x ↦ D x` of the size
variable): `∏ pw (t a_i) c_i = e^{-t ∑ a_i} t^{∑ c_i} ∏ a_i^{c_i}/c_i!`. -/
theorem prod_pw_mul_left {ι : Type*} (s : Finset ι) (t : ℝ) (a : ι → ℝ) (c : ι → ℕ) :
    ∏ i ∈ s, pw (t * a i) (c i) =
      Real.exp (-(t * ∑ i ∈ s, a i)) * t ^ (∑ i ∈ s, c i) *
        ∏ i ∈ s, a i ^ c i / ((c i).factorial : ℝ) := by
  rw [prod_pw, ← Finset.mul_sum, mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow]
  ring

/-- The two-region identity of Lemma 8.13(e),(f) and Lemma 8.14 (`lem:law3`, `lem:pieces3`):
`k` points in the union of two disjoint regions with means `A` (inner) and `B` (outer), at most
`k - 1` of them in the inner region, has probability `e^{-(A+B)} ((A + B)^k - A^k)/k!`. -/
theorem sum_range_pw_mul_pw (A B : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, pw A i * pw B (k - i) =
      Real.exp (-(A + B)) * ((A + B) ^ k - A ^ k) / (k.factorial : ℝ) := by
  have h := pw_add A B k
  rw [Finset.sum_range_succ, Nat.sub_self, pw_zero] at h
  have h' : ∑ i ∈ Finset.range k, pw A i * pw B (k - i) =
      pw (A + B) k - pw A k * Real.exp (-B) := by
    rw [h]
    ring
  rw [h']
  unfold pw
  rw [neg_add, Real.exp_add]
  ring

/-- Lemma 8.13(e) (`lem:law3`): two points in the union of the regions with means `L` and `R`,
at most one of them in the region with mean `L`, has probability `e^{-(L+R)} Υ(L, R)` with
`Υ = ups L R = R(2L + R)/2` of Proposition 8.15. -/
theorem sum_range_two_pw_mul_pw (L R : ℝ) :
    ∑ i ∈ Finset.range 2, pw L i * pw R (2 - i) = Real.exp (-(L + R)) * ups L R := by
  rw [sum_range_pw_mul_pw]
  unfold ups
  simp only [Nat.factorial]
  ring

/-- Lemma 8.13(f) (`lem:law3`): three points in the union of the regions with means `L` and `R`,
at most two of them in the region with mean `L`, has probability `e^{-(L+R)} Υ'(L, R)` with
`Υ' = ups3 L R = R(3L² + 3LR + R²)/6` of Proposition 8.15. -/
theorem sum_range_three_pw_mul_pw (L R : ℝ) :
    ∑ i ∈ Finset.range 3, pw L i * pw R (3 - i) = Real.exp (-(L + R)) * ups3 L R := by
  rw [sum_range_pw_mul_pw]
  unfold ups3
  simp only [Nat.factorial]
  norm_num
  ring

/-- `Υ(L, R) = R(2L + R)/2` of Proposition 8.15 is nonnegative for `L, R ≥ 0`. -/
theorem ups_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ ups L R := by
  unfold ups
  positivity

/-- `Υ'(L, R) = R(3L² + 3LR + R²)/6` of Proposition 8.15 is nonnegative for `L, R ≥ 0`. -/
theorem ups3_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ ups3 L R := by
  unfold ups3
  positivity

/-- `Υ(L, R)` does not decrease in `L` and `R` on nonnegative arguments, so lower bounds of the
areas give a lower bound of the factor of Lemma 8.13(e). -/
theorem ups_le_ups {L R L' R' : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hLL' : L ≤ L') (hRR' : R ≤ R') :
    ups L R ≤ ups L' R' := by
  unfold ups
  nlinarith [mul_le_mul hRR' hLL' hL (hR.trans hRR'), mul_le_mul hRR' hRR' hR (hR.trans hRR')]

/-- `Υ'(L, R)` does not decrease in `L` and `R` on nonnegative arguments (Lemma 8.13(f)). -/
theorem ups3_le_ups3 {L R L' R' : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hLL' : L ≤ L')
    (hRR' : R ≤ R') : ups3 L R ≤ ups3 L' R' := by
  have h : ∀ x y : ℝ, ups3 x y = ((x + y) ^ 3 - x ^ 3) / 6 := fun x y => by unfold ups3; ring
  rw [h, h]
  have hL' : 0 ≤ L' := hL.trans hLL'
  have hR' : 0 ≤ R' := hR.trans hRR'
  -- `(x + y)^3 - x^3 = y (3x² + 3xy + y²)`, a product of nondecreasing nonnegative factors
  have e1 : (L + R) ^ 3 - L ^ 3 = R * (3 * L ^ 2 + 3 * L * R + R ^ 2) := by ring
  have e2 : (L' + R') ^ 3 - L' ^ 3 = R' * (3 * L' ^ 2 + 3 * L' * R' + R' ^ 2) := by ring
  rw [e1, e2]
  have hq : 3 * L ^ 2 + 3 * L * R + R ^ 2 ≤ 3 * L' ^ 2 + 3 * L' * R' + R' ^ 2 := by
    nlinarith [mul_le_mul hLL' hLL' hL hL', mul_le_mul hLL' hRR' hR hL',
      mul_le_mul hRR' hRR' hR hR']
  have hq0 : 0 ≤ 3 * L ^ 2 + 3 * L * R + R ^ 2 := by positivity
  have := mul_le_mul hRR' hq hq0 hR'
  linarith

/-! ### Monotonicity in the mean -/

/-- **Monotonicity in the mean.** If `g` is nonnegative and does not increase on `{0, …, N - 1}`,
then `∑_{m < N} P(Poi(A) = m) g(m)` does not increase in `A ≥ 0`. Proof: write
`Poi(A') = Poi(A) + Poi(A' - A)` (`pw_add`) and use `g(i + l) ≤ g(i)`. -/
theorem sum_pw_mul_le_of_le {A A' : ℝ} (hA : 0 ≤ A) (hAA' : A ≤ A') (N : ℕ) {g : ℕ → ℝ}
    (hg0 : ∀ m < N, 0 ≤ g m) (hg : ∀ m m', m ≤ m' → m' < N → g m' ≤ g m) :
    ∑ m ∈ Finset.range N, pw A' m * g m ≤ ∑ m ∈ Finset.range N, pw A m * g m := by
  set δ := A' - A with hδdef
  have hδ : 0 ≤ δ := sub_nonneg.mpr hAA'
  have hA' : A' = A + δ := by rw [hδdef]; ring
  calc ∑ m ∈ Finset.range N, pw A' m * g m
      = ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (m + 1), pw A i * pw δ (m - i) * g m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hA', pw_add, Finset.sum_mul]
    _ = ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico i N, pw A i * pw δ (m - i) * g m := by
        refine Finset.sum_comm' fun m i => ?_
        simp only [Finset.mem_range, Finset.mem_Ico]
        omega
    _ ≤ ∑ i ∈ Finset.range N, ∑ m ∈ Finset.Ico i N, pw A i * pw δ (m - i) * g i := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Ico] at hm
        exact mul_le_mul_of_nonneg_left (hg i m hm.1 hm.2)
          (mul_nonneg (pw_nonneg hA i) (pw_nonneg hδ _))
    _ = ∑ i ∈ Finset.range N, pw A i * g i *
          ∑ l ∈ Finset.range (N - i), pw δ l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Nat.add_sub_cancel_left]
        ring
    _ ≤ ∑ i ∈ Finset.range N, pw A i * g i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := sum_pw_le_one hδ (Finset.range (N - i))
        have h2 : 0 ≤ pw A i * g i :=
          mul_nonneg (pw_nonneg hA i) (hg0 i (Finset.mem_range.mp hi))
        calc pw A i * g i * ∑ l ∈ Finset.range (N - i), pw δ l ≤ pw A i * g i * 1 :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = pw A i * g i := mul_one _

/-! ### The cumulative function `poiCdf` -/

/-- `Q(k, A) = 0` for `k < 0` (paper:594). -/
theorem poiCdf_of_neg {k : ℤ} (hk : k < 0) (A : ℝ) : poiCdf k A = 0 := by
  have h : (k + 1).toNat = 0 := by omega
  unfold poiCdf
  rw [h, Finset.sum_range_zero]

/-- `Q(k, A)` for a natural number `k` is the sum of the weights of `0, …, k`. -/
theorem poiCdf_natCast (k : ℕ) (A : ℝ) :
    poiCdf k A = ∑ j ∈ Finset.range (k + 1), pw A j := by
  have h : ((k : ℤ) + 1).toNat = k + 1 := by omega
  unfold poiCdf
  rw [h]

/-- `Q(k, A) = P(Poi(A) ≤ k)` is nonnegative for `A ≥ 0`. -/
theorem poiCdf_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℤ) : 0 ≤ poiCdf k A :=
  Finset.sum_nonneg fun j _ => pw_nonneg hA j

/-- `Q(k, A) = P(Poi(A) ≤ k)` is at most `1` for `A ≥ 0`. -/
theorem poiCdf_le_one {A : ℝ} (hA : 0 ≤ A) (k : ℤ) : poiCdf k A ≤ 1 :=
  sum_pw_le_one hA _

/-- `Q(k, A)` does not decrease in `k` for `A ≥ 0` (paper:697-698). -/
theorem poiCdf_mono {A : ℝ} (hA : 0 ≤ A) {k k' : ℤ} (hk : k ≤ k') :
    poiCdf k A ≤ poiCdf k' A :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Int.toNat_le_toNat (by omega)))
    fun j _ _ => pw_nonneg hA j

/-- `Q(k, A)` is continuous in the mean `A`. -/
theorem continuous_poiCdf (k : ℤ) : Continuous fun A : ℝ => poiCdf k A := by
  unfold poiCdf
  exact continuous_finsetSum _ fun j _ => continuous_pw j

/-- `Q(-1, A) = 0` (paper:594). -/
theorem poiCdf_neg_one (A : ℝ) : poiCdf (-1) A = 0 :=
  poiCdf_of_neg (by norm_num) A

/-- `Q(0, A) = e^{-A}`, the void probability. -/
theorem poiCdf_zero (A : ℝ) : poiCdf 0 A = Real.exp (-A) := by
  simp [poiCdf, pw]

/-- `Q(1, A) = e^{-A} (1 + A)`. -/
theorem poiCdf_one (A : ℝ) : poiCdf 1 A = Real.exp (-A) * (1 + A) := by
  simp [poiCdf, pw, Finset.sum_range_succ]
  ring

/-- `Q(2, A) = e^{-A} (1 + A + A²/2)`. -/
theorem poiCdf_two (A : ℝ) : poiCdf 2 A = Real.exp (-A) * (1 + A + A ^ 2 / 2) := by
  simp [poiCdf, pw, Finset.sum_range_succ]
  ring

/-- `Q(3, A) = e^{-A} (1 + A + A²/2 + A³/6)`. -/
theorem poiCdf_three (A : ℝ) :
    poiCdf 3 A = Real.exp (-A) * (1 + A + A ^ 2 / 2 + A ^ 3 / 6) := by
  simp [poiCdf, pw, Finset.sum_range_succ, Nat.factorial]
  ring

/-- One more term: `Q(k + 1, A) = Q(k, A) + P(Poi(A) = k + 1)` for `k ≥ -1`. -/
theorem poiCdf_add_one {k : ℤ} (hk : -1 ≤ k) (A : ℝ) :
    poiCdf (k + 1) A = poiCdf k A + pw A (k + 1).toNat := by
  have h : (k + 1 + 1).toNat = (k + 1).toNat + 1 := by omega
  unfold poiCdf
  rw [h, Finset.sum_range_succ]

/-- **Monotonicity in the mean** (paper:697-698): `Q(k, A)` does not increase in `A ≥ 0`. -/
theorem poiCdf_anti {A A' : ℝ} (hA : 0 ≤ A) (hAA' : A ≤ A') (k : ℤ) :
    poiCdf k A' ≤ poiCdf k A := by
  have h := sum_pw_mul_le_of_le hA hAA' (k + 1).toNat (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simpa [poiCdf] using h

/-- `Q(k, ·)` is antitone on `[0, ∞)`. -/
theorem antitoneOn_poiCdf (k : ℤ) : AntitoneOn (fun A => poiCdf k A) (Ici 0) :=
  fun _ hA _ _ hAA' => poiCdf_anti hA hAA' k

/-- **Poisson convolution for the cumulative function**: for `k < N`,
`Q(k, A + B) = ∑_{m < N} P(Poi(B) = m) Q(k - m, A)`; the terms with `m > k` vanish. This
generalises WP-T2's `sum_pw_mul_poiCdf` (`k = 1, 2`, `N = 3`). -/
theorem poiCdf_add {k : ℤ} {N : ℕ} (hkN : k < N) (A B : ℝ) :
    poiCdf k (A + B) = ∑ m ∈ Finset.range N, pw B m * poiCdf (k - m) A := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [poiCdf_of_neg hk]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [poiCdf_of_neg (by omega), mul_zero]
  · obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hKN : K + 1 ≤ N := by omega
    have hsplit : ∑ m ∈ Finset.range N, pw B m * poiCdf ((K : ℤ) - m) A =
        ∑ m ∈ Finset.range (K + 1), pw B m * poiCdf ((K : ℤ) - m) A := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr hKN) fun m hm hmK => ?_
      have : K < m := by simp only [Finset.mem_range] at hm hmK; omega
      rw [poiCdf_of_neg (by omega), mul_zero]
    rw [hsplit, poiCdf_natCast]
    calc ∑ j ∈ Finset.range (K + 1), pw (A + B) j
        = ∑ j ∈ Finset.range (K + 1), ∑ m ∈ Finset.range (j + 1), pw B m * pw A (j - m) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm, pw_add]
      _ = ∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.Ico m (K + 1), pw B m * pw A (j - m) := by
          refine Finset.sum_comm' fun j m => ?_
          simp only [Finset.mem_range, Finset.mem_Ico]
          omega
      _ = ∑ m ∈ Finset.range (K + 1), pw B m * poiCdf ((K : ℤ) - m) A := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hcast : ((K : ℤ) - m) = ((K - m : ℕ) : ℤ) := by omega
          rw [hcast, poiCdf_natCast, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
            show K + 1 - m = K - m + 1 by omega]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Nat.add_sub_cancel_left]

/-- The probability of more than `k` points: `1 - Q(k, A) = ∑_{j > k} P(Poi(A) = j)`, which is
nonnegative for `A ≥ 0`. -/
theorem one_sub_poiCdf_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℤ) : 0 ≤ 1 - poiCdf k A :=
  sub_nonneg.mpr (poiCdf_le_one hA k)

/-! ### The trinomial sum (5.1) of Proposition 5.1 -/

/-- The sum (5.1) of Proposition 5.1 (`prop:Jformula`, paper:596-599) as a function of the limits
`n₁, n₂` and the three means: for independent Poisson counts `N₁, N₁₂, N₂` with means
`A₁, A₁₂, A₂` it is `P(N₁ + N₁₂ ≤ n₁, N₂ + N₁₂ ≤ n₂)` whenever `n₁ ≤ 2` or `n₂ ≤ 2`
(`poiVec_trinom` in `Prob/Poisson/Basic`). -/
def poiTri (n1 n2 : ℤ) (A1 A12 A2 : ℝ) : ℝ :=
  ∑ m ∈ Finset.range 3, pw A12 m * poiCdf (n1 - m) A1 * poiCdf (n2 - m) A2

/-- `G(s, t; ρ)` of (5.1) is the trinomial sum with the areas `πs² - Λ`, `Λ`, `πt² - Λ` of the
two disks and their lens, and the limits `2 - [ρ ≤ s]`, `2 - [ρ ≤ t]`. -/
theorem GJ_eq_poiTri (s t ρ : ℝ) :
    GJ s t ρ = poiTri (if ρ ≤ s then 1 else 2) (if ρ ≤ t then 1 else 2)
      (Real.pi * s ^ 2 - lens s t ρ) (lens s t ρ) (Real.pi * t ^ 2 - lens s t ρ) :=
  rfl

/-- The three terms of the trinomial sum. -/
theorem poiTri_eq (n1 n2 : ℤ) (A1 A12 A2 : ℝ) :
    poiTri n1 n2 A1 A12 A2 =
      Real.exp (-A12) * poiCdf n1 A1 * poiCdf n2 A2 +
        Real.exp (-A12) * A12 * poiCdf (n1 - 1) A1 * poiCdf (n2 - 1) A2 +
        Real.exp (-A12) * A12 ^ 2 / 2 * poiCdf (n1 - 2) A1 * poiCdf (n2 - 2) A2 := by
  simp only [poiTri, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    sub_zero, Nat.cast_one, Nat.cast_ofNat, pw_zero, pw_one, pw_two]

/-- The trinomial sum is nonnegative for nonnegative means. -/
theorem poiTri_nonneg {A1 A12 A2 : ℝ} (h1 : 0 ≤ A1) (h12 : 0 ≤ A12) (h2 : 0 ≤ A2) (n1 n2 : ℤ) :
    0 ≤ poiTri n1 n2 A1 A12 A2 :=
  Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (pw_nonneg h12 m) (poiCdf_nonneg h1 _)) (poiCdf_nonneg h2 _)

/-- The trinomial sum is at most the probability `Q(n₁, A₁ + A₁₂)` of at most `n₁` points in the
first disk, for `n₁ < 3`. -/
theorem poiTri_le_poiCdf_left {A1 A12 A2 : ℝ} (h1 : 0 ≤ A1) (h12 : 0 ≤ A12) (h2 : 0 ≤ A2)
    {n1 : ℤ} (hn1 : n1 < 3) (n2 : ℤ) :
    poiTri n1 n2 A1 A12 A2 ≤ poiCdf n1 (A1 + A12) := by
  rw [poiCdf_add (N := 3) (by exact_mod_cast hn1)]
  refine Finset.sum_le_sum fun m _ => ?_
  calc pw A12 m * poiCdf (n1 - m) A1 * poiCdf (n2 - m) A2
      ≤ pw A12 m * poiCdf (n1 - m) A1 * 1 :=
        mul_le_mul_of_nonneg_left (poiCdf_le_one h2 _)
          (mul_nonneg (pw_nonneg h12 m) (poiCdf_nonneg h1 _))
    _ = pw A12 m * poiCdf (n1 - m) A1 := mul_one _

/-- The trinomial sum is at most the probability `Q(n₂, A₂ + A₁₂)` of at most `n₂` points in the
second disk, for `n₂ < 3`. -/
theorem poiTri_le_poiCdf_right {A1 A12 A2 : ℝ} (h1 : 0 ≤ A1) (h12 : 0 ≤ A12) (h2 : 0 ≤ A2)
    (n1 : ℤ) {n2 : ℤ} (hn2 : n2 < 3) :
    poiTri n1 n2 A1 A12 A2 ≤ poiCdf n2 (A2 + A12) := by
  rw [poiCdf_add (N := 3) (by exact_mod_cast hn2)]
  refine Finset.sum_le_sum fun m _ => ?_
  calc pw A12 m * poiCdf (n1 - m) A1 * poiCdf (n2 - m) A2
      ≤ pw A12 m * 1 * poiCdf (n2 - m) A2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (poiCdf_le_one h1 _) (pw_nonneg h12 m))
          (poiCdf_nonneg h2 _)
    _ = pw A12 m * poiCdf (n2 - m) A2 := by rw [mul_one]

/-- The trinomial sum is at most `1` for nonnegative means. -/
theorem poiTri_le_one {A1 A12 A2 : ℝ} (h1 : 0 ≤ A1) (h12 : 0 ≤ A12) (h2 : 0 ≤ A2) (n1 n2 : ℤ) :
    poiTri n1 n2 A1 A12 A2 ≤ 1 := by
  calc poiTri n1 n2 A1 A12 A2 ≤ ∑ m ∈ Finset.range 3, pw A12 m := by
        refine Finset.sum_le_sum fun m _ => ?_
        calc pw A12 m * poiCdf (n1 - m) A1 * poiCdf (n2 - m) A2 ≤ pw A12 m * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (poiCdf_le_one h1 _) (pw_nonneg h12 m))
                (poiCdf_le_one h2 _) (poiCdf_nonneg h2 _)
                (mul_nonneg (pw_nonneg h12 m) zero_le_one)
          _ = pw A12 m := by ring
    _ ≤ 1 := sum_pw_le_one h12 _

/-- **Monotonicity of the trinomial sum** (paper:697-698, used by Proposition 5.3 `prop:Jcells`):
it does not increase when one of the three means grows and does not decrease when `n₁` or `n₂`
grows. -/
theorem poiTri_le_poiTri {n1 n2 n1' n2' : ℤ} {A1 A12 A2 A1' A12' A2' : ℝ}
    (h1 : 0 ≤ A1) (h12 : 0 ≤ A12) (h2 : 0 ≤ A2)
    (h1' : A1 ≤ A1') (h12' : A12 ≤ A12') (h2' : A2 ≤ A2') (hn1 : n1' ≤ n1) (hn2 : n2' ≤ n2) :
    poiTri n1' n2' A1' A12' A2' ≤ poiTri n1 n2 A1 A12 A2 := by
  have hA1' : 0 ≤ A1' := h1.trans h1'
  have hA2' : 0 ≤ A2' := h2.trans h2'
  calc poiTri n1' n2' A1' A12' A2'
      = ∑ m ∈ Finset.range 3, pw A12' m * (poiCdf (n1' - m) A1' * poiCdf (n2' - m) A2') := by
        simp only [poiTri, mul_assoc]
    _ ≤ ∑ m ∈ Finset.range 3, pw A12 m * (poiCdf (n1' - m) A1' * poiCdf (n2' - m) A2') := by
        refine sum_pw_mul_le_of_le h12 h12' 3 (fun m _ => ?_) fun m m' hmm' _ => ?_
        · exact mul_nonneg (poiCdf_nonneg hA1' _) (poiCdf_nonneg hA2' _)
        · exact mul_le_mul (poiCdf_mono hA1' (by omega)) (poiCdf_mono hA2' (by omega))
            (poiCdf_nonneg hA2' _) (poiCdf_nonneg hA1' _)
    _ ≤ ∑ m ∈ Finset.range 3, pw A12 m * (poiCdf (n1 - m) A1 * poiCdf (n2 - m) A2) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg h12 m)
        exact mul_le_mul
          ((poiCdf_anti h1 h1' _).trans (poiCdf_mono h1 (by omega)))
          ((poiCdf_anti h2 h2' _).trans (poiCdf_mono h2 (by omega)))
          (poiCdf_nonneg hA2' _) (poiCdf_nonneg h1 _)
    _ = poiTri n1 n2 A1 A12 A2 := by
        simp only [poiTri, mul_assoc]

/-- The trinomial sum is continuous in the three means. -/
theorem continuous_poiTri (n1 n2 : ℤ) :
    Continuous fun x : ℝ × ℝ × ℝ => poiTri n1 n2 x.1 x.2.1 x.2.2 := by
  unfold poiTri
  refine continuous_finsetSum _ fun m _ => ?_
  exact (((continuous_pw m).comp (continuous_fst.comp continuous_snd)).mul
    ((continuous_poiCdf _).comp continuous_fst)).mul
    ((continuous_poiCdf _).comp (continuous_snd.comp continuous_snd))

/-! ### The Poisson law on `ℕ` -/

open ProbabilityTheory in
/-- `P(Poi(r) = k) = pw r k`. -/
theorem poissonMeasure_singleton_eq (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r {k} = ENNReal.ofReal (pw r k) :=
  poissonMeasure_singleton r k

open ProbabilityTheory in
/-- The void probability `P(Poi(r) = 0) = e^{-r}`. -/
theorem poissonMeasure_zero (r : ℝ≥0) :
    poissonMeasure r {0} = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  rw [poissonMeasure_singleton_eq, pw_zero]

open ProbabilityTheory in
/-- The law of `Poi(r)` on a finite set. -/
theorem poissonMeasure_finset (r : ℝ≥0) (S : Finset ℕ) :
    poissonMeasure r ↑S = ENNReal.ofReal (∑ k ∈ S, pw r k) := by
  rw [← sum_measure_singleton,
    ENNReal.ofReal_sum_of_nonneg fun k _ => pw_nonneg (NNReal.coe_nonneg r) k]
  exact Finset.sum_congr rfl fun k _ => poissonMeasure_singleton_eq r k

open ProbabilityTheory in
/-- `P(Poi(r) ≤ k) = Q(k, r)` for an integer `k`; the set is empty for `k < 0`. -/
theorem poissonMeasure_le (r : ℝ≥0) (k : ℤ) :
    poissonMeasure r {j : ℕ | (j : ℤ) ≤ k} = ENNReal.ofReal (poiCdf k r) := by
  have hset : {j : ℕ | (j : ℤ) ≤ k} = ↑(Finset.range (k + 1).toNat) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    omega
  rw [hset, poissonMeasure_finset]
  rfl

open ProbabilityTheory in
/-- `P(Poi(r) ≤ k) = Q(k, r)` for a natural number `k`. -/
theorem poissonMeasure_Iic (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r (Iic k) = ENNReal.ofReal (poiCdf k r) := by
  rw [← poissonMeasure_le r k]
  congr 1
  ext j
  simp

open ProbabilityTheory in
/-- `P(Poi(r) > k) = 1 - Q(k, r)` for an integer `k`. -/
theorem poissonMeasure_gt (r : ℝ≥0) (k : ℤ) :
    poissonMeasure r {j : ℕ | k < (j : ℤ)} = ENNReal.ofReal (1 - poiCdf k r) := by
  have hc : {j : ℕ | k < (j : ℤ)} = {j : ℕ | (j : ℤ) ≤ k}ᶜ := by
    ext j
    simp
  rw [hc, prob_compl_eq_one_sub (Set.to_countable _).measurableSet, poissonMeasure_le,
    ENNReal.ofReal_sub _ (poiCdf_nonneg (NNReal.coe_nonneg r) k), ENNReal.ofReal_one]

open ProbabilityTheory in
/-- `P(Poi(r) > k) = 1 - Q(k, r)` for a natural number `k`. -/
theorem poissonMeasure_Ioi (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r (Ioi k) = ENNReal.ofReal (1 - poiCdf k r) := by
  rw [← poissonMeasure_gt r k]
  congr 1
  ext j
  simp

open ProbabilityTheory in
/-- `P(Poi(r) ≥ k + 1) = 1 - Q(k, r)`. -/
theorem poissonMeasure_Ici_succ (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r (Ici (k + 1)) = ENNReal.ofReal (1 - poiCdf k r) := by
  rw [← poissonMeasure_Ioi r k]
  rfl

open ProbabilityTheory in
/-- At least one point: `P(Poi(r) ≥ 1) = 1 - e^{-r}`. -/
theorem poissonMeasure_Ici_one (r : ℝ≥0) :
    poissonMeasure r (Ici 1) = ENNReal.ofReal (1 - Real.exp (-(r : ℝ))) := by
  have h := poissonMeasure_Ici_succ r 0
  rw [zero_add, Nat.cast_zero, poiCdf_zero] at h
  exact h

/-! #### Real forms of the Poisson law -/

open ProbabilityTheory in
/-- The real form of `poissonMeasure_singleton_eq`: `P(Poi(r) = k) = pw r k`. -/
theorem poissonMeasure_singleton_toReal (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r {k}).toReal = pw r k := by
  rw [poissonMeasure_singleton_eq, ENNReal.toReal_ofReal (pw_nonneg (NNReal.coe_nonneg r) k)]

open ProbabilityTheory in
/-- The real form of `poissonMeasure_le`: `P(Poi(r) ≤ k) = Q(k, r)`. -/
theorem poissonMeasure_le_toReal (r : ℝ≥0) (k : ℤ) :
    (poissonMeasure r {j : ℕ | (j : ℤ) ≤ k}).toReal = poiCdf k r := by
  rw [poissonMeasure_le, ENNReal.toReal_ofReal (poiCdf_nonneg (NNReal.coe_nonneg r) k)]

open ProbabilityTheory in
/-- The real form of `poissonMeasure_Iic`. -/
theorem poissonMeasure_Iic_toReal (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r (Iic k)).toReal = poiCdf k r := by
  rw [poissonMeasure_Iic, ENNReal.toReal_ofReal (poiCdf_nonneg (NNReal.coe_nonneg r) k)]

open ProbabilityTheory in
/-- The real form of `poissonMeasure_gt`: `P(Poi(r) > k) = 1 - Q(k, r)`. -/
theorem poissonMeasure_gt_toReal (r : ℝ≥0) (k : ℤ) :
    (poissonMeasure r {j : ℕ | k < (j : ℤ)}).toReal = 1 - poiCdf k r := by
  rw [poissonMeasure_gt, ENNReal.toReal_ofReal (one_sub_poiCdf_nonneg (NNReal.coe_nonneg r) k)]

open ProbabilityTheory in
/-- The real form of `poissonMeasure_Ici_succ`: `P(Poi(r) ≥ k + 1) = 1 - Q(k, r)`. -/
theorem poissonMeasure_Ici_succ_toReal (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r (Ici (k + 1))).toReal = 1 - poiCdf k r := by
  rw [poissonMeasure_Ici_succ,
    ENNReal.toReal_ofReal (one_sub_poiCdf_nonneg (NNReal.coe_nonneg r) k)]

end

end TSPConstant
