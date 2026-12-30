/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Model

/-!
# Lemma O3: the Harris loss as a sum of nonnegative products of one-mean factors

Statement O3 of `lean_lower2/PLAN.md` Section 3.3 (Lemma O3 of `gap2/overlap/DESIGN_OVERLAP.md`,
Section 4.6 of the proof note), exact form. The interval form (Corollary O3) is in
`Overlap/HarrisLossBox.lean`.

With `Φ(ν) = PhiNu K m₂ m₃ A a₂ a₃ U ν₂ ν₃ ν₂₃` (means `A - |ν|, ν₂, ν₃, ν₂₃, a₂ - ν₂, a₃ - ν₃,
U - ν₂₃`) and `ν₂ + ν₃ + ν₂₃ ≤ A`, `ν₂ ≤ a₂`, `ν₃ ≤ a₃`, `ν₂₃ ≤ U`:

`Φ(0) - Φ(ν) = T₁ + T₂ + T₃` (`harris_loss`), where (`T1`, `T2`, `T3`) each step is the exact
remainder of Lemma O1 for one atom:
* `T₁ = ∑_{w < w'} p_{ν₂}(w) p_{ν₂}(w') P(K - w' < X₁ ≤ K - w) ∑_{y=w}^{w'-1} v₁₀(m₂ - y, m₃)`,
  `X₁ ~ Po(A - ν₂)`, `v` at means `(a₂ - ν₂, a₃, U)`;
* `T₂ = E_{S₂}[…]` with `X₂ ~ Po(A - ν₂ - ν₃)` and `v₀₁(m₂ - S₂, m₃ - y)` at `(a₂ - ν₂, a₃ - ν₃, U)`;
* `T₃ = E_{S₂,S₃}[…]` with `X₃ ~ Po(A - |ν|)` and `(v₁₀ + v₀₁ + v₁₁)(m₂ - S₂ - y, m₃ - S₃ - y)` at
  `(a₂ - ν₂, a₃ - ν₃, U - ν₂₃)`.

The factorizations `phi2_sub` (`φ(w) - φ(w') = P(c - w' < X ≤ c - w)`, `rangeP`) and `psi2_sub`,
`psi3_sub`, `psi23_sub` (telescoping of `J`, `v₁₀ = P(Y = m₂ - 1, Y' ≥ m₃)`,
`v₀₁ = P(Y ≥ m₂, Y' = m₃ - 1)`, `v₁₁ = P(Y = m₂ - 1, Y' = m₃ - 1)`) give the product form of each
summand; `v10_eq_sum`, `v01_eq_sum`, `v11_eq_sum` write the `v`'s as finite sums of products of
one-mean factors.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-! ### Range probabilities and the pivotal masses `v` -/

/-- `P(l ≤ Po(μ) ≤ h) = ∑_{n = l}^{h} p_μ(n)` (masses at negative `n` are `0`). -/
def rangeP (μ : ℝ≥0) (l h : ℤ) : ℝ := ∑ i ∈ Finset.range (h + 1 - l).toNat, pmassZ μ (l + i)

theorem rangeP_nonneg (μ : ℝ≥0) (l h : ℤ) : 0 ≤ rangeP μ l h :=
  Finset.sum_nonneg fun _ _ => pmassZ_nonneg μ _

theorem cdf_sub_cdf_eq_sum (μ : ℝ≥0) (l : ℤ) (n : ℕ) :
    cdf μ (l - 1 + n) - cdf μ (l - 1) = ∑ i ∈ Finset.range n, pmassZ μ (l + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := cdf_sub_cdf_pred μ (l + n)
    rw [show l + (n : ℤ) - 1 = l - 1 + n by ring] at h
    rw [show l - 1 + ((n + 1 : ℕ) : ℤ) = l + n by push_cast; ring]
    linarith

/-- `P(Po(μ) ≤ h) - P(Po(μ) ≤ l - 1) = P(l ≤ Po(μ) ≤ h)`. -/
theorem cdf_sub_cdf_eq_rangeP (μ : ℝ≥0) {l h : ℤ} (hlh : l ≤ h + 1) :
    cdf μ h - cdf μ (l - 1) = rangeP μ l h := by
  unfold rangeP
  rw [← cdf_sub_cdf_eq_sum]
  congr 2
  omega

/-- `v₁₀(m₂, m₃) = J(m₂ - 1, m₃) - J(m₂, m₃) = P(Y = m₂ - 1, Y' ≥ m₃)`. -/
def v10 (a b s : ℝ≥0) (m2 m3 : ℤ) : ℝ := Jf a b s (m2 - 1) m3 - Jf a b s m2 m3

/-- `v₀₁(m₂, m₃) = J(m₂, m₃ - 1) - J(m₂, m₃) = P(Y ≥ m₂, Y' = m₃ - 1)`. -/
def v01 (a b s : ℝ≥0) (m2 m3 : ℤ) : ℝ := Jf a b s m2 (m3 - 1) - Jf a b s m2 m3

/-- `v₁₁(m₂, m₃) = P(Y = m₂ - 1, Y' = m₃ - 1)`. -/
def v11 (a b s : ℝ≥0) (m2 m3 : ℤ) : ℝ :=
  ∫ y, pmassZ a (m2 - 1 - y) * pmassZ b (m3 - 1 - y) ∂poissonMeasure s

theorem abs_pmassZ_le (μ : ℝ≥0) (k : ℤ) : |pmassZ μ k| ≤ 1 := by
  rw [abs_of_nonneg (pmassZ_nonneg μ k)]; exact pmassZ_le_one μ k

theorem abs_pmassZ_mul_sf_le (a b : ℝ≥0) (k m : ℤ) : |pmassZ a k * sf b m| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (abs_pmassZ_le a k) (abs_nonneg _) (abs_sf_le b m)

theorem abs_sf_mul_pmassZ_le (a b : ℝ≥0) (m k : ℤ) : |sf a m * pmassZ b k| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (abs_sf_le a m) (abs_nonneg _) (abs_pmassZ_le b k)

theorem abs_pmassZ_mul_pmassZ_le (a b : ℝ≥0) (k k' : ℤ) : |pmassZ a k * pmassZ b k'| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (abs_pmassZ_le a k) (abs_nonneg _) (abs_pmassZ_le b k')

theorem v10_eq_int (a b s : ℝ≥0) (m2 m3 : ℤ) :
    v10 a b s m2 m3 = ∫ y, pmassZ a (m2 - 1 - y) * sf b (m3 - y) ∂poissonMeasure s := by
  unfold v10 Jf
  rw [← integral_sub_bdd (fun y => abs_sf_mul_sf_le a b _ _) (fun y => abs_sf_mul_sf_le a b _ _)]
  congr 1; funext y
  rw [← sub_mul, ← sf_sub_sf_succ a (m2 - 1 - y)]
  congr 3; ring

theorem v01_eq_int (a b s : ℝ≥0) (m2 m3 : ℤ) :
    v01 a b s m2 m3 = ∫ y, sf a (m2 - y) * pmassZ b (m3 - 1 - y) ∂poissonMeasure s := by
  unfold v01 Jf
  rw [← integral_sub_bdd (fun y => abs_sf_mul_sf_le a b _ _) (fun y => abs_sf_mul_sf_le a b _ _)]
  congr 1; funext y
  rw [← mul_sub, ← sf_sub_sf_succ b (m3 - 1 - y)]
  congr 3; ring

theorem v10_nonneg (a b s : ℝ≥0) (m2 m3 : ℤ) : 0 ≤ v10 a b s m2 m3 := by
  rw [v10_eq_int]
  exact integral_nonneg fun y => mul_nonneg (pmassZ_nonneg a _) (sf_nonneg b _)

theorem v01_nonneg (a b s : ℝ≥0) (m2 m3 : ℤ) : 0 ≤ v01 a b s m2 m3 := by
  rw [v01_eq_int]
  exact integral_nonneg fun y => mul_nonneg (sf_nonneg a _) (pmassZ_nonneg b _)

theorem v11_nonneg (a b s : ℝ≥0) (m2 m3 : ℤ) : 0 ≤ v11 a b s m2 m3 :=
  integral_nonneg fun y => mul_nonneg (pmassZ_nonneg a _) (pmassZ_nonneg b _)

/-- `v₁₀(m₂, m₃ - 1) = v₁₀(m₂, m₃) + v₁₁(m₂, m₃)`. -/
theorem v10_pred (a b s : ℝ≥0) (m2 m3 : ℤ) :
    v10 a b s m2 (m3 - 1) = v10 a b s m2 m3 + v11 a b s m2 m3 := by
  rw [v10_eq_int, v10_eq_int, v11, ← integral_add_bdd (fun y => abs_pmassZ_mul_sf_le a b _ _)
    (fun y => abs_pmassZ_mul_pmassZ_le a b _ _)]
  congr 1; funext y
  rw [← mul_add, ← sf_sub_sf_succ b (m3 - 1 - y)]
  rw [show m3 - 1 - (y : ℤ) + 1 = m3 - y by ring]
  ring

/-- **Telescoping of `J`** (vp_poisson docstring): `J(m₂ - 1, m₃ - 1) - J(m₂, m₃) =
v₁₀ + v₀₁ + v₁₁`. -/
theorem Jf_pred_pred (a b s : ℝ≥0) (m2 m3 : ℤ) :
    Jf a b s (m2 - 1) (m3 - 1) - Jf a b s m2 m3 =
      v10 a b s m2 m3 + v01 a b s m2 m3 + v11 a b s m2 m3 := by
  have h1 := v10_pred a b s m2 m3
  simp only [v10, v01] at h1 ⊢
  linarith

/-- `J(m₂ - n, m₃) - J(m₂, m₃) = ∑_{i < n} v₁₀(m₂ - i, m₃)`. -/
theorem Jf_sub_tele10 (a b s : ℝ≥0) (m2 m3 : ℤ) (n : ℕ) :
    Jf a b s (m2 - n) m3 - Jf a b s m2 m3 = ∑ i ∈ Finset.range n, v10 a b s (m2 - i) m3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, v10]
    push_cast
    rw [show m2 - ((n : ℤ) + 1) = m2 - n - 1 by ring]
    ring

theorem Jf_sub_tele01 (a b s : ℝ≥0) (m2 m3 : ℤ) (n : ℕ) :
    Jf a b s m2 (m3 - n) - Jf a b s m2 m3 = ∑ i ∈ Finset.range n, v01 a b s m2 (m3 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, v01]
    push_cast
    rw [show m3 - ((n : ℤ) + 1) = m3 - n - 1 by ring]
    ring

theorem Jf_sub_tele11 (a b s : ℝ≥0) (m2 m3 : ℤ) (n : ℕ) :
    Jf a b s (m2 - n) (m3 - n) - Jf a b s m2 m3 = ∑ i ∈ Finset.range n,
      (v10 a b s (m2 - i) (m3 - i) + v01 a b s (m2 - i) (m3 - i) + v11 a b s (m2 - i) (m3 - i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← Jf_pred_pred]
    push_cast
    rw [show m2 - ((n : ℤ) + 1) = m2 - n - 1 by ring, show m3 - ((n : ℤ) + 1) = m3 - n - 1 by ring]
    ring

/-! ### The factors of one summand -/

/-- `φ(w) - φ(w') = P(c - w' < X ≤ c - w)` for the `X` side, `c = K - j₂ - j₃ - j₂₃`. -/
theorem phi2_sub (K : ℤ) (xo : ℝ≥0) (j2 j3 j23 : ℕ) {w w' : ℕ} (h : w ≤ w') :
    phi2 K xo j2 j3 j23 w - phi2 K xo j2 j3 j23 w' =
      rangeP xo (K - j2 - j3 - j23 - w' + 1) (K - j2 - j3 - j23 - w) := by
  unfold phi2
  rw [← cdf_sub_cdf_eq_rangeP xo (by have := Int.ofNat_le.2 h; omega)]
  congr 2; ring

theorem sum_Ico_eq (f : ℕ → ℝ) {w w' : ℕ} (h : w ≤ w') :
    ∑ y ∈ Finset.Ico w w', f y = ∑ i ∈ Finset.range (w' - w), f (w + i) :=
  Finset.sum_Ico_eq_sum_range f w w'

/-- `ψ(w') - ψ(w) = ∑_{y=w}^{w'-1} v₁₀(m₂' - y, m₃')` (atom `X ∩ B₂ \ B₃`). -/
theorem psi2_sub (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) {w w' : ℕ} (h : w ≤ w') :
    psi2 m2 m3 ya yb ys j2 j3 j23 w' - psi2 m2 m3 ya yb ys j2 j3 j23 w =
      ∑ y ∈ Finset.Ico w w', v10 ya yb ys (m2 - j2 - j23 - y) (m3 - j3 - j23) := by
  unfold psi2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_Ico_eq _ h, Nat.add_sub_cancel_left]
  have := Jf_sub_tele10 ya yb ys (m2 - j2 - j23 - w) (m3 - j3 - j23) n
  push_cast at this ⊢
  rw [show m2 - j2 - j23 - ((w : ℤ) + n) = m2 - j2 - j23 - w - n by ring, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ring

/-- `ψ(w') - ψ(w) = ∑_{y=w}^{w'-1} v₀₁(m₂', m₃' - y)` (atom `X ∩ B₃ \ B₂`). -/
theorem psi3_sub (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) {w w' : ℕ} (h : w ≤ w') :
    psi3 m2 m3 ya yb ys j2 j3 j23 w' - psi3 m2 m3 ya yb ys j2 j3 j23 w =
      ∑ y ∈ Finset.Ico w w', v01 ya yb ys (m2 - j2 - j23) (m3 - j3 - j23 - y) := by
  unfold psi3
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_Ico_eq _ h, Nat.add_sub_cancel_left]
  have := Jf_sub_tele01 ya yb ys (m2 - j2 - j23) (m3 - j3 - j23 - w) n
  push_cast at this ⊢
  rw [show m3 - j3 - j23 - ((w : ℤ) + n) = m3 - j3 - j23 - w - n by ring, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ring

/-- `ψ(w') - ψ(w) = ∑_{y=w}^{w'-1} (v₁₀ + v₀₁ + v₁₁)(m₂' - y, m₃' - y)` (atom `X ∩ B₂ ∩ B₃`). -/
theorem psi23_sub (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) {w w' : ℕ} (h : w ≤ w') :
    psi23 m2 m3 ya yb ys j2 j3 j23 w' - psi23 m2 m3 ya yb ys j2 j3 j23 w =
      ∑ y ∈ Finset.Ico w w', (v10 ya yb ys (m2 - j2 - j23 - y) (m3 - j3 - j23 - y) +
        v01 ya yb ys (m2 - j2 - j23 - y) (m3 - j3 - j23 - y) +
        v11 ya yb ys (m2 - j2 - j23 - y) (m3 - j3 - j23 - y)) := by
  unfold psi23
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_Ico_eq _ h, Nat.add_sub_cancel_left]
  have := Jf_sub_tele11 ya yb ys (m2 - j2 - j23 - w) (m3 - j3 - j23 - w) n
  push_cast at this ⊢
  rw [show m2 - j2 - j23 - ((w : ℤ) + n) = m2 - j2 - j23 - w - n by ring,
    show m3 - j3 - j23 - ((w : ℤ) + n) = m3 - j3 - j23 - w - n by ring, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m2 - j2 - j23 - (w : ℤ) - i = m2 - j2 - j23 - ((w : ℤ) + i) by ring,
    show m3 - j3 - j23 - (w : ℤ) - i = m3 - j3 - j23 - ((w : ℤ) + i) by ring]

/-! ### The three steps and Lemma O3 -/

/-- Step 1 of Lemma O3 (atom `X ∩ B₂ \ B₃`). -/
def T1 (K m2 m3 : ℤ) (A a2 a3 U ν2 : ℝ≥0) : ℝ :=
  chebRem ν2 (phi2 K (A - ν2) 0 0 0) (psi2 m2 m3 (a2 - ν2) a3 U 0 0 0)

/-- Step 2 of Lemma O3 (atom `X ∩ B₃ \ B₂`), averaged over `S₂ ~ Po(ν₂)`. -/
def T2 (K m2 m3 : ℤ) (A a2 a3 U ν2 ν3 : ℝ≥0) : ℝ :=
  ∫ j, chebRem ν3 (phi2 K (A - ν2 - ν3) j 0 0) (psi3 m2 m3 (a2 - ν2) (a3 - ν3) U j 0 0)
    ∂poissonMeasure ν2

/-- Step 3 of Lemma O3 (atom `X ∩ B₂ ∩ B₃`), averaged over `S₂ ~ Po(ν₂)`, `S₃ ~ Po(ν₃)`. -/
def T3 (K m2 m3 : ℤ) (A a2 a3 U ν2 ν3 ν23 : ℝ≥0) : ℝ :=
  ∫ j2, ∫ j3, chebRem ν23 (phi2 K (A - ν2 - ν3 - ν23) j2 j3 0)
    (psi23 m2 m3 (a2 - ν2) (a3 - ν3) (U - ν23) j2 j3 0) ∂poissonMeasure ν3 ∂poissonMeasure ν2

theorem T1_nonneg (K m2 m3 : ℤ) (A a2 a3 U ν2 : ℝ≥0) : 0 ≤ T1 K m2 m3 A a2 a3 U ν2 :=
  chebRem_nonneg _ (phi2_anti _ _ _ _ _) (psi2_mono _ _ _ _ _ _ _ _)

theorem T2_nonneg (K m2 m3 : ℤ) (A a2 a3 U ν2 ν3 : ℝ≥0) : 0 ≤ T2 K m2 m3 A a2 a3 U ν2 ν3 :=
  integral_nonneg fun _ => chebRem_nonneg _ (phi2_anti _ _ _ _ _) (psi3_mono _ _ _ _ _ _ _ _)

theorem T3_nonneg (K m2 m3 : ℤ) (A a2 a3 U ν2 ν3 ν23 : ℝ≥0) :
    0 ≤ T3 K m2 m3 A a2 a3 U ν2 ν3 ν23 :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    chebRem_nonneg _ (phi2_anti _ _ _ _ _) (psi23_mono _ _ _ _ _ _ _ _)

/-- **Lemma O3 (exact form)**: `Φ(0) - Φ(ν) = T₁ + T₂ + T₃`, each `Tᵢ ≥ 0`. -/
theorem harris_loss (K m2 m3 : ℤ) {A a2 a3 U ν2 ν3 ν23 : ℝ≥0} (hA : ν2 + ν3 + ν23 ≤ A)
    (h2 : ν2 ≤ a2) (h3 : ν3 ≤ a3) (h23 : ν23 ≤ U) :
    PhiNu K m2 m3 A a2 a3 U 0 0 0 - PhiNu K m2 m3 A a2 a3 U ν2 ν3 ν23 =
      T1 K m2 m3 A a2 a3 U ν2 + T2 K m2 m3 A a2 a3 U ν2 ν3 + T3 K m2 m3 A a2 a3 U ν2 ν3 ν23 := by
  have hA2 : ν2 ≤ A := le_trans (by simp [add_assoc]) hA
  have hA3 : ν3 ≤ A - ν2 := by
    rw [le_tsub_iff_left hA2]; exact le_trans (by simp [add_assoc]) hA
  have hA23 : ν23 ≤ A - ν2 - ν3 := by
    rw [tsub_tsub, le_tsub_iff_left (le_trans (by simp) hA)]; exact hA
  -- the four models of the telescoping
  have e1 := Phi_step2 K m2 m3 (A - ν2) 0 0 0 (a2 - ν2) a3 U ν2
  have e2 := Phi_step3 K m2 m3 (A - ν2 - ν3) ν2 0 0 (a2 - ν2) (a3 - ν3) U ν3
  have e3 := Phi_step23 K m2 m3 (A - ν2 - ν3 - ν23) ν2 ν3 0 (a2 - ν2) (a3 - ν3) (U - ν23) ν23
  rw [tsub_add_cancel_of_le hA2, tsub_add_cancel_of_le h2, E3_zero] at e1
  rw [tsub_add_cancel_of_le hA3, tsub_add_cancel_of_le h3, E3_zero23] at e2
  rw [tsub_add_cancel_of_le hA23, tsub_add_cancel_of_le h23, E3_zero3] at e3
  simp only [zero_add] at e1 e2 e3
  have hP0 : PhiNu K m2 m3 A a2 a3 U 0 0 0 = Phi K m2 m3 ⟨A, 0, 0, 0, a2, a3, U⟩ := by
    simp [PhiNu, meansAt]
  have hPν : PhiNu K m2 m3 A a2 a3 U ν2 ν3 ν23 =
      Phi K m2 m3 ⟨A - ν2 - ν3 - ν23, ν2, ν3, ν23, a2 - ν2, a3 - ν3, U - ν23⟩ := by
    simp [PhiNu, meansAt, tsub_tsub, add_assoc]
  rw [hP0, hPν, T1, T2, T3]
  linarith

end

end TSPConstantL2.Overlap
