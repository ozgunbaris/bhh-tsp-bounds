/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlPois
import TSPConstant.Num.ElemSound.Exp
import TSPConstant.Num.IntervalSound
import TSPConstantL2.Overlap.HarrisLossBox

/-!
# Soundness of the overlap checker, Poisson part: point rows and factor tables

For the checker `TSPCheckL2/Gap2/OvlPois.lean`, in every model `DirArithModel`:

* `tRow_spec`: the bounds of `x^k/k!` and of `Σ_{j<k} x^j/j!`;
* `serLo_spec`: the series loop gives a lower bound of a partial sum of `Σ_i x^i m!/(m+i)!`;
  `pmass_mul_series_le`: `P(Po(μ) = m) Σ_{i<N} μ^i m!/(m+i)! ≤ P(Po(μ) ≥ m)`;
* `pRow_P`, `pRow_S`: the point rows are lower bounds of `P(Po(μ) = k)` and `P(Po(μ) ≥ k)`;
* `pTab_spec` (`PSpec`): the table of `[L, H]` bounds `pLo lo hi k` and `sf lo k` for every real
  interval `[lo, hi] ⊆ [max(L, 0), H]`;
* `vLo_spec`, `prangeL_spec`: the masses `v₁₀, v₀₁, v₁₁` and the range sums;
* `covStep_spec`: one step of `D_cov` is a lower bound of `pre · stepLo` with `W_T = 6`;
* `buildCov_spec` (`CovSpec`): the eleven tables of `D_cov` bound the factors of `DcovLo` when the
  double box `M` encloses the real box `B` (`MIv`) and `ν = val s`;
* `dCov_spec`: `dCov` is a lower bound of `DcovLo K m₂ m₃ B ν₂ ν₃ ν₂₃ 6`.
-/

open scoped NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPConstantL2.Overlap
open TSPCheckL2.Gap2.Ovl

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Rules for the clamped operations -/

section Rules

variable {p a b : α × Bool} {x y : ℝ}

theorem lo_lo0 (h : Lo p x) (hx : 0 ≤ x) : Lo (lo0 p) x := by
  unfold lo0
  split_ifs
  · exact h
  · exact lo_zLo hx

theorem lo_addL (ha : Lo a x) (hb : Lo b y) (hx : 0 ≤ x) (hy : 0 ≤ y) : Lo (addL a b) (x + y) :=
  lo_lo0 (lo_add ha hb) (add_nonneg hx hy)

theorem lo_mulL (ha : Lo a x) (hb : Lo b y) (hx : 0 ≤ x) (hy : 0 ≤ y) : Lo (mulL a b) (x * y) :=
  lo_lo0 (lo_mul ha hb hx hy) (mul_nonneg hx hy)

theorem lo_minL (ha : Lo a x) (hb : Lo b y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Lo (minL a b) (min x y) := by
  unfold minL
  split_ifs with h1 h2 h3
  · intro h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    exact ⟨fa, le_min va ((DirArithModel.le_sound _ _ fa fb h2).trans vb)⟩
  · intro h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨fa, va⟩ := ha h1.1
    obtain ⟨fb, vb⟩ := hb h1.2
    exact ⟨fb, le_min ((DirArithModel.le_sound _ _ fb fa h3).trans va) vb⟩
  · exact lo_zLo (le_min hx hy)
  · exact lo_zLo (le_min hx hy)

theorem lo_one : Lo (cDn (α := α) 1 0) 1 := (lo_cDn (α := α) 1 0).mono (by norm_num)

theorem hi_one : Hi (cUp (α := α) 1 0) 1 := (hi_cUp (α := α) 1 0).mono (by norm_num)

/-- A sum over `List.range n` with `addL`, from `0`. -/
theorem lo_fold_range (n : ℕ) {f : ℕ → α × Bool} {g : ℕ → ℝ} (hf : ∀ i < n, Lo (f i) (g i))
    (hg : ∀ i < n, 0 ≤ g i) :
    Lo ((List.range n).foldl (fun acc i => addL acc (f i)) zLo) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa using lo_zLo (α := α) (le_refl (0 : ℝ))
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    exact lo_addL (ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)))
      (hf n (by omega)) (Finset.sum_nonneg fun i hi => hg i (by simp at hi; omega))
      (hg n (by omega))

end Rules

/-! ## Point rows -/

/-- `x^k/k!`. -/
def tpow (x : ℝ) (k : ℕ) : ℝ := x ^ k / (k.factorial : ℝ)

theorem tpow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ tpow x k := by
  unfold tpow; positivity

theorem tpow_succ (x : ℝ) (k : ℕ) : tpow x (k + 1) = tpow x k * x / ((k + 1 : ℕ) : ℝ) := by
  unfold tpow
  rw [Nat.factorial_succ]
  push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem tRow_spec {x : α} (hx : 0 ≤ vl x) (k : ℕ) :
    Lo (tRow x k).1 (tpow (vl x) k) ∧ Hi (tRow x k).2.1 (tpow (vl x) k) ∧
      Hi (tRow x k).2.2 (∑ j ∈ Finset.range k, tpow (vl x) j) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [tRow, tpow] using lo_one (α := α)
    · simpa [tRow, tpow] using hi_one (α := α)
    · simpa [tRow] using hi_zHi (α := α) (le_refl (0 : ℝ))
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hp := tpow_nonneg hx k
    refine ⟨?_, ?_, ?_⟩
    · show Lo (lo0 (divNatLo (mulL (tRow x k).1 (chk x)) (k + 1))) _
      rw [tpow_succ]
      exact lo_lo0 (lo_divNat (lo_mulL h1 (lo_chk x) hp hx) (mul_nonneg hp hx) (by omega))
        (by positivity)
    · show Hi (divNatHi (mulHi (tRow x k).2.1 (chk x)) (k + 1)) _
      rw [tpow_succ]
      exact hi_divNat (hi_mul h2 (hi_chk x) hp hx) (mul_nonneg hp hx) _
    · show Hi (addHi (tRow x k).2.2 (tRow x k).2.1) _
      rw [Finset.sum_range_succ]
      exact hi_add h3 h2

omit [DirArithModel α] in
theorem tRows_eq (x : α) (n k : ℕ) :
    tRows x n (tRow x k) k = (List.range' k n).map (tRow x) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, ← ih (k + 1)]
    rfl

theorem getD_toArray_map_range' {β γ : Type} (f : β → γ) (g : ℕ → β) (n k : ℕ) (d : γ) :
    (((List.range' 0 n).map g).map f).toArray.getD k d = if k < n then f (g k) else d := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_map]
  split_ifs with h
  · rw [List.getElem?_map, List.getElem?_range' h]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_toArray_map_range {γ : Type} (f : ℕ → γ) (n k : ℕ) (d : γ) :
    ((List.range n).map f).toArray.getD k d = if k < n then f k else d := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  split_ifs with h
  · rw [List.getElem?_map, List.getElem?_range h]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_map_range {γ : Type} (f : ℕ → γ) (n k : ℕ) (d : γ) :
    ((Array.range n).map f).getD k d = if k < n then f k else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split_ifs <;> simp_all

/-! ## Poisson masses -/

theorem pmass_eq_tpow (μ : ℝ≥0) (k : ℕ) : pmass μ k = Real.exp (-(μ : ℝ)) * tpow μ k := by
  unfold pmass tpow
  ring

/-- `P(Po(μ) ≥ k) = 1 - Σ_{j<k} P(Po(μ) = j)`. -/
theorem sf_eq_one_sub (μ : ℝ≥0) (k : ℕ) : sf μ k = 1 - ∑ j ∈ Finset.range k, pmass μ j := by
  induction k with
  | zero => simp [sf_of_nonpos]
  | succ k ih =>
    have h := sf_sub_sf_succ μ (k : ℤ)
    rw [pmassZ_natCast] at h
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- `P(Po(μ) ≥ m) = P(Po(μ) ≥ m + N) + Σ_{i<N} P(Po(μ) = m + i)`. -/
theorem sf_eq_add_sum (μ : ℝ≥0) (m : ℤ) (N : ℕ) :
    sf μ m = sf μ (m + N) + ∑ i ∈ Finset.range N, pmassZ μ (m + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := sf_sub_sf_succ μ (m + N)
    rw [Finset.sum_range_succ]
    push_cast at h ⊢
    rw [show m + ((N : ℤ) + 1) = m + N + 1 by ring]
    linarith

/-- The series term `x^i m!/(m+i)!`. -/
def qser (x : ℝ) (m i : ℕ) : ℝ := x ^ i * (m.factorial : ℝ) / ((m + i).factorial : ℝ)

theorem qser_nonneg {x : ℝ} (hx : 0 ≤ x) (m i : ℕ) : 0 ≤ qser x m i := by
  unfold qser; positivity

theorem qser_succ (x : ℝ) (m i : ℕ) :
    qser x m (i + 1) = qser x m i * x / ((m + (i + 1) : ℕ) : ℝ) := by
  unfold qser
  rw [show m + (i + 1) = (m + i) + 1 by omega, Nat.factorial_succ]
  push_cast
  have : ((m + i).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem pmass_mul_qser (μ : ℝ≥0) (m i : ℕ) : pmass μ m * qser μ m i = pmass μ (m + i) := by
  unfold pmass qser
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m + i).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp

theorem pmass_mul_series_le (μ : ℝ≥0) (m N : ℕ) :
    pmass μ m * ∑ i ∈ Finset.range N, qser μ m i ≤ sf μ m := by
  rw [Finset.mul_sum, sf_eq_add_sum μ m N]
  have h0 := sf_nonneg μ ((m : ℤ) + N)
  have : ∑ i ∈ Finset.range N, pmass μ m * qser μ m i =
      ∑ i ∈ Finset.range N, pmassZ μ ((m : ℤ) + i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pmass_mul_qser, show ((m : ℤ) + i) = ((m + i : ℕ) : ℤ) by push_cast; ring, pmassZ_natCast]
  rw [this]
  linarith

/-- The series loop gives a lower bound of a partial sum of `Σ_i x^i m!/(m+i)!`. -/
theorem serLo_spec {x : α} (hx : 0 ≤ vl x) (m : ℕ) :
    ∀ (fuel i : ℕ) (ulo qlo qhi : α × Bool),
      Lo ulo (∑ j ∈ Finset.range (i + 1), qser (vl x) m j) → Lo qlo (qser (vl x) m i) →
      ∃ N, Lo (serLo x m fuel i ulo qlo qhi) (∑ j ∈ Finset.range N, qser (vl x) m j) := by
  intro fuel
  induction fuel with
  | zero => intro i ulo qlo qhi hu _; exact ⟨i + 1, hu⟩
  | succ fuel ih =>
    intro i ulo qlo qhi hu hq
    have hq0 := qser_nonneg hx m i
    have hq' : Lo (lo0 (divNatLo (mulL qlo (chk x)) (m + (i + 1)))) (qser (vl x) m (i + 1)) := by
      rw [qser_succ]
      exact lo_lo0 (lo_divNat (lo_mulL hq (lo_chk x) hq0 hx) (mul_nonneg hq0 hx) (by omega))
        (by positivity)
    simp only [serLo]
    split_ifs
    · exact ⟨i + 1, hu⟩
    · refine ih (i + 1) _ _ _ ?_ hq'
      rw [Finset.sum_range_succ _ (i + 1)]
      exact lo_addL hu hq' (Finset.sum_nonneg fun j _ => qser_nonneg hx m j)
        (qser_nonneg hx m (i + 1))

theorem seriesLo_spec {x : α} (hx : 0 ≤ vl x) (m : ℕ) :
    ∃ N, Lo (seriesLo x m) (∑ j ∈ Finset.range N, qser (vl x) m j) := by
  have h1 : qser (vl x) m 0 = 1 := by
    simp only [qser, pow_zero, one_mul, add_zero]
    exact div_self (by positivity)
  refine serLo_spec hx m 60 0 _ _ _ ?_ ?_
  · rw [Finset.sum_range_one, h1]; exact lo_one
  · rw [h1]; exact lo_one

/-- The real mean of a nonnegative value. -/
def nnOf (x : α) (hx : 0 ≤ vl x) : ℝ≥0 := ⟨vl x, hx⟩

/-- The `P` row of `pRow` (both branches with `x > 0`). -/
theorem pArr_spec {x : α} (hx : 0 ≤ vl x) (k : ℕ) :
    Lo (((tRows x 8 (tRow x 0) 0).map fun r => mulL (expNegLo (chk x)) r.1).toArray.getD k zLo)
      (pmass (nnOf x hx) k) := by
  rw [tRows_eq, getD_toArray_map_range']
  split_ifs with hk
  · rw [pmass_eq_tpow]
    exact lo_mulL (expNegLo_sound (hi_chk x)) (tRow_spec hx k).1 (Real.exp_pos _).le
      (tpow_nonneg hx k)
  · exact lo_zLo (pmass_nonneg _ k)

theorem pRow_P {x : α} (hx : 0 ≤ vl x) (k : ℕ) :
    Lo ((pRow x).1.getD k zLo) (pmass (nnOf x hx) k) := by
  have hp0 : ∀ k, 0 ≤ pmass (nnOf x hx) k := pmass_nonneg _
  unfold pRow
  split_ifs with hnp hbig
  · have hx0 : vl x = 0 := le_antisymm (nonpos_spec hnp).2 hx
    rw [getD_map_range]
    split_ifs with hk hk0
    · subst hk0
      have hc : ((nnOf x hx : ℝ≥0) : ℝ) = 0 := hx0
      have h1 : pmass (nnOf x hx) 0 = 1 := by
        simp only [pmass, hc, neg_zero, Real.exp_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, mul_one]
      rw [h1]; exact lo_one
    · exact lo_zLo (hp0 k)
    · exact lo_zLo (hp0 k)
  all_goals exact pArr_spec hx k

/-- `S_{7-n}` by the downward recursion. -/
theorem sDown_spec {P : Array (α × Bool)} {s7 : α × Bool} {μ : ℝ≥0}
    (hP : ∀ k, Lo (P.getD k zLo) (pmass μ k)) (hs7 : Lo s7 (sf μ 7)) :
    ∀ n, n ≤ 7 → Lo (sDown P s7 n) (sf μ ((7 - n : ℕ) : ℤ)) := by
  intro n
  induction n with
  | zero => intro _; exact hs7
  | succ n ih =>
    intro hn
    have h := sf_sub_sf_succ μ ((6 - n : ℕ) : ℤ)
    rw [pmassZ_natCast] at h
    have e : ((6 - n : ℕ) : ℤ) + 1 = ((7 - n : ℕ) : ℤ) := by omega
    rw [e] at h
    have e2 : 7 - (n + 1) = 6 - n := by omega
    rw [e2, show sf μ ((6 - n : ℕ) : ℤ) = sf μ ((7 - n : ℕ) : ℤ) + pmass μ (6 - n) by linarith]
    exact lo_addL (ih (by omega)) (hP (6 - n)) (sf_nonneg _ _) (pmass_nonneg _ _)

theorem pRow_S {x : α} (hx : 0 ≤ vl x) (k : ℕ) :
    Lo ((pRow x).2.getD k zLo) (sf (nnOf x hx) k) := by
  have hs0 : ∀ k : ℤ, 0 ≤ sf (nnOf x hx) k := sf_nonneg _
  unfold pRow
  split_ifs with hnp hbig
  · rw [getD_map_range]
    split_ifs with hk hk0
    · subst hk0
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sf_of_nonpos _ le_rfl]
      exact lo_one
    · exact lo_zLo (hs0 k)
    · exact lo_zLo (hs0 k)
  · simp only []
    rw [tRows_eq, getD_toArray_map_range']
    split_ifs with hk
    · refine lo_lo0 ?_ (hs0 k)
      rw [sf_eq_one_sub]
      have h := lo_sub (lo_one (α := α)) (hi_mul (expNegHi_sound (lo_chk x) hx)
        (tRow_spec hx k).2.2 (Real.exp_pos _).le
        (Finset.sum_nonneg fun j _ => tpow_nonneg hx j))
      convert h using 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => pmass_eq_tpow _ j
    · exact lo_zLo (hs0 k)
  · simp only []
    rw [getD_toArray_map_range]
    split_ifs with hk
    · have hP := pArr_spec hx
      obtain ⟨N, hN⟩ := seriesLo_spec hx 7
      have hs7 : Lo (mulL (((tRows x 8 (tRow x 0) 0).map fun r =>
          mulL (expNegLo (chk x)) r.1).toArray.getD 7 zLo) (seriesLo x 7)) (sf (nnOf x hx) 7) :=
        (lo_mulL (hP 7) hN (pmass_nonneg _ _)
          (Finset.sum_nonneg fun j _ => qser_nonneg hx 7 j)).mono
          (pmass_mul_series_le (nnOf x hx) 7 N)
      have h := sDown_spec hP hs7 (7 - k) (by omega)
      rwa [show 7 - (7 - k) = k by omega] at h
    · exact lo_zLo (hs0 k)

/-! ## Factor tables -/

/-- The table `T` bounds the box minimum `pLo lo hi k` of `P(Po(μ) = k)` and `sf lo k`. -/
def PSpec (T : PTab α) (lo hi : ℝ≥0) : Prop :=
  (∀ k : ℤ, Lo (T.p k) (pLo lo hi k)) ∧ ∀ k : ℤ, Lo (T.s k) (sf lo k)

theorem PTab.zero_spec (lo hi : ℝ≥0) : PSpec (PTab.zero : PTab α) lo hi := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · unfold PTab.p PTab.zero
    split_ifs
    · exact lo_zLo (pLo_nonneg _ _ _)
    · rw [getD_map_range]
      split_ifs <;> exact lo_zLo (pLo_nonneg _ _ _)
  · unfold PTab.s PTab.zero
    split_ifs with hk
    · rw [sf_of_nonpos _ hk]; exact lo_one
    · rw [getD_map_range]
      split_ifs <;> exact lo_zLo (sf_nonneg _ _)

theorem pTabAt_spec {L H : α} {lo hi : ℝ≥0} (hcL : isNonneg L = true) (hcH : isNonneg H = true)
    (hLlo : vl L ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ vl H) : PSpec (pTabAt L H) lo hi := by
  have hL0 : 0 ≤ vl L := (DirArithModel.isNonneg_sound hcL).2
  have hH0 : 0 ≤ vl H := (DirArithModel.isNonneg_sound hcH).2
  have hlo1 : nnOf L hL0 ≤ lo := hLlo
  have hhi1 : hi ≤ nnOf H hH0 := hhi
  refine ⟨fun k => ?_, fun k => ?_⟩
  · unfold PTab.p pTabAt
    split_ifs with hk
    · exact lo_zLo (pLo_nonneg _ _ _)
    · simp only []
      rw [getD_map_range]
      split_ifs with hk8
      · have h := lo_minL (pRow_P hL0 k.toNat) (pRow_P hH0 k.toNat) (pmass_nonneg _ _)
          (pmass_nonneg _ _)
        refine h.mono ?_
        have hk0 : (0 : ℤ) ≤ k := by omega
        unfold pLo pmassZ
        simp only [hk0, ↓reduceIte]
        exact le_min (pmass_min_le hlo1 (hlh.trans hhi1) _)
          (pmass_min_le (hlo1.trans hlh) hhi1 _)
      · exact lo_zLo (pLo_nonneg _ _ _)
  · unfold PTab.s pTabAt
    split_ifs with hk
    · rw [sf_of_nonpos _ hk]; exact lo_one
    · simp only []
      have h := pRow_S hL0 k.toNat
      rw [show ((k.toNat : ℕ) : ℤ) = k by omega] at h
      exact h.mono (sf_mono_mean hlo1 k)

/-- **Factor tables**: `pTab L H` bounds `pLo lo hi` and `sf lo` for `[lo, hi] ⊆ [max(L, 0), H]`. -/
theorem pTab_spec {L H : α} {lo hi : ℝ≥0} (hL : fin L = true → vl L ≤ lo) (hlh : lo ≤ hi)
    (hH : fin H = true → (hi : ℝ) ≤ vl H) : PSpec (pTab L H) lo hi := by
  unfold pTab
  simp only []
  split_ifs with h1 h2 h2
  · simp only [Bool.and_eq_true] at h2
    exact pTabAt_spec h2.1 h2.2 (hL (DirArithModel.isNonneg_sound h1).1) hlh
      (hH (DirArithModel.isNonneg_sound h2.2).1)
  · exact PTab.zero_spec lo hi
  · simp only [Bool.and_eq_true] at h2
    exact pTabAt_spec h2.1 h2.2
      ((DirArithModel.val_zeroDn_le (DirArithModel.isNonneg_sound h2.1).1).trans lo.2) hlh
      (hH (DirArithModel.isNonneg_sound h2.2).1)
  · exact PTab.zero_spec lo hi

/-! ## Sums of factor products -/

/-- A fold over `List.range n` whose step adds a term or skips it (a term `≥ 0`). -/
theorem lo_fold_range_gen (n : ℕ) {F : α × Bool → ℕ → α × Bool} {g : ℕ → ℝ}
    (hF : ∀ i < n, ∀ acc A, Lo acc A → 0 ≤ A → Lo (F acc i) (A + g i))
    (hg : ∀ i < n, 0 ≤ g i) :
    ∀ acc A, Lo acc A → 0 ≤ A →
      Lo ((List.range n).foldl F acc) (A + ∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => intro acc A h _; simpa using h
  | succ n ih =>
    intro acc A h hA
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 := ih (fun i hi => hF i (by omega)) (fun i hi => hg i (by omega)) acc A h hA
    have h2 := hF n (by omega) _ _ h1
      (add_nonneg hA (Finset.sum_nonneg fun i hi => hg i (by simp at hi; omega)))
    rwa [add_assoc] at h2

theorem lo_skip {acc : α × Bool} {A t : ℝ} (h : Lo acc A) (ht : 0 ≤ t) : Lo acc (A + t) :=
  h.mono (by linarith)

theorem pLo_self (μ : ℝ≥0) (n : ℕ) : pLo μ μ (n : ℤ) = pmass μ n := by
  unfold pLo; rw [min_self, pmassZ_natCast]

theorem prangeL_spec {T : PTab α} {lo hi : ℝ≥0} (hT : PSpec T lo hi) (l h : ℤ) :
    Lo (prangeL T l h) (prangeLo lo hi l h) := by
  unfold prangeL prangeLo
  simp only []
  rcases lt_or_ge 0 l with hl | hl
  · simp only [hl, ↓reduceIte]
    simpa using lo_fold_range _ (fun i _ => hT.1 (l + i)) (fun i _ => pLo_nonneg _ _ _)
  · simp only [show ¬ (0 < l) from not_lt.2 hl, ↓reduceIte]
    have h0 := lo_fold_range ((h + 1 - 0).toNat) (g := fun i => pLo lo hi (0 + (i : ℤ)))
      (fun i _ => hT.1 (0 + i)) (fun i _ => pLo_nonneg _ _ _)
    refine h0.mono ?_
    rcases lt_or_ge (h + 1) 0 with hh | hh
    · rw [show (h + 1 - 0).toNat = 0 by omega, Finset.sum_range_zero]
      exact Finset.sum_nonneg fun _ _ => pLo_nonneg _ _ _
    · rw [show (h + 1 - l).toNat = (-l).toNat + (h + 1 - 0).toNat by omega, Finset.sum_range_add]
      have e : ∀ j ∈ Finset.range (h + 1 - 0).toNat,
          pLo lo hi (l + (((-l).toNat + j : ℕ) : ℤ)) = pLo lo hi (0 + (j : ℤ)) := by
        intro j _; congr 1; push_cast; omega
      rw [Finset.sum_congr rfl e]
      have := Finset.sum_nonneg (s := Finset.range (-l).toNat)
        (f := fun i : ℕ => pLo lo hi (l + (i : ℤ))) fun _ _ => pLo_nonneg _ _ _
      linarith

theorem vsum_spec {V : Array (α × Bool)} {v : ℕ → ℝ} (hV : ∀ y < 6, Lo (V.getD y zLo) (v y))
    (hv : ∀ y, 0 ≤ v y) {w wp : ℕ} (hwp : wp ≤ 6) :
    Lo (vsum V w wp) (∑ y ∈ Finset.Ico w wp, v y) := by
  unfold vsum
  rw [Finset.sum_Ico_eq_sum_range]
  exact lo_fold_range _ (fun i hi => hV (w + i) (by omega)) (fun i _ => hv _)

/-- **`_vlo`**: the three masses are lower bounds of `v10Lo`, `v01Lo`, `v11Lo` of the boxes of the
tables. -/
theorem vLo_spec {ta tb ts : PTab α} {alo ahi blo bhi slo shi : ℝ≥0} (ha : PSpec ta alo ahi)
    (hb : PSpec tb blo bhi) (hs : PSpec ts slo shi) (m2 m3 : ℤ) :
    Lo (vLo 0 m2 m3 ta tb ts) (v10Lo alo ahi blo bhi slo shi m2 m3) ∧
      Lo (vLo 1 m2 m3 ta tb ts) (v01Lo alo ahi blo bhi slo shi m2 m3) ∧
      Lo (vLo 2 m2 m3 ta tb ts) (v11Lo alo ahi blo bhi slo shi m2 m3) := by
  have e0 : vLo 0 m2 m3 ta tb ts = if 6 < m2 || 6 < m3 then zLo else
      (List.range m2.toNat).foldl (fun acc (y : ℕ) =>
        addL acc (mulL (mulL (ts.p y) (ta.p (m2 - 1 - y))) (tb.s (m3 - y)))) zLo := rfl
  have e1 : vLo 1 m2 m3 ta tb ts = if 6 < m2 || 6 < m3 then zLo else
      (List.range m3.toNat).foldl (fun acc (y : ℕ) =>
        addL acc (mulL (mulL (ts.p y) (ta.s (m2 - y))) (tb.p (m3 - 1 - y)))) zLo := rfl
  have e2 : vLo 2 m2 m3 ta tb ts = if 6 < m2 || 6 < m3 then zLo else
      (List.range (min m2 m3).toNat).foldl (fun acc (y : ℕ) =>
        addL acc (mulL (mulL (ts.p y) (ta.p (m2 - 1 - y))) (tb.p (m3 - 1 - y)))) zLo := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]
    split_ifs with h6
    · exact lo_zLo (v10Lo_nonneg _ _ _ _ _ _ _ _)
    · exact lo_fold_range _ (fun y _ => lo_mulL (lo_mulL (hs.1 y) (ha.1 _) (pLo_nonneg _ _ _)
        (pLo_nonneg _ _ _)) (hb.2 _) (mul_nonneg (pLo_nonneg _ _ _) (pLo_nonneg _ _ _))
        (sf_nonneg _ _)) (fun y _ => mul_nonneg (mul_nonneg (pLo_nonneg _ _ _)
        (pLo_nonneg _ _ _)) (sf_nonneg _ _))
  · rw [e1]
    split_ifs with h6
    · exact lo_zLo (v01Lo_nonneg _ _ _ _ _ _ _ _)
    · exact lo_fold_range _ (fun y _ => lo_mulL (lo_mulL (hs.1 y) (ha.2 _) (pLo_nonneg _ _ _)
        (sf_nonneg _ _)) (hb.1 _) (mul_nonneg (pLo_nonneg _ _ _) (sf_nonneg _ _))
        (pLo_nonneg _ _ _)) (fun y _ => mul_nonneg (mul_nonneg (pLo_nonneg _ _ _)
        (sf_nonneg _ _)) (pLo_nonneg _ _ _))
  · rw [e2]
    split_ifs with h6
    · exact lo_zLo (v11Lo_nonneg _ _ _ _ _ _ _ _)
    · exact lo_fold_range _ (fun y _ => lo_mulL (lo_mulL (hs.1 y) (ha.1 _) (pLo_nonneg _ _ _)
        (pLo_nonneg _ _ _)) (hb.1 _) (mul_nonneg (pLo_nonneg _ _ _) (pLo_nonneg _ _ _))
        (pLo_nonneg _ _ _)) (fun y _ => mul_nonneg (mul_nonneg (pLo_nonneg _ _ _)
        (pLo_nonneg _ _ _)) (pLo_nonneg _ _ _))

theorem stepLo_nonneg (ε : ℝ≥0) {r v : ℕ → ℕ → ℝ} (hr : ∀ w w', 0 ≤ r w w')
    (hv : ∀ w w', 0 ≤ v w w') (WT : ℕ) : 0 ≤ stepLo ε r v WT :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
    (pmass_nonneg _ _) (pmass_nonneg _ _)) (mul_nonneg (hr _ _) (hv _ _))

/-- **One step of `D_cov`**: a lower bound of `pre · stepLo` with `W_T = 6`. -/
theorem covStep_spec {K' : ℤ} {pre : α × Bool} {TS TR : PTab α} {V : Array (α × Bool)}
    {preR : ℝ} {ε lo hi : ℝ≥0} {v : ℕ → ℝ} (hpre : Lo pre preR) (hpre0 : 0 ≤ preR)
    (hTS : PSpec TS ε ε) (hTR : PSpec TR lo hi) (hV : ∀ y < 6, Lo (V.getD y zLo) (v y))
    (hv : ∀ y, 0 ≤ v y) :
    Lo (covStep K' pre TS TR V) (preR * stepLo ε
      (fun w w' => prangeLo lo hi (K' - w' + 1) (K' - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w', v y) 6) := by
  have hr0 : ∀ w w' : ℕ, 0 ≤ prangeLo lo hi (K' - w' + 1) (K' - w) :=
    fun _ _ => prangeLo_nonneg _ _ _ _
  have hv0 : ∀ w w' : ℕ, 0 ≤ ∑ y ∈ Finset.Ico w w', v y :=
    fun _ _ => Finset.sum_nonneg fun _ _ => hv _
  set T : ℕ → ℕ → ℝ := fun w w' => preR * (pmass ε w * pmass ε w' *
    (prangeLo lo hi (K' - w' + 1) (K' - w) * ∑ y ∈ Finset.Ico w w', v y)) with hTdef
  have hT0 : ∀ w w', 0 ≤ T w w' := fun w w' => mul_nonneg hpre0 (mul_nonneg (mul_nonneg
    (pmass_nonneg _ _) (pmass_nonneg _ _)) (mul_nonneg (hr0 w w') (hv0 w w')))
  have hval : preR * stepLo ε (fun w w' => prangeLo lo hi (K' - w' + 1) (K' - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w', v y) 6 =
      ∑ w' ∈ Finset.range 7, ∑ w ∈ Finset.range w', T w w' := by
    unfold stepLo
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w' _ => by rw [Finset.mul_sum]
  rw [hval]
  unfold covStep
  split_ifs with hK
  · exact lo_zLo (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hT0 _ _)
  · refine Lo.mono (x := 0 + ∑ w' ∈ Finset.range 7, ∑ w ∈ Finset.range w', T w w') ?_ (by simp)
    refine lo_fold_range_gen 7 (g := fun w' => ∑ w ∈ Finset.range w', T w w') ?_
      (fun w' _ => Finset.sum_nonneg fun w _ => hT0 w w') zLo 0 (lo_zLo (α := α) le_rfl) le_rfl
    intro wp hwp acc A hacc hA
    refine lo_fold_range_gen wp (g := fun w => T w wp) ?_ (fun w _ => hT0 w wp) acc A hacc hA
    intro w hw acc2 A2 hacc2 hA2
    simp only []
    split_ifs with h1 h2 h3 h4
    · exact lo_skip hacc2 (hT0 w wp)
    · exact lo_skip hacc2 (hT0 w wp)
    · exact lo_skip hacc2 (hT0 w wp)
    · exact lo_skip hacc2 (hT0 w wp)
    · have hpp : Lo (mulL (mulL pre (TS.p (w : ℤ))) (TS.p (wp : ℤ)))
          (preR * pmass ε w * pmass ε wp) := by
        have a1 := hTS.1 (w : ℤ)
        have a2 := hTS.1 (wp : ℤ)
        rw [pLo_self] at a1 a2
        exact lo_mulL (lo_mulL hpre a1 hpre0 (pmass_nonneg _ _)) a2
          (mul_nonneg hpre0 (pmass_nonneg _ _)) (pmass_nonneg _ _)
      have hpx := prangeL_spec hTR (K' - (wp : ℤ) + 1) (K' - (w : ℤ))
      have hvs := vsum_spec hV hv (w := w) (wp := wp) (by omega)
      have hpp0 : 0 ≤ preR * pmass ε w * pmass ε wp :=
        mul_nonneg (mul_nonneg hpre0 (pmass_nonneg _ _)) (pmass_nonneg _ _)
      have ht := lo_mulL (lo_mulL hpp hpx hpp0 (hr0 w wp)) hvs
        (mul_nonneg hpp0 (hr0 w wp)) (hv0 w wp)
      refine lo_addL hacc2 (ht.mono (le_of_eq ?_)) hA2 (hT0 w wp)
      simp only [hTdef]
      ring

/-! ## The factor tables of `D_cov` -/

theorem val_subDn_le {a b : α} (ha : fin a = true) (hb : fin b = true)
    (h : fin (subDn a b) = true) : vl (subDn a b) ≤ vl a - vl b := by
  obtain ⟨fn, vn⟩ := DirArithModel.val_neg b hb
  have := DirArithModel.addDn_le a (neg b) ha fn h
  unfold subDn; rw [vn] at this; linarith

theorem le_val_subUp {a b : α} (ha : fin a = true) (hb : fin b = true)
    (h : fin (subUp a b) = true) : vl a - vl b ≤ vl (subUp a b) := by
  obtain ⟨fn, vn⟩ := DirArithModel.val_neg b hb
  have := DirArithModel.le_addUp a (neg b) ha fn h
  unfold subUp; rw [vn] at this; linarith

theorem coe_sub_ge (a b : ℝ≥0) : (a : ℝ) - b ≤ ((a - b : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_sub_def]; exact le_max_left _ _

/-- The table of `[L - e₀, H - e₁]` with `e₁ ≤ ν ≤ e₀` bounds the factors of `[lo - ν, hi - ν]`. -/
theorem pTab_sub_spec {L H e0 e1 : α} {lo hi ν : ℝ≥0} (hfL : fin L = true) (hfH : fin H = true)
    (hL : vl L ≤ lo) (hH : (hi : ℝ) ≤ vl H) (hf0 : fin e0 = true) (h0 : (ν : ℝ) ≤ vl e0)
    (hf1 : fin e1 = true) (h1 : vl e1 ≤ ν) (hlh : lo ≤ hi) (hν : ν ≤ hi) :
    PSpec (pTab (subDn L e0) (subUp H e1)) (lo - ν) (hi - ν) := by
  refine pTab_spec (fun hf => ?_) (tsub_le_tsub_right hlh ν) (fun hf => ?_)
  · have := val_subDn_le hfL hf0 hf
    have := coe_sub_ge lo ν
    linarith
  · have := le_val_subUp hfH hf1 hf
    rw [NNReal.coe_sub hν]
    linarith

/-- The real box `B` is enclosed by the double box `M`. -/
structure MIv (M : MeanIv α) (B : MeanBox) : Prop where
  fAlo : fin M.Alo = true
  fAhi : fin M.Ahi = true
  fa2lo : fin M.a2lo = true
  fa2hi : fin M.a2hi = true
  fa3lo : fin M.a3lo = true
  fa3hi : fin M.a3hi = true
  fUlo : fin M.Ulo = true
  fUhi : fin M.Uhi = true
  Alo : vl M.Alo ≤ B.Alo
  Ahi : (B.Ahi : ℝ) ≤ vl M.Ahi
  a2lo : vl M.a2lo ≤ B.a2lo
  a2hi : (B.a2hi : ℝ) ≤ vl M.a2hi
  a3lo : vl M.a3lo ≤ B.a3lo
  a3hi : (B.a3hi : ℝ) ≤ vl M.a3hi
  Ulo : vl M.Ulo ≤ B.Ulo
  Uhi : (B.Uhi : ℝ) ≤ vl M.Uhi
  A : B.Alo ≤ B.Ahi
  a2 : B.a2lo ≤ B.a2hi
  a3 : B.a3lo ≤ B.a3hi
  U : B.Ulo ≤ B.Uhi

/-- The eleven tables of `buildCov` bound the factors of `DcovLo` for the box `B` and the shared
means `ν`. -/
structure CovSpec (C : CovTabs α) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) : Prop where
  t2 : PSpec C.t2 ν2 ν2
  t3 : PSpec C.t3 ν3 ν3
  t23 : PSpec C.t23 ν23 ν23
  tA2 : PSpec C.tA2 (B.Alo - ν2) (B.Ahi - ν2)
  tA23 : PSpec C.tA23 (B.Alo - ν2 - ν3) (B.Ahi - ν2 - ν3)
  tA223 : PSpec C.tA223 (B.Alo - ν2 - ν3 - ν23) (B.Ahi - ν2 - ν3 - ν23)
  ta2 : PSpec C.ta2 (B.a2lo - ν2) (B.a2hi - ν2)
  tb : PSpec C.tb B.a3lo B.a3hi
  tb3 : PSpec C.tb3 (B.a3lo - ν3) (B.a3hi - ν3)
  tU : PSpec C.tU B.Ulo B.Uhi
  tU23 : PSpec C.tU23 (B.Ulo - ν23) (B.Uhi - ν23)

/-- **`build_cov`**: the tables bound the factors of `DcovLo` when `M` encloses `B`, the shared
means are `ν = val s` and `ν` fits under the upper ends of the box. -/
theorem buildCov_spec {M : MeanIv α} {B : MeanBox} (hM : MIv M B) {s2 s3 s23 : α}
    {ν2 ν3 ν23 : ℝ≥0} (hf2 : fin s2 = true) (hf3 : fin s3 = true) (hf23 : fin s23 = true)
    (hv2 : vl s2 = ν2) (hv3 : vl s3 = ν3) (hv23 : vl s23 = ν23)
    (hνA : ν2 + ν3 + ν23 ≤ B.Ahi) (hν2 : ν2 ≤ B.a2hi) (hν3 : ν3 ≤ B.a3hi) (hν23 : ν23 ≤ B.Uhi) :
    CovSpec (buildCov M s2 s3 s23) B ν2 ν3 ν23 := by
  have hA2 : ν2 ≤ B.Ahi := le_trans (by simp [add_assoc]) hνA
  have hA23 : ν2 + ν3 ≤ B.Ahi := le_trans (by simp) hνA
  have self : ∀ {s : α} {ν : ℝ≥0}, vl s = ν → PSpec (pTab s s) ν ν := fun hv =>
    pTab_spec (fun _ => le_of_eq hv) le_rfl (fun _ => ge_of_eq hv)
  refine ⟨self hv2, self hv3, self hv23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pTab_sub_spec hM.fAlo hM.fAhi hM.Alo hM.Ahi hf2 (ge_of_eq hv2) hf2 (le_of_eq hv2)
      hM.A hA2
  · show PSpec (if isFin (addUp s2 s3) && isFin (addDn s2 s3) then _ else PTab.zero) _ _
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      have h0 := DirArithModel.le_addUp s2 s3 hf2 hf3 hc.1
      have h1 := DirArithModel.addDn_le s2 s3 hf2 hf3 hc.2
      rw [tsub_tsub, tsub_tsub]
      exact pTab_sub_spec hM.fAlo hM.fAhi hM.Alo hM.Ahi hc.1 (by push_cast; linarith) hc.2
        (by push_cast; linarith) hM.A hA23
    · exact PTab.zero_spec _ _
  · show PSpec (if isFin (addUp s2 s3) && isFin (addDn s2 s3) &&
        isFin (addUp (addUp s2 s3) s23) && isFin (addDn (addDn s2 s3) s23) then _
      else PTab.zero) _ _
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := hc
      have h0 := DirArithModel.le_addUp s2 s3 hf2 hf3 c0
      have h1 := DirArithModel.addDn_le s2 s3 hf2 hf3 c1
      have h2 := DirArithModel.le_addUp _ s23 c0 hf23 c2
      have h3 := DirArithModel.addDn_le _ s23 c1 hf23 c3
      rw [tsub_tsub, tsub_tsub, tsub_tsub, tsub_tsub]
      exact pTab_sub_spec hM.fAlo hM.fAhi hM.Alo hM.Ahi c2 (by push_cast; linarith) c3
        (by push_cast; linarith) hM.A (by rw [← add_assoc]; exact hνA)
    · exact PTab.zero_spec _ _
  · exact pTab_sub_spec hM.fa2lo hM.fa2hi hM.a2lo hM.a2hi hf2 (ge_of_eq hv2) hf2 (le_of_eq hv2)
      hM.a2 hν2
  · exact pTab_spec (fun _ => hM.a3lo) hM.a3 (fun _ => hM.a3hi)
  · exact pTab_sub_spec hM.fa3lo hM.fa3hi hM.a3lo hM.a3hi hf3 (ge_of_eq hv3) hf3 (le_of_eq hv3)
      hM.a3 hν3
  · exact pTab_spec (fun _ => hM.Ulo) hM.U (fun _ => hM.Uhi)
  · exact pTab_sub_spec hM.fUlo hM.fUhi hM.Ulo hM.Uhi hf23 (ge_of_eq hv23) hf23
      (le_of_eq hv23) hM.U hν23

/-! ## `D_cov` -/

theorem lo_fold_range_gen0 (n : ℕ) {F : α × Bool → ℕ → α × Bool} {g : ℕ → ℝ}
    (hF : ∀ i < n, ∀ acc A, Lo acc A → 0 ≤ A → Lo (F acc i) (A + g i))
    (hg : ∀ i < n, 0 ≤ g i) : Lo ((List.range n).foldl F zLo) (∑ i ∈ Finset.range n, g i) := by
  have h := lo_fold_range_gen n hF hg zLo 0 (lo_zLo (α := α) le_rfl) le_rfl
  rwa [zero_add] at h

theorem vArr_spec {f : ℕ → α × Bool} {v : ℕ → ℝ} (h : ∀ y < 6, Lo (f y) (v y)) :
    ∀ y < 6, Lo ((vArr f).getD y zLo) (v y) := by
  intro y hy
  unfold vArr
  rw [getD_map_range]
  simp only [hy, ↓reduceIte]
  exact h y hy

theorem t1Lo_nn (K m2 m3 : ℤ) (B : MeanBox) (ν2 : ℝ≥0) : 0 ≤ T1Lo K m2 m3 B ν2 6 :=
  stepLo_nonneg _ (fun _ _ => prangeLo_nonneg _ _ _ _)
    (fun _ _ => Finset.sum_nonneg fun _ _ => v10Lo_nonneg _ _ _ _ _ _ _ _) 6

theorem t2Term_nn (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 : ℝ≥0) (j : ℕ) :
    0 ≤ pmass ν2 j *
      stepLo ν3 (fun w w' => prangeLo (B.Alo - ν2 - ν3) (B.Ahi - ν2 - ν3) (K - j - w' + 1)
        (K - j - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w',
        v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) B.Ulo B.Uhi (m2 - j)
          (m3 - y)) 6 :=
  mul_nonneg (pmass_nonneg _ _) (stepLo_nonneg _ (fun _ _ => prangeLo_nonneg _ _ _ _)
    (fun _ _ => Finset.sum_nonneg fun _ _ => v01Lo_nonneg _ _ _ _ _ _ _ _) 6)

theorem t3Term_nn (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) (j2 j3 : ℕ) :
    0 ≤ pmass ν2 j2 * pmass ν3 j3 *
    stepLo ν23 (fun w w' => prangeLo (B.Alo - ν2 - ν3 - ν23) (B.Ahi - ν2 - ν3 - ν23)
        (K - j2 - j3 - w' + 1) (K - j2 - j3 - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w',
        (v10Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23) (B.Uhi - ν23)
            (m2 - j2 - y) (m3 - j3 - y) +
          v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
            (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
          v11Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
            (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y))) 6 :=
  mul_nonneg (mul_nonneg (pmass_nonneg _ _) (pmass_nonneg _ _))
    (stepLo_nonneg _ (fun _ _ => prangeLo_nonneg _ _ _ _)
    (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (v10Lo_nonneg _ _ _ _ _ _ _ _)
      (v01Lo_nonneg _ _ _ _ _ _ _ _)) (v11Lo_nonneg _ _ _ _ _ _ _ _)) 6)

theorem t2Lo_nn (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 : ℝ≥0) : 0 ≤ T2Lo K m2 m3 B ν2 ν3 6 :=
  Finset.sum_nonneg fun j _ => t2Term_nn K m2 m3 B ν2 ν3 j

theorem t3Lo_nn (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) :
    0 ≤ T3Lo K m2 m3 B ν2 ν3 ν23 6 :=
  Finset.sum_nonneg fun j2 _ => Finset.sum_nonneg fun j3 _ => t3Term_nn K m2 m3 B ν2 ν3 ν23 j2 j3

variable {C : CovTabs α} {B : MeanBox} {ν2 ν3 ν23 : ℝ≥0}

theorem dSt1_spec (hC : CovSpec C B ν2 ν3 ν23) (K m2 m3 : ℤ) (s2 : α) :
    Lo (dSt1 K m2 m3 s2 C) (T1Lo K m2 m3 B ν2 6) := by
  unfold dSt1
  split_ifs
  · have h := covStep_spec (K' := K) (lo_one (α := α)) zero_le_one hC.t2 hC.tA2
      (v := fun y : ℕ => v10Lo (B.a2lo - ν2) (B.a2hi - ν2) B.a3lo B.a3hi B.Ulo B.Uhi (m2 - y) m3)
      (vArr_spec fun y _ => (vLo_spec hC.ta2 hC.tb hC.tU (m2 - y) m3).1)
      (fun y => v10Lo_nonneg _ _ _ _ _ _ _ _)
    rw [one_mul] at h
    exact h
  · exact lo_zLo (t1Lo_nn K m2 m3 B ν2)

theorem dSt2_spec (hC : CovSpec C B ν2 ν3 ν23) (K m2 m3 : ℤ) (s3 : α) :
    Lo (dSt2 K m2 m3 s3 C) (T2Lo K m2 m3 B ν2 ν3 6) := by
  unfold dSt2
  split_ifs
  · unfold T2Lo
    refine lo_fold_range_gen0 _ ?_ (fun j _ => t2Term_nn K m2 m3 B ν2 ν3 j)
    intro jn _ acc A hacc hA
    simp only []
    split_ifs
    · exact lo_skip hacc (t2Term_nn K m2 m3 B ν2 ν3 jn)
    · have hpj : Lo (C.t2.p (jn : ℤ)) (pmass ν2 jn) := by
        have := hC.t2.1 (jn : ℤ); rwa [pLo_self] at this
      exact lo_addL hacc (covStep_spec hpj (pmass_nonneg _ _) hC.t3 hC.tA23
        (v := fun y : ℕ => v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) B.Ulo
          B.Uhi (m2 - jn) (m3 - y))
        (vArr_spec fun y _ => (vLo_spec hC.ta2 hC.tb3 hC.tU (m2 - jn) (m3 - y)).2.1)
        (fun y => v01Lo_nonneg _ _ _ _ _ _ _ _)) hA (t2Term_nn K m2 m3 B ν2 ν3 jn)
  · exact lo_zLo (t2Lo_nn K m2 m3 B ν2 ν3)

theorem dSt3_spec (hC : CovSpec C B ν2 ν3 ν23) (K m2 m3 : ℤ) (s23 : α) :
    Lo (dSt3 K m2 m3 s23 C) (T3Lo K m2 m3 B ν2 ν3 ν23 6) := by
  unfold dSt3
  split_ifs
  · unfold T3Lo
    refine lo_fold_range_gen0 _ ?_
      (fun j2 _ => Finset.sum_nonneg fun j3 _ => t3Term_nn K m2 m3 B ν2 ν3 ν23 j2 j3)
    intro j2 hj2 acc A hacc hA
    have hin := lo_fold_range_gen (K.toNat + 1 - j2)
      (g := fun j3 => pmass ν2 j2 * pmass ν3 j3 *
        stepLo ν23 (fun w w' => prangeLo (B.Alo - ν2 - ν3 - ν23) (B.Ahi - ν2 - ν3 - ν23)
          (K - j2 - j3 - w' + 1) (K - j2 - j3 - w))
        (fun w w' => ∑ y ∈ Finset.Ico w w',
          (v10Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
              (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
            v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
              (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
            v11Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
              (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y))) 6)
      (F := fun acc2 (j3n : ℕ) =>
        let j2' : ℤ := j2
        let j3 : ℤ := j3n
        let pj := mulL (C.t2.p j2') (C.t3.p j3)
        if !posB pj then acc2
        else addL acc2 (covStep (K - j2' - j3) pj C.t23 C.tA223 (vArr fun y =>
          addL (addL (vLo 0 (m2 - j2' - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23)
            (vLo 1 (m2 - j2' - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23))
            (vLo 2 (m2 - j2' - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23))))
      ?_ (fun j3 _ => t3Term_nn K m2 m3 B ν2 ν3 ν23 j2 j3) acc A hacc hA
    · refine hin.mono ?_
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (Nat.sub_le (K.toNat + 1) j2))
        (fun j3 _ _ => t3Term_nn K m2 m3 B ν2 ν3 ν23 j2 j3)
      linarith
    intro j3 _ acc2 A2 hacc2 hA2
    simp only []
    split_ifs
    · exact lo_skip hacc2 (t3Term_nn K m2 m3 B ν2 ν3 ν23 j2 j3)
    · have h2 : Lo (C.t2.p (j2 : ℤ)) (pmass ν2 j2) := by
        have := hC.t2.1 (j2 : ℤ); rwa [pLo_self] at this
      have h3 : Lo (C.t3.p (j3 : ℤ)) (pmass ν3 j3) := by
        have := hC.t3.1 (j3 : ℤ); rwa [pLo_self] at this
      have hpj := lo_mulL h2 h3 (pmass_nonneg _ _) (pmass_nonneg _ _)
      have hV : ∀ y < 6, Lo ((vArr fun y : ℕ =>
          addL (addL (vLo 0 (m2 - j2 - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23)
            (vLo 1 (m2 - j2 - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23))
            (vLo 2 (m2 - j2 - y) (m3 - j3 - y) C.ta2 C.tb3 C.tU23)).getD y zLo)
          (v10Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
              (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
            v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
              (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
            v11Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
              (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y)) := by
        refine vArr_spec fun y _ => ?_
        obtain ⟨a, b, c⟩ := vLo_spec hC.ta2 hC.tb3 hC.tU23 (m2 - j2 - y) (m3 - j3 - y)
        exact lo_addL (lo_addL a b (v10Lo_nonneg _ _ _ _ _ _ _ _) (v01Lo_nonneg _ _ _ _ _ _ _ _)) c
          (add_nonneg (v10Lo_nonneg _ _ _ _ _ _ _ _) (v01Lo_nonneg _ _ _ _ _ _ _ _))
          (v11Lo_nonneg _ _ _ _ _ _ _ _)
      exact lo_addL hacc2 (covStep_spec hpj (mul_nonneg (pmass_nonneg _ _) (pmass_nonneg _ _))
        hC.t23 hC.tA223 hV (fun y => add_nonneg (add_nonneg (v10Lo_nonneg _ _ _ _ _ _ _ _)
          (v01Lo_nonneg _ _ _ _ _ _ _ _)) (v11Lo_nonneg _ _ _ _ _ _ _ _)))
        hA2 (t3Term_nn K m2 m3 B ν2 ν3 ν23 j2 j3)
  · exact lo_zLo (t3Lo_nn K m2 m3 B ν2 ν3 ν23)

/-- **`D_cov`**: `dCov` is a lower bound of `DcovLo` (with `W_T = 6`) when the tables satisfy
`CovSpec`. -/
theorem dCov_spec (hC : CovSpec C B ν2 ν3 ν23) (K m2 m3 : ℤ) (s2 s3 s23 : α) :
    Lo (dCov K m2 m3 s2 s3 s23 C) (DcovLo K m2 m3 B ν2 ν3 ν23 6) := by
  unfold dCov DcovLo
  split_ifs
  · exact lo_zLo (add_nonneg (add_nonneg (t1Lo_nn K m2 m3 B ν2) (t2Lo_nn K m2 m3 B ν2 ν3))
      (t3Lo_nn K m2 m3 B ν2 ν3 ν23))
  · exact lo_addL (lo_addL (dSt1_spec hC K m2 m3 s2) (dSt2_spec hC K m2 m3 s3)
      (t1Lo_nn K m2 m3 B ν2) (t2Lo_nn K m2 m3 B ν2 ν3)) (dSt3_spec hC K m2 m3 s23)
      (add_nonneg (t1Lo_nn K m2 m3 B ν2) (t2Lo_nn K m2 m3 B ν2 ν3)) (t3Lo_nn K m2 m3 B ν2 ν3 ν23)

end Gap2.Ovl

end

end TSPConstantL2
