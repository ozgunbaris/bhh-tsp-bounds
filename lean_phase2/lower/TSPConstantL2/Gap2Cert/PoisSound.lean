/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.PoissonBridge
import TSPConstantL2.Gap2.Basic
import TSPCheckL2.Gap2.Pois
import TSPConstant.Num.ElemSound.Exp

/-!
# Soundness of the Poisson bounds (`TSPCheckL2/Gap2/Pois.lean`)

`Q(k, A) = e^{-A} Σ_{j < 3 - k} A^j/j!` (`Qf_eq_sum`), `dQ_k(A) = e^{-A} A^{2-k}/(2-k)!`
(`dQf_eq`), `Sf k A = 1 - Q(k, A)`; with the monotonicity of `Qf` and `Sf` in `A`:
`qUp_sound`, `dqLo_sound`, `pgeLo_sound` (with the series bound `pgeSer_sound`:
`ptail m A ≥ e^{-A} Σ_{i<n} A^{m+i}/(m+i)!`).
-/

open Set MeasureTheory

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2 (polyHi qUp monoLo dqLo pgeLo powFacLo serLo pgeSer pgeBase)
open TSPConstant.DirArithModel (val)

variable {α : Type} [DirArith α] [DirArithModel α]

theorem Qf_eq_sum {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    Qf k A = ∑ j ∈ Finset.range (3 - k), pw A j := by
  rw [Qf_eq_ptail hA, ptail]; ring

theorem Qf_eq_poly {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : k < 3) :
    Qf k A = Real.exp (-A) *
      (if k = 0 then 1 + A + 1 / 2 * (A * A) else if k = 1 then 1 + A else 1) := by
  rw [Qf_eq_sum hA]
  interval_cases k <;> simp [Finset.sum_range_succ, pw, Nat.factorial] <;> ring

theorem Sf_eq_one_sub {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : Sf k A = 1 - Qf k A := by
  rw [Sf_eq_ptail hA, Qf_eq_ptail hA]; ring

theorem dQf_eq {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : k < 3) :
    dQf k A = Real.exp (-A) *
      (if k = 0 then 1 / 2 * (A * A) else if k = 1 then A else 1) := by
  unfold dQf
  rw [Qf_eq_sum hA, Qf_eq_sum hA]
  interval_cases k <;> simp [Finset.sum_range_succ, pw, Nat.factorial] <;> ring

theorem Qf_three_le {k : ℕ} (hk : 3 ≤ k) (A : ℝ) : Qf k A = 0 := by
  unfold Qf
  have : {n : ℕ | n + k ≤ 2} = ∅ := by
    ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega
  rw [this, measure_empty]; rfl

theorem dQf_three_le {k : ℕ} (hk : 3 ≤ k) (A : ℝ) : dQf k A = 0 := by
  unfold dQf; rw [Qf_three_le hk, Qf_three_le (by omega)]; ring

theorem polyHi_sound {a : α × Bool} {A : ℝ} (ha : Hi a A) (hA : 0 ≤ A) {k : ℕ} (hk : k < 3) :
    Hi (polyHi a k) (if k = 0 then 1 + A + 1 / 2 * (A * A) else if k = 1 then 1 + A else 1) := by
  have h1 : Hi (cUp (α := α) 1 0) 1 := (hi_cUp (α := α) 1 0).mono (by norm_num)
  have hh : Hi (cUp (α := α) 1 1) (1 / 2) := (hi_cUp (α := α) 1 1).mono (by norm_num)
  interval_cases k
  · simp only [polyHi, if_true]
    exact hi_add (hi_add h1 ha) (hi_mul hh (hi_mul ha ha hA hA) (by norm_num) (by positivity))
  · simp only [polyHi, one_ne_zero, if_false, if_true]
    exact hi_add h1 ha
  · simp only [polyHi]
    simpa using h1

theorem monoLo_sound {a : α × Bool} {A : ℝ} (ha : Lo a A) (hA : 0 ≤ A) {k : ℕ} (hk : k < 3) :
    Lo (monoLo a k) (if k = 0 then 1 / 2 * (A * A) else if k = 1 then A else 1) := by
  have h1 : Lo (cDn (α := α) 1 0) 1 := (lo_cDn (α := α) 1 0).mono (by norm_num)
  have hh : Lo (cDn (α := α) 1 1) (1 / 2) := (lo_cDn (α := α) 1 1).mono (by norm_num)
  interval_cases k
  · simp only [monoLo, if_true]
    exact lo_mul hh (lo_mul ha ha hA hA) (by norm_num) (by positivity)
  · simpa [monoLo] using ha
  · simpa [monoLo] using h1

/-- **`qUp`**: an upper bound of `Q(k, A')` for every `A' ≥ val A ≥ 0`. -/
theorem qUp_sound {A : α} (hA : 0 ≤ val A) (k : ℕ) {A' : ℝ} (hA' : val A ≤ A') :
    Hi (qUp A k) (Qf k A') := by
  unfold qUp
  split_ifs with hk
  · have hQ : Qf k A' ≤ Qf k (val A) := Qf_anti_A k hA'
    refine Hi.mono ?_ hQ
    refine hi_min ?_ ((hi_cUp (α := α) 1 0).mono (by simpa using Qf_le_one k (val A)))
    rw [Qf_eq_poly hA hk]
    exact hi_mul (expNegHi_sound (lo_chk A) hA) (polyHi_sound (hi_chk A) hA hk) (by positivity)
      (by split_ifs <;> positivity)
  · rw [Qf_three_le (by omega)]
    exact hi_zHi le_rfl

/-- **`dqLo`**: a lower bound of `dQ_k(val A)` for `val A ≥ 0`. -/
theorem dqLo_sound {A : α} (hA : 0 ≤ val A) (k : ℕ) : Lo (dqLo A k) (dQf k (val A)) := by
  unfold dqLo
  split_ifs with hk
  · rw [dQf_eq hA hk]
    exact lo_max (lo_mul (expNegLo_sound (hi_chk A)) (monoLo_sound (lo_chk A) hA hk)
      (by positivity) (by split_ifs <;> positivity)) (lo_zLo (by
        rw [← dQf_eq hA hk]; exact dQf_nonneg k (val A)))
  · rw [dQf_three_le (by omega)]
    exact lo_zLo le_rfl

/-- The truncated series is below the tail: `Σ_{i<n} pw A (m + i) ≤ ptail m A`. -/
theorem sum_pw_le_ptail {A : ℝ} (hA : 0 ≤ A) (m n : ℕ) :
    ∑ i ∈ Finset.range n, pw A (m + i) ≤ ptail m A := by
  have hs := summable_pw hA
  have h1 := hs.sum_add_tsum_nat_add m
  rw [tsum_pw hA] at h1
  have h2 : ∑ i ∈ Finset.range n, pw A (i + m) ≤ ∑' i, pw A (i + m) :=
    Summable.sum_le_tsum _ (fun i _ => pw_nonneg hA _) ((summable_nat_add_iff m).mpr hs)
  have e : ∑ i ∈ Finset.range n, pw A (m + i) = ∑ i ∈ Finset.range n, pw A (i + m) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  unfold ptail
  linarith

theorem hi_cUp_succ (j : ℕ) : Hi (cUp (α := α) ((j + 1 : ℕ) : ℤ) 0) ((j : ℝ) + 1) :=
  (hi_cUp (α := α) ((j + 1 : ℕ) : ℤ) 0).mono (le_of_eq (by push_cast; ring))

theorem powFacLo_sound {a : α × Bool} {A : ℝ} (ha : Lo a A) (hA : 0 ≤ A) :
    ∀ m : ℕ, Lo (powFacLo a m) (A ^ m / (m.factorial : ℝ))
  | 0 => by
    simp only [powFacLo]
    exact (lo_cDn (α := α) 1 0).mono (by norm_num)
  | m + 1 => by
    simp only [powFacLo]
    have h := lo_div (lo_mul (powFacLo_sound ha hA m) ha (by positivity) hA) (hi_cUp_succ m)
      (by positivity) (by positivity)
    refine h.mono (le_of_eq ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

theorem serLo_sound {a : α × Bool} {A : ℝ} (ha : Lo a A) (hA : 0 ≤ A) :
    ∀ (n j : ℕ) {t : α × Bool}, Lo t (A ^ j / (j.factorial : ℝ)) →
      Lo (serLo a j n t) (∑ i ∈ Finset.range n, A ^ (j + i) / ((j + i).factorial : ℝ))
  | 0, j, t, _ => by
    simp only [serLo, Finset.range_zero, Finset.sum_empty]
    exact lo_zLo le_rfl
  | n + 1, j, t, ht => by
    simp only [serLo]
    split_ifs with h
    · have hn := lo_div (lo_mul ht ha (by positivity) hA) (hi_cUp_succ j) (by positivity)
        (by positivity)
      have hn' : Lo (divLo (mulLo t a) (cUp ((j + 1 : ℕ) : ℤ) 0))
          (A ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        refine hn.mono (le_of_eq ?_)
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
        have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
      refine (lo_add ht (serLo_sound ha hA n (j + 1) hn')).mono (le_of_eq ?_)
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega]
    · exact lo_zLo (Finset.sum_nonneg fun i _ => by positivity)

/-- **`pgeSer`**: the series bound is a lower bound of `P(Poisson(A') + k ≥ 3)` for every
`A' ≥ val A ≥ 0`. -/
theorem pgeSer_sound {A : α} (hA : 0 ≤ val A) (k : ℕ) {A' : ℝ} (hA' : val A ≤ A') :
    Lo (pgeSer A k) (Sf k A') := by
  unfold pgeSer
  have hs := serLo_sound (lo_chk A) hA 25 (3 - k) (powFacLo_sound (lo_chk A) hA (3 - k))
  have h := lo_mul (expNegLo_sound (hi_chk A)) hs (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => by positivity)
  refine h.mono ?_
  calc Real.exp (-val A) * ∑ i ∈ Finset.range 25, val A ^ (3 - k + i) / ((3 - k + i).factorial : ℝ)
      = ∑ i ∈ Finset.range 25, pw (val A) (3 - k + i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold pw; ring
    _ ≤ ptail (3 - k) (val A) := sum_pw_le_ptail hA _ _
    _ = Sf k (val A) := (Sf_eq_ptail hA k).symm
    _ ≤ Sf k A' := Sf_mono_A k hA'

theorem pgeBase_sound {A : α} (hA : 0 ≤ val A) (k : ℕ) {A' : ℝ}
    (hA' : val A ≤ A') : Lo (pgeBase A k) (Sf k A') := by
  unfold pgeBase
  refine lo_max ?_ (lo_zLo (Sf_nonneg k A'))
  have h := lo_sub ((lo_cDn (α := α) 1 0)) (qUp_sound hA k hA')
  rw [Sf_eq_one_sub (hA.trans hA')]
  exact h.mono (by norm_num)

/-- **`pgeLo`**: a lower bound of `P(Poisson(A') + k ≥ 3)` for every `A' ≥ val A ≥ 0`. -/
theorem pgeLo_sound {A : α} (hA : 0 ≤ val A) (k : ℕ) {A' : ℝ} (hA' : val A ≤ A') :
    Lo (pgeLo A k) (Sf k A') := by
  unfold pgeLo
  split_ifs with hk h1
  · exact pgeBase_sound hA k hA'
  · exact lo_max (pgeBase_sound hA k hA') (pgeSer_sound hA k hA')
  · have : Sf k A' = 1 := by
      rw [Sf_eq_one_sub (hA.trans hA'), Qf_three_le (by omega)]; ring
    rw [this]
    exact (lo_cDn (α := α) 1 0).mono (by norm_num)

end Gap2

end

end TSPConstantL2
