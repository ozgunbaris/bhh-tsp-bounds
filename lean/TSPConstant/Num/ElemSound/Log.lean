/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound.Basic
import TSPCheck.Elem.Log

/-!
# Soundness of the logarithm of a rational number

Helper module of WP-N2a (BLUEPRINT.md Section 5.6) for the code of `TSPCheck/Elem/Log.lean`. The
real side: the Horner form of `∑_{i<n} x^{i+1}/(i+1)` (`mul_hornL_eq`), the bound
`|∑_{i<48} x^{i+1}/(i+1) + log(1 - x)| ≤ 2^-77` for `0 ≤ x ≤ 1/3` (`log_one_sub_series`, from
`Real.abs_log_sub_add_sum_range_le`), `log 2 = -log(3/4) - log(2/3)` (`log_two_eq`) and
`log (p/q) = k log 2 + log (a/b)` for the scaled pair of `logScale` (`log_logScale`).

Main results, for every model of a `DirArith` instance and all natural numbers `p, q`:
* `logRatLo_sound : Lo (logRatLo p q) (Real.log (p / q))`;
* `logRatHi_sound : Hi (logRatHi p q) (Real.log (p / q))`;
* `log2Lo_sound`, `log2Hi_sound`; `logOneSubLo_sound`, `logOneSubHi_sound` for
  `-log(1 - m/d)` with `0 < d` and `3m ≤ d`.
The flags are `false` unless `p > 0` and `q > 0`.
-/

namespace TSPConstant

namespace Elem

open TSPCheck TSPCheck.Elem

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

namespace WP_N2a

/-- The real Horner recursion of `logHornLo`, `logHornHi`. -/
noncomputable def hornL (x : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | j + 1, h => hornL x j (1 / (j + 1) + x * h)

theorem hornL_eq (x : ℝ) (j : ℕ) (h : ℝ) :
    hornL x j h = (∑ i ∈ Finset.range j, x ^ i / (i + 1)) + x ^ j * h := by
  induction j generalizing h with
  | zero => simp [hornL]
  | succ j ih =>
    rw [hornL, ih, Finset.sum_range_succ]
    ring

theorem hornL_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ (j : ℕ) (h : ℝ), 0 ≤ h → 0 ≤ hornL x j h := by
  intro j
  induction j with
  | zero => intro h h0; simpa [hornL] using h0
  | succ j ih => intro h h0; exact ih _ (by positivity)

theorem mul_hornL_eq (x : ℝ) (n : ℕ) :
    x * hornL x n 0 = ∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1) := by
  rw [hornL_eq, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem log_one_sub_series {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) :
    |(∑ i ∈ Finset.range 48, x ^ (i + 1) / (i + 1)) + Real.log (1 - x)| ≤ 1 / 2 ^ 77 := by
  have h1 : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le h1 48
  rw [abs_of_nonneg hx0] at hb
  refine hb.trans ?_
  have hp : x ^ (48 + 1) ≤ (1 / 3) ^ (48 + 1) := pow_le_pow_left₀ hx0 hx _
  have hd : (2 : ℝ) / 3 ≤ 1 - x := by linarith
  calc x ^ (48 + 1) / (1 - x) ≤ (1 / 3) ^ (48 + 1) / (2 / 3) :=
        div_le_div₀ (by positivity) hp (by norm_num) hd
    _ ≤ 1 / 2 ^ 77 := by norm_num

theorem log_two_eq : Real.log 2 = -Real.log (1 - 1 / 4) + -Real.log (1 - 1 / 3) := by
  have h : Real.log ((1 - 1 / 4) * (1 - 1 / 3)) = Real.log (1 - 1 / 4) + Real.log (1 - 1 / 3) :=
    Real.log_mul (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) - 1 / 4) * (1 - 1 / 3) = 2⁻¹ := by norm_num
  rw [h2, Real.log_inv] at h
  linarith

/-- `log (p/q) = k log 2 + log (a/b)` for `(a, b) = logScale p q k`. -/
theorem log_logScale {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℤ) :
    Real.log ((p : ℝ) / q) = k * Real.log 2 +
      Real.log (((logScale p q k).1 : ℝ) / (logScale p q k).2) := by
  simp only [logScale]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  push_cast
  have e1 : Real.log ((p : ℝ) * 2 ^ (-k).toNat / ((q : ℝ) * 2 ^ k.toNat)) =
      Real.log p + (-k).toNat * Real.log 2 - (Real.log q + k.toNat * Real.log 2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [e1, Real.log_div hp'.ne' hq'.ne']
  have hk : ((k.toNat : ℤ) : ℝ) - (((-k).toNat : ℤ) : ℝ) = k := by
    have := Int.toNat_sub_toNat_neg k
    exact_mod_cast this
  push_cast at hk
  linear_combination (Real.log 2) * hk

theorem logReduce_eq (p q : ℕ) : ∃ k : ℤ, logReduce p q = (k, logScale p q k) := by
  unfold logReduce
  dsimp only
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end WP_N2a

open WP_N2a

theorem logHornLo_sound {xl : α × Bool} {x : ℝ} (hxl : Lo xl x) (hx : 0 ≤ x) :
    ∀ (j : ℕ) (b : α × Bool) (h : ℝ), 0 ≤ h → Lo b h → Lo (logHornLo xl j b) (hornL x j h) := by
  intro j
  induction j with
  | zero => intro b h _ hb; simpa [logHornLo, hornL] using hb
  | succ j ih =>
    intro b h h0 hb
    rw [logHornLo, hornL]
    apply ih _ _ (by positivity)
    have e1 := lo_divNat (lo_cDn (α := α) 1 0) (by norm_num) (Nat.succ_pos j)
    have e2 := lo_add e1 (lo_mul hxl hb hx h0)
    refine e2.mono (le_of_eq ?_)
    push_cast
    ring

theorem logHornHi_sound {xh : α × Bool} {x : ℝ} (hxh : Hi xh x) (hx : 0 ≤ x) :
    ∀ (j : ℕ) (b : α × Bool) (h : ℝ), 0 ≤ h → Hi b h → Hi (logHornHi xh j b) (hornL x j h) := by
  intro j
  induction j with
  | zero => intro b h _ hb; simpa [logHornHi, hornL] using hb
  | succ j ih =>
    intro b h h0 hb
    rw [logHornHi, hornL]
    apply ih _ _ (by positivity)
    have e1 := hi_divNat (hi_cUp (α := α) 1 0) (by norm_num) (j + 1)
    have e2 := hi_add e1 (hi_mul hxh hb hx h0)
    refine e2.mono (le_of_eq ?_)
    push_cast
    ring

/-- Lower bound of `L(m/d) = -log(1 - m/d)` for `0 < d`, `3m ≤ d`. -/
theorem logOneSubLo_sound {m d : ℕ} (hd : 0 < d) (h3 : 3 * m ≤ d) :
    Lo (logOneSubLo m d : α × Bool) (-Real.log (1 - (m : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 ≤ (m : ℝ) / d := by positivity
  have hx1 : (m : ℝ) / d ≤ 1 / 3 := by
    rw [div_le_iff₀ hd']
    have : (3 * m : ℝ) ≤ d := by exact_mod_cast h3
    linarith
  have hxl := lo_div (lo_cDn (α := α) (m : Int) 0) (hi_cUp (α := α) (d : Int) 0) (by positivity)
    (by simpa using hd')
  have hxl' : Lo (divLo (cDn (m : Int) 0) (cUp (d : Int) 0) : α × Bool) ((m : ℝ) / d) :=
    hxl.mono (le_of_eq (by simp))
  have hH := logHornLo_sound hxl' hx0 48 zLo 0 le_rfl (lo_zLo le_rfl)
  have hS := lo_mul hxl' hH hx0 (hornL_nonneg hx0 48 0 le_rfl)
  have h := lo_sub hS (hi_cUp (α := α) 1 77)
  unfold logOneSubLo
  refine h.mono ?_
  rw [mul_hornL_eq]
  have := (abs_le.mp (log_one_sub_series hx0 hx1)).2
  norm_num at this ⊢
  linarith

/-- Upper bound of `L(m/d) = -log(1 - m/d)` for `0 < d`, `3m ≤ d`. -/
theorem logOneSubHi_sound {m d : ℕ} (hd : 0 < d) (h3 : 3 * m ≤ d) :
    Hi (logOneSubHi m d : α × Bool) (-Real.log (1 - (m : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 ≤ (m : ℝ) / d := by positivity
  have hx1 : (m : ℝ) / d ≤ 1 / 3 := by
    rw [div_le_iff₀ hd']
    have : (3 * m : ℝ) ≤ d := by exact_mod_cast h3
    linarith
  have hxh := hi_div (hi_cUp (α := α) (m : Int) 0) (lo_cDn (α := α) (d : Int) 0) (by positivity)
  have hxh' : Hi (divHi (cUp (m : Int) 0) (cDn (d : Int) 0) : α × Bool) ((m : ℝ) / d) :=
    hxh.mono (le_of_eq (by simp))
  have hH := logHornHi_sound hxh' hx0 48 zHi 0 le_rfl (hi_zHi le_rfl)
  have hS := hi_mul hxh' hH hx0 (hornL_nonneg hx0 48 0 le_rfl)
  have h := hi_add hS (hi_cUp (α := α) 1 77)
  unfold logOneSubHi
  refine h.mono ?_
  rw [mul_hornL_eq]
  have := (abs_le.mp (log_one_sub_series hx0 hx1)).1
  norm_num at this ⊢
  linarith

theorem log2Lo_sound : Lo (log2Lo : α × Bool) (Real.log 2) := by
  have h := lo_add (logOneSubLo_sound (α := α) (m := 1) (d := 4) (by norm_num) (by norm_num))
    (logOneSubLo_sound (α := α) (m := 1) (d := 3) (by norm_num) (by norm_num))
  refine h.mono (le_of_eq ?_)
  rw [log_two_eq]
  norm_num

theorem log2Hi_sound : Hi (log2Hi : α × Bool) (Real.log 2) := by
  have h := hi_add (logOneSubHi_sound (α := α) (m := 1) (d := 4) (by norm_num) (by norm_num))
    (logOneSubHi_sound (α := α) (m := 1) (d := 3) (by norm_num) (by norm_num))
  refine h.mono (le_of_eq ?_)
  rw [log_two_eq]
  norm_num

theorem log_reduced_eq {a b : ℕ} (hb : 0 < b) (h1 : 2 * b ≤ 3 * a) :
    (b ≤ a → Real.log ((a : ℝ) / b) = -Real.log (1 - ((a - b : ℕ) : ℝ) / a)) ∧
    (¬ b ≤ a → Real.log ((a : ℝ) / b) = -(-Real.log (1 - ((b - a : ℕ) : ℝ) / b))) := by
  have ha : 0 < a := by omega
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · intro hba
    rw [Nat.cast_sub hba]
    have : 1 - ((a : ℝ) - b) / a = b / a := by field_simp; ring
    rw [this, Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
    ring
  · intro hba
    rw [Nat.cast_sub (by omega)]
    have : 1 - ((b : ℝ) - a) / b = a / b := by field_simp; ring
    rw [this]
    ring

theorem logZLo_sound {a b : ℕ} (hb : 0 < b) (h21 : 2 * b ≤ 3 * a) (h34 : 3 * a ≤ 4 * b) :
    Lo ((if b ≤ a then logOneSubLo (a - b) a else negB (logOneSubHi (b - a) b)) : α × Bool)
      (Real.log ((a : ℝ) / b)) := by
  split_ifs with h
  · rw [(log_reduced_eq hb h21).1 h]
    exact logOneSubLo_sound (by omega) (by omega)
  · rw [(log_reduced_eq hb h21).2 h]
    exact lo_neg (logOneSubHi_sound hb (by omega))

theorem logZHi_sound {a b : ℕ} (hb : 0 < b) (h21 : 2 * b ≤ 3 * a) (h34 : 3 * a ≤ 4 * b) :
    Hi ((if b ≤ a then logOneSubHi (a - b) a else negB (logOneSubLo (b - a) b)) : α × Bool)
      (Real.log ((a : ℝ) / b)) := by
  split_ifs with h
  · rw [(log_reduced_eq hb h21).1 h]
    exact logOneSubHi_sound (by omega) (by omega)
  · rw [(log_reduced_eq hb h21).2 h]
    exact hi_neg (logOneSubLo_sound hb (by omega))

theorem logKLo_sound (k : ℤ) :
    Lo ((if 0 ≤ k then mulLo (cDn k 0) log2Lo else negB (mulHi (cUp (-k) 0) log2Hi)) :
      α × Bool) (k * Real.log 2) := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  split_ifs with h
  · have hk0 : (0 : ℝ) ≤ ((k : ℤ) : ℝ) / 2 ^ 0 := by simpa using h
    have := lo_mul (lo_cDn (α := α) k 0) log2Lo_sound hk0 hl2
    simpa using this
  · have hk0 : (0 : ℝ) ≤ ((-k : ℤ) : ℝ) / 2 ^ 0 := by
      have : 0 ≤ -k := by omega
      simpa using this
    have := lo_neg (hi_mul (hi_cUp (α := α) (-k) 0) log2Hi_sound hk0 hl2)
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

theorem logKHi_sound (k : ℤ) :
    Hi ((if 0 ≤ k then mulHi (cUp k 0) log2Hi else negB (mulLo (cDn (-k) 0) log2Lo)) :
      α × Bool) (k * Real.log 2) := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  split_ifs with h
  · have hk0 : (0 : ℝ) ≤ ((k : ℤ) : ℝ) / 2 ^ 0 := by simpa using h
    have := hi_mul (hi_cUp (α := α) k 0) log2Hi_sound hk0 hl2
    simpa using this
  · have hk0 : (0 : ℝ) ≤ ((-k : ℤ) : ℝ) / 2 ^ 0 := by
      have : 0 ≤ -k := by omega
      simpa using this
    have := hi_neg (lo_mul (lo_cDn (α := α) (-k) 0) log2Lo_sound hk0 hl2)
    refine this.mono (le_of_eq ?_)
    push_cast
    ring

/-- **Lower bound of `log (p/q)`**: `Lo (logRatLo p q) (Real.log (p / q))`. -/
theorem logRatLo_sound (p q : ℕ) : Lo (logRatLo p q : α × Bool) (Real.log ((p : ℝ) / q)) := by
  obtain ⟨k, hk⟩ := logReduce_eq p q
  unfold logRatLo
  rw [hk]
  dsimp only
  split
  · rename_i hc
    simp only [logOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hp, hq⟩, ⟨hb, h21⟩, h34⟩ := hc
    rw [log_logScale hp hq k]
    exact lo_add (logKLo_sound k) (logZLo_sound hb h21 h34)
  · intro h
    exact absurd h (by simp)

/-- **Upper bound of `log (p/q)`**: `Hi (logRatHi p q) (Real.log (p / q))`. -/
theorem logRatHi_sound (p q : ℕ) : Hi (logRatHi p q : α × Bool) (Real.log ((p : ℝ) / q)) := by
  obtain ⟨k, hk⟩ := logReduce_eq p q
  unfold logRatHi
  rw [hk]
  dsimp only
  split
  · rename_i hc
    simp only [logOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hp, hq⟩, ⟨hb, h21⟩, h34⟩ := hc
    rw [log_logScale hp hq k]
    exact hi_add (logKHi_sound k) (logZHi_sound hb h21 h34)
  · intro h
    exact absurd h (by simp)

end Elem

end TSPConstant
