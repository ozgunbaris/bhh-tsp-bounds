/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.JSound
import TSPConstant.Cert.TSound
import TSPConstant.Lower.Assembly
import TSPConstant.Num.FixSound
import TSPConstant.Cert.JFastSound
import TSPConstant.Cert.TFastSound
import TSPConstant.Num.FloatModel.Lower
import TSPConstant.Cert.GapFastSound.Float
import TSPConstant.Cert.MbarSound.Fast
import TSPConstant.Cert.WFastSound

/-!
# Combination of the checked lower bounds

Owned by WP-N10 (BLUEPRINT.md Section 4.2). `eventually_lower_of_checks` is the shape of the
M1-L form in eventual form, `t - ε ≤ E L_n/√n` for all large `n` (REVIEW_1.md finding 2), with a
complete proof from the two soundness theorems and `eventually_lower_M1`; `lower_of_checks` (BC:238)
is the same bound for every BHH constant `β`. The hypotheses `hJ` and `hT` are the shard theorems
of `TSPShardsSmall` or `TSPShards`. `val_kappa0Fix64` and `val_c0Fix64` are the hypotheses `hκ`,
`hc` of every soundness theorem for the monomorphic checkers `<term>.<check>Fix64`, which evaluate
the generic checkers at `kappa0Fix64` and `c0Fix64`. WP-N10 adds the shapes of the later
milestones here.

The two helpers in `TSPConstant.WP_N10` serve the combinations that `scripts/gen_shards.py`
writes: the cuts and bounds of the shards are read from lists of numerals, `monotone_getD` gives the
hypothesis `Monotone cut`, and `sum_val_getD` turns the sum of the shard bounds into the sum of a
list of numerators over `2^64`, which `norm_num` evaluates.

WP-N10c adds, in `TSPConstant.WP_N10c`, the combinations of the later milestones for the checkers
on doubles. `eventually_lower_M1_of_bounds`, `_M2_`, `_M3_` and `_B5_of_bounds` take one bound per
term (an upper bound of `J` and lower bounds of `T`, `T2`, `T3`, the gap term `A`, `M` and `W`) and
give `t - ε ≤ E L_n/√n` for all large `n` whenever `t` is at most the sum of Theorem 4.1 with
Propositions 5.3, 6.7, 7.4 and 8.3 (the forms of `TSPConstant.Lower.Assembly`).
`eventually_lower_mono` passes an eventual form to a smaller constant. `dyNum w` is the exact
value of the finite nonnegative double with bit pattern `w`, times `2^1075`, and `sum_fval_getD`
turns the sum of the shard bounds read from a list of bit patterns into one natural number over
`2^1075`. `sum_fval_ge` and `sum_fval_le` compare that sum with a decimal `a / 10^d` by an
inequality of natural numbers, which `decide +kernel` checks, so that the generated statements
carry short numerals.
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- `κ₀` is exact in `Fix 64`. -/
theorem val_kappa0Fix64 : val kappa0Fix64 = kappa0 := by
  rw [fix_val_eq, kappa0Fix64, kappa0]
  norm_num

/-- `c₀` is exact in `Fix 64`. -/
theorem val_c0Fix64 : val c0Fix64 = c0 := by
  rw [fix_val_eq, c0Fix64, c0]
  norm_num

/-- M1-L shape in eventual form (Theorem 4.1 with Propositions 5.3 and 6.7): the constant `t`
of the J and T checks of one grid satisfies `t - ε ≤ E L_n/√n` for all large `n`. -/
theorem eventually_lower_of_checks {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (gJ : JGrid) (gT : TGrid)
    (KJ KT : ℕ) (cutJ cutT : ℕ → ℕ) (bJ bT : ℕ → α) (hM : 0 < gJ.M)
    (h0 : cutJ 0 = 0) (hK : cutJ KJ = gJ.M) (hmonoJ : Monotone cutJ) (hmonoT : Monotone cutT)
    (hJ : ∀ k < KJ, TSPCheck.J.rows κ c gJ (cutJ k) (cutJ (k + 1)) (bJ k) = true)
    (hT : ∀ k < KT, TSPCheck.T.range κ c gT (cutT k) (cutT (k + 1)) (bT k) = true)
    {t : ℝ} (ht : t ≤ 15 / 8 * kappa0 + c0 -
      (∑ k ∈ Finset.range KJ, val (bJ k) + 1 / 10 ^ 20) / 2 + ∑ k ∈ Finset.range KT, val (bT k)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  have hJb := J_def_le_of_rows hκ hc gJ KJ cutJ bJ hM h0 hK hmonoJ hJ
  obtain ⟨cT, hcT⟩ := TCells_of_ranges hκ hc gT KT cutT bT hmonoT hT
  intro ε hε
  filter_upwards [eventually_lower_M1 kappa0_pos kappa0_lt_one c0_neg cT ε hε] with n hn
  linarith

/-- M1-L shape: the checked constant from the J and T checks of one grid. -/
theorem lower_of_checks {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (gJ : JGrid) (gT : TGrid)
    (KJ KT : ℕ) (cutJ cutT : ℕ → ℕ) (bJ bT : ℕ → α) (hM : 0 < gJ.M)
    (h0 : cutJ 0 = 0) (hK : cutJ KJ = gJ.M) (hmonoJ : Monotone cutJ) (hmonoT : Monotone cutT)
    (hJ : ∀ k < KJ, TSPCheck.J.rows κ c gJ (cutJ k) (cutJ (k + 1)) (bJ k) = true)
    (hT : ∀ k < KT, TSPCheck.T.range κ c gT (cutT k) (cutT (k + 1)) (bT k) = true)
    {t : ℝ} (ht : t ≤ 15 / 8 * kappa0 + c0 -
      (∑ k ∈ Finset.range KJ, val (bJ k) + 1 / 10 ^ 20) / 2 + ∑ k ∈ Finset.range KT, val (bT k))
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : t ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ
    (eventually_lower_of_checks hκ hc gJ gT KJ KT cutJ cutT bJ bT hM h0 hK hmonoJ hmonoT hJ hT ht)

namespace WP_N10

/-- A cut function read from a sorted list, with a default at least every entry, is monotone. -/
theorem monotone_getD (l : List ℕ) (d : ℕ) (hl : l.Pairwise (· ≤ ·)) (hd : ∀ x ∈ l, x ≤ d) :
    Monotone fun k => l.getD k d := by
  intro i j hij
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
      Option.getD_some]
    rcases hij.lt_or_eq with h | h
    · exact List.Pairwise.rel_getElem_of_lt hi hj hl h
    · subst h
      exact le_rfl
  · rw [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
    by_cases hi : i < l.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact hd _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]

/-- The sum of shard bounds read from a list `l` of numerators is `(∑ l) / 2^64`. -/
theorem sum_val_getD (b : ℕ → Fix 64) (l : List ℤ) (hb : ∀ k, b k = ⟨l.getD k 0⟩) (K : ℕ)
    (hK : l.length = K) : ∑ k ∈ Finset.range K, val (b k) = (l.sum : ℝ) / 2 ^ 64 := by
  subst hK
  simp only [hb, fix_val_eq]
  rw [← Finset.sum_div]
  congr 1
  clear hb b
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons, Int.cast_add]
    ring

end WP_N10

namespace WP_N10c

/-- M1-L with one bound per term (Theorem 4.1 with Propositions 5.3 and 6.7). -/
theorem eventually_lower_M1_of_bounds {Jb Tb t : ℝ} (hJ : J_def kappa0 c0 ≤ Jb)
    (hT : ∃ C : TCells kappa0 c0, Tb ≤ C.value) (ht : t ≤ 15 / 8 * kappa0 + c0 - Jb / 2 + Tb) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  obtain ⟨cT, hcT⟩ := hT
  intro ε hε
  filter_upwards [eventually_lower_M1 kappa0_pos kappa0_lt_one c0_neg cT ε hε] with n hn
  linarith

/-- M2-L with one bound per term: M1-L with the terms `T2` and `T3` of Proposition 7.4. -/
theorem eventually_lower_M2_of_bounds {Jb Tb T2b T3b t : ℝ} (hJ : J_def kappa0 c0 ≤ Jb)
    (hT : ∃ C : TCells kappa0 c0, Tb ≤ C.value) (hT2 : ∃ C : T2Cells kappa0 c0, T2b ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, T3b ≤ C.value)
    (ht : t ≤ 15 / 8 * kappa0 + c0 - Jb / 2 + Tb + T2b + T3b) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  intro ε hε
  filter_upwards [eventually_lower_M2 kappa0_pos kappa0_lt_one c0_neg cT cT2 cT3 ε hε] with n hn
  linarith

/-- M3-L with one bound per term: M2-L with the gap term `A`. -/
theorem eventually_lower_M3_of_bounds {Jb Tb T2b T3b Ab t : ℝ} (hJ : J_def kappa0 c0 ≤ Jb)
    (hT : ∃ C : TCells kappa0 c0, Tb ≤ C.value) (hT2 : ∃ C : T2Cells kappa0 c0, T2b ≤ C.value)
    (hT3 : ∃ C : T3Cells kappa0 c0, T3b ≤ C.value) (hA : ∃ A : GapData kappa0 c0, Ab ≤ A.value)
    (ht : t ≤ 15 / 8 * kappa0 + c0 - Jb / 2 + Tb + T2b + T3b + Ab) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  obtain ⟨cA, hcA⟩ := hA
  intro ε hε
  filter_upwards [eventually_lower_M3 kappa0_pos kappa0_lt_one c0_neg cT cT2 cT3 cA ε hε]
    with n hn
  linarith

/-- The full sum `B5` with one bound per term: M3-L with the terms `M` and `W` (Proposition 8.3). -/
theorem eventually_lower_B5_of_bounds {Jb Tb T2b T3b Ab Mb Wb t : ℝ}
    (hJ : J_def kappa0 c0 ≤ Jb) (hT : ∃ C : TCells kappa0 c0, Tb ≤ C.value)
    (hT2 : ∃ C : T2Cells kappa0 c0, T2b ≤ C.value) (hT3 : ∃ C : T3Cells kappa0 c0, T3b ≤ C.value)
    (hA : ∃ A : GapData kappa0 c0, Ab ≤ A.value) (hM : ∃ C : MCells kappa0 c0, Mb ≤ C.value)
    (hW : Wb ≤ W_def kappa0 c0)
    (ht : t ≤ 15 / 8 * kappa0 + c0 - Jb / 2 + Tb + T2b + T3b + Ab + Mb + Wb) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  obtain ⟨cT, hcT⟩ := hT
  obtain ⟨cT2, hcT2⟩ := hT2
  obtain ⟨cT3, hcT3⟩ := hT3
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cM, hcM⟩ := hM
  intro ε hε
  filter_upwards [eventually_lower_B5 kappa0_pos kappa0_lt_one c0_neg cT cT2 cT3 cA cM ε hε]
    with n hn
  linarith

/-- An eventual lower bound `t` gives every smaller constant `s`. -/
theorem eventually_lower_mono {s t : ℝ} (hst : s ≤ t)
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      t - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      s - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  fun ε hε => (h ε hε).mono fun _ hn => by linarith

/-- `2^1075` times the value of the finite nonnegative double with bit pattern `w`. -/
def dyNum (w : UInt64) : ℕ :=
  if w.toNat / 2 ^ 52 = 0 then 2 * (w.toNat % 2 ^ 52)
  else (2 ^ 52 + w.toNat % 2 ^ 52) * 2 ^ (w.toNat / 2 ^ 52)

/-- `2^(e - 1075) = 2^e / 2^1075` for a natural number `e`. -/
theorem two_zpow_sub (e : ℕ) : (2 : ℝ) ^ ((e : ℤ) - 1075) = 2 ^ e / 2 ^ 1075 := by
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, show (1075 : ℤ) = ((1075 : ℕ) : ℤ) from rfl,
    zpow_natCast]

/-- The value of a finite nonnegative double is `dyNum` over `2^1075`. -/
theorem fval_ofBits_dyNum (w : UInt64) (hw : w.toNat < 2047 * 2 ^ 52) :
    WP_N11.fval (Float.ofBits w) = (dyNum w : ℝ) / 2 ^ 1075 := by
  rw [WP_N11.fval_ofBits w (by omega), WP_N11.bval_pos _ (by omega)]
  unfold WP_N11.mag dyNum
  split_ifs with h
  · rw [show (-1074 : ℤ) = ((1 : ℕ) : ℤ) - 1075 from rfl, two_zpow_sub, pow_one]
    push_cast
    generalize (2 : ℝ) ^ 1075 = D
    ring
  · rw [two_zpow_sub]
    push_cast
    generalize (2 : ℝ) ^ 1075 = D
    ring

/-- The sum of shard bounds read from a list `l` of bit patterns of finite nonnegative doubles is
the sum of `dyNum` over `l`, divided by `2^1075`. -/
theorem sum_fval_getD (b : ℕ → Float) (l : List UInt64)
    (hb : ∀ k, b k = Float.ofBits (l.getD k 0)) (K : ℕ) (hK : l.length = K)
    (hl : (l.all fun w => decide (w.toNat < 2047 * 2 ^ 52)) = true) (N : ℕ)
    (hN : (l.map dyNum).sum = N) :
    ∑ k ∈ Finset.range K, WP_N11.fval (b k) = (N : ℝ) / 2 ^ 1075 := by
  subst hK hN
  simp only [hb]
  clear hb b
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih hl.2, List.map_cons, List.sum_cons,
      fval_ofBits_dyNum a hl.1, Nat.cast_add]
    generalize (2 : ℝ) ^ 1075 = D
    ring

/-- A lower bound `a / 10^d` of the sum of shard bounds read from a list of bit patterns, from an
inequality of natural numbers that the kernel decides. -/
theorem sum_fval_ge (b : ℕ → Float) (l : List UInt64)
    (hb : ∀ k, b k = Float.ofBits (l.getD k 0)) (K : ℕ) (hK : l.length = K)
    (hl : (l.all fun w => decide (w.toNat < 2047 * 2 ^ 52)) = true) (a d : ℕ)
    (h : a * 2 ^ 1075 ≤ (l.map dyNum).sum * 10 ^ d) :
    (a : ℝ) / 10 ^ d ≤ ∑ k ∈ Finset.range K, WP_N11.fval (b k) := by
  rw [sum_fval_getD b l hb K hK hl _ rfl, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- An upper bound `a / 10^d` of the sum of shard bounds read from a list of bit patterns, from an
inequality of natural numbers that the kernel decides. -/
theorem sum_fval_le (b : ℕ → Float) (l : List UInt64)
    (hb : ∀ k, b k = Float.ofBits (l.getD k 0)) (K : ℕ) (hK : l.length = K)
    (hl : (l.all fun w => decide (w.toNat < 2047 * 2 ^ 52)) = true) (a d : ℕ)
    (h : (l.map dyNum).sum * 10 ^ d ≤ a * 2 ^ 1075) :
    ∑ k ∈ Finset.range K, WP_N11.fval (b k) ≤ (a : ℝ) / 10 ^ d := by
  rw [sum_fval_getD b l hb K hK hl _ rfl, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

end WP_N10c

end TSPConstant
