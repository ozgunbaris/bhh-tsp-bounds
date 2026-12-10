/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPCheck.Arith.Fix

/-!
# Rounding lemmas of the fixed-point instance

Owned by WP-N1 (BLUEPRINT.md Sections 2.4 and 5.6): the model `val x = x.m / 2^p` of `Fix p`. The
frozen part is the instance and its value `fix_val_eq`. The proofs for addition, multiplication,
negation and comparison are those of AS:309-358 (`lean_work/design/ArchStatements.lean`) adapted to
the class of BC:101-127. The dyadic conversions, division and square root (WP-N1) rest on three
facts about the integer code: Euclidean division by a positive divisor rounds down
(`WP_N1.int_ediv_le`), its negated form `-((-a) / d)` rounds up (`WP_N1.le_neg_ediv_neg`), and
`r = Nat.sqrt n` satisfies `r * r ≤ n < (r + 1) * (r + 1)` (core's `Nat.sqrt_le`,
`Nat.lt_succ_sqrt`).

The further facts `fix_isFin`, `fix_le_iff` and `fix_le_total` say that every value of `Fix p` is
finite and that its comparison is the total order of the integers.
-/

namespace TSPConstant

open TSPCheck

namespace WP_N1

/-- `⌊q/d⌋ ≤ q/d` for `d > 0` (AS:318). -/
theorem int_ediv_le (q d : ℤ) (hd : 0 < d) : ((q / d : ℤ) : ℝ) ≤ (q : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h := Int.ediv_mul_le q (ne_of_gt hd)
  exact_mod_cast h

/-- `q/d ≤ -⌊-q/d⌋` for `d > 0`: the ceiling division rounds up. -/
theorem le_neg_ediv_neg (q d : ℤ) (hd : 0 < d) : (q : ℝ) / d ≤ ((-((-q) / d) : ℤ) : ℝ) := by
  have h := int_ediv_le (-q) d hd
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-- `⌊m 2^p / 2^k⌋ / 2^p ≤ m / 2^k`. -/
theorem ofDyadicDn_aux (m : ℤ) (p k : ℕ) :
    (((m * 2 ^ p) / (2 : ℤ) ^ k : ℤ) : ℝ) / 2 ^ p ≤ (m : ℝ) / 2 ^ k := by
  have hd : (0 : ℤ) < 2 ^ k := by positivity
  have h := int_ediv_le (m * 2 ^ p) (2 ^ k) hd
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  push_cast at h
  rw [div_le_iff₀ h2]
  calc _ ≤ (m : ℝ) * 2 ^ p / 2 ^ k := h
    _ = (m : ℝ) / 2 ^ k * 2 ^ p := by ring

/-- `m / 2^k ≤ ⌈m 2^p / 2^k⌉ / 2^p`. -/
theorem le_ofDyadicUp_aux (m : ℤ) (p k : ℕ) :
    (m : ℝ) / 2 ^ k ≤ ((cdivNat (m * 2 ^ p) (2 ^ k) : ℤ) : ℝ) / 2 ^ p := by
  have hd : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
  have h := le_neg_ediv_neg (m * 2 ^ p) ((2 ^ k : ℕ) : ℤ) hd
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  unfold cdivNat
  rw [le_div_iff₀ h2]
  push_cast at h ⊢
  calc (m : ℝ) / 2 ^ k * 2 ^ p = (m : ℝ) * 2 ^ p / 2 ^ k := by ring
    _ ≤ _ := h

/-- A fixed-point number with positive value has a positive integer `m`. -/
theorem pos_of_val_pos (m : ℤ) (p : ℕ) (h : 0 < (m : ℝ) / 2 ^ p) : 0 < m := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have : (0 : ℝ) < (m : ℝ) := by
    have := mul_pos h h2
    rwa [div_mul_cancel₀ _ h2.ne'] at this
  exact_mod_cast this

/-- A fixed-point number with nonnegative value has a nonnegative integer `m`. -/
theorem nonneg_of_val_nonneg (m : ℤ) (p : ℕ) (h : 0 ≤ (m : ℝ) / 2 ^ p) : 0 ≤ m := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have : (0 : ℝ) ≤ (m : ℝ) := by
    have := mul_nonneg h h2.le
    rwa [div_mul_cancel₀ _ h2.ne'] at this
  exact_mod_cast this

/-- `⌊a 2^p / b⌋ / 2^p ≤ (a / 2^p) / (b / 2^p)` for `b > 0`. -/
theorem divDn_aux (a b : ℤ) (p : ℕ) (hb : 0 < b) :
    (((a * 2 ^ p) / b : ℤ) : ℝ) / 2 ^ p ≤ (a : ℝ) / 2 ^ p / ((b : ℝ) / 2 ^ p) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have h := int_ediv_le (a * 2 ^ p) b hb
  push_cast at h
  rw [div_div_div_cancel_right₀ h2.ne', div_le_iff₀ h2]
  calc _ ≤ (a : ℝ) * 2 ^ p / b := h
    _ = (a : ℝ) / b * 2 ^ p := by ring

/-- `(a / 2^p) / (b / 2^p) ≤ ⌈a 2^p / b⌉ / 2^p` for `b > 0`. -/
theorem le_divUp_aux (a b : ℤ) (p : ℕ) (hb : 0 < b) :
    (a : ℝ) / 2 ^ p / ((b : ℝ) / 2 ^ p) ≤ ((-((-(a * 2 ^ p)) / b) : ℤ) : ℝ) / 2 ^ p := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have h := le_neg_ediv_neg (a * 2 ^ p) b hb
  rw [div_div_div_cancel_right₀ h2.ne', le_div_iff₀ h2]
  push_cast at h ⊢
  calc (a : ℝ) / b * 2 ^ p = (a : ℝ) * 2 ^ p / b := by ring
    _ ≤ _ := h

/-- The natural number `a.toNat * 2^p` as a real number is `a * 2^p` for `a ≥ 0`. -/
theorem cast_toNat_mul (a : ℤ) (p : ℕ) (ha : 0 ≤ a) :
    ((a.toNat * 2 ^ p : ℕ) : ℝ) = (a : ℝ) * 2 ^ p := by
  have hto : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha
  have : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hto
  push_cast
  rw [this]

/-- `⌊√(a 2^p)⌋ / 2^p ≤ √(a / 2^p)` for `a ≥ 0`. -/
theorem sqrtDn_aux (a : ℤ) (p : ℕ) (ha : 0 ≤ a) :
    ((Int.ofNat (Nat.sqrt (a.toNat * 2 ^ p)) : ℤ) : ℝ) / 2 ^ p ≤ Real.sqrt ((a : ℝ) / 2 ^ p) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  set n := a.toNat * 2 ^ p with hn
  have hr := Nat.sqrt_le n
  have hrR : ((Nat.sqrt n : ℕ) : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
  have hnR : (n : ℝ) = (a : ℝ) * 2 ^ p := cast_toNat_mul a p ha
  apply Real.le_sqrt_of_sq_le
  have hcast : ((Int.ofNat (Nat.sqrt n) : ℤ) : ℝ) = ((Nat.sqrt n : ℕ) : ℝ) := by
    simp
  rw [hcast, div_pow, div_le_div_iff₀ (by positivity) h2]
  rw [hnR] at hrR
  calc ((Nat.sqrt n : ℕ) : ℝ) ^ 2 * 2 ^ p = ((Nat.sqrt n : ℕ) : ℝ) * (Nat.sqrt n : ℝ) * 2 ^ p := by
        ring
    _ ≤ (a : ℝ) * 2 ^ p * 2 ^ p := by gcongr
    _ = (a : ℝ) * (2 ^ p) ^ 2 := by ring

/-- `√(a / 2^p) ≤ ⌈√(a 2^p)⌉ / 2^p` for `a ≥ 0`. -/
theorem le_sqrtUp_aux (a : ℤ) (p : ℕ) (ha : 0 ≤ a) :
    Real.sqrt ((a : ℝ) / 2 ^ p) ≤
      ((Int.ofNat (if Nat.sqrt (a.toNat * 2 ^ p) * Nat.sqrt (a.toNat * 2 ^ p) = a.toNat * 2 ^ p
        then Nat.sqrt (a.toNat * 2 ^ p) else Nat.sqrt (a.toNat * 2 ^ p) + 1) : ℤ) : ℝ) / 2 ^ p := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  set n := a.toNat * 2 ^ p with hn
  set s := (if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1) with hs
  have hns : n ≤ s * s := by
    rw [hs]
    split_ifs with h
    · omega
    · exact (Nat.lt_succ_sqrt n).le
  have hnsR : (n : ℝ) ≤ (s : ℝ) * (s : ℝ) := by exact_mod_cast hns
  have hnR : (n : ℝ) = (a : ℝ) * 2 ^ p := cast_toNat_mul a p ha
  have hcast : ((Int.ofNat s : ℤ) : ℝ) = (s : ℝ) := by simp
  rw [hcast, Real.sqrt_le_left (by positivity), div_pow, div_le_div_iff₀ h2 (by positivity)]
  rw [hnR] at hnsR
  calc (a : ℝ) * (2 ^ p) ^ 2 = (a : ℝ) * 2 ^ p * 2 ^ p := by ring
    _ ≤ (s : ℝ) * (s : ℝ) * 2 ^ p := by gcongr
    _ = (s : ℝ) ^ 2 * 2 ^ p := by ring

end WP_N1

/-- The fixed-point model: `Fix p` is the number `m / 2^p`. -/
noncomputable instance instDirArithModelFix (p : ℕ) : DirArithModel (Fix p) where
  val a := (a.m : ℝ) / 2 ^ p
  ofDyadicDn_le m k _ := WP_N1.ofDyadicDn_aux m p k
  le_ofDyadicUp m k _ := WP_N1.le_ofDyadicUp_aux m p k
  val_neg x _ := by
    refine ⟨rfl, ?_⟩
    change ((-x.m : ℤ) : ℝ) / 2 ^ p = -((x.m : ℝ) / 2 ^ p)
    push_cast
    ring
  addDn_le x y _ _ _ := by
    change ((x.m + y.m : ℤ) : ℝ) / 2 ^ p ≤ (x.m : ℝ) / 2 ^ p + (y.m : ℝ) / 2 ^ p
    push_cast
    ring_nf
    exact le_refl _
  le_addUp x y _ _ _ := by
    change (x.m : ℝ) / 2 ^ p + (y.m : ℝ) / 2 ^ p ≤ ((x.m + y.m : ℤ) : ℝ) / 2 ^ p
    push_cast
    ring_nf
    exact le_refl _
  mulDn_le x y _ _ _ := by
    change (((x.m * y.m) / (2 : ℤ) ^ p : ℤ) : ℝ) / 2 ^ p ≤ (x.m : ℝ) / 2 ^ p * ((y.m : ℝ) / 2 ^ p)
    have hd : (0 : ℤ) < 2 ^ p := by positivity
    have h := WP_N1.int_ediv_le (x.m * y.m) (2 ^ p) hd
    have h2 : (0 : ℝ) < 2 ^ p := by positivity
    push_cast at h ⊢
    rw [div_mul_div_comm, div_le_div_iff₀ h2 (by positivity)]
    have h4 := (le_div_iff₀ h2).mp h
    nlinarith [h4, h2]
  le_mulUp x y _ _ _ := by
    change (x.m : ℝ) / 2 ^ p * ((y.m : ℝ) / 2 ^ p) ≤ ((cdivNat (x.m * y.m) (2 ^ p) : ℤ) : ℝ) / 2 ^ p
    have hd : (0 : ℤ) < ((2 ^ p : ℕ) : ℤ) := by positivity
    have h := WP_N1.le_neg_ediv_neg (x.m * y.m) ((2 ^ p : ℕ) : ℤ) hd
    have h2 : (0 : ℝ) < 2 ^ p := by positivity
    unfold cdivNat
    push_cast at h ⊢
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h2]
    have h4 := (div_le_iff₀ h2).mp h
    nlinarith [h4, h2]
  divDn_le x y _ _ hy _ := WP_N1.divDn_aux x.m y.m p (WP_N1.pos_of_val_pos y.m p hy)
  le_divUp x y _ _ hy _ := WP_N1.le_divUp_aux x.m y.m p (WP_N1.pos_of_val_pos y.m p hy)
  sqrtDn_le x _ hx _ := WP_N1.sqrtDn_aux x.m p (WP_N1.nonneg_of_val_nonneg x.m p hx)
  le_sqrtUp x _ hx _ := WP_N1.le_sqrtUp_aux x.m p (WP_N1.nonneg_of_val_nonneg x.m p hx)
  le_sound x y _ _ h := by
    have hle : x.m ≤ y.m := of_decide_eq_true h
    have h2 : (0 : ℝ) < 2 ^ p := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) h2.le

/-- The value of a fixed-point number (frozen; the soundness theorems of `Cert/*` and the shard
bounds `⟨m⟩ : Fix 64` rely on it). -/
theorem fix_val_eq (p : ℕ) (x : Fix p) : DirArithModel.val x = (x.m : ℝ) / 2 ^ p := rfl

/-- Every fixed-point number is finite. -/
theorem fix_isFin {p : ℕ} (x : Fix p) : DirArith.isFin x = true := rfl

/-- The comparison of `Fix p` compares the integers. -/
theorem fix_le_iff {p : ℕ} (x y : Fix p) : DirArith.le x y = true ↔ x.m ≤ y.m :=
  decide_eq_true_iff

/-- The comparison of `Fix p` is total. -/
theorem fix_le_total {p : ℕ} (x y : Fix p) : DirArith.le x y = true ∨ DirArith.le y x = true := by
  rw [fix_le_iff, fix_le_iff]
  exact le_total x.m y.m

end TSPConstant
