/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.Num.Model
import TSPCheck.Elem.Basic

/-!
# Soundness of the checked one-sided bounds

Helper module of WP-N2a (BLUEPRINT.md Section 5.6): the meaning `Lo`, `Hi` of the bounds of
`TSPCheck/Elem/Basic.lean` and the rules for the arithmetic on them, for every model
`DirArithModel` of a `DirArith` instance. The rules carry the names of the code: `lo_add` for
`addLo`, `hi_mul` for `mulHi`, and so on; `Lo.mono` and `Hi.mono` weaken a bound.
-/

namespace TSPConstant

namespace Elem

open TSPCheck TSPCheck.Elem

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-- `p` is a lower bound of `x`: if its flag is set, its value is finite and at most `x`. -/
def Lo (p : α × Bool) (x : ℝ) : Prop := p.2 = true → fin p.1 = true ∧ vl p.1 ≤ x

/-- `p` is an upper bound of `x`: if its flag is set, its value is finite and at least `x`. -/
def Hi (p : α × Bool) (x : ℝ) : Prop := p.2 = true → fin p.1 = true ∧ x ≤ vl p.1

section Rules

variable {p a b : α × Bool} {x y : ℝ}

theorem Lo.mono (h : Lo p x) (hxy : x ≤ y) : Lo p y := fun hp =>
  ⟨(h hp).1, (h hp).2.trans hxy⟩

theorem Hi.mono (h : Hi p x) (hyx : y ≤ x) : Hi p y := fun hp =>
  ⟨(h hp).1, hyx.trans (h hp).2⟩

theorem lo_chk (z : α) : Lo (chk z) (vl z) := fun h => ⟨h, le_rfl⟩

theorem hi_chk (z : α) : Hi (chk z) (vl z) := fun h => ⟨h, le_rfl⟩

theorem lo_withFlag (c : Bool) (h : Lo p x) : Lo (withFlag c p) x := by
  intro hp
  simp only [withFlag, Bool.and_eq_true] at hp
  exact h hp.2

theorem hi_withFlag (c : Bool) (h : Hi p x) : Hi (withFlag c p) x := by
  intro hp
  simp only [withFlag, Bool.and_eq_true] at hp
  exact h hp.2

theorem lo_cDn (m : Int) (k : Nat) : Lo (cDn m k : α × Bool) ((m : ℝ) / 2 ^ k) := fun h =>
  ⟨h, DirArithModel.ofDyadicDn_le m k h⟩

theorem hi_cUp (m : Int) (k : Nat) : Hi (cUp m k : α × Bool) ((m : ℝ) / 2 ^ k) := fun h =>
  ⟨h, DirArithModel.le_ofDyadicUp m k h⟩

theorem lo_zLo (hx : 0 ≤ x) : Lo (zLo : α × Bool) x :=
  (lo_cDn 0 0).mono (by simpa using hx)

theorem hi_zHi (hx : x ≤ 0) : Hi (zHi : α × Bool) x :=
  (hi_cUp 0 0).mono (by simpa using hx)

theorem nonneg_spec {z : α} (h : nonneg z = true) : fin z = true ∧ 0 ≤ vl z := by
  simp only [nonneg, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := DirArithModel.le_sound _ _ h1 h2 h3
  have h5 := DirArithModel.le_ofDyadicUp (α := α) 0 0 h1
  simp only [Int.cast_zero, zero_div] at h5
  exact ⟨h2, h5.trans h4⟩

theorem nonpos_spec {z : α} (h : nonpos z = true) : fin z = true ∧ vl z ≤ 0 := by
  simp only [nonpos, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := DirArithModel.le_sound _ _ h2 h1 h3
  have h5 := DirArithModel.ofDyadicDn_le (α := α) 0 0 h1
  simp only [Int.cast_zero, zero_div] at h5
  exact ⟨h2, h4.trans h5⟩

theorem pos_of_le_tiny (k : ℕ) {z : α} (h1 : fin (DirArith.ofDyadicUp (α := α) 1 k) = true)
    (h2 : fin z = true) (h3 : DirArith.le (DirArith.ofDyadicUp 1 k) z = true) : 0 < vl z := by
  have h4 := DirArithModel.le_sound _ _ h1 h2 h3
  have h5 := DirArithModel.le_ofDyadicUp (α := α) 1 k h1
  have h6 : (0 : ℝ) < ((1 : Int) : ℝ) / 2 ^ k := by positivity
  linarith

theorem pos_spec {z : α} (h : pos z = true) : fin z = true ∧ 0 < vl z := by
  simp only [pos, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h2, pos_of_le_tiny _ h1 h2 h3⟩

theorem leC_spec {z w : α} (h : leC z w = true) : fin z = true ∧ fin w = true ∧ vl z ≤ vl w := by
  simp only [leC, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, DirArithModel.le_sound _ _ h1 h2 h3⟩

theorem lo_add (ha : Lo a x) (hb : Lo b y) : Lo (addLo a b) (x + y) := by
  intro h
  simp only [addLo, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f1, v1⟩ := ha h1
  obtain ⟨f2, v2⟩ := hb h2
  refine ⟨h3, ?_⟩
  have := DirArithModel.addDn_le _ _ f1 f2 h3
  linarith

theorem hi_add (ha : Hi a x) (hb : Hi b y) : Hi (addHi a b) (x + y) := by
  intro h
  simp only [addHi, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f1, v1⟩ := ha h1
  obtain ⟨f2, v2⟩ := hb h2
  refine ⟨h3, ?_⟩
  have := DirArithModel.le_addUp _ _ f1 f2 h3
  linarith

theorem lo_neg (ha : Hi a x) : Lo (negB a) (-x) := by
  intro h
  obtain ⟨f1, v1⟩ := ha h
  obtain ⟨f2, v2⟩ := DirArithModel.val_neg _ f1
  exact ⟨f2, by simp only [negB] at v2 ⊢; linarith⟩

theorem hi_neg (ha : Lo a x) : Hi (negB a) (-x) := by
  intro h
  obtain ⟨f1, v1⟩ := ha h
  obtain ⟨f2, v2⟩ := DirArithModel.val_neg _ f1
  exact ⟨f2, by simp only [negB] at v2 ⊢; linarith⟩

theorem lo_sub (ha : Lo a x) (hb : Hi b y) : Lo (subLo a b) (x - y) := by
  have := lo_add ha (lo_neg hb)
  simpa [subLo, sub_eq_add_neg] using this

theorem hi_sub (ha : Hi a x) (hb : Lo b y) : Hi (subHi a b) (x - y) := by
  have := hi_add ha (hi_neg hb)
  simpa [subHi, sub_eq_add_neg] using this

theorem lo_mul (ha : Lo a x) (hb : Lo b y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Lo (mulLo a b) (x * y) := by
  unfold mulLo
  split_ifs with hs
  · intro h
    simp only [Bool.and_eq_true] at hs h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨f1, v1⟩ := ha h1
    obtain ⟨f2, v2⟩ := hb h2
    have s1 := (nonneg_spec hs.1).2
    have s2 := (nonneg_spec hs.2).2
    refine ⟨h3, ?_⟩
    have := DirArithModel.mulDn_le _ _ f1 f2 h3
    calc _ ≤ _ := this
      _ ≤ x * y := mul_le_mul v1 v2 s2 hx
  · exact lo_zLo (mul_nonneg hx hy)

theorem hi_mul (ha : Hi a x) (hb : Hi b y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Hi (mulHi a b) (x * y) := by
  intro h
  simp only [mulHi, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f1, v1⟩ := ha h1
  obtain ⟨f2, v2⟩ := hb h2
  refine ⟨h3, ?_⟩
  have := DirArithModel.le_mulUp _ _ f1 f2 h3
  calc x * y ≤ _ := mul_le_mul v1 v2 hy (hx.trans v1)
    _ ≤ _ := this

theorem lo_div (ha : Lo a x) (hb : Hi b y) (hx : 0 ≤ x) (hy : 0 < y) :
    Lo (divLo a b) (x / y) := by
  intro h
  simp only [divLo, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f1, v1⟩ := ha h1
  obtain ⟨f2, v2⟩ := hb h2
  have hb0 : 0 < vl b.1 := hy.trans_le v2
  refine ⟨h3, ?_⟩
  have := DirArithModel.divDn_le _ _ f1 f2 hb0 h3
  calc _ ≤ _ := this
    _ ≤ x / vl b.1 := div_le_div_of_nonneg_right v1 hb0.le
    _ ≤ x / y := div_le_div_of_nonneg_left hx hy v2

theorem hi_div (ha : Hi a x) (hb : Lo b y) (hx : 0 ≤ x) : Hi (divHi a b) (x / y) := by
  unfold divHi
  split_ifs with hs
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨f1, v1⟩ := ha h1
    obtain ⟨f2, v2⟩ := hb h2
    have hb0 := (pos_spec hs).2
    refine ⟨h3, ?_⟩
    have := DirArithModel.le_divUp _ _ f1 f2 hb0 h3
    calc x / y ≤ x / vl b.1 := div_le_div_of_nonneg_left hx hb0 v2
      _ ≤ vl a.1 / vl b.1 := div_le_div_of_nonneg_right v1 hb0.le
      _ ≤ _ := this
  · intro h
    exact absurd h (by simp)

theorem lo_divNat (ha : Lo a x) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    Lo (divNatLo a n) (x / n) := by
  have h := lo_div ha (hi_cUp (α := α) (n : Int) 0) hx (by simpa using hn)
  simpa [divNatLo] using h

theorem hi_divNat (ha : Hi a x) (hx : 0 ≤ x) (n : ℕ) : Hi (divNatHi a n) (x / n) := by
  have h := hi_div ha (lo_cDn (α := α) (n : Int) 0) hx
  simpa [divNatHi] using h

theorem lo_sqrt (ha : Lo a x) : Lo (sqrtLo a) (Real.sqrt x) := by
  unfold sqrtLo
  split_ifs with hs
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h3⟩ := h
    obtain ⟨f1, v1⟩ := ha h1
    have s1 := (nonneg_spec hs).2
    refine ⟨h3, ?_⟩
    have := DirArithModel.sqrtDn_le _ f1 s1 h3
    exact this.trans (Real.sqrt_le_sqrt v1)
  · exact lo_zLo (Real.sqrt_nonneg _)

theorem hi_sqrt (ha : Hi a x) (hx : 0 ≤ x) : Hi (sqrtHi a) (Real.sqrt x) := by
  intro h
  simp only [sqrtHi, Bool.and_eq_true] at h
  obtain ⟨h1, h3⟩ := h
  obtain ⟨f1, v1⟩ := ha h1
  refine ⟨h3, ?_⟩
  have := DirArithModel.le_sqrtUp _ f1 (hx.trans v1) h3
  exact (Real.sqrt_le_sqrt v1).trans this

theorem lo_max (ha : Lo a x) (hb : Lo b x) : Lo (maxLo a b) x := by
  unfold maxLo
  split_ifs <;> assumption

theorem hi_min (ha : Hi a x) (hb : Hi b x) : Hi (minHi a b) x := by
  unfold minHi
  split_ifs <;> assumption

theorem lo_dbl (k : ℕ) (ha : Lo a x) : Lo (dblLo k a) (2 ^ k * x) := by
  induction k generalizing a x with
  | zero => simpa [dblLo] using ha
  | succ k ih =>
    have h := ih (lo_add ha ha)
    simp only [dblLo]
    exact h.mono (by ring_nf; exact le_rfl)

theorem hi_dbl (k : ℕ) (ha : Hi a x) : Hi (dblHi k a) (2 ^ k * x) := by
  induction k generalizing a x with
  | zero => simpa [dblHi] using ha
  | succ k ih =>
    have h := ih (hi_add ha ha)
    simp only [dblHi]
    exact h.mono (by ring_nf; exact le_rfl)

/-! ## Directions and flags -/

/-- The direction of a bound: `Hi` for `true`, `Lo` for `false`. -/
def Dir (c : Bool) (p : α × Bool) (x : ℝ) : Prop := if c then Hi p x else Lo p x

/-- The direction after `j` alternating steps that start with `lower` (the Horner chains of
`expHorner` and `atanHorner`). -/
def dirAfter (lower : Bool) (j : ℕ) : Bool := if j % 2 = 0 then lower else !lower

theorem dirAfter_succ (lower : Bool) (j : ℕ) : dirAfter (!lower) j = dirAfter lower (j + 1) := by
  unfold dirAfter
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h' : (j + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (j + 1) % 2 = 0 := by omega
    simp [h, h']

omit [DirArithModel α] in
theorem mulHi_flag {a b : α × Bool} (h : (mulHi a b).2 = true) : a.2 = true ∧ b.2 = true := by
  simp only [mulHi, Bool.and_eq_true] at h
  exact h.1

end Rules

end Elem

end TSPConstant
