/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FixSound
import TSPCheck.Arith.Interval

/-!
# Soundness of the interval layer

Owned by WP-N1 (BLUEPRINT.md Sections 2.4, 4.2 and 5.6): the lemmas that the soundness proofs of
the checkers (`TSPConstant/Cert/*`, `TSPConstant/Num/ElemSound.lean` and the geometry files) need
about the code of `TSPCheck/Arith/Interval.lean`. Everything is stated for an arbitrary model
`DirArithModel α`, so it holds for `Fix p` (`TSPConstant/Num/FixSound.lean`) and for a later
`Float` model alike.

* Scalar facts in the namespace `TSPConstant.DirArithModel`: the directed constants
  (`val_zeroDn_le`, `zero_le_val_zeroUp`, `val_tiny_pos`, ...), the certified comparisons
  (`leFin_sound`, `isNonneg_sound`, `isNonpos_sound`, `isPos_sound`), the checked minimum and
  maximum (`minChk_spec`, `maxChk_spec`), rounded subtraction (`subDn_le`, `le_subUp`), the
  monotone forms of the rounding lemmas (`addDn_le_of_le`, ..., `mulDn_le_of_le` for products
  of nonnegative lower bounds, `le_mulUp_of_le`, `divDn_le_of_le`, `le_divUp_of_le`,
  `sqrtDn_le_of_le`, `le_sqrtUp_of_le`) and the rounded sums: a sum computed with `addDn` is at
  most the real sum (`sumDn_le`), one computed with `addUp` at least (`le_sumUp`).
* Enclosures: `Encl I x` says that the interval `I` encloses the real number `x` whenever
  `I.ok = true`. Because it is an implication from the flag, the lemmas `Encl.add`, `Encl.sub`,
  `Encl.mul`, `Encl.sqr`, `Encl.npow`, `Encl.div`, `Encl.inv`, `Encl.sqrt`, `Encl.abs`,
  `Encl.min`, `Encl.max`, `Encl.meet`, `Encl.hull_left`, `Encl.hull_right`, `Encl.sum` have no
  side conditions; the constants are `Encl.ofDyadic`, `Encl.ofInt`, `Encl.ofNat`, `Encl.ofRat`,
  `Encl.zero`, `Encl.one`, `Encl.point`. The certified tests give real inequalities:
  `Encl.le_of_certLe`, `Encl.ge_of_certGe`, `Encl.le_of_certLeIv`, `Encl.nonneg_of_certNonneg`,
  `Encl.nonpos_of_certNonpos`, `Encl.pos_of_certPos`.

The sign cases of a product (`WP_N1.mul_pp` to `WP_N1.mul_mm`) are real-number facts with the
corner products of the textbook rule for interval multiplication.

These lemmas prove the rule of Section 7 of the paper, paragraph "Arithmetic" (paper:1016-1027),
for every model: results rounded in the direction of an inequality keep it valid (paper:1018), and
sums for lower bounds are rounded downward from lower bounds of their terms, sums for upper bounds
upward (paper:1022; `sumDn_le`, `le_sumUp`). With the model for `Fix p` they replace
assumptions (a) and (b) of Section 10 (paper:3951-3953) for checks in `Fix p`.
-/

namespace TSPConstant

open TSPCheck TSPCheck.DirArith

/-! ## Real-number facts for the sign cases of a product -/

namespace WP_N1

variable {a b c d x y : ℝ}

/-- Both factors nonnegative: `a c ≤ x y ≤ b d`. -/
theorem mul_pp (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : a * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hx1) (hc.trans hy1), mul_nonneg ha (sub_nonneg.2 hy1)],
    by nlinarith [mul_nonneg (sub_nonneg.2 hx2) (hc.trans hy1),
      mul_nonneg (ha.trans (hx1.trans hx2)) (sub_nonneg.2 hy2)]⟩

/-- First factor nonnegative, second nonpositive: `b c ≤ x y ≤ a d`. -/
theorem mul_pn (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (ha : 0 ≤ a)
    (hd : d ≤ 0) : b * c ≤ x * y ∧ x * y ≤ a * d :=
  ⟨by nlinarith [mul_nonneg (ha.trans hx1) (sub_nonneg.2 hy1),
      mul_nonneg (sub_nonneg.2 hx2) (neg_nonneg.2 (hy1.trans (hy2.trans hd)))],
    by nlinarith [mul_nonneg (sub_nonneg.2 hx1) (neg_nonneg.2 hd),
      mul_nonneg (ha.trans hx1) (sub_nonneg.2 hy2)]⟩

/-- First factor nonnegative, second interval contains zero: `b c ≤ x y ≤ b d`. -/
theorem mul_pm (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (ha : 0 ≤ a)
    (hc : c ≤ 0) (hd : 0 ≤ d) : b * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨by nlinarith [mul_nonneg (ha.trans hx1) (sub_nonneg.2 hy1),
      mul_nonneg (sub_nonneg.2 hx2) (neg_nonneg.2 hc)],
    by nlinarith [mul_nonneg (ha.trans hx1) (sub_nonneg.2 hy2), mul_nonneg hd (sub_nonneg.2 hx2)]⟩

/-- First factor nonpositive, second nonnegative: `a d ≤ x y ≤ b c`. -/
theorem mul_np (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (hb : b ≤ 0)
    (hc : 0 ≤ c) : a * d ≤ x * y ∧ x * y ≤ b * c :=
  ⟨by nlinarith [mul_nonneg (neg_nonneg.2 (hx2.trans hb)) (sub_nonneg.2 hy2),
      mul_nonneg (hc.trans (hy1.trans hy2)) (sub_nonneg.2 hx1)],
    by nlinarith [mul_nonneg hc (sub_nonneg.2 hx2),
      mul_nonneg (neg_nonneg.2 (hx2.trans hb)) (sub_nonneg.2 hy1)]⟩

/-- Both factors nonpositive: `b d ≤ x y ≤ a c`. -/
theorem mul_nn (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (hb : b ≤ 0)
    (hd : d ≤ 0) : b * d ≤ x * y ∧ x * y ≤ a * c :=
  ⟨by nlinarith [mul_nonneg (neg_nonneg.2 (hx2.trans hb)) (sub_nonneg.2 hy2),
      mul_nonneg (neg_nonneg.2 hd) (sub_nonneg.2 hx2)],
    by nlinarith [mul_nonneg (neg_nonneg.2 (hy1.trans (hy2.trans hd))) (sub_nonneg.2 hx1),
      mul_nonneg (neg_nonneg.2 (hx2.trans hb)) (sub_nonneg.2 hy1)]⟩

/-- First factor nonpositive, second interval contains zero: `a d ≤ x y ≤ a c`. -/
theorem mul_nm (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (hb : b ≤ 0)
    (hc : c ≤ 0) (hd : 0 ≤ d) : a * d ≤ x * y ∧ x * y ≤ a * c :=
  ⟨by nlinarith [mul_nonneg (neg_nonneg.2 (hx2.trans hb)) (sub_nonneg.2 hy2),
      mul_nonneg hd (sub_nonneg.2 hx1)],
    by nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_nonneg.2 hx1),
      mul_nonneg (neg_nonneg.2 (hx2.trans hb)) (sub_nonneg.2 hy1)]⟩

/-- First interval contains zero, second factor nonnegative: `a d ≤ x y ≤ b d`. -/
theorem mul_mp (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (ha : a ≤ 0)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : a * d ≤ x * y ∧ x * y ≤ b * d :=
  ⟨by nlinarith [mul_nonneg (hc.trans hy1) (sub_nonneg.2 hx1),
      mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hy2)],
    by nlinarith [mul_nonneg (hc.trans hy1) (sub_nonneg.2 hx2), mul_nonneg hb (sub_nonneg.2 hy2)]⟩

/-- First interval contains zero, second factor nonpositive: `b c ≤ x y ≤ a c`. -/
theorem mul_mn (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (ha : a ≤ 0)
    (hb : 0 ≤ b) (hd : d ≤ 0) : b * c ≤ x * y ∧ x * y ≤ a * c :=
  ⟨by nlinarith [mul_nonneg (neg_nonneg.2 (hy2.trans hd)) (sub_nonneg.2 hx2),
      mul_nonneg hb (sub_nonneg.2 hy1)],
    by nlinarith [mul_nonneg (neg_nonneg.2 (hy2.trans hd)) (sub_nonneg.2 hx1),
      mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hy1)]⟩

/-- First interval contains zero (the second may be arbitrary):
`min (a d) (b c) ≤ x y ≤ max (a c) (b d)`. -/
theorem mul_mm (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) (ha : a ≤ 0)
    (hb : 0 ≤ b) :
    min (a * d) (b * c) ≤ x * y ∧ x * y ≤ max (a * c) (b * d) := by
  rcases le_total 0 y with hy | hy
  · have h1 : a * d ≤ x * y := by
      nlinarith [mul_nonneg hy (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hy2)]
    have h2 : x * y ≤ b * d := by
      nlinarith [mul_nonneg hy (sub_nonneg.2 hx2), mul_nonneg hb (sub_nonneg.2 hy2)]
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have h1 : b * c ≤ x * y := by
      nlinarith [mul_nonneg (neg_nonneg.2 hy) (sub_nonneg.2 hx2), mul_nonneg hb (sub_nonneg.2 hy1)]
    have h2 : x * y ≤ a * c := by
      nlinarith [mul_nonneg (neg_nonneg.2 hy) (sub_nonneg.2 hx1),
        mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hy1)]
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

end WP_N1

/-! ## Lemmas for the generic helpers -/

namespace DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `zeroDn` is at most `0`. -/
theorem val_zeroDn_le (h : isFin (zeroDn : α) = true) : val (zeroDn : α) ≤ 0 := by
  have := ofDyadicDn_le (α := α) 0 0 h
  norm_num at this
  exact this

/-- `zeroUp` is at least `0`. -/
theorem zero_le_val_zeroUp (h : isFin (zeroUp : α) = true) : 0 ≤ val (zeroUp : α) := by
  have := le_ofDyadicUp (α := α) 0 0 h
  norm_num at this
  exact this

/-- `oneDn` is at most `1`. -/
theorem val_oneDn_le (h : isFin (oneDn : α) = true) : val (oneDn : α) ≤ 1 := by
  have := ofDyadicDn_le (α := α) 1 0 h
  norm_num at this
  exact this

/-- `oneUp` is at least `1`. -/
theorem one_le_val_oneUp (h : isFin (oneUp : α) = true) : 1 ≤ val (oneUp : α) := by
  have := le_ofDyadicUp (α := α) 1 0 h
  norm_num at this
  exact this

/-- `ofIntDn n` is at most `n`. -/
theorem val_ofIntDn_le (n : ℤ) (h : isFin (ofIntDn n : α) = true) :
    val (ofIntDn n : α) ≤ n := by
  have := ofDyadicDn_le (α := α) n 0 h
  norm_num at this
  exact this

/-- `ofIntUp n` is at least `n`. -/
theorem le_val_ofIntUp (n : ℤ) (h : isFin (ofIntUp n : α) = true) :
    (n : ℝ) ≤ val (ofIntUp n : α) := by
  have := le_ofDyadicUp (α := α) n 0 h
  norm_num at this
  exact this

/-- `2^-k` rounded up is positive. -/
theorem val_ofDyadicUp_one_pos (k : ℕ) (h : isFin (ofDyadicUp 1 k : α) = true) :
    0 < val (ofDyadicUp 1 k : α) := by
  have := le_ofDyadicUp (α := α) 1 k h
  have hp : (0 : ℝ) < ((1 : ℤ) : ℝ) / 2 ^ k := by positivity
  exact lt_of_lt_of_le hp this

/-- `tiny` is positive. -/
theorem val_tiny_pos (h : isFin (tiny : α) = true) : 0 < val (tiny : α) :=
  val_ofDyadicUp_one_pos tinyExp h

/-- A successful `leFin a b` gives finite `a`, `b` and `val a ≤ val b`. -/
theorem leFin_sound {a b : α} (h : leFin a b = true) :
    isFin a = true ∧ isFin b = true ∧ val a ≤ val b := by
  simp only [leFin, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hab⟩ := h
  exact ⟨ha, hb, le_sound a b ha hb hab⟩

/-- A successful `isNonneg a` gives a finite `a` with `0 ≤ val a`. -/
theorem isNonneg_sound {a : α} (h : isNonneg a = true) : isFin a = true ∧ 0 ≤ val a := by
  obtain ⟨h0, ha, hle⟩ := leFin_sound h
  exact ⟨ha, (zero_le_val_zeroUp h0).trans hle⟩

/-- A successful `isNonpos a` gives a finite `a` with `val a ≤ 0`. -/
theorem isNonpos_sound {a : α} (h : isNonpos a = true) : isFin a = true ∧ val a ≤ 0 := by
  obtain ⟨ha, h0, hle⟩ := leFin_sound h
  exact ⟨ha, hle.trans (val_zeroDn_le h0)⟩

/-- A successful `isPos a` gives a finite `a` with `0 < val a`. -/
theorem isPos_sound {a : α} (h : isPos a = true) : isFin a = true ∧ 0 < val a := by
  obtain ⟨h0, ha, hle⟩ := leFin_sound h
  exact ⟨ha, (val_tiny_pos h0).trans_le hle⟩

/-- With its flag, `minChk p q` is the minimum of `val p` and `val q`. -/
theorem minChk_spec {p q : α} (h : (minChk p q).2 = true) :
    isFin p = true ∧ isFin q = true ∧ isFin (minChk p q).1 = true ∧
      val (minChk p q).1 = min (val p) (val q) := by
  unfold minChk at h ⊢
  split_ifs at h ⊢ with hpq
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hp, hq⟩ := h
    exact ⟨hp, hq, hp, (min_eq_left (le_sound p q hp hq hpq)).symm⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hp, hq⟩, hqp⟩ := h
    exact ⟨hp, hq, hq, (min_eq_right (le_sound q p hq hp hqp)).symm⟩

/-- With its flag, `maxChk p q` is the maximum of `val p` and `val q`. -/
theorem maxChk_spec {p q : α} (h : (maxChk p q).2 = true) :
    isFin p = true ∧ isFin q = true ∧ isFin (maxChk p q).1 = true ∧
      val (maxChk p q).1 = max (val p) (val q) := by
  unfold maxChk at h ⊢
  split_ifs at h ⊢ with hpq
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hp, hq⟩ := h
    exact ⟨hp, hq, hq, (max_eq_right (le_sound p q hp hq hpq)).symm⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hp, hq⟩, hqp⟩ := h
    exact ⟨hp, hq, hp, (max_eq_left (le_sound q p hq hp hqp)).symm⟩

/-- `subDn` rounds down. -/
theorem subDn_le (a b : α) (ha : isFin a = true) (hb : isFin b = true)
    (h : isFin (subDn a b) = true) : val (subDn a b) ≤ val a - val b := by
  obtain ⟨hnb, hv⟩ := val_neg b hb
  have := addDn_le a (DirArith.neg b) ha hnb h
  change val (addDn a (DirArith.neg b)) ≤ val a - val b
  linarith

/-- `subUp` rounds up. -/
theorem le_subUp (a b : α) (ha : isFin a = true) (hb : isFin b = true)
    (h : isFin (subUp a b) = true) : val a - val b ≤ val (subUp a b) := by
  obtain ⟨hnb, hv⟩ := val_neg b hb
  have := le_addUp a (DirArith.neg b) ha hnb h
  change val a - val b ≤ val (addUp a (DirArith.neg b))
  linarith

/-- A lower bound of a sum from lower bounds of the summands. -/
theorem addDn_le_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hab : isFin (addDn a b) = true) (hax : val a ≤ x) (hby : val b ≤ y) :
    val (addDn a b) ≤ x + y :=
  (addDn_le a b ha hb hab).trans (add_le_add hax hby)

/-- An upper bound of a sum from upper bounds of the summands. -/
theorem le_addUp_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hab : isFin (addUp a b) = true) (hxa : x ≤ val a) (hyb : y ≤ val b) :
    x + y ≤ val (addUp a b) :=
  (add_le_add hxa hyb).trans (le_addUp a b ha hb hab)

/-- A lower bound of `x - y` from a lower bound of `x` and an upper bound of `y`. -/
theorem subDn_le_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hab : isFin (subDn a b) = true) (hax : val a ≤ x) (hyb : y ≤ val b) :
    val (subDn a b) ≤ x - y :=
  (subDn_le a b ha hb hab).trans (sub_le_sub hax hyb)

/-- An upper bound of `x - y` from an upper bound of `x` and a lower bound of `y`. -/
theorem le_subUp_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hab : isFin (subUp a b) = true) (hxa : x ≤ val a) (hby : val b ≤ y) :
    x - y ≤ val (subUp a b) :=
  (sub_le_sub hxa hby).trans (le_subUp a b ha hb hab)

/-- A product of nonnegative lower bounds, rounded down, is a lower bound of the product. -/
theorem mulDn_le_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hab : isFin (mulDn a b) = true) (ha0 : 0 ≤ val a) (hb0 : 0 ≤ val b) (hax : val a ≤ x)
    (hby : val b ≤ y) : val (mulDn a b) ≤ x * y :=
  (mulDn_le a b ha hb hab).trans (mul_le_mul hax hby hb0 (ha0.trans hax))

/-- A product of upper bounds of nonnegative numbers, rounded up, is an upper bound of the
product. -/
theorem le_mulUp_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hab : isFin (mulUp a b) = true) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxa : x ≤ val a)
    (hyb : y ≤ val b) : x * y ≤ val (mulUp a b) :=
  (mul_le_mul hxa hyb hy0 (hx0.trans hxa)).trans (le_mulUp a b ha hb hab)

/-- A lower bound of `x / y` from a nonnegative lower bound of `x` and an upper bound of
`y > 0`. -/
theorem divDn_le_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hy : 0 < y) (hyb : y ≤ val b) (hab : isFin (divDn a b) = true) (ha0 : 0 ≤ val a)
    (hax : val a ≤ x) : val (divDn a b) ≤ x / y := by
  have hb0 : 0 < val b := hy.trans_le hyb
  calc val (divDn a b) ≤ val a / val b := divDn_le a b ha hb hb0 hab
    _ ≤ val a / y := div_le_div_of_nonneg_left ha0 hy hyb
    _ ≤ x / y := div_le_div_of_nonneg_right hax hy.le

/-- An upper bound of `x / y` from a nonnegative upper bound of `x` and a positive lower
bound of `y`. -/
theorem le_divUp_of_le {a b : α} {x y : ℝ} (ha : isFin a = true) (hb : isFin b = true)
    (hb0 : 0 < val b) (hby : val b ≤ y) (hab : isFin (divUp a b) = true) (ha0 : 0 ≤ val a)
    (hxa : x ≤ val a) : x / y ≤ val (divUp a b) := by
  have hy : 0 < y := hb0.trans_le hby
  calc x / y ≤ val a / y := div_le_div_of_nonneg_right hxa hy.le
    _ ≤ val a / val b := div_le_div_of_nonneg_left ha0 hb0 hby
    _ ≤ val (divUp a b) := le_divUp a b ha hb hb0 hab

/-- A lower bound of `√x` from a nonnegative lower bound of `x`. -/
theorem sqrtDn_le_of_le {a : α} {x : ℝ} (ha : isFin a = true) (h : isFin (sqrtDn a) = true)
    (ha0 : 0 ≤ val a) (hax : val a ≤ x) : val (sqrtDn a) ≤ Real.sqrt x :=
  (sqrtDn_le a ha ha0 h).trans (Real.sqrt_le_sqrt hax)

/-- An upper bound of `√x` from a nonnegative upper bound of `x`. -/
theorem le_sqrtUp_of_le {a : α} {x : ℝ} (ha : isFin a = true) (h : isFin (sqrtUp a) = true)
    (ha0 : 0 ≤ val a) (hxa : x ≤ val a) : Real.sqrt x ≤ val (sqrtUp a) :=
  (Real.sqrt_le_sqrt hxa).trans (le_sqrtUp a ha ha0 h)

/-! ### Rounded sums -/

/-- The loop of `sumDn`: with all flags set, the result is finite and at most `val acc` plus the
sum of the real bounds `g`. -/
theorem sumDnLoop_le (f : ℕ → α × Bool) (g : ℕ → ℝ) :
    ∀ (n i : ℕ) (acc : α) (ok : Bool),
      (∀ k, i ≤ k → k < i + n → (f k).2 = true → isFin (f k).1 = true → val (f k).1 ≤ g k) →
      (ok = true → isFin acc = true) → (sumDnLoop f i n acc ok).2 = true →
      ok = true ∧ isFin (sumDnLoop f i n acc ok).1 = true ∧
        val (sumDnLoop f i n acc ok).1 ≤ val acc + ∑ k ∈ Finset.range n, g (i + k) := by
  intro n
  induction n with
  | zero =>
    intro i acc ok _ hacc h
    simp only [sumDnLoop] at h ⊢
    exact ⟨h, hacc h, by simp⟩
  | succ n ih =>
    intro i acc ok hf hacc h
    simp only [sumDnLoop] at h ⊢
    obtain ⟨hok', hfin, hle⟩ := ih (i + 1) _ _ (fun k hk1 hk2 => hf k (by omega) (by omega))
      (fun h' => by simp only [Bool.and_eq_true] at h'; exact h'.2) h
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨⟨⟨hok, ht2⟩, ht1⟩, hs⟩ := hok'
    refine ⟨hok, hfin, ?_⟩
    have h1 := addDn_le acc (f i).1 (hacc hok) ht1 hs
    have h2 := hf i le_rfl (by omega) ht2 ht1
    have e : ∑ k ∈ Finset.range n, g (i + 1 + k) = ∑ k ∈ Finset.range n, g (i + (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [Finset.sum_range_succ', add_zero]
    linarith

/-- The loop of `sumUp`: with all flags set, the result is finite and at least `val acc` plus
the sum of the real bounds `g`. -/
theorem le_sumUpLoop (f : ℕ → α × Bool) (g : ℕ → ℝ) :
    ∀ (n i : ℕ) (acc : α) (ok : Bool),
      (∀ k, i ≤ k → k < i + n → (f k).2 = true → isFin (f k).1 = true → g k ≤ val (f k).1) →
      (ok = true → isFin acc = true) → (sumUpLoop f i n acc ok).2 = true →
      ok = true ∧ isFin (sumUpLoop f i n acc ok).1 = true ∧
        val acc + ∑ k ∈ Finset.range n, g (i + k) ≤ val (sumUpLoop f i n acc ok).1 := by
  intro n
  induction n with
  | zero =>
    intro i acc ok _ hacc h
    simp only [sumUpLoop] at h ⊢
    exact ⟨h, hacc h, by simp⟩
  | succ n ih =>
    intro i acc ok hf hacc h
    simp only [sumUpLoop] at h ⊢
    obtain ⟨hok', hfin, hle⟩ := ih (i + 1) _ _ (fun k hk1 hk2 => hf k (by omega) (by omega))
      (fun h' => by simp only [Bool.and_eq_true] at h'; exact h'.2) h
    simp only [Bool.and_eq_true] at hok'
    obtain ⟨⟨⟨hok, ht2⟩, ht1⟩, hs⟩ := hok'
    refine ⟨hok, hfin, ?_⟩
    have h1 := le_addUp acc (f i).1 (hacc hok) ht1 hs
    have h2 := hf i le_rfl (by omega) ht2 ht1
    have e : ∑ k ∈ Finset.range n, g (i + 1 + k) = ∑ k ∈ Finset.range n, g (i + (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [Finset.sum_range_succ', add_zero]
    linarith

/-- **Rounded-down sums.** If every summand `f k` with its flag is at most `g k`, a sum computed
by `sumDn` with its flag set is finite and at most `∑ g`. -/
theorem sumDn_le (f : ℕ → α × Bool) (g : ℕ → ℝ) (lo n : ℕ)
    (hf : ∀ k, lo ≤ k → k < lo + n → (f k).2 = true → isFin (f k).1 = true → val (f k).1 ≤ g k)
    (h : (sumDn f lo n).2 = true) :
    isFin (sumDn f lo n).1 = true ∧ val (sumDn f lo n).1 ≤ ∑ k ∈ Finset.range n, g (lo + k) := by
  unfold sumDn at h ⊢
  obtain ⟨h0, hfin, hle⟩ := sumDnLoop_le f g n lo zeroDn _ hf (fun h => h) h
  exact ⟨hfin, by linarith [val_zeroDn_le (α := α) h0]⟩

/-- **Rounded-up sums.** If every summand `f k` with its flag is at least `g k`, a sum computed
by `sumUp` with its flag set is finite and at least `∑ g`. -/
theorem le_sumUp (f : ℕ → α × Bool) (g : ℕ → ℝ) (lo n : ℕ)
    (hf : ∀ k, lo ≤ k → k < lo + n → (f k).2 = true → isFin (f k).1 = true → g k ≤ val (f k).1)
    (h : (sumUp f lo n).2 = true) :
    isFin (sumUp f lo n).1 = true ∧ ∑ k ∈ Finset.range n, g (lo + k) ≤ val (sumUp f lo n).1 := by
  unfold sumUp at h ⊢
  obtain ⟨h0, hfin, hle⟩ := le_sumUpLoop f g n lo zeroUp _ hf (fun h => h) h
  exact ⟨hfin, by linarith [zero_le_val_zeroUp (α := α) h0]⟩

end DirArithModel

open DirArithModel

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Enclosures -/

/-- `I` encloses the real number `x`: if `I.ok = true`, both ends of `I` are finite and
`val I.lo ≤ x ≤ val I.hi`. -/
def Encl (I : Ival α) (x : ℝ) : Prop :=
  I.ok = true → isFin I.lo = true ∧ isFin I.hi = true ∧ val I.lo ≤ x ∧ x ≤ val I.hi

namespace Encl

/-- The lower end of a valid enclosure is at most the number. -/
theorem lo_le {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : val I.lo ≤ x :=
  (h hok).2.2.1

/-- The upper end of a valid enclosure is at least the number. -/
theorem le_hi {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : x ≤ val I.hi :=
  (h hok).2.2.2

/-- The lower end of a valid enclosure is finite. -/
theorem fin_lo {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : isFin I.lo = true :=
  (h hok).1

/-- The upper end of a valid enclosure is finite. -/
theorem fin_hi {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) : isFin I.hi = true :=
  (h hok).2.1

/-- The ends of a valid enclosure are ordered. -/
theorem lo_le_hi {I : Ival α} {x : ℝ} (h : Encl I x) (hok : I.ok = true) :
    val I.lo ≤ val I.hi :=
  (h.lo_le hok).trans (h.le_hi hok)

/-- An enclosure of `x` encloses every number equal to `x`. -/
theorem congr {I : Ival α} {x y : ℝ} (h : Encl I x) (e : x = y) : Encl I y := e ▸ h

/-- An interval with `ok = false` encloses every number. -/
theorem of_not_ok {I : Ival α} {x : ℝ} (h : I.ok = false) : Encl I x := by
  intro h'
  rw [h] at h'
  exact absurd h' (by decide)

/-- The enclosure by `Ival.mkChk` from bounds of its ends. -/
theorem mkChk {lo hi : α} {ok : Bool} {x : ℝ}
    (h : ok = true → isFin lo = true → isFin hi = true → val lo ≤ x ∧ x ≤ val hi) :
    Encl (Ival.mkChk lo hi ok) x := by
  intro hok
  simp only [Ival.mkChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hlo⟩, hhi⟩ := hok
  exact ⟨hlo, hhi, h hok hlo hhi⟩

/-- `Ival.ofDyadic m k` encloses `m / 2^k`. -/
theorem ofDyadic (m : ℤ) (k : ℕ) : Encl (Ival.ofDyadic m k : Ival α) ((m : ℝ) / 2 ^ k) :=
  mkChk fun _ hlo hhi => ⟨ofDyadicDn_le m k hlo, le_ofDyadicUp m k hhi⟩

/-- `Ival.ofInt n` encloses `n`. -/
theorem ofInt (n : ℤ) : Encl (Ival.ofInt n : Ival α) (n : ℝ) :=
  (ofDyadic (α := α) n 0).congr (by simp)

/-- `Ival.ofNat n` encloses `n`. -/
theorem ofNat (n : ℕ) : Encl (Ival.ofNat n : Ival α) (n : ℝ) :=
  (ofDyadic (α := α) n 0).congr (by simp)

/-- `Ival.zero` encloses `0`. -/
theorem zero : Encl (Ival.zero : Ival α) 0 := (ofInt (α := α) 0).congr (by simp)

/-- `Ival.one` encloses `1`. -/
theorem one : Encl (Ival.one : Ival α) 1 := (ofInt (α := α) 1).congr (by simp)

/-- The point interval of `x` encloses `val x`. -/
theorem point (x : α) : Encl (Ival.point x) (val x) := fun h => ⟨h, h, le_rfl, le_rfl⟩

/-- Negation of enclosures. -/
theorem neg {I : Ival α} {x : ℝ} (h : Encl I x) : Encl I.neg (-x) := by
  intro hok
  obtain ⟨fa, fb, ha, hb⟩ := h hok
  obtain ⟨fna, va⟩ := val_neg I.lo fa
  obtain ⟨fnb, vb⟩ := val_neg I.hi fb
  refine ⟨fnb, fna, ?_, ?_⟩
  · change val (DirArith.neg I.hi) ≤ -x
    rw [vb]
    linarith
  · change -x ≤ val (DirArith.neg I.lo)
    rw [va]
    linarith

/-- Bounds of two enclosures whose flags are both set. -/
theorem bounds2 {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y)
    (hok : (I.ok && J.ok) = true) :
    (isFin I.lo = true ∧ isFin I.hi = true ∧ val I.lo ≤ x ∧ x ≤ val I.hi) ∧
      (isFin J.lo = true ∧ isFin J.hi = true ∧ val J.lo ≤ y ∧ y ≤ val J.hi) := by
  simp only [Bool.and_eq_true] at hok
  exact ⟨hI hok.1, hJ hok.2⟩

/-- Sum of enclosures. -/
theorem add {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (I.add J) (x + y) :=
  mkChk fun hok hlo hhi => by
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    exact ⟨addDn_le_of_le fa fc hlo ha hc, le_addUp_of_le fb fd hhi hb hd⟩

/-- Difference of enclosures. -/
theorem sub {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (I.sub J) (x - y) :=
  mkChk fun hok hlo hhi => by
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    exact ⟨subDn_le_of_le fa fd hlo ha hd, le_subUp_of_le fb fc hhi hb hc⟩

/-- The sign class `nonneg` gives `0 ≤ val I.lo`. -/
theorem sgn_nonneg {I : Ival α} (h : I.sgn = .nonneg) : isFin I.lo = true ∧ 0 ≤ val I.lo := by
  unfold Ival.sgn at h
  split_ifs at h with h1 h2 h3
  · exact isNonneg_sound h1

/-- The sign class `nonpos` gives `val I.hi ≤ 0`. -/
theorem sgn_nonpos {I : Ival α} (h : I.sgn = .nonpos) : isFin I.hi = true ∧ val I.hi ≤ 0 := by
  unfold Ival.sgn at h
  split_ifs at h with h1 h2 h3
  · exact isNonpos_sound h2

/-- The sign class `mixed` gives `val I.lo ≤ 0 ≤ val I.hi`. -/
theorem sgn_mixed {I : Ival α} (h : I.sgn = .mixed) : val I.lo ≤ 0 ∧ 0 ≤ val I.hi := by
  unfold Ival.sgn at h
  split_ifs at h with h1 h2 h3
  · simp only [Bool.and_eq_true] at h3
    exact ⟨(isNonpos_sound h3.1).2, (isNonneg_sound h3.2).2⟩

/-- An interval of rounded corner products encloses `z` when the exact corner products do. -/
theorem mkChk_mul {p q r s : α} {ok : Bool} {z : ℝ}
    (h : ok = true → isFin p = true ∧ isFin q = true ∧ isFin r = true ∧ isFin s = true ∧
      val p * val q ≤ z ∧ z ≤ val r * val s) :
    Encl (Ival.mkChk (mulDn p q) (mulUp r s) ok) z :=
  mkChk fun hok hlo hhi => by
    obtain ⟨fp, fq, fr, fs, h1, h2⟩ := h hok
    exact ⟨(mulDn_le p q fp fq hlo).trans h1, h2.trans (le_mulUp r s fr fs hhi)⟩

/-- Product of enclosures. -/
theorem mul {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (I.mul J) (x * y) := by
  cases hsI : I.sgn <;> cases hsJ : J.sgn <;> simp only [Ival.mul, hsI, hsJ]
  all_goals try exact of_not_ok rfl
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_pp ha hb hc hd (sgn_nonneg hsI).2 (sgn_nonneg hsJ).2
    exact ⟨fa, fc, fb, fd, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_pn ha hb hc hd (sgn_nonneg hsI).2 (sgn_nonpos hsJ).2
    exact ⟨fb, fc, fa, fd, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_pm ha hb hc hd (sgn_nonneg hsI).2 (sgn_mixed hsJ).1 (sgn_mixed hsJ).2
    exact ⟨fb, fc, fb, fd, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_np ha hb hc hd (sgn_nonpos hsI).2 (sgn_nonneg hsJ).2
    exact ⟨fa, fd, fb, fc, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_nn ha hb hc hd (sgn_nonpos hsI).2 (sgn_nonpos hsJ).2
    exact ⟨fb, fd, fa, fc, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_nm ha hb hc hd (sgn_nonpos hsI).2 (sgn_mixed hsJ).1 (sgn_mixed hsJ).2
    exact ⟨fa, fd, fa, fc, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_mp ha hb hc hd (sgn_mixed hsI).1 (sgn_mixed hsI).2 (sgn_nonneg hsJ).2
    exact ⟨fa, fd, fb, fd, h⟩
  · refine mkChk_mul fun hok => ?_
    obtain ⟨⟨fa, fb, ha, hb⟩, fc, fd, hc, hd⟩ := bounds2 hI hJ hok
    have h := WP_N1.mul_mn ha hb hc hd (sgn_mixed hsI).1 (sgn_mixed hsI).2 (sgn_nonpos hsJ).2
    exact ⟨fb, fc, fa, fc, h⟩
  · refine mkChk fun hok hlo hhi => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hok, hl⟩, hh⟩ := hok
    obtain ⟨fa, fb, ha, hb⟩ := hI hok.1
    obtain ⟨fc, fd, hc, hd⟩ := hJ hok.2
    obtain ⟨fp, fq, -, vl⟩ := minChk_spec hl
    obtain ⟨fr, fs, -, vh⟩ := maxChk_spec hh
    have h := WP_N1.mul_mm ha hb hc hd (sgn_mixed hsI).1 (sgn_mixed hsI).2
    refine ⟨?_, ?_⟩
    · rw [vl]
      exact (min_le_min (mulDn_le _ _ fa fd fp) (mulDn_le _ _ fb fc fq)).trans h.1
    · rw [vh]
      exact h.2.trans (max_le_max (le_mulUp _ _ fa fc fr) (le_mulUp _ _ fb fd fs))

/-- Square of an enclosure. -/
theorem sqr {I : Ival α} {x : ℝ} (hI : Encl I x) : Encl I.sqr (x ^ 2) := by
  cases hs : I.sgn <;> simp only [Ival.sqr, hs]
  · refine mkChk_mul fun hok => ?_
    obtain ⟨fa, fb, ha, hb⟩ := hI hok
    have h0 := (sgn_nonneg hs).2
    refine ⟨fa, fa, fb, fb, ?_, ?_⟩
    · nlinarith [mul_le_mul ha ha h0 (h0.trans ha)]
    · nlinarith [mul_le_mul hb hb (h0.trans ha) (h0.trans (ha.trans hb))]
  · refine mkChk_mul fun hok => ?_
    obtain ⟨fa, fb, ha, hb⟩ := hI hok
    have h0 := (sgn_nonpos hs).2
    refine ⟨fb, fb, fa, fa, ?_, ?_⟩
    · nlinarith [mul_nonneg (neg_nonneg.2 (hb.trans h0)) (sub_nonneg.2 hb),
        mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 hb)]
    · nlinarith [mul_nonneg (neg_nonneg.2 (hb.trans h0)) (sub_nonneg.2 ha),
        mul_nonneg (neg_nonneg.2 ((ha.trans hb).trans h0)) (sub_nonneg.2 ha)]
  · refine mkChk fun hok hlo _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hok, hh⟩ := hok
    obtain ⟨fa, fb, ha, hb⟩ := hI hok
    obtain ⟨fr, fs, -, vh⟩ := maxChk_spec hh
    have hm := sgn_mixed hs
    refine ⟨(val_zeroDn_le hlo).trans (sq_nonneg x), ?_⟩
    rw [vh]
    have hra := le_mulUp _ _ fa fa fr
    have hsb := le_mulUp _ _ fb fb fs
    rcases le_total 0 x with hx | hx
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact of_not_ok rfl

/-- Natural powers of an enclosure. -/
theorem npow {I : Ival α} {x : ℝ} (hI : Encl I x) : ∀ n : ℕ, Encl (I.npow n) (x ^ n)
  | 0 => one.congr (pow_zero x).symm
  | n + 1 => ((npow hI n).mul hI).congr (pow_succ x n).symm

/-- The lower end of a quotient. -/
theorem divLo_spec {a c d : α} {x y : ℝ} (fa : isFin a = true) (fc : isFin c = true)
    (fd : isFin d = true) (hc : 0 < val c) (hax : val a ≤ x) (hcy : val c ≤ y)
    (hyd : y ≤ val d) (h : (Ival.divLo a c d).2 = true)
    (hfin : isFin (Ival.divLo a c d).1 = true) : val (Ival.divLo a c d).1 ≤ x / y := by
  have hy : 0 < y := hc.trans_le hcy
  unfold Ival.divLo at h hfin ⊢
  split_ifs at h hfin ⊢ with h1 h2
  · exact divDn_le_of_le fa fd hy hyd hfin (isNonneg_sound h1).2 hax
  · have ha0 := (isNonpos_sound h2).2
    calc val (divDn a c) ≤ val a / val c := divDn_le a c fa fc hc hfin
      _ ≤ val a / y := by
        rw [div_le_div_iff₀ hc hy]
        nlinarith [mul_nonneg (neg_nonneg.2 ha0) (sub_nonneg.2 hcy)]
      _ ≤ x / y := div_le_div_of_nonneg_right hax hy.le

/-- The upper end of a quotient. -/
theorem divHi_spec {b c d : α} {x y : ℝ} (fb : isFin b = true) (fc : isFin c = true)
    (fd : isFin d = true) (hc : 0 < val c) (hxb : x ≤ val b) (hcy : val c ≤ y)
    (hyd : y ≤ val d) (h : (Ival.divHi b c d).2 = true)
    (hfin : isFin (Ival.divHi b c d).1 = true) : x / y ≤ val (Ival.divHi b c d).1 := by
  have hy : 0 < y := hc.trans_le hcy
  have hd : 0 < val d := hy.trans_le hyd
  unfold Ival.divHi at h hfin ⊢
  split_ifs at h hfin ⊢ with h1 h2
  · exact le_divUp_of_le fb fc hc hcy hfin (isNonneg_sound h1).2 hxb
  · have hb0 := (isNonpos_sound h2).2
    calc x / y ≤ val b / y := div_le_div_of_nonneg_right hxb hy.le
      _ ≤ val b / val d := by
        rw [div_le_div_iff₀ hy hd]
        nlinarith [mul_nonneg (neg_nonneg.2 hb0) (sub_nonneg.2 hyd)]
      _ ≤ val (divUp b d) := le_divUp b d fb fd hd hfin

/-- Quotient of enclosures (valid only if the divisor was proved positive). -/
theorem div {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (I.div J) (x / y) := by
  unfold Ival.div
  split_ifs with hp
  · refine mkChk fun hok hlo hhi => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hIo, hJo⟩, hl⟩, hh⟩ := hok
    obtain ⟨fa, fb, ha, hb⟩ := hI hIo
    obtain ⟨fc, fd, hc, hd⟩ := hJ hJo
    have hc0 := (isPos_sound hp).2
    exact ⟨divLo_spec fa fc fd hc0 ha hc hd hl hlo, divHi_spec fb fc fd hc0 hb hc hd hh hhi⟩
  · exact of_not_ok rfl

/-- Reciprocal of an enclosure. -/
theorem inv {J : Ival α} {y : ℝ} (hJ : Encl J y) : Encl J.inv y⁻¹ :=
  (one.div hJ).congr (one_div y)

/-- `Ival.ofRat q` encloses the rational number `q`. -/
theorem ofRat (q : ℚ) : Encl (Ival.ofRat q : Ival α) (q : ℝ) :=
  ((ofInt (α := α) q.num).div (ofInt (α := α) (q.den : ℤ))).congr (by
    rw [Rat.cast_def]
    push_cast
    rfl)

/-- Square root of an enclosure (`Real.sqrt` is `0` on negative numbers). -/
theorem sqrt {I : Ival α} {x : ℝ} (hI : Encl I x) : Encl I.sqrt (Real.sqrt x) := by
  refine mkChk fun hok hlo hhi => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hIo, hh⟩ := hok
  obtain ⟨fa, fb, ha, hb⟩ := hI hIo
  refine ⟨?_, ?_⟩
  · unfold Ival.sqrtLo at hlo ⊢
    split_ifs at hlo ⊢ with h1
    · exact sqrtDn_le_of_le fa hlo (isNonneg_sound h1).2 ha
    · exact (val_zeroDn_le hlo).trans (Real.sqrt_nonneg x)
  · unfold Ival.sqrtHi at hh hhi ⊢
    split_ifs at hh hhi ⊢ with h1 h2
    · exact le_sqrtUp_of_le fb hhi (isNonneg_sound h1).2 hb
    · rw [Real.sqrt_eq_zero_of_nonpos (hb.trans (isNonpos_sound h2).2)]
      exact zero_le_val_zeroUp hhi

/-- Absolute value of an enclosure. -/
theorem abs {I : Ival α} {x : ℝ} (hI : Encl I x) : Encl I.abs |x| := by
  cases hs : I.sgn <;> simp only [Ival.abs, hs]
  · intro hok
    obtain ⟨fa, fb, ha, hb⟩ := hI hok
    have hx : 0 ≤ x := (sgn_nonneg hs).2.trans ha
    rw [abs_of_nonneg hx]
    exact ⟨fa, fb, ha, hb⟩
  · intro hok
    obtain ⟨_, _, _, hb⟩ := hI hok
    have hx : x ≤ 0 := hb.trans (sgn_nonpos hs).2
    rw [abs_of_nonpos hx]
    exact hI.neg hok
  · refine mkChk fun hok hlo _ => ?_
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hok, hh⟩ := hok
    obtain ⟨fa, fb, ha, hb⟩ := hI hok
    obtain ⟨_, _, -, vh⟩ := maxChk_spec hh
    obtain ⟨_, va⟩ := val_neg I.lo fa
    refine ⟨(val_zeroDn_le hlo).trans (abs_nonneg x), ?_⟩
    rw [vh, va]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact hb.trans (le_max_right _ _)
    · rw [abs_of_nonpos hx]
      exact le_trans (by linarith) (le_max_left _ _)
  · exact of_not_ok rfl

/-- Minimum of enclosures. -/
theorem min {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (I.min J) (Min.min x y) := by
  refine mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hIo, hJo⟩, hl⟩, hh⟩ := hok
  obtain ⟨_, _, ha, hb⟩ := hI hIo
  obtain ⟨_, _, hc, hd⟩ := hJ hJo
  obtain ⟨_, _, -, vl⟩ := minChk_spec hl
  obtain ⟨_, _, -, vh⟩ := minChk_spec hh
  rw [vl, vh]
  exact ⟨min_le_min ha hc, min_le_min hb hd⟩

/-- Maximum of enclosures. -/
theorem max {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (I.max J) (Max.max x y) := by
  refine mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hIo, hJo⟩, hl⟩, hh⟩ := hok
  obtain ⟨_, _, ha, hb⟩ := hI hIo
  obtain ⟨_, _, hc, hd⟩ := hJ hJo
  obtain ⟨_, _, -, vl⟩ := maxChk_spec hl
  obtain ⟨_, _, -, vh⟩ := maxChk_spec hh
  rw [vl, vh]
  exact ⟨max_le_max ha hc, max_le_max hb hd⟩

/-- Intersection of two enclosures of one number. -/
theorem meet {I J : Ival α} {x : ℝ} (hI : Encl I x) (hJ : Encl J x) : Encl (I.meet J) x := by
  refine mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hIo, hJo⟩, hl⟩, hh⟩ := hok
  obtain ⟨_, _, ha, hb⟩ := hI hIo
  obtain ⟨_, _, hc, hd⟩ := hJ hJo
  obtain ⟨_, _, -, vl⟩ := maxChk_spec hl
  obtain ⟨_, _, -, vh⟩ := minChk_spec hh
  rw [vl, vh]
  exact ⟨max_le ha hc, le_min hb hd⟩

/-- The hull of `I` and `J` encloses what `I` encloses. -/
theorem hull_left {I : Ival α} {x : ℝ} (hI : Encl I x) (J : Ival α) : Encl (I.hull J) x := by
  refine mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hIo, _⟩, hl⟩, hh⟩ := hok
  obtain ⟨_, _, ha, hb⟩ := hI hIo
  obtain ⟨_, _, -, vl⟩ := minChk_spec hl
  obtain ⟨_, _, -, vh⟩ := maxChk_spec hh
  rw [vl, vh]
  exact ⟨(min_le_left _ _).trans ha, hb.trans (le_max_left _ _)⟩

/-- The hull of `I` and `J` encloses what `J` encloses. -/
theorem hull_right (I : Ival α) {J : Ival α} {x : ℝ} (hJ : Encl J x) : Encl (I.hull J) x := by
  refine mkChk fun hok _ _ => ?_
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨_, hJo⟩, hl⟩, hh⟩ := hok
  obtain ⟨_, _, hc, hd⟩ := hJ hJo
  obtain ⟨_, _, -, vl⟩ := minChk_spec hl
  obtain ⟨_, _, -, vh⟩ := maxChk_spec hh
  rw [vl, vh]
  exact ⟨(min_le_right _ _).trans hc, hd.trans (le_max_right _ _)⟩

/-- The loop of `Ival.sum`. -/
theorem sumLoop (f : ℕ → Ival α) (g : ℕ → ℝ) :
    ∀ (n i : ℕ) (acc : Ival α) (s : ℝ), Encl acc s →
      (∀ k, i ≤ k → k < i + n → Encl (f k) (g k)) →
      Encl (Ival.sumLoop f i n acc) (s + ∑ k ∈ Finset.range n, g (i + k)) := by
  intro n
  induction n with
  | zero =>
    intro i acc s hacc _
    simp only [Ival.sumLoop, Finset.range_zero, Finset.sum_empty, add_zero]
    exact hacc
  | succ n ih =>
    intro i acc s hacc hf
    simp only [Ival.sumLoop]
    have h := ih (i + 1) (acc.add (f i)) (s + g i) (hacc.add (hf i le_rfl (by omega)))
      (fun k hk1 hk2 => hf k (by omega) (by omega))
    refine h.congr ?_
    rw [Finset.sum_range_succ', add_zero]
    have e : ∑ k ∈ Finset.range n, g (i + 1 + k) = ∑ k ∈ Finset.range n, g (i + (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [e]
    ring

/-- Sum of enclosures over a range of indices. -/
theorem sum (f : ℕ → Ival α) (g : ℕ → ℝ) (lo n : ℕ)
    (hf : ∀ k, lo ≤ k → k < lo + n → Encl (f k) (g k)) :
    Encl (Ival.sum f lo n) (∑ k ∈ Finset.range n, g (lo + k)) :=
  (sumLoop f g n lo Ival.zero 0 zero hf).congr (zero_add _)

/-! ### Certified tests -/

/-- A successful `certLe I b` bounds the enclosed number by `val b` from above. -/
theorem le_of_certLe {I : Ival α} {x : ℝ} {b : α} (h : Encl I x) (hc : I.certLe b = true) :
    x ≤ val b := by
  simp only [Ival.certLe, Bool.and_eq_true] at hc
  exact (h.le_hi hc.1).trans (leFin_sound hc.2).2.2

/-- A successful `certGe I b` bounds the enclosed number by `val b` from below. -/
theorem ge_of_certGe {I : Ival α} {x : ℝ} {b : α} (h : Encl I x) (hc : I.certGe b = true) :
    val b ≤ x := by
  simp only [Ival.certGe, Bool.and_eq_true] at hc
  exact (leFin_sound hc.2).2.2.trans (h.lo_le hc.1)

/-- A successful `certLeIv I J` orders the enclosed numbers. -/
theorem le_of_certLeIv {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y)
    (hc : I.certLeIv J = true) : x ≤ y := by
  simp only [Ival.certLeIv, Bool.and_eq_true] at hc
  obtain ⟨⟨hIo, hJo⟩, hle⟩ := hc
  exact ((hI.le_hi hIo).trans (leFin_sound hle).2.2).trans (hJ.lo_le hJo)

/-- A successful `certNonneg I` makes the enclosed number nonnegative. -/
theorem nonneg_of_certNonneg {I : Ival α} {x : ℝ} (h : Encl I x) (hc : I.certNonneg = true) :
    0 ≤ x := by
  simp only [Ival.certNonneg, Bool.and_eq_true] at hc
  exact (isNonneg_sound hc.2).2.trans (h.lo_le hc.1)

/-- A successful `certNonpos I` makes the enclosed number nonpositive. -/
theorem nonpos_of_certNonpos {I : Ival α} {x : ℝ} (h : Encl I x) (hc : I.certNonpos = true) :
    x ≤ 0 := by
  simp only [Ival.certNonpos, Bool.and_eq_true] at hc
  exact (h.le_hi hc.1).trans (isNonpos_sound hc.2).2

/-- A successful `certPos I` makes the enclosed number positive. -/
theorem pos_of_certPos {I : Ival α} {x : ℝ} (h : Encl I x) (hc : I.certPos = true) : 0 < x := by
  simp only [Ival.certPos, Bool.and_eq_true] at hc
  exact (isPos_sound hc.2).2.trans_le (h.lo_le hc.1)

end Encl

end TSPConstant
