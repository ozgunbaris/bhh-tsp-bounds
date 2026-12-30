/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.FloatFast
import TSPConstant.Num.FloatModel

/-!
# `instFastN = FloatDir.instFast`

The native comparisons of `TSPCheckL2/Gap2/FloatFast.lean` agree with the order key of
`FloatDir.le` and the exponent test of `FloatDir.isFin` on every double, in Lean's `Float.Model`
(the model in which phase 1 proves the rounding lemmas, `TSPConstant/Num/FloatModel.lean`):

* `isFinN_eq`: `(-∞ < x) && (x < +∞) = isFin x`;
* `lt_key`: `x < y` (IEEE) gives `key x < key y`, so `leN_eq`: `leN x y = le x y`;
* `ofDyadicDnM_eq`, `ofDyadicUpM_eq`: the memoized `π` conversions equal `ofDyadicDnF`,
  `ofDyadicUpF` (case split on the two stored arguments);
* **`instFastN_eq`**: `instFastN = FloatDir.instFast`.

Method: `classify` sorts a double by its bit pattern into `NaN`, `±∞`, `±0` and finite nonzero
values (`unpack_fin`, `unpack_inf` of phase 1 and `unpack_nan` here); `UnpackedFloat.compare`
orders finite values of one sign lexicographically by `(exponent, mantissa)`, which is the order of
the pattern index `idx` (`idx_lt`).
-/

namespace TSPConstantL2

namespace Gap2

namespace FloatFastEq

open TSPCheck TSPCheck.FloatDir TSPCheckL2.Gap2.FloatFast TSPConstant.WP_N11
open Float.Model Float.Model.UnpackedFloat

/-- A `NaN` pattern unpacks to `notANumber`. -/
theorem unpack_nan (w : UInt64) (hf : 2047 * 2 ^ 52 < w.toNat % 2 ^ 63) :
    UnpackedFloat.unpack .binary64 w.toBitVec = .notANumber := by
  have hn : w.toNat = w.toBitVec.toNat := rfl
  set b := w.toBitVec
  have hb := b.isLt
  rw [hn] at hf
  simp only [UnpackedFloat.unpack]
  have h1 : unpackExponent (spec := .binary64) b = -1#_ := by
    rw [BitVec.toNat_eq, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    simp only [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp; omega
  have h2 : ¬ unpackMantissa (spec := .binary64) b = 0#_ := by
    rw [BitVec.toNat_eq]
    simp only [unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp; omega
  rw [if_pos h1, if_neg h2]

theorem unpack_eq (x : Float) :
    x.toModel.unpack = UnpackedFloat.unpack .binary64 x.toBits.toBitVec := rfl

/-- The four kinds of doubles, by the bit pattern. -/
theorem classify (x : Float) :
    (x.toModel.unpack = .notANumber ∧ 2047 * 2 ^ 52 < x.toBits.toNat % 2 ^ 63) ∨
    (x.toModel.unpack = .infinity (sg x.toBits.toNat) ∧
      x.toBits.toNat % 2 ^ 63 = 2047 * 2 ^ 52) ∨
    (x.toModel.unpack = .zero (sg x.toBits.toNat) ∧ x.toBits.toNat % 2 ^ 63 = 0) ∨
    (∃ m e h, x.toModel.unpack = .finite (sg x.toBits.toNat) m e h ∧
      idx m e = x.toBits.toNat % 2 ^ 63 ∧ Canon m e ∧
      x.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52) := by
  rw [unpack_eq]
  rcases lt_trichotomy (x.toBits.toNat % 2 ^ 63) (2047 * 2 ^ 52) with h | h | h
  · rcases unpack_fin x.toBits h with ⟨h1, h2⟩ | ⟨m, e, hm, h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, e, hm, h1, h2, h3, h⟩))
  · exact Or.inr (Or.inl ⟨unpack_inf x.toBits h, h⟩)
  · exact Or.inl ⟨unpack_nan x.toBits h, h⟩

theorem lt_iff (a b : Float) : a < b ↔ a.toModel.unpack.compare b.toModel.unpack = some .lt := by
  show a.toModel.unpack.lt b.toModel.unpack = true ↔ _
  unfold UnpackedFloat.lt
  simp only [beq_iff_eq]

theorem negInf_unpack : negInfN.toModel.unpack = .infinity .negative := by
  rw [unpack_eq]
  have hb : negInfN.toBits = 0xFFF0000000000000 := toBits_ofBits _ (by decide)
  rw [hb, unpack_inf _ (by decide)]
  rfl

theorem posInf_unpack : posInfN.toModel.unpack = .infinity .positive := by
  rw [unpack_eq]
  have hb : posInfN.toBits = 0x7FF0000000000000 := toBits_ofBits _ (by decide)
  rw [hb, unpack_inf _ (by decide)]
  rfl

theorem sg_cases (n : Nat) :
    (sg n = .positive ∧ n < 2 ^ 63) ∨ (sg n = .negative ∧ ¬ n < 2 ^ 63) := by
  unfold sg
  by_cases h : n < 9223372036854775808
  · exact Or.inl ⟨if_pos h, h⟩
  · exact Or.inr ⟨if_neg h, by omega⟩

theorem cmp_nn : compare Sign.negative Sign.negative = .eq := rfl
theorem cmp_np : compare Sign.negative Sign.positive = .lt := rfl
theorem cmp_pn : compare Sign.positive Sign.negative = .gt := rfl
theorem cmp_pp : compare Sign.positive Sign.positive = .eq := rfl

/-- **`isFinN = isFin`**. -/
theorem isFinN_eq (x : Float) : isFinN x = isFin x := by
  apply Bool.eq_iff_iff.mpr
  unfold isFinN
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, lt_iff, lt_iff, negInf_unpack,
    posInf_unpack, isFin_iff]
  rcases classify x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨m, e, hm, h1, h2, h3, h4⟩ <;>
    rw [h1]
  · simp only [UnpackedFloat.compare, reduceCtorEq, false_and, false_iff]; omega
  · rcases sg_cases x.toBits.toNat with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;>
      simp [UnpackedFloat.compare, compare] <;> omega
  · simp only [UnpackedFloat.compare, and_self, true_iff]; omega
  · simp only [UnpackedFloat.compare, and_self, true_iff]; omega

/-- The signed index of a non-`NaN` pattern: the order of `UnpackedFloat.compare` (with `±0`
equal). -/
def ordI (n : Nat) : Int := if n < 2 ^ 63 then (n : Int) else -((n - 2 ^ 63 : Nat) : Int)

theorem idx_lt (m1 m2 : Nat) (e1 e2 : Int) (c1 : Canon m1 e1) (c2 : Canon m2 e2)
    (h : e1 < e2 ∨ e1 = e2 ∧ m1 < m2) : idx m1 e1 < idx m2 e2 := by
  unfold Canon at c1 c2
  unfold idx
  obtain ⟨t1, ht1⟩ : ∃ t : Nat, (t : Int) = e1 + 1074 := ⟨(e1 + 1074).toNat, by omega⟩
  obtain ⟨t2, ht2⟩ : ∃ t : Nat, (t : Int) = e2 + 1074 := ⟨(e2 + 1074).toNat, by omega⟩
  have q1 : (e1 + 1074).toNat = t1 := by omega
  have q2 : (e2 + 1074).toNat = t2 := by omega
  rw [q1, q2]
  have p52 : (2 : Nat) ^ 52 = 4503599627370496 := by norm_num
  have p53 : (2 : Nat) ^ 53 = 9007199254740992 := by norm_num
  rw [p52] at c1 c2 ⊢
  rw [p53] at c1 c2
  rcases h with h | ⟨h, hm⟩
  · have : t1 + 1 ≤ t2 := by omega
    have hm2 : 4503599627370496 ≤ m2 := by rcases c2.2.2 with h' | h' <;> omega
    nlinarith
  · have : t1 = t2 := by omega
    subst this; omega

theorem pos_of_canon (m : Nat) (e : Int) (hm : 0 < m) (c : Canon m e) : 0 < idx m e := by
  unfold idx; omega

/-- `x < y` gives `ordI` order. -/
theorem lt_ord (x y : Float) (h : x < y) : ordI x.toBits.toNat < ordI y.toBits.toNat := by
  rw [lt_iff] at h
  have hx := x.toBits.toNat_lt
  have hy := y.toBits.toNat_lt
  unfold ordI
  rcases classify x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨m1, e1, hm1, a1, a2, a3, a4⟩ <;>
  rcases classify y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨m2, e2, hm2, b1, b2, b3, b4⟩ <;>
  rw [a1, b1] at h <;>
  rcases sg_cases x.toBits.toNat with ⟨sx, px⟩ | ⟨sx, px⟩ <;>
  rcases sg_cases y.toBits.toNat with ⟨sy, py⟩ | ⟨sy, py⟩ <;>
  simp (failIfUnchanged := false) only [sx, sy] at h <;>
  simp (failIfUnchanged := false) [UnpackedFloat.compare, cmp_nn, cmp_np, cmp_pn, cmp_pp,
    Ordering.then_eq_lt,
    Ordering.then_eq_gt, Int.compare_eq_lt, Int.compare_eq_eq, Int.compare_eq_gt,
    Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_gt] at h <;>
  simp only [px, py, ↓reduceIte] <;>
  first
  | omega
  | (have := pos_of_canon m1 e1 hm1 a3; omega)
  | (have := pos_of_canon m2 e2 hm2 b3; omega)
  | (rcases h with h | ⟨h, h'⟩
     · have := idx_lt m1 m2 e1 e2 a3 b3 (Or.inl (by omega)); omega
     · have := idx_lt m1 m2 e1 e2 a3 b3 (Or.inr ⟨by omega, by omega⟩); omega)
  | (rcases h with h | ⟨h, h'⟩
     · have := idx_lt m2 m1 e2 e1 b3 a3 (Or.inl (by omega)); omega
     · have := idx_lt m2 m1 e2 e1 b3 a3 (Or.inr ⟨by omega, by omega⟩); omega)

theorem key_toNat (x : Float) : (key x).toNat =
    if x.toBits.toNat < 2 ^ 63 then x.toBits.toNat + 2 ^ 63 else 2 ^ 64 - 1 - x.toBits.toNat := by
  have hl := x.toBits.toNat_lt
  unfold key
  by_cases h : x.toBits < 0x8000000000000000
  · have h' : x.toBits.toNat < 2 ^ 63 := by rw [UInt64.lt_iff_toNat_lt] at h; simpa using h
    rw [if_pos h, if_pos h', UInt64.toNat_add]; simp; omega
  · have h' : ¬ x.toBits.toNat < 2 ^ 63 := by rw [UInt64.lt_iff_toNat_lt] at h; simpa using h
    rw [if_neg h, if_neg h',
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
    simp

/-- **IEEE `x < y` gives a smaller order key.** -/
theorem lt_key (x y : Float) (h : x < y) : (key x).toNat < (key y).toNat := by
  have ho := lt_ord x y h
  have hx := x.toBits.toNat_lt
  have hy := y.toBits.toNat_lt
  rw [key_toNat, key_toNat]
  unfold ordI at ho
  split <;> split <;> rename_i h1 h2 <;> simp only [h1, h2, if_true, if_false] at ho <;> omega

/-- **`leN = le`**. -/
theorem leN_eq (x y : Float) : leN x y = le x y := by
  unfold leN
  by_cases h1 : x < y
  · rw [if_pos h1]
    unfold le
    have := lt_key x y h1
    rw [eq_comm, decide_eq_true_iff, UInt64.le_iff_toNat_le]; omega
  · rw [if_neg h1]
    by_cases h2 : y < x
    · rw [if_pos h2]
      unfold le
      have := lt_key y x h2
      rw [eq_comm, decide_eq_false_iff_not, UInt64.le_iff_toNat_le]; omega
    · rw [if_neg h2]

/-- **`ofDyadicDnM = ofDyadicDnF`**: the two memoized arguments give the stored values. -/
theorem ofDyadicDnM_eq : ofDyadicDnM = ofDyadicDnF := by
  funext m k
  unfold ofDyadicDnM
  by_cases h1 : (k == 64 && m == piNumLo) = true
  · rw [if_pos h1]
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · rw [if_neg h1]
    by_cases h2 : (k == 65 && m == piNumLo) = true
    · rw [if_pos h2]
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rfl
    · rw [if_neg h2]

/-- **`ofDyadicUpM = ofDyadicUpF`**. -/
theorem ofDyadicUpM_eq : ofDyadicUpM = ofDyadicUpF := by
  funext m k
  unfold ofDyadicUpM
  by_cases h1 : (k == 64 && m == piNumHi) = true
  · rw [if_pos h1]
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · rw [if_neg h1]
    by_cases h2 : (k == 65 && m == piNumHi) = true
    · rw [if_pos h2]
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rfl
    · rw [if_neg h2]

/-- **`instFastN = FloatDir.instFast`**: every check at `instFastN` computes what it computes at
`instFast`. -/
theorem instFastN_eq : instFastN = instFast := by
  have h1 : isFinN = isFin := funext isFinN_eq
  have h2 : leN = le := funext fun x => funext (leN_eq x)
  unfold instFastN instFast
  rw [h1, h2, ofDyadicDnM_eq, ofDyadicUpM_eq]

end FloatFastEq

end Gap2

end TSPConstantL2
