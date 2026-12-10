/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.Num.Model
import TSPConstant.Num.FloatModel.Core
import TSPCheck.Arith.FloatDir

/-!
# The `Float` model of directed rounding

Package WP-N11 (BLUEPRINT.md Sections 4.2, 6.2 and 7.2): the instance
`TSPConstant.instDirArithModelFloat` of the frozen class `DirArithModel` (WP-N1) for the
directed rounding `TSPCheck.instDirArithFloat` of `TSPCheck/Arith/FloatDir.lean`. With it,
every soundness theorem of `TSPConstant/Cert/*` stated for all models holds at `Float`.

`fval x` is the real number of the bit pattern of `x` (`bval`, from
`TSPConstant/Num/FloatModel/Core.lean`). Addition and multiplication round faithfully in Lean's
`Float.Model` (`add_faith`, `mul_faith`), so one adjacent-double step down or up (`nextDown`,
`nextUp`) rounds in the stated direction (`nextDown_le`, `le_nextUp`). Division and square root
are sound through the candidate tests of `FloatDir` (`divUpAux_sound` and the three
analogous lemmas). The statements hold for Lean's logical model of `Float`; that compiled code
computes as `Float.Model` is the trust assumption of FEASIBILITY.md Section 2, in place of
assumption (a) of Section 10 of the paper (paper:3951-3953).
-/

namespace TSPConstant
namespace WP_N11
open TSPCheck TSPCheck.FloatDir Float.Model Float.Model.UnpackedFloat

/-- The real value of a double. -/
noncomputable def fval (x : Float) : ℝ := bval x.toBits.toNat

theorem toNat_shl1 (b : UInt64) : (b <<< 1).toNat = 2 * (b.toNat % 2 ^ 63) := by
  have := b.toNat_lt
  rw [UInt64.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

theorem fin_iff_bits (b : UInt64) :
    b <<< 1 < 0xFFE0000000000000 ↔ b.toNat % 2 ^ 63 < 2047 * 2 ^ 52 := by
  rw [UInt64.lt_iff_toNat_lt, toNat_shl1]
  simp only [UInt64.reduceToNat]
  omega

theorem isFin_iff (x : Float) : isFin x = true ↔ x.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52 := by
  unfold isFin mag2
  rw [decide_eq_true_iff, fin_iff_bits]

theorem toBits_ofBits (w : UInt64) (hw : w.toNat % 2 ^ 63 ≤ 2047 * 2 ^ 52) :
    (Float.ofBits w).toBits = w := ofBits_toBits w hw

theorem fval_ofBits (w : UInt64) (hw : w.toNat % 2 ^ 63 ≤ 2047 * 2 ^ 52) :
    fval (Float.ofBits w) = bval w.toNat := by
  rw [fval, toBits_ofBits w hw]

theorem bval_pos (n : ℕ) (h : n < 2 ^ 63) : bval n = mag n := by
  have hs : sg n = .positive := ite_eq_left (by omega)
  rw [bval, hs, Nat.mod_eq_of_lt h]; simp [sgR]

theorem bval_neg (n : ℕ) (h : 2 ^ 63 ≤ n) (h2 : n < 2 ^ 64) : bval n = -mag (n - 2 ^ 63) := by
  have hs : sg n = .negative := ite_eq_right (by omega)
  rw [bval, hs, show n % 2 ^ 63 = n - 2 ^ 63 by omega]; simp [sgR]

theorem sg_pos (n : ℕ) (h : n < 2 ^ 63) : sg n = .positive := ite_eq_left (by omega)
theorem sg_neg (n : ℕ) (h : 2 ^ 63 ≤ n) : sg n = .negative := ite_eq_right (by omega)

theorem isFin_of_next {x : Float} (h : ¬x.toBits <<< 1 < 0xFFE0000000000000) :
    isFin x = false := by
  unfold isFin mag2; simp [h]

/-- The next double up is at least every real that `x` rounds faithfully. -/
theorem le_nextUp (x : Float) (z : ℝ) (h : Faith x.toBits.toNat z)
    (hf : isFin (nextUp x) = true) : z ≤ fval (nextUp x) := by
  have hlt := x.toBits.toNat_lt
  unfold nextUp at hf ⊢
  by_cases h1 : x.toBits <<< 1 < 0xFFE0000000000000
  swap
  · rw [ite_eq_right h1] at hf; rw [isFin_of_next h1] at hf; exact absurd hf (by simp)
  have hfin := (fin_iff_bits _).mp h1
  obtain ⟨H0, H1, H2⟩ := h hfin
  rw [ite_eq_left h1] at hf ⊢
  by_cases h2 : (x.toBits <<< 1 == 0) = true
  · rw [ite_eq_left h2]
    have hi : x.toBits.toNat % 2 ^ 63 = 0 := by
      have := congrArg UInt64.toNat (beq_iff_eq.mp h2); rw [toNat_shl1] at this; simp at this
      omega
    rw [fval_ofBits 1 (by simp), bval_pos _ (by simp)]
    rw [hi] at H1
    simp only [UInt64.reduceToNat, zero_add] at H1 ⊢
    cases hs : sg x.toBits.toNat <;> rw [hs] at H0 H1 <;> simp only [sgR] at H0 H1 <;>
      linarith [mag_nonneg 1]
  rw [ite_eq_right h2] at hf ⊢
  have hi : x.toBits.toNat % 2 ^ 63 ≠ 0 := by
    intro hc; apply h2; rw [beq_iff_eq, ← UInt64.toNat_inj, toNat_shl1, hc]; rfl
  by_cases h3 : x.toBits < 0x8000000000000000
  · rw [ite_eq_left h3] at hf ⊢
    have hn3 : x.toBits.toNat < 2 ^ 63 := by
      rw [UInt64.lt_iff_toNat_lt] at h3; simpa using h3
    have hb : (x.toBits + 1).toNat = x.toBits.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [fval_ofBits _ (by rw [hb]; omega), hb, bval_pos _ (by omega)]
    rw [sg_pos _ hn3, Nat.mod_eq_of_lt hn3] at H1
    simp only [sgR, one_mul] at H1; exact H1
  · rw [ite_eq_right h3] at hf ⊢
    have hn3 : 2 ^ 63 ≤ x.toBits.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at h3; simp at h3; omega
    have hb : (x.toBits - 1).toNat = x.toBits.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]; · simp
      rw [UInt64.le_iff_toNat_le]; simp; omega
    rw [fval_ofBits _ (by rw [hb]; omega), hb, bval_neg _ (by omega) (by omega)]
    have := H2 (by omega)
    rw [sg_neg _ hn3, show x.toBits.toNat % 2 ^ 63 - 1 = x.toBits.toNat - 1 - 2 ^ 63 by omega]
      at this
    simp only [sgR] at this; linarith

/-- The next double down is at most every real that `x` rounds faithfully. -/
theorem nextDown_le (x : Float) (z : ℝ) (h : Faith x.toBits.toNat z)
    (hf : isFin (nextDown x) = true) : fval (nextDown x) ≤ z := by
  have hlt := x.toBits.toNat_lt
  unfold nextDown at hf ⊢
  by_cases h1 : x.toBits <<< 1 < 0xFFE0000000000000
  swap
  · rw [ite_eq_right h1] at hf; rw [isFin_of_next h1] at hf; exact absurd hf (by simp)
  have hfin := (fin_iff_bits _).mp h1
  obtain ⟨H0, H1, H2⟩ := h hfin
  rw [ite_eq_left h1] at hf ⊢
  by_cases h2 : (x.toBits <<< 1 == 0) = true
  · rw [ite_eq_left h2]
    have hi : x.toBits.toNat % 2 ^ 63 = 0 := by
      have := congrArg UInt64.toNat (beq_iff_eq.mp h2); rw [toNat_shl1] at this; simp at this
      omega
    rw [fval_ofBits _ (by simp), bval_neg _ (by simp) (by simp)]
    rw [hi] at H1
    simp only [UInt64.reduceToNat, zero_add] at H1 ⊢
    norm_num
    cases hs : sg x.toBits.toNat <;> rw [hs] at H0 H1 <;> simp only [sgR] at H0 H1 <;>
      linarith [mag_nonneg 1]
  rw [ite_eq_right h2] at hf ⊢
  have hi : x.toBits.toNat % 2 ^ 63 ≠ 0 := by
    intro hc; apply h2; rw [beq_iff_eq, ← UInt64.toNat_inj, toNat_shl1, hc]; rfl
  by_cases h3 : x.toBits < 0x8000000000000000
  · rw [ite_eq_left h3] at hf ⊢
    have hn3 : x.toBits.toNat < 2 ^ 63 := by
      rw [UInt64.lt_iff_toNat_lt] at h3; simpa using h3
    have hb : (x.toBits - 1).toNat = x.toBits.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]; · simp
      rw [UInt64.le_iff_toNat_le]; simp; omega
    rw [fval_ofBits _ (by rw [hb]; omega), hb, bval_pos _ (by omega)]
    have := H2 (by omega)
    rw [sg_pos _ hn3, Nat.mod_eq_of_lt hn3] at this
    simp only [sgR, one_mul] at this; exact this
  · rw [ite_eq_right h3] at hf ⊢
    have hn3 : 2 ^ 63 ≤ x.toBits.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at h3; simp at h3; omega
    have hb : (x.toBits + 1).toNat = x.toBits.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [fval_ofBits _ (by rw [hb]; omega), hb, bval_neg _ (by omega) (by omega)]
    rw [sg_neg _ hn3, show x.toBits.toNat % 2 ^ 63 + 1 = x.toBits.toNat + 1 - 2 ^ 63 by omega]
      at H1
    simp only [sgR] at H1; linarith

theorem add_faithF (x y : Float) (hx : isFin x = true) (hy : isFin y = true) :
    Faith (x + y).toBits.toNat (fval x + fval y) :=
  add_faith x.toModel y.toModel ((isFin_iff x).mp hx) ((isFin_iff y).mp hy)

theorem mul_faithF (x y : Float) (hx : isFin x = true) (hy : isFin y = true) :
    Faith (x * y).toBits.toNat (fval x * fval y) :=
  mul_faith x.toModel y.toModel ((isFin_iff x).mp hx) ((isFin_iff y).mp hy)

theorem mulDn_le' (x y : Float) (hx : isFin x = true) (hy : isFin y = true)
    (h : isFin (mulDn x y) = true) : fval (mulDn x y) ≤ fval x * fval y :=
  nextDown_le _ _ (mul_faithF x y hx hy) h

theorem le_mulUp' (x y : Float) (hx : isFin x = true) (hy : isFin y = true)
    (h : isFin (mulUp x y) = true) : fval x * fval y ≤ fval (mulUp x y) :=
  le_nextUp _ _ (mul_faithF x y hx hy) h

/-- Comparison by the order key is sound for finite doubles. -/
theorem le_sound' (x y : Float) (hx : isFin x = true) (hy : isFin y = true)
    (h : le x y = true) : fval x ≤ fval y := by
  have hx' := (isFin_iff x).mp hx
  have hy' := (isFin_iff y).mp hy
  have hlx := x.toBits.toNat_lt
  have hly := y.toBits.toNat_lt
  unfold le key at h
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le] at h
  unfold fval
  by_cases h1 : x.toBits < 0x8000000000000000 <;> by_cases h2 : y.toBits < 0x8000000000000000 <;>
    simp only [h1, h2, ↓reduceIte] at h <;>
    rw [UInt64.lt_iff_toNat_lt] at h1 h2 <;> simp only [UInt64.reduceToNat] at h1 h2
  · rw [UInt64.toNat_add, UInt64.toNat_add] at h; simp at h
    rw [bval_pos _ h1, bval_pos _ h2]; exact mag_mono (by omega)
  · rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      at h
    simp at h; omega
  · rw [bval_neg _ (by omega) hlx, bval_pos _ h2]
    linarith [mag_nonneg (x.toBits.toNat - 2 ^ 63), mag_nonneg y.toBits.toNat]
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega),
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)] at h
    simp at h
    rw [bval_neg _ (by omega) hlx, bval_neg _ (by omega) hly]
    have := mag_mono (show y.toBits.toNat - 2 ^ 63 ≤ x.toBits.toNat - 2 ^ 63 by omega)
    linarith


@[simp] theorem neg_neg' : -Sign.negative = Sign.positive := rfl
@[simp] theorem neg_pos' : -Sign.positive = Sign.negative := rfl

theorem sgR_neg (s : Sign) : sgR (-s) = -sgR s := by
  cases s <;> simp [sgR]

/-- Negation is exact on finite doubles. -/
theorem neg_fin (x : Float) (hx : isFin x = true) : isFin (-x) = true ∧ fval (-x) = -fval x := by
  have hf := (isFin_iff x).mp hx
  have hdef : (-x).toBits = (Float.Model.pack (Float.Model.UnpackedFloat.neg
      (UnpackedFloat.unpack .binary64 x.toBits.toBitVec))).toBits := rfl
  rw [isFin_iff, fval, fval, hdef]
  rcases unpack_fin x.toBits hf with ⟨a1, a2⟩ | ⟨m, e, h, a1, a2, c⟩
  · rw [a1]
    simp only [Float.Model.UnpackedFloat.neg]
    rw [pack_zero]
    have hm := mod_bits (-sg x.toBits.toNat) 0 (by norm_num)
    rw [add_zero] at hm
    refine ⟨by rw [hm]; norm_num, ?_⟩
    rw [bval, bval, hm, a2, mag_zero]; simp
  · rw [a1]
    simp only [Float.Model.UnpackedFloat.neg]
    rw [pack_fin _ _ _ _ c, a2, min_eq_left hf.le]
    have hlt : x.toBits.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    refine ⟨by rw [mod_bits _ _ hlt]; exact hf, ?_⟩
    rw [bval, bval, mod_bits _ _ hlt, sg_bits _ _ hlt, sgR_neg]
    ring

/-- The bit pattern of `pow2neg k`. -/
theorem pow2neg_bits (k : ℕ) (hk : k ≤ 1022) :
    ((1023 - k).toUInt64 <<< 52).toNat = (1023 - k) * 2 ^ 52 := by
  rw [UInt64.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

theorem pow2neg_fin (k : ℕ) (hk : k ≤ 1022) : isFin (pow2neg k) = true := by
  rw [isFin_iff, pow2neg, toBits_ofBits _ (by rw [pow2neg_bits k hk]; omega), pow2neg_bits k hk]
  omega

theorem pow2neg_val (k : ℕ) (hk : k ≤ 1022) : fval (pow2neg k) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [pow2neg, fval_ofBits _ (by rw [pow2neg_bits k hk]; omega), pow2neg_bits k hk,
    bval_pos _ (by omega)]
  have hi : idx (2 ^ 52) (-(k : ℤ) - 52) = (1023 - k) * 2 ^ 52 := by
    simp only [idx]
    rw [show (-(k : ℤ) - 52 + 1074).toNat = 1022 - k by omega]
    omega
  rw [← hi, mag_idx _ _ (by omega) (by norm_num) (Or.inr le_rfl)]
  rw [show -(k : ℤ) - 52 = -(k : ℤ) + (-52) by ring, zpow_add₀ (by norm_num)]
  have : (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
  push_cast; rw [this]; ring

theorem pow2pos_bits (e : ℕ) (he : e ≤ 1023) :
    ((1023 + e).toUInt64 <<< 52).toNat = (1023 + e) * 2 ^ 52 := by
  rw [UInt64.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

theorem pow2pos_fin (e : ℕ) (he : e ≤ 1023) : isFin (pow2pos e) = true := by
  rw [isFin_iff, pow2pos, toBits_ofBits _ (by rw [pow2pos_bits e he]; omega), pow2pos_bits e he]
  omega

theorem pow2pos_val (e : ℕ) (he : e ≤ 1023) : fval (pow2pos e) = (2 : ℝ) ^ e := by
  rw [pow2pos, fval_ofBits _ (by rw [pow2pos_bits e he]; omega), pow2pos_bits e he,
    bval_pos _ (by omega)]
  have hi : idx (2 ^ 52) ((e : ℤ) - 52) = (1023 + e) * 2 ^ 52 := by
    simp only [idx]
    rw [show ((e : ℤ) - 52 + 1074).toNat = e + 1022 by omega]
    omega
  rw [← hi, mag_idx _ _ (by omega) (by norm_num) (Or.inr le_rfl)]
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  push_cast; field_simp
  norm_num

theorem toFloat_faith (u : UInt64) : Faith (UInt64.toFloat u).toBits.toNat (u.toNat : ℝ) := by
  have hdef : (UInt64.toFloat u).toBits = (Float.Model.pack
      (Float.Model.UnpackedFloat.normalize .binary64 (u.toNat : ℤ) 0 .positive)).toBits := rfl
  rw [hdef]
  exact faith_congr (normalize_faith _ 0) (by simp)

theorem posInf_not : isFin posInf = false := by
  rw [Bool.eq_false_iff]; intro h
  rw [isFin_iff, posInf, toBits_ofBits _ (by simp)] at h; simp at h

theorem negInf_not : isFin negInf = false := by
  rw [Bool.eq_false_iff]; intro h
  rw [isFin_iff, negInf, toBits_ofBits _ (by simp)] at h; simp at h

theorem zero_fin : isFin FloatDir.zero = true := by
  rw [isFin_iff, FloatDir.zero, toBits_ofBits _ (by simp)]; simp

theorem zero_val : fval FloatDir.zero = 0 := by
  rw [FloatDir.zero, fval_ofBits _ (by simp)]; simp [bval, mag_zero]

theorem toUInt64_toNat (n : ℕ) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp; omega

/-- `dyExact n k` is the double `n / 2^k` when `0 < n < 2^53` and `k ≤ log2 n + 1022`. -/
theorem dyExact_spec (n k : ℕ) (h0 : n ≠ 0) (h1 : n < 2 ^ 53 ∧ k ≤ n.log2 + 1022) :
    isFin (dyExact n k) = true ∧ fval (dyExact n k) = (n : ℝ) / 2 ^ k := by
  have hl1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le h0
  have hl2 : n.log2 < 53 := (Nat.log2_lt h0).mpr h1.1
  have hl3 := Nat.lt_log2_self (n := n)
  obtain ⟨q, hq⟩ : ∃ q, q = n * 2 ^ (52 - n.log2) := ⟨_, rfl⟩
  have hq1 : 2 ^ 52 ≤ q := by
    rw [hq]
    calc 2 ^ 52 = 2 ^ n.log2 * 2 ^ (52 - n.log2) := by rw [← pow_add]; congr 1; omega
      _ ≤ n * 2 ^ (52 - n.log2) := Nat.mul_le_mul_right _ hl1
  have hq2 : q < 2 ^ 53 := by
    rw [hq]
    calc n * 2 ^ (52 - n.log2) < 2 ^ (n.log2 + 1) * 2 ^ (52 - n.log2) :=
          Nat.mul_lt_mul_of_pos_right hl3 (by positivity)
      _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
  have e1 : ((n.log2 + 1023 - k).toUInt64 <<< 52).toNat = (n.log2 + 1023 - k) * 2 ^ 52 := by
    rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have e2 : (n <<< (52 - n.log2) - 2 ^ 52).toUInt64.toNat = q - 2 ^ 52 := by
    rw [Nat.shiftLeft_eq, ← hq]; simp; omega
  have hb : ((n.log2 + 1023 - k).toUInt64 <<< 52 + (n <<< (52 - n.log2) - 2 ^ 52).toUInt64).toNat
      = (n.log2 + 1023 - k) * 2 ^ 52 + (q - 2 ^ 52) := by
    rw [UInt64.toNat_add, e1, e2]; omega
  have hw : ((n.log2 + 1023 - k).toUInt64 <<< 52 +
      (n <<< (52 - n.log2) - 2 ^ 52).toUInt64).toNat % 2 ^ 63 ≤ 2047 * 2 ^ 52 := by
    rw [hb]; omega
  constructor
  · rw [isFin_iff, dyExact, toBits_ofBits _ hw, hb]; omega
  · rw [dyExact, fval_ofBits _ hw, hb, bval_pos _ (by omega)]
    have hi : idx q ((n.log2 : ℤ) - k - 52) = (n.log2 + 1023 - k) * 2 ^ 52 + (q - 2 ^ 52) := by
      simp only [idx]
      rw [show ((n.log2 : ℤ) - k - 52 + 1074).toNat = n.log2 + 1022 - k by omega]
      have : n.log2 + 1023 - k = (n.log2 + 1022 - k) + 1 := by omega
      rw [this]; ring_nf; omega
    rw [← hi, mag_idx _ _ (by omega) hq2.le (Or.inr hq1), hq]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
      show (((52 - n.log2 : ℕ) : ℤ) + ((n.log2 : ℤ) - k - 52)) = -(k : ℤ) by omega,
      zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem dyDnBase_le (n k : ℕ) (h : isFin (dyDnBase n k) = true) :
    fval (dyDnBase n k) ≤ (n : ℝ) / 2 ^ k := by
  unfold dyDnBase at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h0 hE h1 h2
  · rw [zero_val, h0]; simp
  · exact (dyExact_spec n k h0 hE).2.le
  · have ha := nextDown_le _ _ (toFloat_faith n.toUInt64) h2
    rw [toUInt64_toNat n h1.1] at ha
    have hm := mulDn_le' _ _ h2 (pow2neg_fin k h1.2) h
    rw [pow2neg_val k h1.2] at hm
    have hp : (0 : ℝ) < 2 ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    rw [zpow_neg, zpow_natCast] at hp hm
    rw [div_eq_mul_inv]
    nlinarith
  · rw [negInf_not] at h; exact absurd h (by simp)
  · rw [negInf_not] at h; exact absurd h (by simp)

theorem le_dyUpBase (n k : ℕ) (h : isFin (dyUpBase n k) = true) :
    (n : ℝ) / 2 ^ k ≤ fval (dyUpBase n k) := by
  unfold dyUpBase at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h0 hE h1 h2
  · rw [zero_val, h0]; simp
  · exact (dyExact_spec n k h0 hE).2.ge
  · have ha := le_nextUp _ _ (toFloat_faith n.toUInt64) h2
    rw [toUInt64_toNat n h1.1] at ha
    have hm := le_mulUp' _ _ h2 (pow2neg_fin k h1.2) h
    rw [pow2neg_val k h1.2] at hm
    have hp : (0 : ℝ) < 2 ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    rw [zpow_neg, zpow_natCast] at hp hm
    rw [div_eq_mul_inv]
    nlinarith
  · rw [posInf_not] at h; exact absurd h (by simp)
  · rw [posInf_not] at h; exact absurd h (by simp)

theorem pow_split (k s : ℕ) (h : s ≤ k) : (2 : ℝ) ^ k = 2 ^ (k - s) * 2 ^ s := by
  rw [← pow_add, Nat.sub_add_cancel h]

theorem dyDnNat_le (n k : ℕ) (h : isFin (dyDnNat n k) = true) :
    fval (dyDnNat n k) ≤ (n : ℝ) / 2 ^ k := by
  unfold dyDnNat at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h3
  · refine (dyDnBase_le _ _ h).trans ?_
    set s := n.log2 - 62
    have h2 : ((n >>> s : ℕ) : ℝ) * 2 ^ s ≤ n := by
      rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self n (2 ^ s)
    have hp1 : (0 : ℝ) < 2 ^ (k - s) := by positivity
    have hp2 : (0 : ℝ) < 2 ^ s := by positivity
    rw [div_le_div_iff₀ hp1 (by positivity), pow_split k s h1]
    nlinarith
  · set s := n.log2 - 62
    have ha := dyDnBase_le _ 0 h3.1
    simp only [pow_zero, div_one] at ha
    have hm := mulDn_le' _ _ h3.1 (pow2pos_fin _ h3.2) h
    rw [pow2pos_val _ h3.2] at hm
    have h2 : ((n >>> s : ℕ) : ℝ) * 2 ^ s ≤ n := by
      rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self n (2 ^ s)
    have hp1 : (0 : ℝ) < 2 ^ (s - k) := by positivity
    have hp2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [le_div_iff₀ hp2]
    calc fval _ * 2 ^ k ≤ fval (dyDnBase (n >>> s) 0) * 2 ^ (s - k) * 2 ^ k :=
          mul_le_mul_of_nonneg_right hm hp2.le
      _ ≤ ((n >>> s : ℕ) : ℝ) * 2 ^ (s - k) * 2 ^ k := by gcongr
      _ = ((n >>> s : ℕ) : ℝ) * 2 ^ s := by rw [pow_split s k (by omega)]; ring
      _ ≤ n := h2
  · rw [negInf_not] at h; exact absurd h (by simp)

theorem le_dyUpNat (n k : ℕ) (h : isFin (dyUpNat n k) = true) :
    (n : ℝ) / 2 ^ k ≤ fval (dyUpNat n k) := by
  unfold dyUpNat at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h0 h3
  · refine le_trans ?_ (le_dyUpBase _ _ h)
    rw [h0]; simp
  · refine le_trans ?_ (le_dyUpBase _ _ h)
    set s := n.log2 - 62
    have h2 : (n : ℝ) ≤ (((n >>> s) + 1 : ℕ) : ℝ) * 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.lt_div_mul_add (a := n) (show 0 < 2 ^ s by positivity)
      exact_mod_cast (by rw [Nat.add_mul, one_mul]; omega : n ≤ (n / 2 ^ s + 1) * 2 ^ s)
    have hp1 : (0 : ℝ) < 2 ^ (k - s) := by positivity
    have hp2 : (0 : ℝ) < 2 ^ s := by positivity
    rw [div_le_div_iff₀ (by positivity) hp1, pow_split k s h1]
    nlinarith
  · set s := n.log2 - 62
    have ha := le_dyUpBase _ 0 h3.1
    simp only [pow_zero, div_one] at ha
    have hm := le_mulUp' _ _ h3.1 (pow2pos_fin _ h3.2) h
    rw [pow2pos_val _ h3.2] at hm
    have h2 : (n : ℝ) ≤ (((n >>> s) + 1 : ℕ) : ℝ) * 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.lt_div_mul_add (a := n) (show 0 < 2 ^ s by positivity)
      exact_mod_cast (by rw [Nat.add_mul, one_mul]; omega : n ≤ (n / 2 ^ s + 1) * 2 ^ s)
    have hp1 : (0 : ℝ) < 2 ^ (s - k) := by positivity
    have hp2 : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ hp2]
    calc (n : ℝ) ≤ (((n >>> s) + 1 : ℕ) : ℝ) * 2 ^ s := h2
      _ = (((n >>> s) + 1 : ℕ) : ℝ) * 2 ^ (s - k) * 2 ^ k := by
          rw [pow_split s k (by omega)]; ring
      _ ≤ fval (dyUpBase ((n >>> s) + 1) 0) * 2 ^ (s - k) * 2 ^ k := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hp2.le
  · rw [posInf_not] at h; exact absurd h (by simp)

theorem ofDyadicDn_le' (m : ℤ) (k : ℕ) (h : isFin (ofDyadicDn m k) = true) :
    fval (ofDyadicDn m k) ≤ (m : ℝ) / 2 ^ k := by
  unfold ofDyadicDn at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · have := dyDnNat_le _ k h
    rwa [show ((m.toNat : ℕ) : ℝ) = m by exact_mod_cast Int.toNat_of_nonneg h1] at this
  · have := le_dyUpNat _ k h2
    rw [show (((-m).toNat : ℕ) : ℝ) = -m by exact_mod_cast Int.toNat_of_nonneg (by omega)]
      at this
    rw [(neg_fin _ h2).2]
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [neg_div] at this; linarith
  · rw [negInf_not] at h; exact absurd h (by simp)

theorem le_ofDyadicUp' (m : ℤ) (k : ℕ) (h : isFin (ofDyadicUp m k) = true) :
    (m : ℝ) / 2 ^ k ≤ fval (ofDyadicUp m k) := by
  unfold ofDyadicUp at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with h1 h2
  · have := le_dyUpNat _ k h
    rwa [show ((m.toNat : ℕ) : ℝ) = m by exact_mod_cast Int.toNat_of_nonneg h1] at this
  · have := dyDnNat_le _ k h2
    rw [show (((-m).toNat : ℕ) : ℝ) = -m by exact_mod_cast Int.toNat_of_nonneg (by omega)]
      at this
    rw [(neg_fin _ h2).2]
    rw [neg_div] at this; linarith
  · rw [posInf_not] at h; exact absurd h (by simp)

theorem divUpAux_sound (x y : Float) (hx : isFin x = true) (hy : isFin y = true)
    (hy0 : 0 < fval y) (n : ℕ) (c : Float) (h : isFin (divUpAux x y n c) = true) :
    fval x / fval y ≤ fval (divUpAux x y n c) := by
  induction n generalizing c with
  | zero => simp only [divUpAux] at h; rw [posInf_not] at h; exact absurd h (by simp)
  | succ n ih =>
    simp only [divUpAux] at h ⊢
    split_ifs at h ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have := le_sound' x _ hx h2 h3
      have := mulDn_le' c y h1 hy h2
      rw [div_le_iff₀ hy0]; linarith
    · exact ih _ h

theorem divDnAux_sound (x y : Float) (hx : isFin x = true) (hy : isFin y = true)
    (hy0 : 0 < fval y) (n : ℕ) (c : Float) (h : isFin (divDnAux x y n c) = true) :
    fval (divDnAux x y n c) ≤ fval x / fval y := by
  induction n generalizing c with
  | zero => simp only [divDnAux] at h; rw [negInf_not] at h; exact absurd h (by simp)
  | succ n ih =>
    simp only [divDnAux] at h ⊢
    split_ifs at h ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have := le_sound' _ x h2 hx h3
      have := le_mulUp' c y h1 hy h2
      rw [le_div_iff₀ hy0]; linarith
    · exact ih _ h

theorem sqrtUpAux_sound (x : Float) (hx : isFin x = true) (n : ℕ) (c : Float)
    (h : isFin (sqrtUpAux x n c) = true) : Real.sqrt (fval x) ≤ fval (sqrtUpAux x n c) := by
  induction n generalizing c with
  | zero => simp only [sqrtUpAux] at h; rw [posInf_not] at h; exact absurd h (by simp)
  | succ n ih =>
    simp only [sqrtUpAux] at h ⊢
    split_ifs at h ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := hc
      have hc0 := le_sound' _ _ zero_fin h1 h0
      rw [zero_val] at hc0
      have := le_sound' x _ hx h2 h3
      have := mulDn_le' c c h1 h1 h2
      calc Real.sqrt (fval x) ≤ Real.sqrt (fval c * fval c) := Real.sqrt_le_sqrt (by linarith)
        _ = fval c := Real.sqrt_mul_self hc0
    · exact ih _ h

theorem sqrtDnAux_sound (x : Float) (hx : isFin x = true) (n : ℕ) (c : Float)
    (h : isFin (sqrtDnAux x n c) = true) : fval (sqrtDnAux x n c) ≤ Real.sqrt (fval x) := by
  induction n generalizing c with
  | zero => simp only [sqrtDnAux]; rw [zero_val]; exact Real.sqrt_nonneg _
  | succ n ih =>
    simp only [sqrtDnAux] at h ⊢
    split_ifs at h ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have := le_sound' _ x h2 hx h3
      have := le_mulUp' c c h1 h1 h2
      rcases le_or_gt (fval c) 0 with hc0 | hc0
      · exact hc0.trans (Real.sqrt_nonneg _)
      · calc fval c = Real.sqrt (fval c * fval c) := (Real.sqrt_mul_self hc0.le).symm
          _ ≤ Real.sqrt (fval x) := Real.sqrt_le_sqrt (by linarith)
    · exact ih _ h

end WP_N11

open TSPCheck WP_N11 in
/-- The `Float` model of directed rounding (WP-N11): `val` is the real number of a finite
double, and every operation of `TSPCheck.instDirArithFloat` rounds in its direction. -/
noncomputable instance instDirArithModelFloat : DirArithModel Float where
  val := fval
  ofDyadicDn_le := ofDyadicDn_le'
  le_ofDyadicUp := le_ofDyadicUp'
  val_neg := neg_fin
  addDn_le x y hx hy h := nextDown_le _ _ (add_faithF x y hx hy) h
  le_addUp x y hx hy h := le_nextUp _ _ (add_faithF x y hx hy) h
  mulDn_le := mulDn_le'
  le_mulUp := le_mulUp'
  divDn_le x y hx hy hy0 h := divDnAux_sound x y hx hy hy0 _ _ h
  le_divUp x y hx hy hy0 h := divUpAux_sound x y hx hy hy0 _ _ h
  sqrtDn_le x hx _ h := sqrtDnAux_sound x hx _ _ h
  le_sqrtUp x hx _ h := sqrtUpAux_sound x hx _ _ h
  le_sound := le_sound'

end TSPConstant
