/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Faithful rounding of `Float.Model` addition and multiplication

Helper module of `TSPConstant/Num/FloatModel.lean` (package WP-N11, BLUEPRINT.md Section 6.2).
Lean's core defines the logical model `Float.Model` of `Float` (toolchain
`Init/Data/Float/Model/Float.lean`) and proves no lemma about it. This file gives a finite
binary64 pattern `n` the real value `bval n` and proves that addition and multiplication of two
finite doubles round faithfully: a finite result is within one adjacent-double step of the
exact real result on each side (`add_faith`, `mul_faith`, predicate `Faith`). The directed
rounding of Section 7 of the paper, paragraph "Arithmetic" (paper:1016-1027), then moves one
step down or up (`TSPCheck/Arith/FloatDir.lean`).

The value of the low 63 bits is `mag n`, strictly increasing in `n` (`mag_strictMono`), and
`idx q E` is the pattern of mantissa `q` at exponent `E`. The proofs follow the model's
`roundWithAccuracy`, which returns the truncated mantissa or its successor (`rounded_cases`).
-/

namespace TSPConstant.WP_N11
open Float.Model Float.Model.UnpackedFloat

/-- The real value of the low 63 bits `n` of a binary64 pattern (sign bit removed). -/
noncomputable def mag (n : ℕ) : ℝ :=
  if n / 2 ^ 52 = 0 then ((n % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
  else ((2 ^ 52 + n % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1075)

/-- The low 63 bits of the double with mantissa `q` and exponent `E`. -/
def idx (q : ℕ) (E : ℤ) : ℕ := (E + 1074).toNat * 2 ^ 52 + q

theorem mag_idx (q : ℕ) (E : ℤ) (hE : -1074 ≤ E) (hq : q ≤ 2 ^ 53)
    (hn : E = -1074 ∨ 2 ^ 52 ≤ q) : mag (idx q E) = q * (2 : ℝ) ^ E := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, E = (j : ℤ) - 1074 := ⟨(E + 1074).toNat, by omega⟩
  have hj : ((j : ℤ) - 1074 + 1074).toNat = j := by omega
  simp only [idx, hj, mag]
  rcases lt_or_ge q (2 ^ 52) with h1 | h1
  · have hj0 : j = 0 := by omega
    subst hj0
    have : (0 * 2 ^ 52 + q) / 2 ^ 52 = 0 := by omega
    have h3 : (0 * 2 ^ 52 + q) % 2 ^ 52 = q := by omega
    simp only [this, h3, ↓reduceIte]
    norm_num
  rcases lt_or_ge q (2 ^ 53) with h2 | h2
  · have hd : (j * 2 ^ 52 + q) / 2 ^ 52 = j + 1 := by omega
    have hm : (j * 2 ^ 52 + q) % 2 ^ 52 = q - 2 ^ 52 := by omega
    have : 2 ^ 52 + (q - 2 ^ 52) = q := by omega
    simp only [hd, hm, this, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [show (((j + 1 : ℕ) : ℤ) - 1075) = (j : ℤ) - 1074 by push_cast; ring]
  · have hq' : q = 2 ^ 53 := by omega
    subst hq'
    have hd : (j * 2 ^ 52 + 2 ^ 53) / 2 ^ 52 = j + 2 := by omega
    have hm : (j * 2 ^ 52 + 2 ^ 53) % 2 ^ 52 = 0 := by omega
    simp only [hd, hm, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    push_cast
    rw [show ((j : ℤ) + 2 - 1075) = ((j : ℤ) - 1074) + 1 by ring, zpow_add₀ (by norm_num)]
    ring

/-- Every pattern below `2^63` is `idx q E` for a mantissa in range. -/
theorem exists_idx (n : ℕ) : ∃ q E, idx q E = n ∧ -1074 ≤ E ∧ q < 2 ^ 53 ∧
    (E = -1074 ∨ 2 ^ 52 ≤ q) := by
  rcases lt_or_ge n (2 ^ 53) with h | h
  · exact ⟨n, -1074, by simp [idx], le_rfl, h, Or.inl rfl⟩
  · refine ⟨2 ^ 52 + n % 2 ^ 52, (n / 2 ^ 52 : ℕ) - 1 - 1074, ?_, by omega, by omega,
      Or.inr (by omega)⟩
    simp only [idx]
    have : ((n / 2 ^ 52 : ℕ) - 1 - 1074 + 1074 : ℤ).toNat = n / 2 ^ 52 - 1 := by omega
    rw [this]
    have h2 : 1 ≤ n / 2 ^ 52 := by omega
    have := Nat.div_add_mod n (2 ^ 52)
    zify [h2] at this ⊢
    nlinarith

theorem mag_lt_succ (n : ℕ) : mag n < mag (n + 1) := by
  obtain ⟨q, E, rfl, hE, hq, hn⟩ := exists_idx n
  have h1 : idx q E + 1 = idx (q + 1) E := by simp [idx]; ring
  rw [h1, mag_idx q E hE hq.le hn, mag_idx (q + 1) E hE (by omega) (by omega)]
  have : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) E
  push_cast; nlinarith

theorem mag_strictMono : StrictMono mag := strictMono_nat_of_lt_succ mag_lt_succ

theorem mag_mono : Monotone mag := mag_strictMono.monotone

theorem mag_zero : mag 0 = 0 := by simp [mag]

theorem mag_nonneg (n : ℕ) : 0 ≤ mag n := mag_zero ▸ mag_mono (Nat.zero_le n)


theorem tgt_eq (t : ℤ) : Format.binary64.targetExponent t = max (t - 53) (-1074) := by
  simp [Format.targetExponent, Format.minExponent, Format.mantissaBits]

theorem shr_mantissa (em : ExtendedMantissa) (k : ℕ) :
    (em >>> k).mantissa = em.mantissa / 2 ^ k := by
  induction k with
  | zero =>
    change (Nat.repeat ExtendedMantissa.shiftRightOne 0 em).mantissa = _
    simp [Nat.repeat]
  | succ k ih =>
    change (ExtendedMantissa.shiftRightOne
      (Nat.repeat ExtendedMantissa.shiftRightOne k em)).mantissa = _
    change (Nat.repeat ExtendedMantissa.shiftRightOne k em).mantissa = _ at ih
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, pow_succ]

theorem rounded_cases (em : ExtendedMantissa) :
    em.roundedMantissa = em.mantissa ∨ em.roundedMantissa = em.mantissa + 1 := by
  unfold ExtendedMantissa.roundedMantissa
  generalize em.accuracy = a
  rcases a with _ | o
  · exact Or.inl rfl
  · rcases o with _ | _ | _
    · exact Or.inl rfl
    · change em.mantissa + em.mantissa % 2 = _ ∨ em.mantissa + em.mantissa % 2 = _
      omega
    · exact Or.inr rfl

theorem ofMA_mantissa (m : ℕ) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  unfold ExtendedMantissa.ofMantissaAndAccuracy
  rcases acc with _ | ⟨_ | _ | _⟩ <;> rfl

/-- The target exponent of `m * 2^e` in binary64. -/
def tE (m : ℕ) (e : ℤ) : ℤ := max ((m.log2 : ℤ) + 1 + e - 53) (-1074)

theorem tgt_tot (m : ℕ) (e : ℤ) :
    Format.binary64.targetExponent (totalExponent m e) = tE m e := by
  rw [tgt_eq]; simp [totalExponent, tE]

/-- Facts on the truncated mantissa `q = m / 2^(E - e)`. -/
theorem q_facts (m : ℕ) (hm : 0 < m) (e : ℤ) (he : e ≤ tE m e) :
    m / 2 ^ (tE m e - e).toNat < 2 ^ 53 ∧
    (tE m e = -1074 ∨ 2 ^ 52 ≤ m / 2 ^ (tE m e - e).toNat) := by
  have hl := Nat.lt_log2_self (n := m)
  have hl2 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hm)
  constructor
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc m < 2 ^ (m.log2 + 1) := hl
      _ ≤ 2 ^ (53 + (tE m e - e).toNat) := Nat.pow_le_pow_right (by norm_num) (by
          simp only [tE] at he ⊢; omega)
  · by_cases h : tE m e = -1074
    · exact Or.inl h
    · right
      have h' : tE m e = (m.log2 : ℤ) + 1 + e - 53 := by simp only [tE] at h ⊢; omega
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
      calc 2 ^ (52 + (tE m e - e).toNat) ≤ 2 ^ m.log2 :=
            Nat.pow_le_pow_right (by norm_num) (by rw [h']; omega)
        _ ≤ m := hl2

theorem tE_ge (m : ℕ) (e : ℤ) : -1074 ≤ tE m e := le_max_right _ _

/-- Canonical binary64 pair. -/
def Canon (m : ℕ) (e : ℤ) : Prop := m < 2 ^ 53 ∧ -1074 ≤ e ∧ (e = -1074 ∨ 2 ^ 52 ≤ m)

theorem tE_canon (m : ℕ) (e : ℤ) (hm : 0 < m) (h : Canon m e) : tE m e = e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl := Nat.lt_log2_self (n := m)
  have hl2 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hm)
  have : m.log2 ≤ 52 := by
    by_contra hc
    have : 2 ^ 53 ≤ 2 ^ m.log2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases h3 with h3 | h3
  · simp only [tE]; omega
  · have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr h3
    simp only [tE]; omega

/-- The second step of `roundWithAccuracy`: renormalize the rounded mantissa. -/
def fin2 (s : Sign) (r : ℕ) (e₁ : ℤ) : UnpackedFloat :=
  let (finalExtendedMantissa, finalExponent) := shiftToTargetExponent .binary64 r e₁ .exact
  let finalMantissa := finalExtendedMantissa.mantissa
  if h : finalMantissa = 0 then .zero s
  else .finite s finalMantissa finalExponent (Nat.pos_of_ne_zero h)

theorem rwa_eq (s : Sign) (m : ℕ) (e : ℤ) (acc : Accuracy) :
    roundWithAccuracy .binary64 s m e acc =
      fin2 s (shiftToTargetExponent .binary64 m e acc).1.roundedMantissa
        (shiftToTargetExponent .binary64 m e acc).2 := rfl

theorem sh1_mantissa (m : ℕ) (e : ℤ) (acc : Accuracy) :
    (shiftToTargetExponent .binary64 m e acc).1.mantissa = m / 2 ^ (tE m e - e).toNat := by
  simp only [shiftToTargetExponent, shiftToExponent, tgt_tot, shr_mantissa, ofMA_mantissa]

theorem sh1_exp (m : ℕ) (e : ℤ) (acc : Accuracy) :
    (shiftToTargetExponent .binary64 m e acc).2 = e + ((tE m e - e).toNat : ℤ) := by
  simp only [shiftToTargetExponent, shiftToExponent, tgt_tot]

theorem fin2_cases (s : Sign) (r : ℕ) (E : ℤ) (hE : -1074 ≤ E) (hr : r ≤ 2 ^ 53)
    (hc : E = -1074 ∨ 2 ^ 52 ≤ r) :
    (r = 0 ∧ fin2 s r E = .zero s) ∨
    (∃ m' e' h, fin2 s r E = .finite s m' e' h ∧ idx m' e' = idx r E ∧ Canon m' e') := by
  by_cases hr0 : r = 0
  · left
    refine ⟨hr0, ?_⟩
    subst hr0
    simp only [fin2, shiftToTargetExponent, shiftToExponent, shr_mantissa, ofMA_mantissa,
      Nat.zero_div, ↓reduceDIte]
  right
  rcases lt_or_ge r (2 ^ 53) with h53 | h53
  · have hcn : Canon r E := ⟨h53, hE, hc⟩
    have hT : (tE r E - E).toNat = 0 := by rw [tE_canon r E (by omega) hcn]; simp
    simp only [fin2, shiftToTargetExponent, shiftToExponent, tgt_tot, shr_mantissa,
      ofMA_mantissa, hT, pow_zero, Nat.div_one, Nat.cast_zero, add_zero]
    rw [dite_eq_right hr0]
    exact ⟨r, E, by omega, rfl, rfl, hcn⟩
  · have hr2 : r = 2 ^ 53 := by omega
    subst hr2
    have hT : (tE (2 ^ 53) E - E).toNat = 1 := by
      simp only [tE, Nat.log2_two_pow]; omega
    simp only [fin2, shiftToTargetExponent, shiftToExponent, tgt_tot, shr_mantissa,
      ofMA_mantissa, hT]
    refine ⟨2 ^ 52, E + 1, by norm_num, by simp, ?_, by norm_num, by omega, Or.inr le_rfl⟩
    simp only [idx]
    have : (E + 1 + 1074).toNat = (E + 1074).toNat + 1 := by omega
    rw [this]; ring

/-- The rounding of `m * 2^e` with `e` at most the target exponent. -/
theorem rwa_cases (s : Sign) (m : ℕ) (hm : 0 < m) (e : ℤ) (acc : Accuracy) (he : e ≤ tE m e) :
    ∃ r, (r = m / 2 ^ (tE m e - e).toNat ∨ r = m / 2 ^ (tE m e - e).toNat + 1) ∧
    ((r = 0 ∧ roundWithAccuracy .binary64 s m e acc = .zero s) ∨
     (∃ m' e' h, roundWithAccuracy .binary64 s m e acc = .finite s m' e' h ∧
        idx m' e' = idx r (tE m e) ∧ Canon m' e')) := by
  obtain ⟨hq1, hq2⟩ := q_facts m hm e he
  have hEge : -1074 ≤ tE m e := tE_ge m e
  have hr' := rounded_cases (shiftToTargetExponent .binary64 m e acc).1
  rw [sh1_mantissa] at hr'
  have hEe : e + ((tE m e - e).toNat : ℤ) = tE m e := by omega
  rw [rwa_eq, sh1_exp, hEe]
  refine ⟨_, hr', ?_⟩
  exact fin2_cases s _ _ hEge (by omega) (by omega)

/-- Sign bit as a number. -/
def sgN : Sign → ℕ
  | .negative => 1
  | .positive => 0

/-- Sign as a real factor. -/
def sgR : Sign → ℝ
  | .negative => -1
  | .positive => 1

/-- Sign of a 64-bit pattern. -/
def sg (n : ℕ) : Sign := if n < 9223372036854775808 then .positive else .negative

theorem sgR_mul_self (s : Sign) : sgR s * sgR s = 1 := by cases s <;> norm_num [sgR]

theorem sg_bits (s : Sign) (i : ℕ) (hi : i < 2 ^ 63) : sg (sgN s * 2 ^ 63 + i) = s := by
  cases s
  · change (if 1 * 2 ^ 63 + i < 9223372036854775808 then Sign.positive else Sign.negative) = _
    rw [ite_eq_right (by omega)]
  · change (if 0 * 2 ^ 63 + i < 9223372036854775808 then Sign.positive else Sign.negative) = _
    rw [ite_eq_left (by omega)]

theorem mod_bits (s : Sign) (i : ℕ) (hi : i < 2 ^ 63) : (sgN s * 2 ^ 63 + i) % 2 ^ 63 = i := by
  cases s <;> simp only [sgN] <;> omega

theorem pc_toNat (s : Sign) (ex : BitVec 11) (mm : BitVec 52) :
    (packComponents .binary64 s ex mm).toNat = sgN s * 2 ^ 63 + ex.toNat * 2 ^ 52 + mm.toNat := by
  unfold packComponents
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add]
  cases s <;> simp [Sign.toBitVec, sgN]
  ring

theorem pack_fin (s : Sign) (m : ℕ) (e : ℤ) (h : 0 < m) (hc : Canon m e) :
    (Float.Model.pack (.finite s m e h)).toBits.toNat =
      sgN s * 2 ^ 63 + min (idx m e) (2047 * 2 ^ 52) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hb : (e + ((Format.binary64.exponentBias : ℕ) : ℤ) +
      ((Format.binary64.mantissaBitsWithoutImplicit : ℕ) : ℤ)).toNat = (e + 1075).toNat := by
    simp [Format.exponentBias]; omega
  have hmb : Format.binary64.mantissaBits = 53 := rfl
  simp only [Float.Model.pack, UInt64.toNat_ofBitVec, UnpackedFloat.pack, hb, hmb]
  split_ifs with hA hB
  · simp only [packedInfinity, pc_toNat]
    rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    have : 2047 * 2 ^ 52 ≤ idx m e := by
      simp only [idx]
      rcases h3 with h3 | h3 <;> [simp at hA; skip] <;> omega
    rw [min_eq_right this]; norm_num
  · rw [pc_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hl : 2 ^ 52 ≤ m := by
      have := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp h)
      rw [show m.log2 = 52 by omega] at this; exact this
    have hlt : idx m e < 2047 * 2 ^ 52 := by simp only [idx]; simp at hA; omega
    rw [min_eq_left hlt.le]
    simp only [idx]; simp at hA
    have : (e + 1075).toNat % 2 ^ 11 = (e + 1075).toNat := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  · rw [pc_toNat, BitVec.toNat_ofNat]
    have hl : m < 2 ^ 52 := by
      by_contra hc
      have : 52 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
      have : m.log2 < 53 := (Nat.log2_lt (by omega)).mpr h1
      omega
    have he : e = -1074 := by rcases h3 with h3 | h3 <;> omega
    subst he
    simp [idx]
    omega

theorem pack_zero (s : Sign) :
    (Float.Model.pack (.zero s)).toBits.toNat = sgN s * 2 ^ 63 := by
  simp only [Float.Model.pack, UInt64.toNat_ofBitVec, UnpackedFloat.pack, packedZero, pc_toNat]
  simp

theorem pack_inf (s : Sign) :
    (Float.Model.pack (.infinity s)).toBits.toNat = sgN s * 2 ^ 63 + 2047 * 2 ^ 52 := by
  simp only [Float.Model.pack, UInt64.toNat_ofBitVec, UnpackedFloat.pack, packedInfinity,
    pc_toNat]
  rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; simp

theorem sign_unpack (b : BitVec 64) :
    Sign.ofBitVec (unpackSign (spec := .binary64) b) = sg b.toNat := by
  have hb := b.isLt
  have key : (unpackSign (spec := .binary64) b = 0#1) ↔ b.toNat < 9223372036854775808 := by
    rw [BitVec.toNat_eq]
    simp only [unpackSign, BitVec.extractLsb'_toNat, BitVec.toNat_zero,
      Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceAdd]
    omega
  unfold Sign.ofBitVec sg
  by_cases h : b.toNat < 9223372036854775808
  · rw [ite_eq_left (key.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt key.mp h), ite_eq_right h]

theorem sg_mod (n : ℕ) (hn : n < 2 ^ 64) : sgN (sg n) * 2 ^ 63 + n % 2 ^ 63 = n := by
  by_cases h : n < 9223372036854775808
  · rw [show sg n = .positive from ite_eq_left h]; change 0 * 2 ^ 63 + _ = _; omega
  · rw [show sg n = .negative from ite_eq_right h]; change 1 * 2 ^ 63 + _ = _; omega

/-- Unpacking a finite pattern. -/
theorem unpack_fin (w : UInt64) (hf : w.toNat % 2 ^ 63 < 2047 * 2 ^ 52) :
    (UnpackedFloat.unpack .binary64 w.toBitVec = .zero (sg w.toNat) ∧ w.toNat % 2 ^ 63 = 0) ∨
    ∃ m e h, UnpackedFloat.unpack .binary64 w.toBitVec = .finite (sg w.toNat) m e h ∧
      idx m e = w.toNat % 2 ^ 63 ∧ Canon m e := by
  have hn : w.toNat = w.toBitVec.toNat := rfl
  set b := w.toBitVec
  have hb := b.isLt
  rw [hn] at hf ⊢
  simp only [UnpackedFloat.unpack]
  rw [sign_unpack]
  have hE : (unpackExponent (spec := .binary64) b).toNat = b.toNat % 2 ^ 63 / 2 ^ 52 := by
    simp only [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp; omega
  have hM : (unpackMantissa (spec := .binary64) b).toNat = b.toNat % 2 ^ 52 := by
    simp only [unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp
  have h1 : unpackExponent (spec := .binary64) b ≠ -1#_ := by
    intro h; rw [BitVec.toNat_eq, hE, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at h
    simp at h; omega
  rw [ite_eq_right h1]
  by_cases h0 : unpackExponent (spec := .binary64) b = 0#_
  · rw [ite_eq_left h0]
    have hz : (unpackExponent (spec := .binary64) b).toNat = 0 := by rw [h0]; rfl
    rw [BitVec.toNat_eq, hE] at h0; simp at h0
    by_cases hm0 : unpackMantissa (spec := .binary64) b = 0#_
    · rw [dite_eq_left hm0]
      rw [BitVec.toNat_eq, hM] at hm0; simp at hm0
      left; exact ⟨rfl, by omega⟩
    · rw [dite_eq_right hm0]
      right
      have hm0' := hm0; rw [BitVec.toNat_eq.not, hM] at hm0'; simp at hm0'
      refine ⟨_, _, (by rw [hM]; omega), rfl, ?_, ?_⟩
      · simp only [idx, hM, hE]; simp [Format.exponentBias]; omega
      · refine ⟨by rw [hM]; omega, by simp [Format.exponentBias, hz], Or.inl ?_⟩
        simp [Format.exponentBias, hz]
  · rw [ite_eq_right h0]
    rw [BitVec.toNat_eq.not, hE] at h0; simp at h0
    right
    refine ⟨_, _, (by rw [BitVec.toNat_append_eq_mul_add]; simp), rfl, ?_, ?_⟩
    · simp only [idx, BitVec.toNat_append_eq_mul_add, hM, hE]
      simp [Format.exponentBias]; omega
    · simp only [BitVec.toNat_append_eq_mul_add, hM, hE]
      refine ⟨by simp; omega, by simp [Format.exponentBias]; omega, Or.inr (by simp)⟩

theorem unpack_inf (w : UInt64) (hf : w.toNat % 2 ^ 63 = 2047 * 2 ^ 52) :
    UnpackedFloat.unpack .binary64 w.toBitVec = .infinity (sg w.toNat) := by
  have hn : w.toNat = w.toBitVec.toNat := rfl
  set b := w.toBitVec
  have hb := b.isLt
  rw [hn] at hf ⊢
  simp only [UnpackedFloat.unpack]
  rw [sign_unpack]
  have h1 : unpackExponent (spec := .binary64) b = -1#_ := by
    rw [BitVec.toNat_eq, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    simp only [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp; omega
  have h2 : unpackMantissa (spec := .binary64) b = 0#_ := by
    rw [BitVec.toNat_eq]
    simp only [unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp; omega
  rw [ite_eq_left h1, ite_eq_left h2]

/-- `ofBits` keeps every pattern that is not a `NaN`. -/
theorem ofBits_toBits (w : UInt64) (hw : w.toNat % 2 ^ 63 ≤ 2047 * 2 ^ 52) :
    (Float.Model.ofBits w).toBits = w := by
  have hlt := w.toNat_lt
  apply UInt64.toNat_inj.mp
  have hsm := sg_mod w.toNat hlt
  simp only [Float.Model.ofBits]
  rcases lt_or_eq_of_le hw with hf | hf
  · rcases unpack_fin w hf with ⟨h1, h2⟩ | ⟨m, e, h, h1, h2, h3⟩
    · rw [h1, pack_zero]
      rw [h2, add_zero] at hsm; exact hsm
    · rw [h1]
      have e1 := pack_fin (sg w.toNat) m e h h3
      rw [h2, min_eq_left hf.le] at e1
      rw [e1, hsm]
  · rw [unpack_inf w hf, pack_inf, ← hf, hsm]

/-- The real number of a binary64 pattern. -/
noncomputable def bval (n : ℕ) : ℝ := sgR (sg n) * mag (n % 2 ^ 63)

/-- The real number of an unpacked float (zero for infinities and `NaN`). -/
noncomputable def uval : UnpackedFloat → ℝ
  | .finite s m e _ => sgR s * m * (2 : ℝ) ^ e
  | _ => 0

theorem uval_unpack (w : UInt64) (hf : w.toNat % 2 ^ 63 < 2047 * 2 ^ 52) :
    uval (UnpackedFloat.unpack .binary64 w.toBitVec) = bval w.toNat := by
  rcases unpack_fin w hf with ⟨h1, h2⟩ | ⟨m, e, h, h1, h2, h3⟩
  · rw [h1]; simp only [uval, bval]; rw [h2, mag_zero, mul_zero]
  · rw [h1, bval, ← h2, mag_idx m e h3.2.1 h3.1.le h3.2.2]; simp only [uval]; ring

/-- Faithful rounding: the pattern `w`, if finite, is within one step of `z` on each side. -/
def Faith (w : ℕ) (z : ℝ) : Prop :=
  w % 2 ^ 63 < 2047 * 2 ^ 52 →
    0 ≤ sgR (sg w) * z ∧ sgR (sg w) * z ≤ mag (w % 2 ^ 63 + 1) ∧
    (1 ≤ w % 2 ^ 63 → mag (w % 2 ^ 63 - 1) ≤ sgR (sg w) * z)

theorem faith_exact (w : ℕ) : Faith w (bval w) := by
  intro _
  have hs := sgR_mul_self (sg w)
  simp only [bval, ← mul_assoc, hs, one_mul]
  exact ⟨mag_nonneg _, mag_mono (by omega), fun _ => mag_mono (by omega)⟩

theorem faith_zero (s : Sign) : Faith (sgN s * 2 ^ 63) 0 := by
  intro _
  have : sgN s * 2 ^ 63 % 2 ^ 63 = 0 := by cases s <;> simp [sgN]
  simp only [mul_zero, this, zero_add, le_refl, true_and]
  exact ⟨mag_nonneg 1, fun h => by omega⟩

theorem faith_congr {w : ℕ} {z z' : ℝ} (h : Faith w z) (hz : z = z') : Faith w z' := hz ▸ h

/-- A rounded result: mantissa `q` or `q + 1` at exponent `E` around `X`. -/
theorem faith_round (s : Sign) (q r : ℕ) (E : ℤ) (X : ℝ) (hE : -1074 ≤ E) (hq : q < 2 ^ 53)
    (hc : E = -1074 ∨ 2 ^ 52 ≤ q) (hr : r = q ∨ r = q + 1)
    (hX1 : (q : ℝ) * 2 ^ E ≤ X) (hX2 : X ≤ ((q : ℝ) + 1) * 2 ^ E) :
    Faith (sgN s * 2 ^ 63 + min (idx r E) (2047 * 2 ^ 52)) (sgR s * X) := by
  intro hf
  have hlt : min (idx r E) (2047 * 2 ^ 52) < 2 ^ 63 := by omega
  rw [mod_bits s _ hlt] at hf ⊢
  rw [sg_bits s _ hlt]
  have hmin : min (idx r E) (2047 * 2 ^ 52) = idx r E := min_eq_left (by omega)
  rw [hmin, ← mul_assoc, sgR_mul_self, one_mul]
  have hpos : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) E
  have hX0 : 0 ≤ X := le_trans (by positivity) hX1
  refine ⟨hX0, ?_, ?_⟩
  · rcases hr with rfl | rfl
    · rw [show idx r E + 1 = idx (r + 1) E by simp only [idx]; ring,
        mag_idx _ _ hE (by omega) (by omega)]
      push_cast; exact hX2
    · calc X ≤ ((q : ℝ) + 1) * 2 ^ E := hX2
        _ = mag (idx (q + 1) E) := by rw [mag_idx _ _ hE (by omega) (by omega)]; push_cast; ring
        _ ≤ mag (idx (q + 1) E + 1) := mag_mono (by omega)
  · intro _
    rcases hr with rfl | rfl
    · calc mag (idx r E - 1) ≤ mag (idx r E) := mag_mono (by omega)
        _ = r * 2 ^ E := mag_idx _ _ hE hq.le hc
        _ ≤ X := hX1
    · rw [show idx (q + 1) E - 1 = idx q E by simp only [idx]; omega, mag_idx _ _ hE hq.le hc]
      exact hX1

theorem trunc_bounds (m K : ℕ) (e : ℤ) :
    ((m / 2 ^ K : ℕ) : ℝ) * 2 ^ (e + K) ≤ m * 2 ^ e ∧
    ((m : ℝ) + 1) * 2 ^ e ≤ ((m / 2 ^ K : ℕ) + 1 : ℝ) * 2 ^ (e + K) := by
  have h := Nat.div_add_mod m (2 ^ K)
  have hr := Nat.mod_lt m (show 0 < 2 ^ K by positivity)
  have hpe : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  rw [zpow_add₀ (by norm_num), zpow_natCast]
  set q := m / 2 ^ K
  set t := m % 2 ^ K
  have hR : (m : ℝ) = 2 ^ K * q + t := by exact_mod_cast h.symm
  have hR2 : (t : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast hr
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  constructor
  · rw [hR]; nlinarith
  · rw [hR]; nlinarith

/-- `roundWithAccuracy` rounds faithfully. -/
theorem rwa_faith (s : Sign) (m : ℕ) (hm : 0 < m) (e : ℤ) (acc : Accuracy) (he : e ≤ tE m e)
    (X : ℝ) (h1 : (m : ℝ) * 2 ^ e ≤ X) (h2 : X ≤ ((m : ℝ) + 1) * 2 ^ e) :
    Faith (Float.Model.pack (roundWithAccuracy .binary64 s m e acc)).toBits.toNat (sgR s * X) := by
  obtain ⟨hq1, hq2⟩ := q_facts m hm e he
  have hEge := tE_ge m e
  obtain ⟨b1, b2⟩ := trunc_bounds m (tE m e - e).toNat e
  have hEe : e + ((tE m e - e).toNat : ℤ) = tE m e := by omega
  rw [hEe] at b1 b2
  obtain ⟨r, hr, hcase⟩ := rwa_cases s m hm e acc he
  have hF := faith_round s _ r (tE m e) X hEge hq1 hq2 hr (b1.trans h1) (h2.trans b2)
  rcases hcase with ⟨hr0, hres⟩ | ⟨m', e', h, hres, hidx, hcn⟩
  · rw [hres, pack_zero]
    generalize m / 2 ^ (tE m e - e).toNat = q at hr hq2
    have hq0 : q = 0 := by omega
    have hE : tE m e = -1074 := by omega
    have : min (idx r (tE m e)) (2047 * 2 ^ 52) = 0 := by rw [hr0, hE]; simp [idx]
    rw [this, add_zero] at hF
    exact hF
  · rw [hres, pack_fin _ _ _ _ hcn, hidx]
    exact hF

theorem log2_shl (m k : ℕ) (hm : 0 < m) : (m <<< k).log2 = m.log2 + k := by
  rw [Nat.shiftLeft_eq, Nat.log2_eq_iff (by positivity)]
  have hl := Nat.lt_log2_self (n := m)
  have hl2 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hm)
  constructor
  · rw [pow_add]; exact Nat.mul_le_mul_right _ hl2
  · rw [show m.log2 + k + 1 = (m.log2 + 1) + k by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hl (by positivity)

theorem shl_val (m k : ℕ) (e : ℤ) : ((m <<< k : ℕ) : ℝ) * 2 ^ (e - k) = m * 2 ^ e := by
  rw [Nat.shiftLeft_eq, zpow_sub₀ (by norm_num), zpow_natCast]
  push_cast
  field_simp

/-- `round` rounds faithfully. -/
theorem round_faith (s : Sign) (m : ℕ) (hm : 0 < m) (e : ℤ) :
    Faith (Float.Model.pack (round .binary64 s m e)).toBits.toNat (sgR s * (m * 2 ^ e)) := by
  have hr : round .binary64 s m e = roundWithAccuracy .binary64 s (m <<< (e - tE m e).toNat)
      (e - ((e - tE m e).toNat : ℕ)) .exact := by
    simp only [UnpackedFloat.round, decreaseExponent, tgt_tot]
  rw [hr]
  set k := (e - tE m e).toNat
  have hm' : 0 < m <<< k := by rw [Nat.shiftLeft_eq]; positivity
  have ht : tE (m <<< k) (e - k) = tE m e := by
    simp only [tE, log2_shl m k hm]; push_cast; ring_nf
  have he : e - (k : ℤ) ≤ tE (m <<< k) (e - k) := by rw [ht]; omega
  have hv := shl_val m k e
  have hp : (0 : ℝ) < 2 ^ (e - (k : ℤ)) := zpow_pos (by norm_num) _
  exact rwa_faith s _ hm' _ _ he _ hv.le (by rw [← hv]; nlinarith)

theorem apply_cast (s : Sign) (n : ℕ) : ((s.apply (n : ℤ) : ℤ) : ℝ) = sgR s * n := by
  cases s <;> simp [Sign.apply, sgR]

theorem normalize_faith (M e : ℤ) :
    Faith (Float.Model.pack (UnpackedFloat.normalize .binary64 M e .positive)).toBits.toNat
      (M * 2 ^ e) := by
  unfold UnpackedFloat.normalize
  rcases lt_trichotomy M 0 with h | h | h
  · have hc : compare M 0 = .lt := compare_lt_iff_lt.mpr h
    rw [hc]
    refine faith_congr (round_faith .negative (-M).toNat (by omega) e) ?_
    have : (((-M).toNat : ℕ) : ℝ) = -M := by
      rw [show (((-M).toNat : ℕ) : ℝ) = (((-M).toNat : ℤ) : ℝ) by norm_cast]
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [this]; simp only [sgR]; ring
  · have hc : compare M 0 = .eq := compare_eq_iff_eq.mpr h
    rw [hc, h]
    simp only [Int.cast_zero, zero_mul]
    rw [pack_zero]; exact faith_zero _
  · have hc : compare M 0 = .gt := compare_gt_iff_gt.mpr h
    rw [hc]
    refine faith_congr (round_faith .positive M.toNat (by omega) e) ?_
    have : ((M.toNat : ℕ) : ℝ) = M := by
      rw [show ((M.toNat : ℕ) : ℝ) = ((M.toNat : ℤ) : ℝ) by norm_cast]
      rw [Int.toNat_of_nonneg (by omega)]
    rw [this]; simp only [sgR]; ring

theorem dec_val (m : ℕ) (e em : ℤ) (h : em ≤ e) :
    ((decreaseExponent m e em).1 : ℝ) * 2 ^ em = m * 2 ^ e := by
  simp only [decreaseExponent]
  have := shl_val m (e - em).toNat e
  rwa [show e - ((e - em).toNat : ℤ) = em by omega] at this

/-- Addition of two finite doubles rounds faithfully (spike of WP-N11). -/
theorem add_faith (a b : Float.Model) (ha : a.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52)
    (hb : b.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52) :
    Faith (a + b).toBits.toNat (bval a.toBits.toNat + bval b.toBits.toNat) := by
  have hdef : a + b = Float.Model.pack (UnpackedFloat.add .binary64
      (UnpackedFloat.unpack .binary64 a.toBits.toBitVec)
      (UnpackedFloat.unpack .binary64 b.toBits.toBitVec)) := rfl
  have hA := uval_unpack a.toBits ha
  have hB := uval_unpack b.toBits hb
  have hpb : (Float.Model.pack (UnpackedFloat.unpack .binary64 b.toBits.toBitVec)).toBits
      = b.toBits := ofBits_toBits b.toBits hb.le
  have hpa : (Float.Model.pack (UnpackedFloat.unpack .binary64 a.toBits.toBitVec)).toBits
      = a.toBits := ofBits_toBits a.toBits ha.le
  rw [hdef, ← hA, ← hB]
  rcases unpack_fin a.toBits ha with ⟨a1, _⟩ | ⟨m1, e1, p1, a1, _, _⟩ <;>
    rcases unpack_fin b.toBits hb with ⟨b1, _⟩ | ⟨m2, e2, p2, b1, _, _⟩
  · rw [a1, b1]
    simp only [UnpackedFloat.add, uval, add_zero]
    split_ifs <;> rw [pack_zero] <;> exact faith_zero _
  · have hB' := hB; rw [b1] at hB'; simp only [uval] at hB'
    have hpb' := hpb; rw [b1] at hpb'
    rw [a1, b1]; simp only [UnpackedFloat.add, uval, zero_add]
    rw [hpb', hB']; exact faith_exact _
  · have hA' := hA; rw [a1] at hA'; simp only [uval] at hA'
    have hpa' := hpa; rw [a1] at hpa'
    rw [a1, b1]; simp only [UnpackedFloat.add, uval, add_zero]
    rw [hpa', hA']; exact faith_exact _
  · rw [a1, b1]
    simp only [UnpackedFloat.add]
    refine faith_congr (normalize_faith _ _) ?_
    push_cast
    rw [add_mul, apply_cast, apply_cast, mul_assoc, mul_assoc, dec_val _ _ _ (min_le_left _ _),
      dec_val _ _ _ (min_le_right _ _)]
    simp only [uval]; ring

@[simp] theorem sgR_mul (a b : Sign) : sgR (a * b) = sgR a * sgR b := by
  cases a <;> cases b <;> norm_num [sgR]

theorem mul_exp_ok (m1 m2 : ℕ) (e1 e2 : ℤ) (p1 : 0 < m1) (p2 : 0 < m2) (c1 : Canon m1 e1)
    (c2 : Canon m2 e2) : e1 + e2 ≤ tE (m1 * m2) (e1 + e2) := by
  have h1 : m1 ≤ m1 * m2 := Nat.le_mul_of_pos_right m1 p2
  have h2 : m2 ≤ m1 * m2 := Nat.le_mul_of_pos_left m2 p1
  by_cases h : 2 ^ 52 ≤ m1 * m2
  · have := (Nat.le_log2 (by positivity)).mpr h
    simp only [tE]; omega
  · have := c1.2.2; have := c2.2.2
    simp only [tE]; omega

/-- Multiplication of two finite doubles rounds faithfully (spike of WP-N11). -/
theorem mul_faith (a b : Float.Model) (ha : a.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52)
    (hb : b.toBits.toNat % 2 ^ 63 < 2047 * 2 ^ 52) :
    Faith (a * b).toBits.toNat (bval a.toBits.toNat * bval b.toBits.toNat) := by
  have hdef : a * b = Float.Model.pack (UnpackedFloat.mul .binary64
      (UnpackedFloat.unpack .binary64 a.toBits.toBitVec)
      (UnpackedFloat.unpack .binary64 b.toBits.toBitVec)) := rfl
  rw [hdef, ← uval_unpack a.toBits ha, ← uval_unpack b.toBits hb]
  rcases unpack_fin a.toBits ha with ⟨a1, _⟩ | ⟨m1, e1, p1, a1, _, c1⟩ <;>
    rcases unpack_fin b.toBits hb with ⟨b1, _⟩ | ⟨m2, e2, p2, b1, _, c2⟩ <;>
    rw [a1, b1] <;> simp only [UnpackedFloat.mul, uval, mul_zero, zero_mul]
  · rw [pack_zero]; exact faith_zero _
  · rw [pack_zero]; exact faith_zero _
  · rw [pack_zero]; exact faith_zero _
  · have hm : 0 < m1 * m2 := Nat.mul_pos p1 p2
    have hv := rwa_faith (sg a.toBits.toNat * sg b.toBits.toNat) (m1 * m2) hm (e1 + e2)
      .exact (mul_exp_ok m1 m2 e1 e2 p1 p2 c1 c2) ((m1 * m2 : ℕ) * (2 : ℝ) ^ (e1 + e2)) le_rfl
      (by have := zpow_pos (show (0 : ℝ) < 2 by norm_num) (e1 + e2); nlinarith)
    refine faith_congr hv ?_
    rw [sgR_mul, zpow_add₀ (by norm_num)]
    push_cast; ring

-- PART5

end TSPConstant.WP_N11
