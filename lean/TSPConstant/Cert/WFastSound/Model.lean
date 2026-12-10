/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel
import TSPConstant.Num.ElemSound
import TSPCheck.Lower.WFast

/-!
# Bounds through doubles without flags (WP-N9b)

Helpers of `TSPConstant.W_def_ge_of_rangesFast` (Proposition 8.47 for the kernel
`TSPCheck.WFast`), on WP-N11's model of `Float`:
* `fin_of_addDn`, `fin_of_addUp`, `fin_of_mulDn`, `fin_of_mulUp`: a finite result of a directed
  sum or product has finite operands, because a non-finite operand gives an infinity or `NaN`;
* `LF x X` (`HF x X`): if the double `x` is finite, its value is at most (at least) `X`; the rules
  `lf_addDn`, `hf_addUp`, `lf_subDn`, `hf_subUp`, `lf_mulDn`, `hf_mulUp`, `lf_minS`, `lf_posLo`
  and `hf_posHi` carry these bounds through the operations of the kernel.
-/

namespace TSPConstant.WP_N9b

open TSPCheck TSPCheck.FloatDir Float.Model Float.Model.UnpackedFloat TSPConstant.WP_N11

/-- A non-finite pattern unpacks to an infinity or to `NaN`. -/
theorem unpack_nonfin (w : UInt64) (hf : 2047 * 2 ^ 52 ≤ w.toNat % 2 ^ 63) :
    (∃ s, UnpackedFloat.unpack .binary64 w.toBitVec = .infinity s) ∨
      UnpackedFloat.unpack .binary64 w.toBitVec = .notANumber := by
  have hn : w.toNat = w.toBitVec.toNat := rfl
  set b := w.toBitVec
  have hb := b.isLt
  rw [hn] at hf
  simp only [UnpackedFloat.unpack]
  have h1 : unpackExponent (spec := .binary64) b = -1#_ := by
    rw [BitVec.toNat_eq, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    simp only [unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; simp; omega
  rw [ite_eq_left h1]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem pack_nan_bits : 2047 * 2 ^ 52 ≤ (Float.Model.pack .notANumber).toBits.toNat % 2 ^ 63 := by
  simp only [Float.Model.pack, UInt64.toNat_ofBitVec, UnpackedFloat.pack, packedNaN, pc_toNat]
  simp [sgN]

/-- An infinity or `NaN` packs to a non-finite pattern. -/
theorem pack_nonfin {u : UnpackedFloat} (h : (∃ s, u = .infinity s) ∨ u = .notANumber) :
    2047 * 2 ^ 52 ≤ (Float.Model.pack u).toBits.toNat % 2 ^ 63 := by
  rcases h with ⟨s, rfl⟩ | rfl
  · rw [pack_inf]
    cases s <;> simp [sgN]
  · exact pack_nan_bits

/-- The non-finite unpacked values. -/
def NF (u : UnpackedFloat) : Prop := (∃ s, u = .infinity s) ∨ u = .notANumber

theorem add_nf_left {a : UnpackedFloat} (b : UnpackedFloat) (h : NF a) :
    NF (UnpackedFloat.add .binary64 a b) := by
  rcases h with ⟨s, rfl⟩ | rfl
  · cases b with
    | notANumber => exact Or.inr rfl
    | infinity s' =>
      simp only [UnpackedFloat.add]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr rfl
    | zero s' => exact Or.inl ⟨_, rfl⟩
    | finite s' m e h => exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem add_nf_right (a : UnpackedFloat) {b : UnpackedFloat} (h : NF b) :
    NF (UnpackedFloat.add .binary64 a b) := by
  rcases h with ⟨s, rfl⟩ | rfl
  · cases a with
    | notANumber => exact Or.inr rfl
    | infinity s' =>
      simp only [UnpackedFloat.add]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr rfl
    | zero s' => exact Or.inl ⟨_, rfl⟩
    | finite s' m e h => exact Or.inl ⟨_, rfl⟩
  · cases a <;> exact Or.inr rfl

theorem mul_nf_left {a : UnpackedFloat} (b : UnpackedFloat) (h : NF a) :
    NF (UnpackedFloat.mul .binary64 a b) := by
  rcases h with ⟨s, rfl⟩ | rfl
  · cases b with
    | notANumber => exact Or.inr rfl
    | infinity s' => exact Or.inl ⟨_, rfl⟩
    | zero s' => exact Or.inr rfl
    | finite s' m e h => exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem mul_nf_right (a : UnpackedFloat) {b : UnpackedFloat} (h : NF b) :
    NF (UnpackedFloat.mul .binary64 a b) := by
  rcases h with ⟨s, rfl⟩ | rfl
  · cases a with
    | notANumber => exact Or.inr rfl
    | infinity s' => exact Or.inl ⟨_, rfl⟩
    | zero s' => exact Or.inr rfl
    | finite s' m e h => exact Or.inl ⟨_, rfl⟩
  · cases a <;> exact Or.inr rfl

theorem neg_nf {a : UnpackedFloat} (h : NF a) : NF (UnpackedFloat.neg a) := by
  rcases h with ⟨s, rfl⟩ | rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem nf_of_not_fin {x : Float} (h : isFin x = false) :
    NF (UnpackedFloat.unpack .binary64 x.toBits.toBitVec) := by
  apply unpack_nonfin
  have := (isFin_iff x).not.mp (by simp [h])
  omega

theorem not_fin_of_nf {x : Float} {u : UnpackedFloat} (hx : x.toBits = (Float.Model.pack u).toBits)
    (h : NF u) : isFin x = false := by
  have := pack_nonfin h
  rw [← hx] at this
  rw [Bool.eq_false_iff]
  intro hf
  have := (isFin_iff x).mp hf
  omega

/-- **A finite sum has finite summands** (in Lean's model of `Float`). -/
theorem fin_of_add {x y : Float} (h : isFin (x + y) = true) : isFin x = true ∧ isFin y = true := by
  have hdef : (x + y).toBits = (Float.Model.pack (UnpackedFloat.add .binary64
      (UnpackedFloat.unpack .binary64 x.toBits.toBitVec)
      (UnpackedFloat.unpack .binary64 y.toBits.toBitVec))).toBits := rfl
  constructor
  · by_contra hx
    rw [Bool.not_eq_true] at hx
    rw [not_fin_of_nf hdef (add_nf_left _ (nf_of_not_fin hx))] at h
    exact absurd h (by simp)
  · by_contra hy
    rw [Bool.not_eq_true] at hy
    rw [not_fin_of_nf hdef (add_nf_right _ (nf_of_not_fin hy))] at h
    exact absurd h (by simp)

/-- **A finite product has finite factors**. -/
theorem fin_of_mul {x y : Float} (h : isFin (x * y) = true) : isFin x = true ∧ isFin y = true := by
  have hdef : (x * y).toBits = (Float.Model.pack (UnpackedFloat.mul .binary64
      (UnpackedFloat.unpack .binary64 x.toBits.toBitVec)
      (UnpackedFloat.unpack .binary64 y.toBits.toBitVec))).toBits := rfl
  constructor
  · by_contra hx
    rw [Bool.not_eq_true] at hx
    rw [not_fin_of_nf hdef (mul_nf_left _ (nf_of_not_fin hx))] at h
    exact absurd h (by simp)
  · by_contra hy
    rw [Bool.not_eq_true] at hy
    rw [not_fin_of_nf hdef (mul_nf_right _ (nf_of_not_fin hy))] at h
    exact absurd h (by simp)

/-- A finite negation has a finite operand. -/
theorem fin_of_neg {x : Float} (h : isFin (-x) = true) : isFin x = true := by
  have hdef : (-x).toBits = (Float.Model.pack (UnpackedFloat.neg
      (UnpackedFloat.unpack .binary64 x.toBits.toBitVec))).toBits := rfl
  by_contra hx
  rw [Bool.not_eq_true] at hx
  rw [not_fin_of_nf hdef (neg_nf (nf_of_not_fin hx))] at h
  exact absurd h (by simp)

theorem fin_of_nextDown {x : Float} (h : isFin (nextDown x) = true) : isFin x = true := by
  by_contra hx
  rw [Bool.not_eq_true] at hx
  have h1 : ¬x.toBits <<< 1 < 0xFFE0000000000000 := by
    intro h1; rw [isFin_iff] at *; have := (fin_iff_bits _).mp h1
    rw [Bool.eq_false_iff] at hx; exact hx ((isFin_iff x).mpr this)
  unfold nextDown at h
  rw [ite_eq_right h1, hx] at h
  exact absurd h (by simp)

theorem fin_of_nextUp {x : Float} (h : isFin (nextUp x) = true) : isFin x = true := by
  by_contra hx
  rw [Bool.not_eq_true] at hx
  have h1 : ¬x.toBits <<< 1 < 0xFFE0000000000000 := by
    intro h1; have := (fin_iff_bits _).mp h1
    rw [Bool.eq_false_iff] at hx; exact hx ((isFin_iff x).mpr this)
  unfold nextUp at h
  rw [ite_eq_right h1, hx] at h
  exact absurd h (by simp)

theorem fin_of_addDn {x y : Float} (h : isFin (addDn x y) = true) :
    isFin x = true ∧ isFin y = true := fin_of_add (fin_of_nextDown h)

theorem fin_of_addUp {x y : Float} (h : isFin (addUp x y) = true) :
    isFin x = true ∧ isFin y = true := fin_of_add (fin_of_nextUp h)

theorem fin_of_mulDn {x y : Float} (h : isFin (mulDn x y) = true) :
    isFin x = true ∧ isFin y = true := fin_of_mul (fin_of_nextDown h)

theorem fin_of_mulUp {x y : Float} (h : isFin (mulUp x y) = true) :
    isFin x = true ∧ isFin y = true := fin_of_mul (fin_of_nextUp h)


/-! ## Flag-free bounds -/

open TSPCheck.WFast

/-- `x` is a lower bound of `X` when it is finite. -/
def LF (x : Float) (X : ℝ) : Prop := isFin x = true → fval x ≤ X

/-- `x` is an upper bound of `X` when it is finite. -/
def HF (x : Float) (X : ℝ) : Prop := isFin x = true → X ≤ fval x

variable {a b : Float} {A B : ℝ}

theorem LF.mono (h : LF a A) (hAB : A ≤ B) : LF a B := fun hf => (h hf).trans hAB

theorem HF.mono (h : HF a A) (hBA : B ≤ A) : HF a B := fun hf => hBA.trans (h hf)

theorem lf_self (a : Float) : LF a (fval a) := fun _ => le_rfl

theorem hf_self (a : Float) : HF a (fval a) := fun _ => le_rfl

theorem lf_zero (hA : 0 ≤ A) : LF zero A := fun _ => by rw [zero_val]; exact hA

theorem hf_zero (hA : A ≤ 0) : HF zero A := fun _ => by rw [zero_val]; exact hA

theorem lf_addDn (ha : LF a A) (hb : LF b B) : LF (addDn a b) (A + B) := fun h => by
  obtain ⟨f1, f2⟩ := fin_of_addDn h
  have : fval (addDn a b) ≤ fval a + fval b := nextDown_le _ _ (add_faithF a b f1 f2) h
  linarith [ha f1, hb f2]

theorem hf_addUp (ha : HF a A) (hb : HF b B) : HF (addUp a b) (A + B) := fun h => by
  obtain ⟨f1, f2⟩ := fin_of_addUp h
  have : fval a + fval b ≤ fval (addUp a b) := le_nextUp _ _ (add_faithF a b f1 f2) h
  linarith [ha f1, hb f2]

theorem lf_neg (ha : HF a A) : LF (-a) (-A) := fun h => by
  have f := fin_of_neg h
  rw [(neg_fin a f).2]
  linarith [ha f]

theorem hf_neg (ha : LF a A) : HF (-a) (-A) := fun h => by
  have f := fin_of_neg h
  rw [(neg_fin a f).2]
  linarith [ha f]

theorem lf_subDn (ha : LF a A) (hb : HF b B) : LF (subDn a b) (A - B) := by
  have := lf_addDn ha (lf_neg hb)
  simpa [subDn, sub_eq_add_neg] using this

theorem hf_subUp (ha : HF a A) (hb : LF b B) : HF (subUp a b) (A - B) := by
  have := hf_addUp ha (hf_neg hb)
  simpa [subUp, sub_eq_add_neg] using this

theorem posLo_nonneg (a : Float) (h : isFin (posLo a) = true) : 0 ≤ fval (posLo a) := by
  unfold posLo at h ⊢
  split_ifs at h ⊢ with hz
  · have := le_sound' _ _ zero_fin h hz
    rwa [zero_val] at this
  · rw [zero_val]

theorem lf_posLo (ha : LF a A) : LF (posLo a) (max A 0) := fun h => by
  unfold posLo at h ⊢
  split_ifs at h ⊢
  · exact (ha h).trans (le_max_left _ _)
  · rw [zero_val]; exact le_max_right _ _

theorem hf_posHi (ha : HF a A) : HF (posHi a) (max A 0) := fun h => by
  unfold posHi at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true] at hc
    have h1 := le_sound' _ _ hc.1 zero_fin hc.2
    rw [zero_val] at h1 ⊢
    exact max_le ((ha hc.1).trans h1) le_rfl
  · simp only [Bool.and_eq_true, not_and, Bool.not_eq_true] at hc
    have h0 : le a zero = false := hc h
    have hk : le zero a = true := by
      unfold le at h0 ⊢
      rw [decide_eq_false_iff_not, UInt64.le_iff_toNat_le] at h0
      rw [decide_eq_true_iff, UInt64.le_iff_toNat_le]
      omega
    have := le_sound' _ _ zero_fin h hk
    rw [zero_val] at this
    exact max_le (ha h) this

theorem minS_spec (h : isFin (minS a b) = true) :
    isFin a = true ∧ isFin b = true ∧ fval (minS a b) ≤ fval a ∧ fval (minS a b) ≤ fval b := by
  by_cases ha : isFin a = true
  · by_cases hb : isFin b = true
    · have e : minS a b = if le a b then a else b := by simp only [minS, ha, hb, ↓reduceIte]
      refine ⟨ha, hb, ?_⟩
      rw [e]
      split_ifs with hab
      · exact ⟨le_rfl, le_sound' _ _ ha hb hab⟩
      · refine ⟨?_, le_rfl⟩
        have : le b a = true := by
          unfold le at hab ⊢
          simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le] at hab ⊢
          omega
        exact le_sound' _ _ hb ha this
    · have e : minS a b = b := by simp only [minS, ha, hb, ↓reduceIte, Bool.false_eq_true]
      rw [e] at h; exact absurd h hb
  · have e : minS a b = a := by simp only [minS, ha, ↓reduceIte, Bool.false_eq_true]
    rw [e] at h; exact absurd h ha

theorem lf_minS (ha : LF a A) (hb : LF b B) : LF (minS a b) (min A B) := fun h => by
  obtain ⟨f1, f2, l1, l2⟩ := minS_spec h
  exact le_min (l1.trans (ha f1)) (l2.trans (hb f2))

theorem hf_mulUp (ha : HF a A) (hb : HF b B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    HF (mulUp a b) (A * B) := fun h => by
  obtain ⟨f1, f2⟩ := fin_of_mulUp h
  have := le_mulUp' a b f1 f2 h
  have h1 := ha f1
  have h2 := hb f2
  calc A * B ≤ fval a * fval b := mul_le_mul h1 h2 hB (hA.trans h1)
    _ ≤ _ := this

/-- A product of lower bounds of nonnegative numbers, one of the bounds nonnegative. -/
theorem lf_mulDn (ha : LF a A) (hb : LF b B)
    (hs : isFin a = true → isFin b = true → 0 ≤ fval a ∨ 0 ≤ fval b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    LF (mulDn a b) (A * B) := fun h => by
  obtain ⟨f1, f2⟩ := fin_of_mulDn h
  have hm := mulDn_le' a b f1 f2 h
  have h1 := ha f1
  have h2 := hb f2
  refine hm.trans ?_
  rcases hs f1 f2 with s | s
  · rcases le_or_gt 0 (fval b) with t | t
    · calc fval a * fval b ≤ A * fval b := mul_le_mul_of_nonneg_right h1 t
        _ ≤ A * B := mul_le_mul_of_nonneg_left h2 hA
    · nlinarith [mul_nonneg hA hB]
  · rcases le_or_gt 0 (fval a) with t | t
    · calc fval a * fval b ≤ A * fval b := mul_le_mul_of_nonneg_right h1 s
        _ ≤ A * B := mul_le_mul_of_nonneg_left h2 hA
    · nlinarith [mul_nonneg hA hB]

theorem lf_ent {p : Float × Bool} (h : Elem.Lo p A) : LF (ent p) A := fun hf => by
  unfold ent at hf ⊢
  split_ifs at hf ⊢ with hp
  · exact (h hp).2
  · exact absurd hf (by simp only [isFin, mag2, nanF]; decide)

theorem hf_ent {p : Float × Bool} (h : Elem.Hi p A) : HF (ent p) A := fun hf => by
  unfold ent at hf ⊢
  split_ifs at hf ⊢ with hp
  · exact (h hp).2
  · exact absurd hf (by simp only [isFin, mag2, nanF]; decide)

theorem lo_chk_iff : Elem.Lo (Elem.chk a) A ↔ LF a A :=
  ⟨fun h hf => (h hf).2, fun h hf => ⟨hf, h hf⟩⟩

theorem half_fin : isFin half = true := by
  rw [isFin_iff, half, toBits_ofBits _ (by simp)]; simp

theorem half_val : fval half = 1 / 2 := by
  rw [half, fval_ofBits _ (by simp), bval_pos _ (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num

end TSPConstant.WP_N9b
