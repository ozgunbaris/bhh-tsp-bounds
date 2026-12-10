/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound.Basic
import TSPCheck.Elem.Exp

/-!
# Soundness of the enclosures of `e^{-x}`

Helper module of WP-N2a (BLUEPRINT.md Section 5.6) for the code of `TSPCheck/Elem/Exp.lean`
(Appendix A of the paper, paragraph "Exponential function", paper:4194-4199). The real side: the
Horner recursion `hornR` equals the partial sum of the
exponential series plus a remainder term (`hornR_eq`), the partial sum with the terms `i < 14`
differs from `e^{-y}` by at most `2^-78` for `0 ≤ y ≤ 1/8` (`exp_neg_sub_sum_le`, from
`Real.exp_bound`), and `e^{-46} ≤ 2^-66`, `e^{-700} ≤ 2^-1000` (`exp_neg_cut_le`, from
`Real.log_two_lt_d9`). The loops are proved by induction with the invariants of their docstrings.

Main results, for every model of a `DirArith` instance:
* `expNegLo_sound : Hi x X → Lo (expNegLo x) (Real.exp (-X))`;
* `expNegHi_sound : Lo x X → 0 ≤ X → Hi (expNegHi x) (Real.exp (-X))`;
* `expNegScLo_sound`, `expNegScHi_sound`: the scaled forms `2^-k val a ≤ e^{-X}` and
  `e^{-X} ≤ 2^-k val a`.
-/

namespace TSPConstant

namespace Elem

open TSPCheck TSPCheck.Elem

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Real lemmas -/

namespace WP_N2a

/-- The real Horner recursion of `expHorner`: `hornR y j h` performs `h ↦ 1 - (y/i) h` for
`i = j, …, 1`. -/
noncomputable def hornR (y : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | j + 1, h => hornR y j (1 - y / (j + 1) * h)

theorem hornR_eq (y : ℝ) (j : ℕ) (h : ℝ) :
    hornR y j h = (∑ i ∈ Finset.range j, (-y) ^ i / (i.factorial : ℝ)) +
      (-y) ^ j / (j.factorial : ℝ) * h := by
  induction j generalizing h with
  | zero => simp [hornR]
  | succ j ih =>
    rw [hornR, ih, Finset.sum_range_succ, Nat.factorial_succ]
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    push_cast
    field_simp
    ring

theorem hornR_step_mem {y h : ℝ} (j : ℕ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ 1 - y / (j + 1) * h ∧ 1 - y / (j + 1) * h ≤ 1 := by
  have hj : (1 : ℝ) ≤ j + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  have hq0 : 0 ≤ y / (j + 1) := div_nonneg hy0 (by linarith)
  have hq1 : y / (j + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  constructor
  · have : y / (j + 1) * h ≤ 1 := by
      calc y / (j + 1) * h ≤ 1 * 1 := mul_le_mul hq1 h1 h0 zero_le_one
        _ = 1 := by ring
    linarith
  · have : 0 ≤ y / (j + 1) * h := mul_nonneg hq0 h0
    linarith

theorem exp_neg_sub_sum_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 8) :
    |Real.exp (-y) - ∑ i ∈ Finset.range 14, (-y) ^ i / (i.factorial : ℝ)| ≤ 1 / 2 ^ 78 := by
  have habs : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy0]; linarith
  have hb := Real.exp_bound habs (n := 14) (by norm_num)
  rw [abs_neg, abs_of_nonneg hy0] at hb
  have hp : y ^ 14 ≤ (1 / 8) ^ 14 := pow_le_pow_left₀ hy0 hy 14
  refine hb.trans ?_
  have hc : (0 : ℝ) ≤ ((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)) := by
    positivity
  calc y ^ 14 * (((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))
      ≤ (1 / 8) ^ 14 * (((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ))) :=
        mul_le_mul_of_nonneg_right hp hc
    _ ≤ 1 / 2 ^ 78 := by norm_num [Nat.factorial]

theorem exp_neg_cut_le (n k : ℕ) (hk : (k : ℝ) * 0.6931471808 ≤ n) :
    Real.exp (-(n : ℝ)) ≤ 1 / 2 ^ k := by
  have h2 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have := Real.log_two_lt_d9
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem two_pow_mul_exp_neg_le_one (n k : ℕ) (hk : (k : ℝ) * 0.6931471808 ≤ n) {X : ℝ}
    (hX : (n : ℝ) ≤ X) : 2 ^ k * Real.exp (-X) ≤ 1 := by
  have h1 := exp_neg_cut_le n k hk
  have h2 : Real.exp (-X) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (0 : ℝ) < 2 ^ k := by positivity
  calc (2 : ℝ) ^ k * Real.exp (-X) ≤ 2 ^ k * (1 / 2 ^ k) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) h3.le
    _ = 1 := by field_simp

end WP_N2a

open WP_N2a

/-! ## The loops -/

theorem expHalve_sound {P : ℝ} (hP : 0 ≤ P) :
    ∀ (f m : ℕ) (y : α × Bool), Hi y (P / 2 ^ m) →
      Hi (expHalve f m y).1 (P / 2 ^ (expHalve f m y).2) := by
  intro f
  induction f with
  | zero => intro m y hy; simpa [expHalve] using hy
  | succ f ih =>
    intro m y hy
    unfold expHalve
    split_ifs
    · exact hy
    · apply ih
      have h := hi_mul hy (hi_cUp (α := α) 1 1) (by positivity) (by norm_num)
      refine h.mono (le_of_eq ?_)
      rw [pow_succ]
      push_cast
      ring

theorem expHorner_sound {yl yh : α × Bool} {y : ℝ} (hyl : Lo yl y) (hyh : Hi yh y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ (j : ℕ) (lower : Bool) (b : α × Bool) (h : ℝ), 0 ≤ h → h ≤ 1 → Dir lower b h →
      Dir (dirAfter lower j) (expHorner yl yh j lower b) (hornR y j h) := by
  intro j
  induction j with
  | zero => intro lower b h _ _ hb; simpa [expHorner, hornR, dirAfter] using hb
  | succ j ih =>
    intro lower b h h0 h1 hb
    obtain ⟨m0, m1⟩ := hornR_step_mem j hy0 hy1 h0 h1
    have hq0 : 0 ≤ y / ((j + 1 : ℕ) : ℝ) := div_nonneg hy0 (by positivity)
    rw [expHorner, hornR, ← dirAfter_succ]
    apply ih _ _ _ m0 m1
    cases lower with
    | true =>
      have hb' : Hi b h := by simpa [Dir] using hb
      have e1 := hi_mul (hi_divNat hyh hy0 (j + 1)) hb' hq0 h0
      have e2 := lo_sub (lo_cDn (α := α) 1 0) e1
      simp only [Dir, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine e2.mono (le_of_eq ?_)
      push_cast
      ring
    | false =>
      have hb' : Lo b h := by simpa [Dir] using hb
      have e1 := lo_mul (lo_divNat hyl hy0 (Nat.succ_pos j)) hb' hq0 h0
      have e2 := hi_sub (hi_cUp (α := α) 1 0) e1
      simp only [Dir, Bool.not_false, ↓reduceIte]
      refine e2.mono (le_of_eq ?_)
      push_cast
      ring

theorem expSqLo_sound :
    ∀ (i : ℕ) (a : α × Bool) (k : ℕ) (z : ℝ), Lo a (2 ^ k * Real.exp (-z)) →
      Lo (expSqLo i a k).1 (2 ^ (expSqLo i a k).2 * Real.exp (-(z * 2 ^ i))) := by
  intro i
  induction i with
  | zero => intro a k z ha; simpa [expSqLo] using ha
  | succ i ih =>
    intro a k z ha
    have hs := lo_mul ha ha (by positivity) (by positivity)
    have he : (2 : ℝ) ^ k * Real.exp (-z) * (2 ^ k * Real.exp (-z)) =
        2 ^ (2 * k) * Real.exp (-(2 * z)) := by
      have h1 : (2 : ℝ) ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
      have h2 : Real.exp (-(2 * z)) = Real.exp (-z) * Real.exp (-z) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1, h2]; ring
    rw [he] at hs
    have hz : z * 2 ^ (i + 1) = (2 * z) * 2 ^ i := by rw [pow_succ]; ring
    unfold expSqLo
    dsimp only
    split_ifs
    · have h2 := lo_add hs hs
      have h3 : Lo (addLo (mulLo a a) (mulLo a a)) (2 ^ (2 * k + 1) * Real.exp (-(2 * z))) :=
        h2.mono (le_of_eq (by rw [pow_succ]; ring))
      rw [hz]
      exact ih _ _ _ h3
    · rw [hz]
      exact ih _ _ _ hs

theorem expSqHi_sound :
    ∀ (i : ℕ) (a : α × Bool) (k : ℕ) (z : ℝ), Hi a (2 ^ k * Real.exp (-z)) →
      Hi (expSqHi i a k).1 (2 ^ (expSqHi i a k).2 * Real.exp (-(z * 2 ^ i))) := by
  intro i
  induction i with
  | zero => intro a k z ha; simpa [expSqHi] using ha
  | succ i ih =>
    intro a k z ha
    have hs := hi_mul ha ha (by positivity) (by positivity)
    have he : (2 : ℝ) ^ k * Real.exp (-z) * (2 ^ k * Real.exp (-z)) =
        2 ^ (2 * k) * Real.exp (-(2 * z)) := by
      have h1 : (2 : ℝ) ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
      have h2 : Real.exp (-(2 * z)) = Real.exp (-z) * Real.exp (-z) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1, h2]; ring
    rw [he] at hs
    have hz : z * 2 ^ (i + 1) = (2 * z) * 2 ^ i := by rw [pow_succ]; ring
    unfold expSqHi
    dsimp only
    split_ifs
    · have h2 := hi_add hs hs
      have h3 : Hi (addHi (mulHi a a) (mulHi a a)) (2 ^ (2 * k + 1) * Real.exp (-(2 * z))) :=
        h2.mono (le_of_eq (by rw [pow_succ]; ring))
      rw [hz]
      exact ih _ _ _ h3
    · rw [hz]
      exact ih _ _ _ hs

/-! ## The point evaluations -/

theorem expScLoAt_sound (p : α) (hp : 0 ≤ vl p) :
    Lo (expScLoAt p).1 (2 ^ (expScLoAt p).2 * Real.exp (-(vl p))) := by
  unfold expScLoAt
  dsimp only
  split_ifs with hc
  · obtain ⟨_, _, hc3⟩ := leC_spec hc
    set m := (expHalve 20 0 (chk p)).2 with hm
    set yh := (expHalve 20 0 (chk p)).1 with hyh
    have hyhs : Hi yh (vl p / 2 ^ m) :=
      expHalve_sound hp 20 0 (chk p) (by simpa using hi_chk p)
    have hyls : Lo (mulLo (chk p) (cDn 1 m)) (vl p / 2 ^ m) := by
      have := lo_mul (lo_chk p) (lo_cDn (α := α) 1 m) hp (by positivity)
      exact this.mono (le_of_eq (by push_cast; ring))
    have hy0 : 0 ≤ vl p / 2 ^ m := by positivity
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    have hy8 : vl p / 2 ^ m ≤ 1 / 8 := by
      have h1 := (hyhs hy2).2
      have h2 := DirArithModel.ofDyadicDn_le (α := α) 1 3 (leC_spec hc).2.1
      norm_num at h2
      linarith
    have hH := expHorner_sound hyls hyhs hy0 (by linarith) 13 true (cUp 1 0) 1 zero_le_one
      le_rfl (by simpa [Dir] using hi_cUp (α := α) 1 0)
    have hH' : Lo (expHorner (mulLo (chk p) (cDn 1 m)) yh 13 true (cUp 1 0))
        (hornR (vl p / 2 ^ m) 13 1) := by
      simpa [Dir, dirAfter] using hH
    have hE := lo_sub hH' (hi_cUp (α := α) 1 78)
    have hsum := exp_neg_sub_sum_le hy0 hy8
    rw [hornR_eq, mul_one, ← Finset.sum_range_succ] at hE
    have hE' : Lo (subLo (expHorner (mulLo (chk p) (cDn 1 m)) yh 13 true (cUp 1 0)) (cUp 1 78))
        (2 ^ 0 * Real.exp (-(vl p / 2 ^ m))) := by
      refine hE.mono ?_
      have := (abs_le.mp hsum).1
      norm_num at this ⊢
      linarith
    have hS := expSqLo_sound m _ 0 _ hE'
    have hval : vl p / 2 ^ m * 2 ^ m = vl p := by field_simp
    rw [hval] at hS
    exact hS hr
  · exact lo_zLo (by positivity)

theorem expScHiAt_sound (p : α) (hp : 0 ≤ vl p) :
    Hi (expScHiAt p).1 (2 ^ (expScHiAt p).2 * Real.exp (-(vl p))) := by
  unfold expScHiAt
  dsimp only
  split_ifs with hc
  · set m := (expHalve 20 0 (chk p)).2 with hm
    set yh := (expHalve 20 0 (chk p)).1 with hyh
    have hyhs : Hi yh (vl p / 2 ^ m) :=
      expHalve_sound hp 20 0 (chk p) (by simpa using hi_chk p)
    have hyls : Lo (mulLo (chk p) (cDn 1 m)) (vl p / 2 ^ m) := by
      have := lo_mul (lo_chk p) (lo_cDn (α := α) 1 m) hp (by positivity)
      exact this.mono (le_of_eq (by push_cast; ring))
    have hy0 : 0 ≤ vl p / 2 ^ m := by positivity
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    have hy8 : vl p / 2 ^ m ≤ 1 / 8 := by
      have h1 := (hyhs hy2).2
      have h2 := DirArithModel.ofDyadicDn_le (α := α) 1 3 (leC_spec hc).2.1
      have h3 := (leC_spec hc).2.2
      norm_num at h2
      linarith
    have hH := expHorner_sound hyls hyhs hy0 (by linarith) 13 false (cDn 1 0) 1 zero_le_one
      le_rfl (by simpa [Dir] using lo_cDn (α := α) 1 0)
    have hH' : Hi (expHorner (mulLo (chk p) (cDn 1 m)) yh 13 false (cDn 1 0))
        (hornR (vl p / 2 ^ m) 13 1) := by
      simpa [Dir, dirAfter] using hH
    have hE := hi_add hH' (hi_cUp (α := α) 1 78)
    have hsum := exp_neg_sub_sum_le hy0 hy8
    rw [hornR_eq, mul_one, ← Finset.sum_range_succ] at hE
    have hE' : Hi (addHi (expHorner (mulLo (chk p) (cDn 1 m)) yh 13 false (cDn 1 0)) (cUp 1 78))
        (2 ^ 0 * Real.exp (-(vl p / 2 ^ m))) := by
      refine hE.mono ?_
      have := (abs_le.mp hsum).2
      norm_num at this ⊢
      linarith
    have hS := expSqHi_sound m _ 0 _ hE'
    have hval : vl p / 2 ^ m * 2 ^ m = vl p := by field_simp
    rw [hval] at hS
    exact hS hr
  · intro h
    exact absurd h (by simp)

/-! ## The enclosures -/

/-- **Scaled lower bound of `e^{-X}`** (paper:4194-4199): from an upper bound `x` of `X`,
`2^-k val a ≤ e^{-X}` for `(a, k) = expNegScLo x`. -/
theorem expNegScLo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) :
    Lo (expNegScLo x).1 (2 ^ (expNegScLo x).2 * Real.exp (-X)) := by
  unfold expNegScLo
  dsimp only
  split_ifs with h1 h2 h3
  · exact lo_zLo (by positivity)
  · have hp := (nonneg_spec h1).2
    have hS := expScLoAt_sound x.1 hp
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := hS hr
    refine ⟨hf, hv.trans ?_⟩
    have := (hx hx2).2
    gcongr
  · intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    have hp := (nonpos_spec h3).2
    have hX := (hx hx2).2
    obtain ⟨hf, hv⟩ := lo_cDn (α := α) 1 0 hr
    refine ⟨hf, ?_⟩
    have : 1 ≤ Real.exp (-X) := Real.one_le_exp (by linarith)
    simp only [withFlag]
    norm_num at hv ⊢
    linarith
  · exact lo_zLo (by positivity)

/-- **Scaled upper bound of `e^{-X}`**: from a lower bound `x` of `X ≥ 0`,
`e^{-X} ≤ 2^-k val a` for `(a, k) = expNegScHi x`. -/
theorem expNegScHi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) (hX : 0 ≤ X) :
    Hi (expNegScHi x).1 (2 ^ (expNegScHi x).2 * Real.exp (-X)) := by
  unfold expNegScHi
  dsimp only
  split_ifs with h1 h2
  · intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    obtain ⟨_, _, hc⟩ := leC_spec h2
    have h7 := DirArithModel.le_ofDyadicUp (α := α) 700 0 (leC_spec h2).1
    have hX7 : (700 : ℝ) ≤ X := by
      have := (hx hx2).2
      norm_num at h7
      linarith
    obtain ⟨hf, hv⟩ := hi_cUp (α := α) 1 0 hr
    refine ⟨hf, ?_⟩
    have := two_pow_mul_exp_neg_le_one 700 1000 (by norm_num) (X := X) (by push_cast; linarith)
    have hv' : (1 : ℝ) ≤ vl (cUp (α := α) 1 0).1 := by simpa using hv
    exact this.trans hv'
  · have hp := (nonneg_spec h1).2
    have hS := expScHiAt_sound x.1 hp
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := hS hr
    refine ⟨hf, le_trans ?_ hv⟩
    have := (hx hx2).2
    gcongr
  · intro hr
    obtain ⟨hf, hv⟩ := hi_cUp (α := α) 1 0 hr
    refine ⟨hf, ?_⟩
    have : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    norm_num at hv ⊢
    linarith

/-- **Lower bound of `e^{-X}`** (paper:4194-4199): `Hi x X → Lo (expNegLo x) (e^{-X})`. -/
theorem expNegLo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) :
    Lo (expNegLo x) (Real.exp (-X)) := by
  unfold expNegLo
  dsimp only
  split_ifs
  · exact lo_zLo (by positivity)
  · have h := lo_mul (expNegScLo_sound hx) (lo_cDn (α := α) 1 (expNegScLo x).2) (by positivity)
      (by positivity)
    refine h.mono (le_of_eq ?_)
    push_cast
    field_simp

/-- **Upper bound of `e^{-X}`** (paper:4194-4199): `Lo x X → 0 ≤ X → Hi (expNegHi x) (e^{-X})`. -/
theorem expNegHi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) (hX : 0 ≤ X) :
    Hi (expNegHi x) (Real.exp (-X)) := by
  unfold expNegHi
  dsimp only
  split_ifs with hc
  · intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    have h7 := DirArithModel.le_ofDyadicUp (α := α) (expCut (expCoarse (α := α)) : ℕ) 0
      (leC_spec hc).1
    have hXc : ((expCut (expCoarse (α := α)) : ℕ) : ℝ) ≤ X := by
      have h1 := (leC_spec hc).2.2
      have := (hx hx2).2
      norm_num at h7
      linarith
    obtain ⟨hf, hv⟩ := hi_cUp (α := α) 1 (expTiny (expCoarse (α := α))) hr
    refine ⟨hf, le_trans ?_ hv⟩
    have hcut : Real.exp (-((expCut (expCoarse (α := α)) : ℕ) : ℝ)) ≤
        1 / 2 ^ (expTiny (expCoarse (α := α))) := by
      unfold expCut expTiny
      split_ifs
      · exact exp_neg_cut_le 46 66 (by norm_num)
      · exact exp_neg_cut_le 700 1000 (by norm_num)
    calc Real.exp (-X) ≤ Real.exp (-((expCut (expCoarse (α := α)) : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hcut
      _ = _ := by norm_num
  · have h := hi_mul (expNegScHi_sound hx hX) (hi_cUp (α := α) 1 (expNegScHi x).2)
      (by positivity) (by positivity)
    refine h.mono (le_of_eq ?_)
    push_cast
    field_simp

end Elem

end TSPConstant
