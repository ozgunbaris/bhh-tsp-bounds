/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound
import TSPConstant.Num.GammaSound.Real
import TSPCheck.Gamma

/-!
# Soundness of the incomplete gamma functions and the size integrals

Owned by WP-N2b (BLUEPRINT.md Sections 4.2 and 5.6): the enclosures of `TSPCheck/Gamma.lean` are
sound for every model `TSPConstant.DirArithModel` of a `TSPCheck.DirArith` instance. The real
functions are those of the interface: `Ip p U R` of `Limit/Pair` (the size integral
`U^{-p/2} Γ(p/2, U R²)` of (6.4), paper:848-851, :1410, :1673-1678, :2307) and `IpBin` of
`Limit/Degree` (Proposition 8.32, `prop:Mcells`); `Γ(p/2, X)` is `Ip p 1 (√X)` and
`Γ(3, X) = (X² + 2X + 2) e^{-X}` (Appendix A, paragraph "Incomplete gamma function",
paper:4220-4234; Lemma 8.42, `lem:size4`, paper:2699). The real analysis is in
`TSPConstant/Num/GammaSound/Real.lean`; the proofs here use only the fields of the model, WP-N2a's
enclosures of the exponential and the Gaussian tail, and Mathlib.

Main results (namespace `TSPConstant.Gamma`, `{α : Type} [DirArith α] [DirArithModel α]`):
* `ipLo_sound : Hi u U → Hi r R → 0 < U → 0 ≤ R → Lo (ipLo p u r) (Ip p U R)`,
  `ipHi_sound : Lo u U → Lo r R → Hi (ipHi p u r) (Ip p U R)`;
* `ipSeqLo_sound`, `ipSeqHi_sound` (`p ≠ 0`): the entry `b` at the place `j` of the list bounds
  `Ip (p + 2j) U R`;
* `ipBinLo_sound : Hi u U → Hi dlo D' → Lo dhi D'' → 0 < U → 0 ≤ D' → D' ≤ D'' →
  Lo (ipBinLo p u dlo dhi) (IpBin p U D' (some D''))`, `ipBinHi_sound` (opposite bounds, no
  `0 < U`), `ipBinOptLo_sound`, `ipBinOptHi_sound` (edges related by `Option.Rel Lo` or
  `Option.Rel Hi`, with `none` for `D'' = ∞`), and the sequence forms `ipBinSeqLo_sound`,
  `ipBinSeqHi_sound`, `ipBinSeqOptLo_sound`, `ipBinSeqOptHi_sound`;
* `gammaLo_sound : Hi x X → 0 ≤ X → Lo (gammaLo p x) (Ip p 1 (√X))`,
  `gammaHi_sound : Lo x X → Hi (gammaHi p x) (Ip p 1 (√X))`, the sequence forms, and the named
  forms `gamma72Lo_sound` to `gamma112Hi_sound`, `gammaHalfLo_sound`, `gammaHalfHi_sound`
  (`Γ(n + 7/2, X) = Ip (2n + 7) 1 (√X)`) and `gamma3Lo_sound`, `gamma3Hi_sound`
  (`(X² + 2X + 2) e^{-X}`, for `0 ≤ X`);
* at a point: `ipLoAt_sound`, `ipHiAt_sound`, `ipSeqLoAt_sound`, `ipSeqHiAt_sound`, and the flag
  lemmas `ipHiAt_flag`, `ipHi_flag`, `ipSeqHiAt_flag`, `ipSeqHi_flag`;
* the exponential and the Gaussian tail with relative precision:
  `expNegPrecLo_sound : Hi x X → Lo (expNegPrecLo x).1 (2 ^ (expNegPrecLo x).2 * e^{-X})`,
  `expNegPrecHi_sound : Lo x X → 0 ≤ X → Hi (expNegPrecHi x).1 (2 ^ (expNegPrecHi x).2 * e^{-X})`,
  `gaussTailPrecLo_sound : Hi y Y → Lo (gaussTailPrecLo y) (gaussTail Y)`,
  `gaussTailPrecHi_sound : Lo y Y → 0 ≤ Y → Hi (gaussTailPrecHi y) (gaussTail Y)`.
-/

namespace TSPConstant

namespace Gamma

open TSPCheck TSPCheck.Elem TSPCheck.Gamma Elem WP_N2b

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Scale and coefficients -/

theorem scDownLo_sound {a : α × Bool} {X : ℝ} (k : ℕ) (ha : Lo a (2 ^ k * X)) (hX : 0 ≤ X) :
    Lo (scDownLo a k) X := by
  have h := lo_div ha (hi_cUp (α := α) ((2 : Int) ^ k) 0) (by positivity) (by positivity)
  refine h.mono (le_of_eq ?_)
  push_cast
  field_simp

theorem scDownHi_sound {a : α × Bool} {X : ℝ} (k : ℕ) (ha : Hi a (2 ^ k * X)) (hX : 0 ≤ X) :
    Hi (scDownHi a k) X := by
  have h := hi_div ha (lo_cDn (α := α) ((2 : Int) ^ k) 0) (by positivity)
  refine h.mono (le_of_eq ?_)
  push_cast
  field_simp

theorem scDownLo_mul_sound {a : α × Bool} {E A : ℝ} (k : ℕ) (ha : Lo a (2 ^ k * E * A))
    (hEA : 0 ≤ E * A) : Lo (scDownLo a k) (E * A) :=
  scDownLo_sound k (ha.mono (le_of_eq (mul_assoc _ _ _))) hEA

theorem scDownHi_mul_sound {a : α × Bool} {E A : ℝ} (k : ℕ) (ha : Hi a (2 ^ k * E * A))
    (hEA : 0 ≤ E * A) : Hi (scDownHi a k) (E * A) :=
  scDownHi_sound k (ha.mono (le_of_eq (mul_assoc _ _ _).symm)) hEA

theorem coefLo_sound {v r2 : α × Bool} {V R2 : ℝ} (hv : Lo v V) (hr2 : Lo r2 R2) (hV : 0 ≤ V)
    (hR2 : 0 ≤ R2) :
    ∀ (n q : ℕ) (s : St α) (S : ℝ × ℝ × ℝ),
      Lo s.1 S.1 → Lo s.2.1 S.2.1 → Lo s.2.2 S.2.2 → 0 ≤ S.1 → 0 ≤ S.2.1 → 0 ≤ S.2.2 →
      Lo (coefLo v r2 n q s).1 (rLoop V R2 n q S).1 ∧
        Lo (coefLo v r2 n q s).2.1 (rLoop V R2 n q S).2.1 ∧
        Lo (coefLo v r2 n q s).2.2 (rLoop V R2 n q S).2.2 := by
  intro n
  induction n with
  | zero => intro q s S h1 h2 h3 _ _ _; exact ⟨h1, h2, h3⟩
  | succ n ih =>
    intro q s S h1 h2 h3 n1 n2 n3
    simp only [coefLo, rLoop]
    have hq : 0 ≤ (q : ℝ) / 2 * V := by positivity
    have hc : Lo (mulLo (cDn (q : Int) 1) v) ((q : ℝ) / 2 * V) := by
      have := lo_mul (lo_cDn (α := α) (q : Int) 1) hv (by positivity) hV
      refine this.mono (le_of_eq ?_)
      push_cast
      ring
    exact ih (q + 2) _ _ (lo_add (lo_mul h3 hv n3 hV) (lo_mul hc h1 hq n1))
      (lo_mul hc h2 hq n2) (lo_mul h3 hr2 n3 hR2) (by positivity) (by positivity)
      (by positivity)

theorem coefHi_sound {v r2 : α × Bool} {V R2 : ℝ} (hv : Hi v V) (hr2 : Hi r2 R2) (hV : 0 ≤ V)
    (hR2 : 0 ≤ R2) :
    ∀ (n q : ℕ) (s : St α) (S : ℝ × ℝ × ℝ),
      Hi s.1 S.1 → Hi s.2.1 S.2.1 → Hi s.2.2 S.2.2 → 0 ≤ S.1 → 0 ≤ S.2.1 → 0 ≤ S.2.2 →
      Hi (coefHi v r2 n q s).1 (rLoop V R2 n q S).1 ∧
        Hi (coefHi v r2 n q s).2.1 (rLoop V R2 n q S).2.1 ∧
        Hi (coefHi v r2 n q s).2.2 (rLoop V R2 n q S).2.2 := by
  intro n
  induction n with
  | zero => intro q s S h1 h2 h3 _ _ _; exact ⟨h1, h2, h3⟩
  | succ n ih =>
    intro q s S h1 h2 h3 n1 n2 n3
    simp only [coefHi, rLoop]
    have hq : 0 ≤ (q : ℝ) / 2 * V := by positivity
    have hc : Hi (mulHi (cUp (q : Int) 1) v) ((q : ℝ) / 2 * V) := by
      have := hi_mul (hi_cUp (α := α) (q : Int) 1) hv (by positivity) hV
      refine this.mono (le_of_eq ?_)
      push_cast
      ring
    exact ih (q + 2) _ _ (hi_add (hi_mul h3 hv n3 hV) (hi_mul hc h1 hq n1))
      (hi_mul hc h2 hq n2) (hi_mul h3 hr2 n3 hR2) (by positivity) (by positivity)
      (by positivity)

/-! ## The exponential and the Gaussian tail with relative precision -/

theorem expPosHiLoop_sound {p : α} (hfp : fin p = true) (hP : 0 ≤ vl p) :
    ∀ (f n : ℕ) (t s : α × Bool), Hi t (vl p ^ n / n.factorial) →
      Hi s (∑ i ∈ Finset.range n, vl p ^ i / i.factorial) →
      ((expPosHiLoop p f n t s).2 = true → ∃ N : ℕ, 2 * vl p ≤ N + 1 ∧
        fin (expPosHiLoop p f n t s).1 = true ∧
        ∑ i ∈ Finset.range N, vl p ^ i / i.factorial + 2 * (vl p ^ N / N.factorial) ≤
          vl (expPosHiLoop p f n t s).1) := by
  intro f
  induction f with
  | zero => intro n t s _ _ h; simp [expPosHiLoop] at h
  | succ f ih =>
    intro n t s ht hs
    have ht' : Hi (divNatHi (mulHi t (chk p)) (n + 1)) (vl p ^ (n + 1) / (n + 1).factorial) := by
      have h1 := hi_mul ht (hi_chk p) (by positivity) hP
      have h2 := hi_divNat h1 (by positivity) (n + 1)
      refine h2.mono (le_of_eq ?_)
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hs' : Hi (addHi s t) (∑ i ∈ Finset.range (n + 1), vl p ^ i / i.factorial) := by
      have := hi_add hs ht
      simpa [Finset.sum_range_succ] using this
    unfold expPosHiLoop
    dsimp only
    split_ifs with hc
    · intro hflag
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hc1, -⟩ := hc
      obtain ⟨fa, fb, v⟩ := leC_spec hc1
      have hadd := DirArithModel.le_addUp p p hfp hfp fa
      have hdn := DirArithModel.ofDyadicDn_le (α := α) ((n + 1 : ℕ) : Int) 0 fb
      have hc' : ((((n + 1 : ℕ) : Int) : ℝ) / 2 ^ 0) = (n : ℝ) + 1 := by
        push_cast
        ring
      rw [hc'] at hdn
      have hsum := hi_add hs (hi_add ht ht) hflag
      refine ⟨n, ?_, hsum.1, ?_⟩
      · linarith
      · linarith [hsum.2]
    · exact ih _ _ _ ht' hs'

theorem expPosLoLoop_sound {p : α} (hP : 0 ≤ vl p) :
    ∀ (f n : ℕ) (t s : α × Bool), Lo t (vl p ^ n / n.factorial) →
      Lo s (∑ i ∈ Finset.range n, vl p ^ i / i.factorial) →
      ∃ N : ℕ, Lo (expPosLoLoop p f n t s) (∑ i ∈ Finset.range N, vl p ^ i / i.factorial) := by
  intro f
  induction f with
  | zero => intro n t s _ hs; exact ⟨n, by simpa [expPosLoLoop] using hs⟩
  | succ f ih =>
    intro n t s ht hs
    have ht' : Lo (divNatLo (mulLo t (chk p)) (n + 1)) (vl p ^ (n + 1) / (n + 1).factorial) := by
      have h1 := lo_mul ht (lo_chk p) (by positivity) hP
      have h2 := lo_divNat h1 (by positivity) (by omega : 0 < n + 1)
      refine h2.mono (le_of_eq ?_)
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hs' : Lo (addLo s t) (∑ i ∈ Finset.range (n + 1), vl p ^ i / i.factorial) := by
      have := lo_add hs ht
      simpa [Finset.sum_range_succ] using this
    unfold expPosLoLoop
    dsimp only
    split_ifs
    · exact ⟨n + 1, hs'⟩
    · exact ih _ _ _ ht' hs'

/-- **Scaled lower bound of `e^{-X}` with relative precision**: `Hi x X →
Lo (expNegPrecLo x).1 (2 ^ (expNegPrecLo x).2 * e^{-X})`. -/
theorem expNegPrecLo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) :
    Lo (expNegPrecLo x).1 (2 ^ (expNegPrecLo x).2 * Real.exp (-X)) := by
  unfold expNegPrecLo
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hfp, hp⟩ := nonneg_spec h.1
    have hS := expPosHiLoop_sound hfp hp 300 0 (cUp 1 0) zHi
      ((hi_cUp (α := α) 1 0).mono (by norm_num)) (hi_zHi (by simp))
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    have hS2 : (expPosHiLoop x.1 300 0 (cUp 1 0) zHi).2 = true := by
      simp only [divLo, Bool.and_eq_true] at hr
      exact hr.1.2
    obtain ⟨N, hN, hSf, hSv⟩ := hS hS2
    have hSHi : Hi (expPosHiLoop x.1 300 0 (cUp 1 0) zHi) (Real.exp (vl x.1)) :=
      fun _ => ⟨hSf, (exp_le_sum_add_two hp hN).trans hSv⟩
    have hq := lo_div (lo_cDn (α := α) ((2 : Int) ^ (log2Up (expPosHiLoop x.1 300 0 (cUp 1 0)
      zHi).1 100 0 + 64)) 0) hSHi (by positivity) (Real.exp_pos _)
    obtain ⟨hf, hv⟩ := hq hr
    refine ⟨hf, hv.trans ?_⟩
    have hXP := (hx hx2).2
    rw [div_eq_mul_inv, ← Real.exp_neg]
    push_cast
    simp only [pow_zero, div_one]
    gcongr
  · exact expNegScLo_sound hx

/-- **Scaled upper bound of `e^{-X}` with relative precision**: `Lo x X → 0 ≤ X →
Hi (expNegPrecHi x).1 (2 ^ (expNegPrecHi x).2 * e^{-X})`. -/
theorem expNegPrecHi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) (hX : 0 ≤ X) :
    Hi (expNegPrecHi x).1 (2 ^ (expNegPrecHi x).2 * Real.exp (-X)) := by
  unfold expNegPrecHi
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨-, hp⟩ := nonneg_spec h.1
    obtain ⟨N, hS⟩ := expPosLoLoop_sound hp 300 0 (cDn 1 0) zLo
      ((lo_cDn (α := α) 1 0).mono (by norm_num)) (lo_zLo (by simp))
    have hSLo : Lo (expPosLoLoop x.1 300 0 (cDn 1 0) zLo) (Real.exp (vl x.1)) :=
      hS.mono (Real.sum_le_exp_of_nonneg hp N)
    have hq := hi_div (hi_cUp (α := α) ((2 : Int) ^ (log2Up (expPosLoLoop x.1 300 0 (cDn 1 0)
      zLo).1 100 0 + 64)) 0) hSLo (by positivity)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hx2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := hq hr
    refine ⟨hf, le_trans ?_ hv⟩
    have hXP := (hx hx2).2
    rw [div_eq_mul_inv, ← Real.exp_neg]
    push_cast
    simp only [pow_zero, div_one]
    gcongr
  · exact expNegScHi_sound hx hX

theorem erfIntPrecLoAt_sound (p : α) (hp : 0 ≤ vl p) :
    Lo (erfIntPrecLoAt p) (∫ t in (0 : ℝ)..vl p, Real.exp (-t ^ 2)) := by
  unfold erfIntPrecLoAt
  dsimp only
  have hE := expNegPrecLo_sound (hi_mul (hi_chk p) (hi_chk p) hp hp)
  have hw := lo_add (lo_mul (lo_chk p) (lo_chk p) hp hp) (lo_mul (lo_chk p) (lo_chk p) hp hp)
  obtain ⟨N, hS⟩ := erfSumLoLoop_sound hp hw 200 0 (chk p) zLo
    (by simpa [erfTerm, erfCoef] using lo_chk p) (lo_zLo (by simp [erfSum]))
  have hSn : 0 ≤ erfSum (vl p) N :=
    Finset.sum_nonneg fun n _ => erfTerm_nonneg hp n
  have h1 := scDownLo_mul_sound _ (lo_mul hE hS (by positivity) hSn) (by positivity)
  refine h1.mono ?_
  have hl := erf_lower hp N
  rw [show vl p * vl p = vl p ^ 2 by ring]
  exact hl

theorem erfIntPrecHiAt_sound (p : α) (hp : 0 ≤ vl p) :
    Hi (erfIntPrecHiAt p) (∫ t in (0 : ℝ)..vl p, Real.exp (-t ^ 2)) := by
  unfold erfIntPrecHiAt
  dsimp only
  have hE := expNegPrecHi_sound (lo_mul (lo_chk p) (lo_chk p) hp hp) (mul_nonneg hp hp)
  have hw := hi_add (hi_mul (hi_chk p) (hi_chk p) hp hp) (hi_mul (hi_chk p) (hi_chk p) hp hp)
  have hS := erfSumHiLoop_sound hp hw (hi_add hw hw) 200 0 (chk p) zHi
    (by simpa [erfTerm, erfCoef] using hi_chk p) (hi_zHi (by simp [erfSum]))
  intro hflag
  have hs2 : (erfSumHiLoop (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
      (addHi (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
        (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))) 200 0 (chk p) zHi).2 = true := by
    simp only [scDownHi, divHi] at hflag
    split_ifs at hflag
    simp only [Bool.and_eq_true] at hflag
    exact (mulHi_flag hflag.1.1).2
  obtain ⟨N, hN, hSf, hSv⟩ := hS hs2
  have hsum0 : 0 ≤ erfSum (vl p) N + 2 * erfTerm (vl p) N :=
    add_nonneg (Finset.sum_nonneg fun n _ => erfTerm_nonneg hp n)
      (mul_nonneg (by norm_num) (erfTerm_nonneg hp N))
  have hS' : Hi (erfSumHiLoop (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
      (addHi (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
        (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))) 200 0 (chk p) zHi)
      (erfSum (vl p) N + 2 * erfTerm (vl p) N) := fun _ => ⟨hSf, hSv⟩
  have h1 := scDownHi_mul_sound _ (hi_mul hE hS' (by positivity) hsum0) (by positivity)
  refine (h1.mono ?_) hflag
  have hu := erf_upper hp N (by linarith)
  rw [show vl p * vl p = vl p ^ 2 by ring]
  exact hu

/-- **Lower bound of the Gaussian tail with relative precision**: `Hi y Y →
Lo (gaussTailPrecLo y) (gaussTail Y)`. -/
theorem gaussTailPrecLo_sound {y : α × Bool} {Y : ℝ} (hy : Hi y Y) :
    Lo (gaussTailPrecLo y) (gaussTail Y) := by
  unfold gaussTailPrecLo
  dsimp only
  split_ifs with h1 h2 h3
  · have hp := (nonneg_spec h1).2
    obtain ⟨f6, -, v6⟩ := leC_spec h2
    have c6 := DirArithModel.le_ofDyadicUp (α := α) 6 0 f6
    have hp6 : 6 ≤ vl y.1 := by norm_num at c6; linarith
    have hpos : 0 < vl y.1 := by linarith
    have he := expNegPrecLo_sound (hi_mul (hi_chk y.1) (hi_chk y.1) hp hp)
    have hc := lo_sub (lo_div (lo_cDn (α := α) 1 1) (hi_chk y.1) (by norm_num) hpos)
      (hi_div (hi_cUp (α := α) 1 2) (lo_mul (lo_chk y.1) (lo_mul (lo_chk y.1) (lo_chk y.1) hp hp)
        hp (by positivity)) (by norm_num))
    have hc0 : 0 ≤ ((1 : Int) : ℝ) / 2 ^ 1 / vl y.1 -
        ((1 : Int) : ℝ) / 2 ^ 2 / (vl y.1 * (vl y.1 * vl y.1)) := by
      have h36 : 1 ≤ vl y.1 * vl y.1 := by nlinarith
      rw [sub_nonneg, div_div, div_div]
      apply div_le_div₀ (by norm_num) (by norm_num) (by positivity)
      nlinarith
    have h := scDownLo_mul_sound _ (lo_mul he hc (by positivity) hc0) (by positivity)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := h hr
    refine ⟨hf, hv.trans ?_⟩
    calc _ = Real.exp (-vl y.1 ^ 2) * (1 / (2 * vl y.1) - 1 / (4 * vl y.1 ^ 3)) := by
          push_cast
          ring_nf
      _ ≤ gaussTail (vl y.1) := le_gaussTail hpos
      _ ≤ gaussTail Y := gaussTail_anti (hy hy2).2
  · have hp := (nonneg_spec h1).2
    have h := lo_sub sqrtPiHalfLo_sound (erfIntPrecHiAt_sound y.1 hp)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := h hr
    refine ⟨hf, hv.trans ?_⟩
    rw [← gaussTail_eq hp]
    exact gaussTail_anti (hy hy2).2
  · have hp := (nonpos_spec h3).2
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := sqrtPiHalfLo_sound (α := α) hr
    refine ⟨hf, hv.trans ?_⟩
    rw [← gaussTail_zero]
    exact gaussTail_anti ((hy hy2).2.trans hp)
  · exact lo_zLo (gaussTail_nonneg Y)

/-- **Upper bound of the Gaussian tail with relative precision**: `Lo y Y → 0 ≤ Y →
Hi (gaussTailPrecHi y) (gaussTail Y)`. -/
theorem gaussTailPrecHi_sound {y : α × Bool} {Y : ℝ} (hy : Lo y Y) (hY : 0 ≤ Y) :
    Hi (gaussTailPrecHi y) (gaussTail Y) := by
  unfold gaussTailPrecHi
  dsimp only
  split_ifs with h1 h2
  · have hp := (nonneg_spec h1).2
    obtain ⟨f6, -, v6⟩ := leC_spec h2
    have c6 := DirArithModel.le_ofDyadicUp (α := α) 6 0 f6
    have hp6 : 6 ≤ vl y.1 := by norm_num at c6; linarith
    have hpos : 0 < vl y.1 := by linarith
    have he := expNegPrecHi_sound (lo_mul (lo_chk y.1) (lo_chk y.1) hp hp) (mul_nonneg hp hp)
    have hc := hi_div (hi_cUp (α := α) 1 1) (lo_chk y.1) (by norm_num)
    have h := scDownHi_mul_sound _ (hi_mul he hc (by positivity) (by positivity))
      (by positivity)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := h hr
    refine ⟨hf, le_trans ?_ hv⟩
    calc gaussTail Y ≤ gaussTail (vl y.1) := gaussTail_anti (hy hy2).2
      _ ≤ Real.exp (-vl y.1 ^ 2) / (2 * vl y.1) := gaussTail_le_div hpos
      _ = _ := by
        push_cast
        field_simp
  · have hp := (nonneg_spec h1).2
    have h := hi_sub sqrtPiHalfHi_sound (erfIntPrecLoAt_sound y.1 hp)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := h hr
    refine ⟨hf, le_trans ?_ hv⟩
    rw [← gaussTail_eq hp]
    exact gaussTail_anti (hy hy2).2
  · refine sqrtPiHalfHi_sound.mono ?_
    rw [← gaussTail_zero]
    exact gaussTail_anti hY

/-! ## The parity start -/

theorem ipStart_eq (p : ℕ) : ipStart p = 1 ∨ ipStart p = 2 := by
  unfold ipStart
  split_ifs <;> simp

theorem ipStart_add {p : ℕ} (hp : p ≠ 0) : ipStart p + 2 * ipSteps p = p := by
  unfold ipSteps ipStart
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · have hc : (decide (p % 2 = 0) && p != 0) = true := by simp [h, hp]
    simp only [hc, ↓reduceIte]
    omega
  · have hc : (decide (p % 2 = 0) && p != 0) = false := by simp [h]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    omega

/-- The exponent `p₀ + 2n` that the code reaches is `p` itself, or `1` for `p = 0`; in both
cases `Ip` takes the same value. -/
theorem Ip_start (p : ℕ) (U R : ℝ) : Ip (ipStart p + 2 * ipSteps p) U R = Ip p U R := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    rw [Ip_zero_eq_one]
    rfl
  · rw [ipStart_add hp.ne']

/-- The decomposition `Ip q U R = e^{-R²U} A + B Ip p₀ U R` after the start steps of the code,
with `q = p₀ + 2n` and `P = R^q`. -/
theorem Ip_decomp (p : ℕ) {U : ℝ} (hU : 0 < U) (R : ℝ) :
    Ip (ipStart p + 2 * ipSteps p) U R = Real.exp (-(R ^ 2 * U)) *
        (rLoop (1 / U) (R ^ 2) (ipSteps p) (ipStart p) (0, 1, R ^ ipStart p)).1 +
      (rLoop (1 / U) (R ^ 2) (ipSteps p) (ipStart p) (0, 1, R ^ ipStart p)).2.1 *
        Ip (ipStart p) U R ∧
    (rLoop (1 / U) (R ^ 2) (ipSteps p) (ipStart p) (0, 1, R ^ ipStart p)).2.2 =
      R ^ (ipStart p + 2 * ipSteps p) :=
  rLoop_Ip hU (ipStart p) (ipSteps p) (ipStart p) (0, 1, R ^ ipStart p) (by simp) rfl

/-! ## The combinations and the sequences -/

theorem combLo_sound {p0 q : ℕ} {big : Bool} {e : (α × Bool) × ℕ} {v w g : α × Bool}
    {s : St α} {U R : ℝ} {S : ℝ × ℝ × ℝ} (hU : 0 < U) (hR : 0 ≤ R) (hp0 : p0 = 1 ∨ p0 = 2)
    (he : Lo e.1 (2 ^ e.2 * Real.exp (-(R ^ 2 * U)))) (hv : Lo v (1 / U))
    (hbig : big = true → 36 ≤ R ^ 2 * U)
    (hw : big = true → Lo w (1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U)))))
    (hg : p0 = 1 → big = false → Lo g (Ip 1 U R)) (h1 : Lo s.1 S.1) (h2 : Lo s.2.1 S.2.1)
    (n1 : 0 ≤ S.1) (n2 : 0 ≤ S.2.1)
    (hinv : Ip q U R = Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * Ip p0 U R) :
    Lo (combLo p0 big e v w g s) (Ip q U R) := by
  unfold combLo
  split_ifs with h hb
  · have h36 := hbig hb
    have hRpos : 0 < R := by
      rcases hR.lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq] at h36
        norm_num at h36
    have hW : 0 ≤ 1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U))) := by
      have : 1 / (2 * (R ^ 2 * U)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have : 0 ≤ 1 - 1 / (2 * (R ^ 2 * U)) := by linarith
      positivity
    have hA := scDownLo_mul_sound _ (lo_mul he (lo_add h1 (lo_mul h2 (hw hb) n2 hW))
      (by positivity) (by positivity)) (by positivity)
    refine hA.mono ?_
    rw [hinv, h]
    have hI := le_Ip_one hU hRpos
    calc Real.exp (-(R ^ 2 * U)) * (S.1 + S.2.1 * (1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U)))))
        = Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 *
          (Real.exp (-(R ^ 2 * U)) * (1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U))))) := by ring
      _ ≤ Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * Ip 1 U R := by gcongr
  · have hb' : big = false := by simpa using hb
    have hI := Ip_nonneg_of_nonneg 1 U hR
    have hA := scDownLo_mul_sound _ (lo_mul he h1 (by positivity) n1) (by positivity)
    refine (lo_add hA (lo_mul h2 (hg h hb') n2 hI)).mono (le_of_eq ?_)
    rw [hinv, h]
  · have h2' : p0 = 2 := hp0.resolve_left h
    have hA := scDownLo_mul_sound _ (lo_mul he (lo_add h1 (lo_mul h2 hv n2 (by positivity)))
      (by positivity) (by positivity)) (by positivity)
    refine hA.mono (le_of_eq ?_)
    rw [hinv, h2', Ip_two_eq hU]
    ring

theorem combHi_sound {p0 q : ℕ} {big : Bool} {e : (α × Bool) × ℕ} {v w g : α × Bool}
    {s : St α} {U R : ℝ} {S : ℝ × ℝ × ℝ} (hU : 0 < U) (hp0 : p0 = 1 ∨ p0 = 2)
    (he : Hi e.1 (2 ^ e.2 * Real.exp (-(R ^ 2 * U)))) (hv : Hi v (1 / U))
    (hbig : big = true → 0 < R) (hw : Hi w (1 / (U * R)))
    (hg : p0 = 1 → big = false → Hi g (Ip 1 U R)) (h1 : Hi s.1 S.1) (h2 : Hi s.2.1 S.2.1)
    (n1 : 0 ≤ S.1) (n2 : 0 ≤ S.2.1)
    (hinv : Ip q U R = Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * Ip p0 U R) :
    Hi (combHi p0 big e v w g s) (Ip q U R) := by
  unfold combHi
  split_ifs with h hb
  · have hRpos := hbig hb
    have hA := scDownHi_mul_sound _ (hi_mul he (hi_add h1 (hi_mul h2 hw n2 (by positivity)))
      (by positivity) (by positivity)) (by positivity)
    refine hA.mono ?_
    rw [hinv, h]
    have hI := Ip_one_le hU hRpos
    calc Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * Ip 1 U R
        ≤ Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * (Real.exp (-(R ^ 2 * U)) / (U * R)) := by
          gcongr
      _ = _ := by ring
  · have hb' : big = false := by simpa using hb
    have hA := scDownHi_mul_sound _ (hi_mul he h1 (by positivity) n1) (by positivity)
    have hI : 0 ≤ Ip 1 U R := by
      rw [Ip_one_eq hU]
      have := gaussTail_nonneg (Real.sqrt U * R)
      positivity
    refine (hi_add hA (hi_mul h2 (hg h hb') n2 hI)).mono (le_of_eq ?_)
    rw [hinv, h]
  · have h2' : p0 = 2 := hp0.resolve_left h
    have hA := scDownHi_mul_sound _ (hi_mul he (hi_add h1 (hi_mul h2 hv n2 (by positivity)))
      (by positivity) (by positivity)) (by positivity)
    refine hA.mono (le_of_eq ?_)
    rw [hinv, h2', Ip_two_eq hU]
    ring

theorem seqLo_sound {p0 : ℕ} {big : Bool} {e : (α × Bool) × ℕ} {v r2 w g : α × Bool}
    {U R : ℝ} (hU : 0 < U) (hR : 0 ≤ R) (hp0 : p0 = 1 ∨ p0 = 2)
    (he : Lo e.1 (2 ^ e.2 * Real.exp (-(R ^ 2 * U)))) (hv : Lo v (1 / U)) (hr2 : Lo r2 (R ^ 2))
    (hbig : big = true → 36 ≤ R ^ 2 * U)
    (hw : big = true → Lo w (1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U)))))
    (hg : p0 = 1 → big = false → Lo g (Ip 1 U R)) :
    ∀ (n q : ℕ) (s : St α) (S : ℝ × ℝ × ℝ), Lo s.1 S.1 → Lo s.2.1 S.2.1 → Lo s.2.2 S.2.2 →
      0 ≤ S.1 → 0 ≤ S.2.1 → 0 ≤ S.2.2 →
      Ip q U R = Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * Ip p0 U R → S.2.2 = R ^ q →
      ∀ (j : ℕ) (b : α × Bool), (seqLo p0 big e v r2 w g n q s)[j]? = some b →
        Lo b (Ip (q + 2 * j) U R) := by
  intro n
  induction n with
  | zero =>
    intro q s S h1 h2 _ n1 n2 _ hinv _ j b hb
    cases j with
    | zero =>
      simp only [seqLo, List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simpa using combLo_sound hU hR hp0 he hv hbig hw hg h1 h2 n1 n2 hinv
    | succ j => simp [seqLo] at hb
  | succ n ih =>
    intro q s S h1 h2 h3 n1 n2 n3 hinv hP j b hb
    cases j with
    | zero =>
      simp only [seqLo, List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simpa using combLo_sound hU hR hp0 he hv hbig hw hg h1 h2 n1 n2 hinv
    | succ j =>
      simp only [seqLo, List.getElem?_cons_succ] at hb
      have hs := coefLo_sound hv hr2 (by positivity) (by positivity) 1 q s S h1 h2 h3 n1 n2 n3
      have hn := rLoop_nonneg (V := 1 / U) (R2 := R ^ 2) (by positivity) (by positivity) 1 q S
        n1 n2 n3
      have hI := rLoop_Ip hU p0 1 q S hinv hP
      have := ih (q + 2) _ _ hs.1 hs.2.1 hs.2.2 hn.1 hn.2.1 hn.2.2 hI.1 hI.2 j b hb
      have hq : q + 2 + 2 * j = q + 2 * (j + 1) := by ring
      rwa [hq] at this

theorem seqHi_sound {p0 : ℕ} {big : Bool} {e : (α × Bool) × ℕ} {v r2 w g : α × Bool}
    {U R : ℝ} (hU : 0 < U) (hp0 : p0 = 1 ∨ p0 = 2)
    (he : Hi e.1 (2 ^ e.2 * Real.exp (-(R ^ 2 * U)))) (hv : Hi v (1 / U)) (hr2 : Hi r2 (R ^ 2))
    (hbig : big = true → 0 < R) (hw : Hi w (1 / (U * R)))
    (hg : p0 = 1 → big = false → Hi g (Ip 1 U R)) :
    ∀ (n q : ℕ) (s : St α) (S : ℝ × ℝ × ℝ), Hi s.1 S.1 → Hi s.2.1 S.2.1 → Hi s.2.2 S.2.2 →
      0 ≤ S.1 → 0 ≤ S.2.1 → 0 ≤ S.2.2 →
      Ip q U R = Real.exp (-(R ^ 2 * U)) * S.1 + S.2.1 * Ip p0 U R → S.2.2 = R ^ q →
      ∀ (j : ℕ) (b : α × Bool), (seqHi p0 big e v r2 w g n q s)[j]? = some b →
        Hi b (Ip (q + 2 * j) U R) := by
  intro n
  induction n with
  | zero =>
    intro q s S h1 h2 _ n1 n2 _ hinv _ j b hb
    cases j with
    | zero =>
      simp only [seqHi, List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simpa using combHi_sound hU hp0 he hv hbig hw hg h1 h2 n1 n2 hinv
    | succ j => simp [seqHi] at hb
  | succ n ih =>
    intro q s S h1 h2 h3 n1 n2 n3 hinv hP j b hb
    cases j with
    | zero =>
      simp only [seqHi, List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simpa using combHi_sound hU hp0 he hv hbig hw hg h1 h2 n1 n2 hinv
    | succ j =>
      simp only [seqHi, List.getElem?_cons_succ] at hb
      have hs := coefHi_sound hv hr2 (by positivity) (by positivity) 1 q s S h1 h2 h3 n1 n2 n3
      have hn := rLoop_nonneg (V := 1 / U) (R2 := R ^ 2) (by positivity) (by positivity) 1 q S
        n1 n2 n3
      have hI := rLoop_Ip hU p0 1 q S hinv hP
      have := ih (q + 2) _ _ hs.1 hs.2.1 hs.2.2 hn.1 hn.2.1 hn.2.2 hI.1 hI.2 j b hb
      have hq : q + 2 + 2 * j = q + 2 * (j + 1) := by ring
      rwa [hq] at this

/-! ## The size integrals at a point -/

theorem ipSeqLoAt_sound (p n : ℕ) {u r : α} (hu : 0 < vl u) (hr : 0 ≤ vl r) :
    ∀ (j : ℕ) (b : α × Bool), (ipSeqLoAt p n u r)[j]? = some b →
      Lo b (Ip (ipStart p + 2 * ipSteps p + 2 * j) (vl u) (vl r)) := by
  set U := vl u with hUdef
  set R := vl r with hRdef
  have hv : Lo (divLo (cDn 1 0) (chk u)) (1 / U) := by
    have := lo_div (lo_cDn (α := α) 1 0) (hi_chk u) (by norm_num) hu
    exact this.mono (le_of_eq (by norm_num [hUdef]))
  have hr2 : Lo (mulLo (chk r) (chk r)) (R ^ 2) := by
    have := lo_mul (lo_chk r) (lo_chk r) hr hr
    exact this.mono (le_of_eq (by ring))
  have hxl := lo_mul hr2 (lo_chk u) (by positivity) hu.le
  have he := expNegPrecLo_sound (hi_mul (hi_mul (hi_chk r) (hi_chk r) hr hr) (hi_chk u)
    (by positivity) hu.le)
  have hx : R * R * U = R ^ 2 * U := by ring
  rw [hx] at he
  have hbig : ((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
      leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1) = true →
      36 ≤ R ^ 2 * U := by
    intro h36
    simp only [Bool.and_eq_true] at h36
    obtain ⟨hx2, h36⟩ := h36
    obtain ⟨f36, -, v36⟩ := leC_spec h36
    have c36 := DirArithModel.le_ofDyadicUp (α := α) 36 0 f36
    have := (hxl hx2).2
    norm_num at c36
    linarith
  have hw : ((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
      leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1) = true →
      Lo (mulLo (divLo (cDn 1 0) (mulHi (chk u) (chk r)))
        (subLo (cDn 1 0) (divHi (cUp 1 1) (mulLo (mulLo (chk r) (chk r)) (chk u)))))
        (1 / (U * R) * (1 - 1 / (2 * (R ^ 2 * U)))) := by
    intro hb
    have h36 := hbig hb
    have hRpos : 0 < R := by
      rcases hr.lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq] at h36
        norm_num at h36
    have ha := lo_div (lo_cDn (α := α) 1 0) (hi_mul (hi_chk u) (hi_chk r) hu.le hr)
      (by norm_num) (by positivity)
    have hb' := lo_sub (lo_cDn (α := α) 1 0) (hi_div (hi_cUp (α := α) 1 1) hxl (by norm_num))
    have hq : 0 ≤ ((1 : Int) : ℝ) / 2 ^ 0 - ((1 : Int) : ℝ) / 2 ^ 1 / (R ^ 2 * U) := by
      have : ((1 : Int) : ℝ) / 2 ^ 1 / (R ^ 2 * U) ≤ 1 := by
        rw [div_le_one (by positivity)]
        norm_num
        linarith
      norm_num at this ⊢
      linarith
    refine (lo_mul ha hb' (by positivity) (by rw [← hUdef]; exact hq)).mono (le_of_eq ?_)
    rw [← hUdef, ← hRdef]
    push_cast
    field_simp
  have hg : ipStart p = 1 → ((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
      leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1) = false →
      Lo (if (ipStart p == 1 && !((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
        leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1)) then
        mulLo (divLo (cDn 2 0) (sqrtHi (chk u)))
          (gaussTailPrecLo (mulHi (sqrtHi (chk u)) (chk r)))
        else zLo) (Ip 1 U R) := by
    intro h hb0
    rw [hb0, h]
    simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    have hc := lo_div (lo_cDn (α := α) 2 0) (hi_sqrt (hi_chk u) hu.le) (by norm_num)
      (Real.sqrt_pos.mpr hu)
    have hgt := gaussTailPrecLo_sound (hi_mul (hi_sqrt (hi_chk u) hu.le) (hi_chk r)
      (Real.sqrt_nonneg _) hr)
    refine (lo_mul hc hgt (by positivity) (gaussTail_nonneg _)).mono (le_of_eq ?_)
    rw [Ip_one_eq hu]
    push_cast
    ring
  have hP : Lo (if ipStart p = 1 then chk r else mulLo (chk r) (chk r)) (R ^ ipStart p) := by
    rcases ipStart_eq p with h | h
    · simp only [h, ↓reduceIte, pow_one]
      exact lo_chk r
    · simp only [h, OfNat.ofNat_ne_one, ↓reduceIte]
      exact hr2
  have hs := coefLo_sound hv hr2 (by positivity) (by positivity) (ipSteps p) (ipStart p)
    (zLo, cDn 1 0, if ipStart p = 1 then chk r else mulLo (chk r) (chk r)) (0, 1, R ^ ipStart p)
    (lo_zLo le_rfl) ((lo_cDn (α := α) 1 0).mono (by norm_num)) hP le_rfl zero_le_one
    (by positivity)
  have hn := rLoop_nonneg (V := 1 / U) (R2 := R ^ 2) (by positivity) (by positivity)
    (ipSteps p) (ipStart p) (0, 1, R ^ ipStart p) le_rfl zero_le_one (by positivity)
  have hdec := Ip_decomp p hu R
  exact seqLo_sound hu hr (ipStart_eq p) he hv hr2 hbig hw hg n _ _ _ hs.1 hs.2.1 hs.2.2
    hn.1 hn.2.1 hn.2.2 hdec.1 hdec.2

omit [DirArithModel α] in
theorem ipSeqHiAt_flag {p n j : ℕ} {u r : α} {b : α × Bool} (hb : (ipSeqHiAt p n u r)[j]? = some b)
    (hf : b.2 = true) : pos u = true ∧ nonneg r = true := by
  unfold ipSeqHiAt at hb
  split_ifs at hb with h
  · simpa only [Bool.and_eq_true] using h
  · rw [List.getElem?_replicate] at hb
    split_ifs at hb
    simp only [Option.some.injEq] at hb
    subst hb
    simp at hf

theorem ipSeqHiAt_sound (p n : ℕ) (u r : α) :
    ∀ (j : ℕ) (b : α × Bool), (ipSeqHiAt p n u r)[j]? = some b →
      Hi b (Ip (ipStart p + 2 * ipSteps p + 2 * j) (vl u) (vl r)) := by
  intro j b hb hflag
  obtain ⟨hpu, hnr⟩ := ipSeqHiAt_flag hb hflag
  have hu := (pos_spec hpu).2
  have hr := (nonneg_spec hnr).2
  revert hflag
  refine (?_ : Hi b _)
  unfold ipSeqHiAt at hb
  simp only [hpu, hnr, Bool.and_self, ↓reduceIte] at hb
  set U := vl u with hUdef
  set R := vl r with hRdef
  have hv : Hi (divHi (cUp 1 0) (chk u)) (1 / U) := by
    have := hi_div (hi_cUp (α := α) 1 0) (lo_chk u) (by norm_num)
    exact this.mono (le_of_eq (by norm_num [hUdef]))
  have hr2 : Hi (mulHi (chk r) (chk r)) (R ^ 2) := by
    have := hi_mul (hi_chk r) (hi_chk r) hr hr
    exact this.mono (le_of_eq (by ring))
  have hxl := lo_mul (lo_mul (lo_chk r) (lo_chk r) hr hr) (lo_chk u) (by positivity) hu.le
  have hx : R * R * U = R ^ 2 * U := by ring
  rw [hx] at hxl
  have he := expNegPrecHi_sound hxl (by positivity)
  have hbig : ((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
      leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1) = true →
      0 < R := by
    intro h36
    simp only [Bool.and_eq_true] at h36
    obtain ⟨hx2, h36⟩ := h36
    obtain ⟨f36, -, v36⟩ := leC_spec h36
    have c36 := DirArithModel.le_ofDyadicUp (α := α) 36 0 f36
    have hX36 : (36 : ℝ) ≤ R ^ 2 * U := by
      have := (hxl hx2).2
      norm_num at c36
      linarith
    rcases hr.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq] at hX36
      norm_num at hX36
  have hw : Hi (divHi (cUp 1 0) (mulLo (chk u) (chk r))) (1 / (U * R)) := by
    have := hi_div (hi_cUp (α := α) 1 0) (lo_mul (lo_chk u) (lo_chk r) hu.le hr) (by norm_num)
    exact this.mono (le_of_eq (by norm_num [hUdef, hRdef]))
  have hg : ipStart p = 1 → ((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
      leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1) = false →
      Hi (if (ipStart p == 1 && !((mulLo (mulLo (chk r) (chk r)) (chk u)).2 &&
        leC (DirArith.ofDyadicUp 36 0) (mulLo (mulLo (chk r) (chk r)) (chk u)).1)) then
        mulHi (divHi (cUp 2 0) (sqrtLo (chk u)))
          (gaussTailPrecHi (mulLo (sqrtLo (chk u)) (chk r)))
        else zHi) (Ip 1 U R) := by
    intro h hb0
    rw [hb0, h]
    simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    have hc := hi_div (hi_cUp (α := α) 2 0) (lo_sqrt (lo_chk u)) (by norm_num)
    have hgt := gaussTailPrecHi_sound (lo_mul (lo_sqrt (lo_chk u)) (lo_chk r)
      (Real.sqrt_nonneg _) hr) (by positivity)
    refine (hi_mul hc hgt (by positivity) (gaussTail_nonneg _)).mono (le_of_eq ?_)
    rw [Ip_one_eq hu]
    push_cast
    ring
  have hP : Hi (if ipStart p = 1 then chk r else mulHi (chk r) (chk r)) (R ^ ipStart p) := by
    rcases ipStart_eq p with h | h
    · simp only [h, ↓reduceIte, pow_one]
      exact hi_chk r
    · simp only [h, OfNat.ofNat_ne_one, ↓reduceIte]
      exact hr2
  have hs := coefHi_sound hv hr2 (by positivity) (by positivity) (ipSteps p) (ipStart p)
    (zHi, cUp 1 0, if ipStart p = 1 then chk r else mulHi (chk r) (chk r)) (0, 1, R ^ ipStart p)
    (hi_zHi le_rfl) ((hi_cUp (α := α) 1 0).mono (by norm_num)) hP le_rfl zero_le_one
    (by positivity)
  have hn := rLoop_nonneg (V := 1 / U) (R2 := R ^ 2) (by positivity) (by positivity)
    (ipSteps p) (ipStart p) (0, 1, R ^ ipStart p) le_rfl zero_le_one (by positivity)
  have hdec := Ip_decomp p hu R
  exact seqHi_sound hu (ipStart_eq p) he hv hr2 hbig hw hg n _ _ _ hs.1 hs.2.1 hs.2.2 hn.1
    hn.2.1 hn.2.2 hdec.1 hdec.2 j b hb

theorem ipLoAt_sound (p : ℕ) {u r : α} (hu : 0 < vl u) (hr : 0 ≤ vl r) :
    Lo (ipLoAt p u r) (Ip p (vl u) (vl r)) := by
  have h := ipSeqLoAt_sound p 0 hu hr 0 (ipLoAt p u r)
    (by simp [ipLoAt, ipSeqLoAt, seqLo])
  rwa [Nat.mul_zero, Nat.add_zero, Ip_start] at h

omit [DirArithModel α] in
theorem ipHiAt_flag (p : ℕ) {u r : α} (h : (ipHiAt p u r).2 = true) :
    pos u = true ∧ nonneg r = true := by
  have hb : (ipSeqHiAt p 0 u r)[0]? = some (ipHiAt p u r) := by
    unfold ipHiAt ipSeqHiAt
    split_ifs <;> simp [seqHi]
  exact ipSeqHiAt_flag hb h

theorem ipHiAt_sound (p : ℕ) (u r : α) : Hi (ipHiAt p u r) (Ip p (vl u) (vl r)) := by
  have hb : (ipSeqHiAt p 0 u r)[0]? = some (ipHiAt p u r) := by
    unfold ipHiAt ipSeqHiAt
    split_ifs <;> simp [seqHi]
  have h := ipSeqHiAt_sound p 0 u r 0 (ipHiAt p u r) hb
  rwa [Nat.mul_zero, Nat.add_zero, Ip_start] at h

/-! ## The size integrals -/

/-- **Lower bound of `Ip p U R`**: `Hi u U → Hi r R → 0 < U → 0 ≤ R →
Lo (ipLo p u r) (Ip p U R)`. -/
theorem ipLo_sound (p : ℕ) {u r : α × Bool} {U R : ℝ} (hu : Hi u U) (hr : Hi r R) (hU : 0 < U)
    (hR : 0 ≤ R) : Lo (ipLo p u r) (Ip p U R) := by
  unfold ipLo
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    have hpu := (pos_spec h.1).2
    have hnr := (nonneg_spec h.2).2
    have hA := ipLoAt_sound p hpu hnr
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨hu2, hr2⟩, hres⟩ := hflag
    obtain ⟨hf, hv⟩ := hA hres
    exact ⟨hf, hv.trans (Ip_anti_UR p hU (hu hu2).2 hR (hr hr2).2)⟩
  · exact lo_zLo (Ip_nonneg_of_nonneg p U hR)

/-- **Upper bound of `Ip p U R`**: `Lo u U → Lo r R → Hi (ipHi p u r) (Ip p U R)` (the flag is
`false` unless `val u > 0` and `val r ≥ 0` are confirmed). -/
theorem ipHi_sound (p : ℕ) {u r : α × Bool} {U R : ℝ} (hu : Lo u U) (hr : Lo r R) :
    Hi (ipHi p u r) (Ip p U R) := by
  intro hflag
  simp only [ipHi, withFlag, Bool.and_eq_true] at hflag
  obtain ⟨⟨hu2, hr2⟩, hres⟩ := hflag
  obtain ⟨hpu, hnr⟩ := ipHiAt_flag p hres
  have hpu' := (pos_spec hpu).2
  have hnr' := (nonneg_spec hnr).2
  obtain ⟨hf, hv⟩ := ipHiAt_sound p u.1 r.1 hres
  exact ⟨hf, le_trans (Ip_anti_UR p hpu' (hu hu2).2 hnr' (hr hr2).2) hv⟩

omit [DirArithModel α] in
theorem ipHi_flag (p : ℕ) {u r : α × Bool} (h : (ipHi p u r).2 = true) :
    u.2 = true ∧ r.2 = true ∧ pos u.1 = true ∧ nonneg r.1 = true := by
  simp only [ipHi, withFlag, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, ipHiAt_flag p h.2⟩

/-- **Lower bounds of `Ip (p + 2j) U R`, `j ≤ n`**: for `p ≥ 1`, `Hi u U → Hi r R → 0 < U →
0 ≤ R →` every entry `b` at the place `j` of `ipSeqLo p n u r` is a lower bound of
`Ip (p + 2j) U R`. -/
theorem ipSeqLo_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {u r : α × Bool} {U R : ℝ} (hu : Hi u U)
    (hr : Hi r R) (hU : 0 < U) (hR : 0 ≤ R) :
    ∀ (j : ℕ) (b : α × Bool), (ipSeqLo p n u r)[j]? = some b → Lo b (Ip (p + 2 * j) U R) := by
  intro j b hb
  unfold ipSeqLo at hb
  split_ifs at hb with h
  · simp only [Bool.and_eq_true] at h
    have hpu := (pos_spec h.1).2
    have hnr := (nonneg_spec h.2).2
    rw [List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hA := ipSeqLoAt_sound p n hpu hnr j b0 hb0
    rw [ipStart_add hp] at hA
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨hu2, hr2⟩, hres⟩ := hflag
    obtain ⟨hf, hv⟩ := hA hres
    exact ⟨hf, hv.trans (Ip_anti_UR _ hU (hu hu2).2 hR (hr hr2).2)⟩
  · rw [List.getElem?_replicate] at hb
    split_ifs at hb
    simp only [Option.some.injEq] at hb
    subst hb
    exact lo_zLo (Ip_nonneg_of_nonneg _ U hR)

omit [DirArithModel α] in
theorem ipSeqHi_flag {p n j : ℕ} {u r : α × Bool} {b : α × Bool}
    (hb : (ipSeqHi p n u r)[j]? = some b) (hf : b.2 = true) :
    u.2 = true ∧ r.2 = true ∧ pos u.1 = true ∧ nonneg r.1 = true := by
  unfold ipSeqHi at hb
  rw [List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  simp only [withFlag, Bool.and_eq_true] at hf
  exact ⟨hf.1.1, hf.1.2, ipSeqHiAt_flag hb0 hf.2⟩

/-- **Upper bounds of `Ip (p + 2j) U R`, `j ≤ n`**: for `p ≥ 1`, `Lo u U → Lo r R →` every entry
`b` at the place `j` of `ipSeqHi p n u r` is an upper bound of `Ip (p + 2j) U R`. -/
theorem ipSeqHi_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {u r : α × Bool} {U R : ℝ} (hu : Lo u U)
    (hr : Lo r R) :
    ∀ (j : ℕ) (b : α × Bool), (ipSeqHi p n u r)[j]? = some b → Hi b (Ip (p + 2 * j) U R) := by
  intro j b hb hflag
  obtain ⟨hu2, hr2, hpu, hnr⟩ := ipSeqHi_flag hb hflag
  have hpu' := (pos_spec hpu).2
  have hnr' := (nonneg_spec hnr).2
  unfold ipSeqHi at hb
  rw [List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  have hA := ipSeqHiAt_sound p n u.1 r.1 j b0 hb0
  rw [ipStart_add hp] at hA
  simp only [withFlag, Bool.and_eq_true] at hflag
  obtain ⟨hf, hv⟩ := hA hflag.2
  exact ⟨hf, le_trans (Ip_anti_UR _ hpu' (hu hu2).2 hnr' (hr hr2).2) hv⟩

/-! ## The bins of `M̄` -/

/-- **Lower bound of a bin**: `Hi u U → Hi dlo D' → Lo dhi D'' → 0 < U → 0 ≤ D' → D' ≤ D'' →
Lo (ipBinLo p u dlo dhi) (IpBin p U D' (some D''))`. -/
theorem ipBinLo_sound (p : ℕ) {u dlo dhi : α × Bool} {U Dlo Dhi : ℝ} (hu : Hi u U)
    (hlo : Hi dlo Dlo) (hhi : Lo dhi Dhi) (hU : 0 < U) (hD : 0 ≤ Dlo) (hDD : Dlo ≤ Dhi) :
    Lo (ipBinLo p u dlo dhi) (IpBin p U Dlo (some Dhi)) := by
  intro hflag
  have hH : (ipHi p u dhi).2 = true := by
    simp only [ipBinLo, subLo, addLo, negB, Bool.and_eq_true] at hflag
    exact hflag.1.2
  obtain ⟨fu, hUU⟩ := hu (ipHi_flag p hH).1
  have hU' : 0 < vl u.1 := hU.trans_le hUU
  have h := lo_sub (ipLo_sound p (fun _ => ⟨fu, le_rfl⟩) hlo hU' hD)
    (ipHi_sound p (fun _ => ⟨fu, le_rfl⟩) hhi)
  obtain ⟨hf, hv⟩ := h hflag
  refine ⟨hf, hv.trans ?_⟩
  rw [← IpBin_some]
  exact IpBin_anti p hU hUU hD hDD

/-- **Upper bound of a bin**: `Lo u U → Lo dlo D' → Hi dhi D'' → 0 ≤ D' → D' ≤ D'' →
Hi (ipBinHi p u dlo dhi) (IpBin p U D' (some D''))`. -/
theorem ipBinHi_sound (p : ℕ) {u dlo dhi : α × Bool} {U Dlo Dhi : ℝ} (hu : Lo u U)
    (hlo : Lo dlo Dlo) (hhi : Hi dhi Dhi) (hD : 0 ≤ Dlo) (hDD : Dlo ≤ Dhi) :
    Hi (ipBinHi p u dlo dhi) (IpBin p U Dlo (some Dhi)) := by
  intro hflag
  have hH : (ipHi p u dlo).2 = true := by
    simp only [ipBinHi, subHi, addHi, negB, Bool.and_eq_true] at hflag
    exact hflag.1.1
  obtain ⟨hu2, -, hpu, -⟩ := ipHi_flag p hH
  obtain ⟨fu, hUU⟩ := hu hu2
  have hpos := (pos_spec hpu).2
  have h := hi_sub (ipHi_sound p (fun _ => ⟨fu, le_rfl⟩) hlo)
    (ipLo_sound p (fun _ => ⟨fu, le_rfl⟩) hhi hpos (hD.trans hDD))
  obtain ⟨hf, hv⟩ := h hflag
  refine ⟨hf, le_trans ?_ hv⟩
  rw [← IpBin_some]
  exact IpBin_anti p hpos hUU hD hDD

/-- **Lower bound of a bin with an optional upper edge** (`none` is the edge `∞`,
`I_p(U, ∞) = 0`): the edges are related by `Option.Rel Lo`. -/
theorem ipBinOptLo_sound (p : ℕ) {u dlo : α × Bool} {dhi : Option (α × Bool)} {U Dlo : ℝ}
    {Dhi : Option ℝ} (hu : Hi u U) (hlo : Hi dlo Dlo) (hhi : Option.Rel Lo dhi Dhi)
    (hU : 0 < U) (hD : 0 ≤ Dlo) (hDD : ∀ D ∈ Dhi, Dlo ≤ D) :
    Lo (ipBinOptLo p u dlo dhi) (IpBin p U Dlo Dhi) := by
  cases hhi with
  | none =>
    rw [IpBin_none]
    exact ipLo_sound p hu hlo hU hD
  | some h => exact ipBinLo_sound p hu hlo h hU hD (hDD _ rfl)

/-- **Upper bound of a bin with an optional upper edge**. -/
theorem ipBinOptHi_sound (p : ℕ) {u dlo : α × Bool} {dhi : Option (α × Bool)} {U Dlo : ℝ}
    {Dhi : Option ℝ} (hu : Lo u U) (hlo : Lo dlo Dlo) (hhi : Option.Rel Hi dhi Dhi)
    (hD : 0 ≤ Dlo) (hDD : ∀ D ∈ Dhi, Dlo ≤ D) :
    Hi (ipBinOptHi p u dlo dhi) (IpBin p U Dlo Dhi) := by
  cases hhi with
  | none =>
    rw [IpBin_none]
    exact ipHi_sound p hu hlo
  | some h => exact ipBinHi_sound p hu hlo h hD (hDD _ rfl)

/-- **Lower bounds of the bins `IpBin (p + 2j) U D' (some D'')`, `j ≤ n`** (`p ≥ 1`). -/
theorem ipBinSeqLo_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {u dlo dhi : α × Bool} {U Dlo Dhi : ℝ}
    (hu : Hi u U) (hlo : Hi dlo Dlo) (hhi : Lo dhi Dhi) (hU : 0 < U) (hD : 0 ≤ Dlo)
    (hDD : Dlo ≤ Dhi) :
    ∀ (j : ℕ) (b : α × Bool), (ipBinSeqLo p n u dlo dhi)[j]? = some b →
      Lo b (IpBin (p + 2 * j) U Dlo (some Dhi)) := by
  intro j b hb hflag
  unfold ipBinSeqLo at hb
  rw [List.getElem?_zipWith_eq_some] at hb
  obtain ⟨x, y, hx, hy, rfl⟩ := hb
  have hH : y.2 = true := by
    simp only [subLo, addLo, negB, Bool.and_eq_true] at hflag
    exact hflag.1.2
  obtain ⟨fu, hUU⟩ := hu (ipSeqHi_flag hy hH).1
  have hU' : 0 < vl u.1 := hU.trans_le hUU
  have h := lo_sub (ipSeqLo_sound hp n (fun _ => ⟨fu, le_rfl⟩) hlo hU' hD j x hx)
    (ipSeqHi_sound hp n (fun _ => ⟨fu, le_rfl⟩) hhi j y hy)
  obtain ⟨hf, hv⟩ := h hflag
  refine ⟨hf, hv.trans ?_⟩
  rw [← IpBin_some]
  exact IpBin_anti _ hU hUU hD hDD

/-- **Upper bounds of the bins `IpBin (p + 2j) U D' (some D'')`, `j ≤ n`** (`p ≥ 1`). -/
theorem ipBinSeqHi_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {u dlo dhi : α × Bool} {U Dlo Dhi : ℝ}
    (hu : Lo u U) (hlo : Lo dlo Dlo) (hhi : Hi dhi Dhi) (hD : 0 ≤ Dlo) (hDD : Dlo ≤ Dhi) :
    ∀ (j : ℕ) (b : α × Bool), (ipBinSeqHi p n u dlo dhi)[j]? = some b →
      Hi b (IpBin (p + 2 * j) U Dlo (some Dhi)) := by
  intro j b hb hflag
  unfold ipBinSeqHi at hb
  rw [List.getElem?_zipWith_eq_some] at hb
  obtain ⟨x, y, hx, hy, rfl⟩ := hb
  have hH : x.2 = true := by
    simp only [subHi, addHi, negB, Bool.and_eq_true] at hflag
    exact hflag.1.1
  obtain ⟨hu2, -, hpu, -⟩ := ipSeqHi_flag hx hH
  obtain ⟨fu, hUU⟩ := hu hu2
  have hpos := (pos_spec hpu).2
  have h := hi_sub (ipSeqHi_sound hp n (fun _ => ⟨fu, le_rfl⟩) hlo j x hx)
    (ipSeqLo_sound hp n (fun _ => ⟨fu, le_rfl⟩) hhi hpos (hD.trans hDD) j y hy)
  obtain ⟨hf, hv⟩ := h hflag
  refine ⟨hf, le_trans ?_ hv⟩
  rw [← IpBin_some]
  exact IpBin_anti _ hpos hUU hD hDD

/-- Lower bounds of the bins with an optional upper edge. -/
theorem ipBinSeqOptLo_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {u dlo : α × Bool}
    {dhi : Option (α × Bool)} {U Dlo : ℝ} {Dhi : Option ℝ} (hu : Hi u U) (hlo : Hi dlo Dlo)
    (hhi : Option.Rel Lo dhi Dhi) (hU : 0 < U) (hD : 0 ≤ Dlo) (hDD : ∀ D ∈ Dhi, Dlo ≤ D) :
    ∀ (j : ℕ) (b : α × Bool), (ipBinSeqOptLo p n u dlo dhi)[j]? = some b →
      Lo b (IpBin (p + 2 * j) U Dlo Dhi) := by
  cases hhi with
  | none =>
    intro j b hb
    rw [IpBin_none]
    exact ipSeqLo_sound hp n hu hlo hU hD j b hb
  | some h => exact ipBinSeqLo_sound hp n hu hlo h hU hD (hDD _ rfl)

/-- Upper bounds of the bins with an optional upper edge. -/
theorem ipBinSeqOptHi_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {u dlo : α × Bool}
    {dhi : Option (α × Bool)} {U Dlo : ℝ} {Dhi : Option ℝ} (hu : Lo u U) (hlo : Lo dlo Dlo)
    (hhi : Option.Rel Hi dhi Dhi) (hD : 0 ≤ Dlo) (hDD : ∀ D ∈ Dhi, Dlo ≤ D) :
    ∀ (j : ℕ) (b : α × Bool), (ipBinSeqOptHi p n u dlo dhi)[j]? = some b →
      Hi b (IpBin (p + 2 * j) U Dlo Dhi) := by
  cases hhi with
  | none =>
    intro j b hb
    rw [IpBin_none]
    exact ipSeqHi_sound hp n hu hlo j b hb
  | some h => exact ipBinSeqHi_sound hp n hu hlo h hD (hDD _ rfl)

/-! ## The incomplete gamma functions -/

/-- **Lower bound of `Γ(p/2, X) = Ip p 1 (√X)`**: `Hi x X → 0 ≤ X → Lo (gammaLo p x)
(Ip p 1 (√X))`. -/
theorem gammaLo_sound (p : ℕ) {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gammaLo p x) (Ip p 1 (Real.sqrt X)) :=
  ipLo_sound p ((hi_cUp (α := α) 1 0).mono (by norm_num)) (hi_sqrt hx hX) one_pos
    (Real.sqrt_nonneg X)

/-- **Upper bound of `Γ(p/2, X) = Ip p 1 (√X)`**: `Lo x X → Hi (gammaHi p x) (Ip p 1 (√X))`. -/
theorem gammaHi_sound (p : ℕ) {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    Hi (gammaHi p x) (Ip p 1 (Real.sqrt X)) :=
  ipHi_sound p ((lo_cDn (α := α) 1 0).mono (by norm_num)) (lo_sqrt hx)

/-- Lower bounds of `Γ(p/2 + j, X) = Ip (p + 2j) 1 (√X)`, `j ≤ n` (`p ≥ 1`). -/
theorem gammaSeqLo_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {x : α × Bool} {X : ℝ} (hx : Hi x X)
    (hX : 0 ≤ X) :
    ∀ (j : ℕ) (b : α × Bool), (gammaSeqLo p n x)[j]? = some b →
      Lo b (Ip (p + 2 * j) 1 (Real.sqrt X)) :=
  ipSeqLo_sound hp n ((hi_cUp (α := α) 1 0).mono (by norm_num)) (hi_sqrt hx hX) one_pos
    (Real.sqrt_nonneg X)

/-- Upper bounds of `Γ(p/2 + j, X) = Ip (p + 2j) 1 (√X)`, `j ≤ n` (`p ≥ 1`). -/
theorem gammaSeqHi_sound {p : ℕ} (hp : p ≠ 0) (n : ℕ) {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    ∀ (j : ℕ) (b : α × Bool), (gammaSeqHi p n x)[j]? = some b →
      Hi b (Ip (p + 2 * j) 1 (Real.sqrt X)) :=
  ipSeqHi_sound hp n ((lo_cDn (α := α) 1 0).mono (by norm_num)) (lo_sqrt hx)

theorem gamma72Lo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gamma72Lo x) (Ip 7 1 (Real.sqrt X)) := gammaLo_sound 7 hx hX

theorem gamma72Hi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    Hi (gamma72Hi x) (Ip 7 1 (Real.sqrt X)) := gammaHi_sound 7 hx

theorem gamma92Lo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gamma92Lo x) (Ip 9 1 (Real.sqrt X)) := gammaLo_sound 9 hx hX

theorem gamma92Hi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    Hi (gamma92Hi x) (Ip 9 1 (Real.sqrt X)) := gammaHi_sound 9 hx

theorem gamma112Lo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gamma112Lo x) (Ip 11 1 (Real.sqrt X)) := gammaLo_sound 11 hx hX

theorem gamma112Hi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    Hi (gamma112Hi x) (Ip 11 1 (Real.sqrt X)) := gammaHi_sound 11 hx

theorem gammaHalfLo_sound (n : ℕ) {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gammaHalfLo n x) (Ip (2 * n + 7) 1 (Real.sqrt X)) := gammaLo_sound _ hx hX

theorem gammaHalfHi_sound (n : ℕ) {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    Hi (gammaHalfHi n x) (Ip (2 * n + 7) 1 (Real.sqrt X)) := gammaHi_sound _ hx

/-- **Lower bound of `Γ(3, X) = (X² + 2X + 2) e^{-X}`** (paper:2699). -/
theorem gamma3Lo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gamma3Lo x) ((X ^ 2 + 2 * X + 2) * Real.exp (-X)) := by
  rw [← Ip_six_one_sqrt hX]
  exact gammaLo_sound 6 hx hX

/-- **Upper bound of `Γ(3, X) = (X² + 2X + 2) e^{-X}`** (paper:2699). -/
theorem gamma3Hi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) (hX : 0 ≤ X) :
    Hi (gamma3Hi x) ((X ^ 2 + 2 * X + 2) * Real.exp (-X)) := by
  rw [← Ip_six_one_sqrt hX]
  exact gammaHi_sound 6 hx

end Gamma

end TSPConstant
