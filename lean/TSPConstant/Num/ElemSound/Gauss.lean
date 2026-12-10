/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Num.ElemSound.GaussReal
import TSPCheck.Elem.Gauss

/-!
# Soundness of the enclosures of the Gaussian tail, erfc, `Θ`, `I_5` and `Γ(5/2, ·)`

Helper module of WP-N2a (BLUEPRINT.md Section 5.6) for the code of `TSPCheck/Elem/Gauss.lean`
(Appendix A of the paper, paragraphs "Error function" and "Incomplete gamma function",
paper:4212-4234; `Θ` of (5.2) and the size integral `I(U, r₀)` of (6.4)), from the real analysis
of `TSPConstant/Num/ElemSound/GaussReal.lean`.

Main results, for every model of a `DirArith` instance:
* `gaussTailLo_sound : Hi y Y → Lo (gaussTailLo y) (gaussTail Y)`,
  `gaussTailHi_sound : Lo y Y → 0 ≤ Y → Hi (gaussTailHi y) (gaussTail Y)`;
* `erfcLo_sound : Hi y Y → Lo (erfcLo y) (erfc Y)`,
  `erfcHi_sound : Lo y Y → 0 ≤ Y → Hi (erfcHi y) (erfc Y)`;
* `thetaLo_sound : Hi a A → Lo (thetaLo a) (Theta A)`,
  `thetaHi_sound : Lo a A → 0 ≤ A → Hi (thetaHi a) (Theta A)`;
* `ip5Lo_sound : Hi u U → Hi r R → 0 < U → Lo (ip5Lo u r) (Ip 5 U R)`,
  `ip5Hi_sound : Lo u U → Lo r R → Hi (ip5Hi u r) (Ip 5 U R)`;
* `gamma52Lo_sound : Hi x X → 0 ≤ X → Lo (gamma52Lo x) (Ip 5 1 (√X))`,
  `gamma52Hi_sound : Lo x X → Hi (gamma52Hi x) (Ip 5 1 (√X))`, where
  `Ip 5 1 (√X) = Γ(5/2, X)`.
-/

namespace TSPConstant

namespace Elem

open TSPCheck TSPCheck.Elem WP_N2a

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

theorem sqrtPiHalfLo_sound : Lo (sqrtPiHalfLo : α × Bool) (Real.sqrt Real.pi / 2) := by
  have h := lo_mul (lo_sqrt (piLo_sound (α := α))) (lo_cDn (α := α) 1 1) (Real.sqrt_nonneg _)
    (by norm_num)
  exact h.mono (le_of_eq (by norm_num; ring))

theorem sqrtPiHalfHi_sound : Hi (sqrtPiHalfHi : α × Bool) (Real.sqrt Real.pi / 2) := by
  have h := hi_mul (hi_sqrt (piHi_sound (α := α)) Real.pi_pos.le) (hi_cUp (α := α) 1 1)
    (Real.sqrt_nonneg _) (by norm_num)
  exact h.mono (le_of_eq (by norm_num; ring))

/-! ## The series loops -/

theorem erfSumLoLoop_sound {P : ℝ} (hP : 0 ≤ P) {w : α × Bool} (hw : Lo w (P * P + P * P)) :
    ∀ (f n : ℕ) (t s : α × Bool), Lo t (erfTerm P n) → Lo s (erfSum P n) →
      ∃ N : ℕ, Lo (erfSumLoLoop w f n t s) (erfSum P N) := by
  intro f
  induction f with
  | zero => intro n t s _ hs; exact ⟨n, by simpa [erfSumLoLoop] using hs⟩
  | succ f ih =>
    intro n t s ht hs
    have hs' : Lo (addLo s t) (erfSum P (n + 1)) := by
      have := lo_add hs ht
      simpa [erfSum, Finset.sum_range_succ] using this
    have ht' : Lo (divNatLo (mulLo t w) (2 * n + 3)) (erfTerm P (n + 1)) := by
      have h1 := lo_mul ht hw (erfTerm_nonneg hP n) (by positivity)
      have h2 := lo_divNat h1 (mul_nonneg (erfTerm_nonneg hP n) (by positivity))
        (by omega : 0 < 2 * n + 3)
      refine h2.mono (le_of_eq ?_)
      rw [erfTerm_succ]
      push_cast
      ring
    unfold erfSumLoLoop
    dsimp only
    split_ifs
    · exact ⟨n + 1, hs'⟩
    · exact ih _ _ _ ht' hs'

theorem erfSumHiLoop_sound {P : ℝ} (hP : 0 ≤ P) {w w4 : α × Bool} (hw : Hi w (P * P + P * P))
    (hw4 : Hi w4 (P * P + P * P + (P * P + P * P))) :
    ∀ (f n : ℕ) (t s : α × Bool), Hi t (erfTerm P n) → Hi s (erfSum P n) →
      ((erfSumHiLoop w w4 f n t s).2 = true → ∃ N : ℕ, 4 * P ^ 2 ≤ 2 * N + 1 ∧
        fin (erfSumHiLoop w w4 f n t s).1 = true ∧
        erfSum P N + 2 * erfTerm P N ≤ vl (erfSumHiLoop w w4 f n t s).1) := by
  intro f
  induction f with
  | zero => intro n t s _ _ h; simp [erfSumHiLoop] at h
  | succ f ih =>
    intro n t s ht hs
    have hs' : Hi (addHi s t) (erfSum P (n + 1)) := by
      have := hi_add hs ht
      simpa [erfSum, Finset.sum_range_succ] using this
    have ht' : Hi (divNatHi (mulHi t w) (2 * n + 3)) (erfTerm P (n + 1)) := by
      have h1 := hi_mul ht hw (erfTerm_nonneg hP n) (by positivity)
      have h2 := hi_divNat h1 (mul_nonneg (erfTerm_nonneg hP n) (by positivity)) (2 * n + 3)
      refine h2.mono (le_of_eq ?_)
      rw [erfTerm_succ]
      push_cast
      ring
    unfold erfSumHiLoop
    dsimp only
    split_ifs with hc
    · intro hflag
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hc1, _⟩ := hc
      simp only [withFlag, Bool.and_eq_true] at hflag
      obtain ⟨hw2, hr⟩ := hflag
      obtain ⟨_, f2, v⟩ := leC_spec hc1
      have c := DirArithModel.ofDyadicDn_le (α := α) ((2 * n + 1 : ℕ) : Int) 0 f2
      have h4 := (hw4 hw2).2
      have hsum := hi_add hs (hi_add ht ht) hr
      have hle := v.trans c
      refine ⟨n, ?_, hsum.1, ?_⟩
      · simp only [pow_zero, div_one] at hle
        push_cast at hle
        nlinarith
      · simp only [withFlag]
        linarith [hsum.2]
    · exact ih _ _ _ ht' hs'

/-! ## The integral `∫_0^P e^{-t²} dt` at a point -/

theorem erfIntLoAt_sound (p : α) (hp : 0 ≤ vl p) :
    Lo (erfIntLoAt p) (∫ t in (0 : ℝ)..vl p, Real.exp (-t ^ 2)) := by
  unfold erfIntLoAt
  dsimp only
  have hE := expNegScLo_sound (hi_mul (hi_chk p) (hi_chk p) hp hp)
  have hw := lo_add (lo_mul (lo_chk p) (lo_chk p) hp hp) (lo_mul (lo_chk p) (lo_chk p) hp hp)
  obtain ⟨N, hS⟩ := erfSumLoLoop_sound hp hw 200 0 (chk p) zLo
    (by simpa [erfTerm, erfCoef] using lo_chk p) (lo_zLo (by simp [erfSum]))
  have hSn : 0 ≤ erfSum (vl p) N :=
    Finset.sum_nonneg fun n _ => erfTerm_nonneg hp n
  have h1 := lo_mul hE hS (by positivity) hSn
  have h2 := lo_mul h1 (lo_cDn (α := α) 1 (expNegScLo (mulHi (chk p) (chk p))).2)
    (by positivity) (by positivity)
  refine h2.mono ?_
  have hl := erf_lower hp N
  have heq : 2 ^ (expNegScLo (mulHi (chk p) (chk p))).2 * Real.exp (-(vl p * vl p)) *
      erfSum (vl p) N * (((1 : Int) : ℝ) / 2 ^ (expNegScLo (mulHi (chk p) (chk p))).2) =
      Real.exp (-vl p ^ 2) * erfSum (vl p) N := by
    push_cast
    field_simp
  rw [heq]
  exact hl

theorem erfIntHiAt_sound (p : α) (hp : 0 ≤ vl p) :
    Hi (erfIntHiAt p) (∫ t in (0 : ℝ)..vl p, Real.exp (-t ^ 2)) := by
  unfold erfIntHiAt
  dsimp only
  have hE := expNegScHi_sound (lo_mul (lo_chk p) (lo_chk p) hp hp) (mul_nonneg hp hp)
  have hw := hi_add (hi_mul (hi_chk p) (hi_chk p) hp hp) (hi_mul (hi_chk p) (hi_chk p) hp hp)
  have hS := erfSumHiLoop_sound hp hw (hi_add hw hw) 200 0 (chk p) zHi
    (by simpa [erfTerm, erfCoef] using hi_chk p) (hi_zHi (by simp [erfSum]))
  set k := (expNegScHi (mulLo (chk p) (chk p))).2 with hk
  by_cases hs2 : (erfSumHiLoop (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
      (addHi (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
        (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))) 200 0 (chk p) zHi).2 = true
  · obtain ⟨N, hN, hSf, hSv⟩ := hS hs2
    have hsum0 : 0 ≤ erfSum (vl p) N + 2 * erfTerm (vl p) N :=
      add_nonneg (Finset.sum_nonneg fun n _ => erfTerm_nonneg hp n)
        (mul_nonneg (by norm_num) (erfTerm_nonneg hp N))
    have hS' : Hi (erfSumHiLoop (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
        (addHi (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))
          (addHi (mulHi (chk p) (chk p)) (mulHi (chk p) (chk p)))) 200 0 (chk p) zHi)
        (erfSum (vl p) N + 2 * erfTerm (vl p) N) := fun _ => ⟨hSf, hSv⟩
    have h1 := hi_mul hE hS' (by positivity) hsum0
    have h2 := hi_mul h1 (hi_cUp (α := α) 1 k) (by positivity) (by positivity)
    refine h2.mono ?_
    have hu := erf_upper hp N (by linarith)
    have heq : 2 ^ k * Real.exp (-(vl p * vl p)) * (erfSum (vl p) N + 2 * erfTerm (vl p) N) *
        (((1 : Int) : ℝ) / 2 ^ k) =
        Real.exp (-vl p ^ 2) * (erfSum (vl p) N + 2 * erfTerm (vl p) N) := by
      push_cast
      field_simp
    rw [heq]
    exact hu
  · intro hflag
    exact absurd (mulHi_flag (mulHi_flag hflag).1).2 hs2

/-! ## The Gaussian tail and erfc -/

/-- **Upper bound of the Gaussian tail**: `Lo y Y → 0 ≤ Y → Hi (gaussTailHi y) (gaussTail Y)`. -/
theorem gaussTailHi_sound {y : α × Bool} {Y : ℝ} (hy : Lo y Y) (hY : 0 ≤ Y) :
    Hi (gaussTailHi y) (gaussTail Y) := by
  unfold gaussTailHi
  dsimp only
  split_ifs with h1 h2
  · have hp := (nonneg_spec h1).2
    obtain ⟨f1, _, v⟩ := leC_spec h2
    have c := DirArithModel.le_ofDyadicUp (α := α) 6 0 f1
    have hp6 : 6 ≤ vl y.1 := by norm_num at c; linarith
    have hpos : 0 < vl y.1 := by linarith
    have he := expNegHi_sound (lo_mul (lo_chk y.1) (lo_chk y.1) hp hp) (mul_nonneg hp hp)
    have hq := hi_div (hi_mul he (hi_cUp (α := α) 1 1) (Real.exp_pos _).le (by norm_num))
      (lo_chk y.1) (by positivity)
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨hy2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := hq hr
    refine ⟨hf, le_trans ?_ hv⟩
    have hYp := (hy hy2).2
    calc gaussTail Y ≤ gaussTail (vl y.1) := gaussTail_anti hYp
      _ ≤ Real.exp (-vl y.1 ^ 2) / (2 * vl y.1) := gaussTail_le_div hpos
      _ = Real.exp (-(vl y.1 * vl y.1)) * ((1 : Int) / 2 ^ 1) / vl y.1 := by
        rw [sq]; push_cast; field_simp
  · have hp := (nonneg_spec h1).2
    have h := hi_sub sqrtPiHalfHi_sound (erfIntLoAt_sound y.1 hp)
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

/-- **Lower bound of the Gaussian tail**: `Hi y Y → Lo (gaussTailLo y) (gaussTail Y)`. -/
theorem gaussTailLo_sound {y : α × Bool} {Y : ℝ} (hy : Hi y Y) :
    Lo (gaussTailLo y) (gaussTail Y) := by
  unfold gaussTailLo
  dsimp only
  split_ifs with h1 h2 h3
  · exact lo_zLo (gaussTail_nonneg Y)
  · have hp := (nonneg_spec h1).2
    have h := lo_sub sqrtPiHalfLo_sound (erfIntHiAt_sound y.1 hp)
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

/-- **Lower bound of `erfc`**: `Hi y Y → Lo (erfcLo y) (erfc Y)`. -/
theorem erfcLo_sound {y : α × Bool} {Y : ℝ} (hy : Hi y Y) : Lo (erfcLo y) (erfc Y) := by
  have hc := lo_div (lo_cDn (α := α) 2 0) (hi_sqrt piHi_sound Real.pi_pos.le) (by norm_num)
    (Real.sqrt_pos.mpr Real.pi_pos)
  have h := lo_mul hc (gaussTailLo_sound hy) (by positivity) (gaussTail_nonneg Y)
  exact h.mono (le_of_eq (by unfold erfc; norm_num))

/-- **Upper bound of `erfc`**: `Lo y Y → 0 ≤ Y → Hi (erfcHi y) (erfc Y)`. -/
theorem erfcHi_sound {y : α × Bool} {Y : ℝ} (hy : Lo y Y) (hY : 0 ≤ Y) :
    Hi (erfcHi y) (erfc Y) := by
  have hc := hi_div (hi_cUp (α := α) 2 0) (lo_sqrt piLo_sound) (by norm_num)
  have h := hi_mul hc (gaussTailHi_sound hy hY) (by positivity) (gaussTail_nonneg Y)
  exact h.mono (le_of_eq (by unfold erfc; norm_num))

/-! ## `Θ` -/

/-- **Upper bound of `Θ`** (5.2): `Lo a A → 0 ≤ A → Hi (thetaHi a) (Theta A)`. -/
theorem thetaHi_sound {a : α × Bool} {A : ℝ} (ha : Lo a A) (hA : 0 ≤ A) :
    Hi (thetaHi a) (Theta A) := by
  have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold thetaHi
  dsimp only
  split_ifs with h1
  · have hp := (nonneg_spec h1).2
    have hg := gaussTailHi_sound (lo_mul (lo_sqrt piLo_sound) (lo_chk a.1) hs0.le hp)
      (mul_nonneg hs0.le hp)
    have hc := hi_div (hi_cUp (α := α) 3 0) (lo_dbl 1 (lo_sqrt piLo_sound)) (by norm_num)
      (y := 2 ^ 1 * Real.sqrt Real.pi)
    have he := expNegHi_sound (lo_mul piLo_sound (lo_mul (lo_chk a.1) (lo_chk a.1) hp hp)
      Real.pi_pos.le (mul_nonneg hp hp)) (by positivity)
    have h2 := hi_mul (hi_mul (hi_chk a.1) (hi_cUp (α := α) 1 1) hp (by norm_num)) he
      (by positivity) (Real.exp_pos _).le
    have h := hi_add (hi_mul hc hg (by positivity) (gaussTail_nonneg _)) h2
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨ha2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := h hr
    refine ⟨hf, le_trans ?_ hv⟩
    calc Theta A ≤ Theta (vl a.1) := Theta_anti (ha ha2).2
      _ = _ := by
        rw [Theta_eq]
        push_cast
        ring_nf
  · refine (hi_cUp (α := α) 3 2).mono ?_
    calc Theta A ≤ Theta 0 := Theta_anti hA
      _ = 3 / 4 := by
        rw [Theta_eq, mul_zero, gaussTail_zero]
        field_simp
        ring
      _ = ((3 : Int) : ℝ) / 2 ^ 2 := by norm_num

/-- **Lower bound of `Θ`** (5.2): `Hi a A → Lo (thetaLo a) (Theta A)`. -/
theorem thetaLo_sound {a : α × Bool} {A : ℝ} (ha : Hi a A) : Lo (thetaLo a) (Theta A) := by
  have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  unfold thetaLo
  dsimp only
  split_ifs with h1
  · have hp := (nonneg_spec h1).2
    have hg := gaussTailLo_sound (hi_mul (hi_sqrt piHi_sound Real.pi_pos.le) (hi_chk a.1)
      hs0.le hp)
    have hc := lo_div (lo_cDn (α := α) 3 0) (hi_dbl 1 (hi_sqrt piHi_sound Real.pi_pos.le))
      (by norm_num) (by positivity)
    have he := expNegLo_sound (hi_mul piHi_sound (hi_mul (hi_chk a.1) (hi_chk a.1) hp hp)
      Real.pi_pos.le (mul_nonneg hp hp))
    have h2 := lo_mul (lo_mul (lo_chk a.1) (lo_cDn (α := α) 1 1) hp (by norm_num)) he
      (by positivity) (Real.exp_pos _).le
    have h := lo_add (lo_mul hc hg (by positivity) (gaussTail_nonneg _)) h2
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨ha2, hr⟩ := hflag
    obtain ⟨hf, hv⟩ := h hr
    refine ⟨hf, hv.trans ?_⟩
    calc _ = Theta (vl a.1) := by
          rw [Theta_eq]
          push_cast
          ring_nf
      _ ≤ Theta A := Theta_anti (ha ha2).2
  · exact lo_zLo (Theta_nonneg A)

/-! ## `I_5` and `Γ(5/2, ·)` -/

theorem Ip_five_nonneg (U r : ℝ) : 0 ≤ Ip 5 U r := by
  unfold Ip
  apply mul_nonneg (by norm_num)
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t _
  norm_num
  positivity

/-- **Lower bound of `I_5`** (paper:848-851): `Hi u U → Hi r R → 0 < U →
Lo (ip5Lo u r) (Ip 5 U R)`. -/
theorem ip5Lo_sound {u r : α × Bool} {U R : ℝ} (hu : Hi u U) (hr : Hi r R) (hU : 0 < U) :
    Lo (ip5Lo u r) (Ip 5 U R) := by
  unfold ip5Lo
  dsimp only
  split_ifs with h1
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have hv := (pos_spec h1a).2
    have hq := (nonneg_spec h1b).2
    have he := expNegLo_sound (hi_mul (hi_chk u.1) (hi_mul (hi_chk r.1) (hi_chk r.1) hq hq)
      hv.le (mul_nonneg hq hq))
    have ht1 := lo_div (lo_mul (lo_chk r.1) (lo_mul (lo_chk r.1) (lo_chk r.1) hq hq) hq
      (mul_nonneg hq hq)) (hi_chk u.1) (by positivity) hv
    have ht2 := lo_div (lo_mul (lo_cDn (α := α) 3 0) (lo_chk r.1) (by norm_num) hq)
      (hi_mul (hi_cUp (α := α) 2 0) (hi_mul (hi_chk u.1) (hi_chk u.1) hv.le hv.le)
        (by norm_num) (by positivity)) (by positivity) (by positivity)
    have hd := hi_mul (hi_cUp (α := α) 2 0) (hi_mul (hi_mul (hi_chk u.1) (hi_chk u.1) hv.le hv.le)
      (hi_sqrt (hi_chk u.1) hv.le) (by positivity) (Real.sqrt_nonneg _)) (by norm_num)
      (by positivity)
    have hsv : 0 < Real.sqrt (vl u.1) := Real.sqrt_pos.mpr hv
    have hc := lo_div (lo_cDn (α := α) 3 0) hd (by norm_num) (by positivity)
    have hg := gaussTailLo_sound (hi_mul (hi_sqrt (hi_chk u.1) hv.le) (hi_chk r.1)
      (Real.sqrt_nonneg _) hq)
    have h := lo_add (lo_mul he (lo_add ht1 ht2) (Real.exp_pos _).le (by positivity))
      (lo_mul hc hg (by positivity) (gaussTail_nonneg _))
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨hu2, hr2⟩, hres⟩ := hflag
    obtain ⟨hf, hval⟩ := h hres
    refine ⟨hf, hval.trans ?_⟩
    have hUV := (hu hu2).2
    have hRQ := (hr hr2).2
    calc _ = Ip 5 (vl u.1) (vl r.1) := by
          rw [Ip_five_eq hv]
          push_cast
          ring_nf
      _ ≤ Ip 5 U R := Ip_five_anti hU hUV hRQ
  · exact lo_zLo (Ip_five_nonneg U R)

/-- **Upper bound of `I_5`** (paper:848-851): `Lo u U → Lo r R → Hi (ip5Hi u r) (Ip 5 U R)`
(the flag is `false` unless `val u > 0` and `val r ≥ 0` are confirmed). -/
theorem ip5Hi_sound {u r : α × Bool} {U R : ℝ} (hu : Lo u U) (hr : Lo r R) :
    Hi (ip5Hi u r) (Ip 5 U R) := by
  unfold ip5Hi
  dsimp only
  split_ifs with h1
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have hv := (pos_spec h1a).2
    have hq := (nonneg_spec h1b).2
    have he := expNegHi_sound (lo_mul (lo_chk u.1) (lo_mul (lo_chk r.1) (lo_chk r.1) hq hq)
      hv.le (mul_nonneg hq hq)) (by positivity)
    have ht1 := hi_div (hi_mul (hi_chk r.1) (hi_mul (hi_chk r.1) (hi_chk r.1) hq hq) hq
      (mul_nonneg hq hq)) (lo_chk u.1) (by positivity)
    have ht2 := hi_div (hi_mul (hi_cUp (α := α) 3 0) (hi_chk r.1) (by norm_num) hq)
      (lo_mul (lo_cDn (α := α) 2 0) (lo_mul (lo_chk u.1) (lo_chk u.1) hv.le hv.le)
        (by norm_num) (by positivity)) (by positivity)
    have hd := lo_mul (lo_cDn (α := α) 2 0) (lo_mul (lo_mul (lo_chk u.1) (lo_chk u.1) hv.le hv.le)
      (lo_sqrt (lo_chk u.1)) (by positivity) (Real.sqrt_nonneg _)) (by norm_num)
      (by positivity)
    have hc := hi_div (hi_cUp (α := α) 3 0) hd (by norm_num)
    have hg := gaussTailHi_sound (lo_mul (lo_sqrt (lo_chk u.1)) (lo_chk r.1)
      (Real.sqrt_nonneg _) hq) (by positivity)
    have h := hi_add (hi_mul he (hi_add ht1 ht2) (Real.exp_pos _).le (by positivity))
      (hi_mul hc hg (by positivity) (gaussTail_nonneg _))
    intro hflag
    simp only [withFlag, Bool.and_eq_true] at hflag
    obtain ⟨⟨hu2, hr2⟩, hres⟩ := hflag
    obtain ⟨hf, hval⟩ := h hres
    refine ⟨hf, le_trans ?_ hval⟩
    have hUV := (hu hu2).2
    have hRQ := (hr hr2).2
    calc Ip 5 U R ≤ Ip 5 (vl u.1) (vl r.1) := Ip_five_anti hv hUV hRQ
      _ = _ := by
          rw [Ip_five_eq hv]
          push_cast
          ring_nf
  · intro h
    exact absurd h (by simp)

/-- **Lower bound of `Γ(5/2, X) = Ip 5 1 (√X)`**: `Hi x X → 0 ≤ X → Lo (gamma52Lo x)
(Ip 5 1 (√X))`. -/
theorem gamma52Lo_sound {x : α × Bool} {X : ℝ} (hx : Hi x X) (hX : 0 ≤ X) :
    Lo (gamma52Lo x) (Ip 5 1 (Real.sqrt X)) :=
  ip5Lo_sound ((hi_cUp (α := α) 1 0).mono (by norm_num)) (hi_sqrt hx hX) one_pos

/-- **Upper bound of `Γ(5/2, X) = Ip 5 1 (√X)`**: `Lo x X → Hi (gamma52Hi x) (Ip 5 1 (√X))`. -/
theorem gamma52Hi_sound {x : α × Bool} {X : ℝ} (hx : Lo x X) :
    Hi (gamma52Hi x) (Ip 5 1 (Real.sqrt X)) :=
  ip5Hi_sound ((lo_cDn (α := α) 1 0).mono (by norm_num)) (lo_sqrt hx)

end Elem

end TSPConstant
