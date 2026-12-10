/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.EdgeBound
import TSPConstant.Num.ElemSound.Log
import TSPConstant.Num.FixSound
import TSPCheck.Upper.Tables

/-!
# Soundness of the cost tables

Owned by WP-U5 (BLUEPRINT.md Sections 4.3 and 5.6): the entries of the table of
`TSPCheck/Upper/Tables.lean` bound `κ̄` of Definition 9.5 (`ub:def:kappa`, paper:3230-3239) for
the classes and sub-classes of an instance, and the class probabilities are `p_a = 1/N_g`
(paper:3150). Helper declarations are in the namespace `TSPConstant.WP_U5`.

* `EqGrid P G`, `EqSub P S`: the classes and sub-classes that `TSPConstant.Represents` fixes
  (`q_a = -log(1 - a/N_g)/h`, `t_b = b h/N_y`, the sub-classes of paper:3150-3153 through the
  survival values `survNum / survDen`).
* `subMom_spec`: Lemma 9.3 (`ub:lem:moments`) for one sub-class, with the mass of the sub-class,
  `0 ≤ μ_{a,i} ≤ mu / S` and `σ²_{a,i} ≤ var / S²` for the bounds of `TSPCheck.Upper.subMom`
  (logarithms from `TSPCheck.Elem.logRatLo`, `logRatHi`, `Num/ElemSound/Log.lean`).
* `pGap_eq_inv`, `omega_spec`: `p_a = 1/N_g` and `ω_{a,i} = wNumOf / wDenOf`.
* `height_le`: the height part of Definition 9.5 is at most `hUpOf n / S²`.
* `le_isqrtUp_sq`, `sqrt_le_isqrtUp`: the integer square root rounded up; `isqrtUp_eq_ceilSqrt`:
  its value is the exact `⌈√n⌉`, whatever `Float` proposes.
* `kSum_spec`: `kSum` adds, for every tuple of sub-classes, the weighted integer sum of square
  roots (exact, in `ℕ`).
* `kappaBar_le_costRow`: **`κ̄(k; gs; b, b') ≤ costRow[|b - b'|] / S`**, and `costTable_getD`,
  `encList_gsList_lt` for the lookup of the row.
-/

open MeasureTheory

namespace TSPConstant

namespace WP_U5

open TSPCheck TSPCheck.Upper

/-! ## Rounding -/

lemma ceilDivI_ge (a : ℤ) {d : ℕ} (hd : 0 < d) : (a : ℝ) / d ≤ (ceilDivI a d : ℝ) := by
  have := WP_N1.le_neg_ediv_neg a d (by exact_mod_cast hd)
  simpa [ceilDivI] using this

lemma ceilDivI_toNat_ge (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / d ≤ ((ceilDivI a d).toNat : ℝ) := by
  have h1 := ceilDivI_ge a hd
  have h2 : ((ceilDivI a d : ℤ) : ℝ) ≤ (((ceilDivI a d).toNat : ℤ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  simp only [Int.cast_natCast] at h2
  linarith

lemma ceilDivN_ge (a : ℕ) {d : ℕ} (hd : 0 < d) : (a : ℝ) / d ≤ (ceilDivN a d : ℝ) := by
  unfold ceilDivN
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  have : a ≤ (a + d - 1) / d * d := by
    have : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
    omega
  exact_mod_cast this

/-! ## The equal grid of an instance -/

/-- The classes of an instance as `Represents` fixes them. -/
structure EqGrid (P : UInst) (G : StripGrid) : Prop where
  Ng_eq : G.Ng = P.Ng
  Ny_eq : G.Ny = P.Ny
  h_eq : G.h = (P.hNum : ℝ) / 2 ^ P.hExp
  q_eq : ∀ a : Fin G.Ng, G.q a = -Real.log (1 - ((a : ℕ) : ℝ) / G.Ng) / G.h
  t_eq : ∀ b : Fin (G.Ny + 1), G.t b = ((b : ℕ) : ℝ) * G.h / G.Ny

/-- The sub-classes of an instance as `Represents` fixes them (paper:3150-3153), with the survival
values `survNum / survDen` of the sub-class edges. -/
structure EqSub (P : UInst) {G : StripGrid} (S : SubGrid G) : Prop where
  m_eq : S.m = P.m
  n_eq : ∀ a, S.nSub a = nSubOf P.Ng P.m P.T a
  set_eq : ∀ a (i : Fin (S.nSub a)), S.subSet a i = {x : ℝ | 0 ≤ x ∧
      (survNum P.Ng P.m P.T a (i.val + 1) : ℝ) / survDen P.Ng P.m P.T a <
        Real.exp (-(G.h * x)) ∧
      Real.exp (-(G.h * x)) ≤ (survNum P.Ng P.m P.T a i.val : ℝ) / survDen P.Ng P.m P.T a}

/-- The mean bound of `subMom` as a real inequality. -/
lemma mean_bound {hn E : ℕ} {h L L' lL hL sp tp : ℝ} (hh : h = hn / 2 ^ E) (hn0 : 0 < hn)
    (htp : 0 ≤ tp) (hsp : tp < sp) (hlo : lL / 2 ^ 64 ≤ L) (hhi : tp * L' ≤ tp * (hL / 2 ^ 64)) :
    (1 / h) * (1 + (tp * L' - sp * L) / (sp - tp)) ≤
      (2 ^ E * (2 ^ 64 * (sp - tp) + (tp * hL - sp * lL))) / (hn * 2 ^ 64 * (sp - tp)) := by
  have hd : 0 < sp - tp := by linarith
  have hsp0 : 0 < sp := by linarith
  have hn' : (0 : ℝ) < hn := by exact_mod_cast hn0
  subst hh
  have h1 : tp * L' - sp * L ≤ tp * (hL / 2 ^ 64) - sp * (lL / 2 ^ 64) := by nlinarith
  rw [show (2 ^ E * (2 ^ 64 * (sp - tp) + (tp * hL - sp * lL))) / (hn * 2 ^ 64 * (sp - tp)) =
    (1 / (hn / 2 ^ E)) * (1 + (tp * (hL / 2 ^ 64) - sp * (lL / 2 ^ 64)) / (sp - tp)) by
      field_simp]
  gcongr

/-- The variance bound of `subMom` as a real inequality, for `c = 2^64`. -/
lemma var_bound {hn E : ℕ} {h L L' dl sp tp c : ℝ} (hh : h = hn / 2 ^ E) (hn0 : 0 < hn)
    (hc : 0 < c) (htp : 0 ≤ tp) (hsp : tp < sp) (hdl : 0 ≤ dl) (hle : dl / c ≤ L - L') :
    1 / h ^ 2 * (1 - (L - L') ^ 2 * (sp * tp) / (sp - tp) ^ 2) ≤
      ((2 ^ E) ^ 2 * (c ^ 2 * (sp - tp) ^ 2 - dl ^ 2 * sp * tp)) /
        (hn ^ 2 * c ^ 2 * (sp - tp) ^ 2) := by
  have hd : 0 < sp - tp := by linarith
  have hsp0 : 0 < sp := by linarith
  have hn' : (0 : ℝ) < hn := by exact_mod_cast hn0
  subst hh
  have h0 : 0 ≤ dl / c := by positivity
  have hsq : (dl / c) ^ 2 ≤ (L - L') ^ 2 := by nlinarith
  have hst : 0 ≤ sp * tp / (sp - tp) ^ 2 := by positivity
  rw [show ((2 ^ E) ^ 2 * (c ^ 2 * (sp - tp) ^ 2 - dl ^ 2 * sp * tp)) /
      (hn ^ 2 * c ^ 2 * (sp - tp) ^ 2) =
      1 / (hn / 2 ^ E) ^ 2 * (1 - (dl / c) ^ 2 * (sp * tp / (sp - tp) ^ 2)) by
    field_simp]
  have h2 : (dl / c) ^ 2 * (sp * tp / (sp - tp) ^ 2) ≤
      (L - L') ^ 2 * (sp * tp / (sp - tp) ^ 2) := mul_le_mul_of_nonneg_right hsq hst
  have hpos : 0 ≤ 1 / (hn / 2 ^ E : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc]
  nlinarith

/-- The lower bound of `logRatLo` in `Fix 64` as a real inequality. -/
lemma logLo_le (p q : ℕ) (h : (TSPCheck.Elem.logRatLo (α := Fix 64) p q).2 = true) :
    ((TSPCheck.Elem.logRatLo (α := Fix 64) p q).1.m : ℝ) / 2 ^ 64 ≤ Real.log ((p : ℝ) / q) := by
  have := (Elem.logRatLo_sound (α := Fix 64) p q) h
  rw [fix_val_eq] at this
  exact this.2

/-- The upper bound of `logRatHi` in `Fix 64` as a real inequality. -/
lemma le_logHi (p q : ℕ) (h : (TSPCheck.Elem.logRatHi (α := Fix 64) p q).2 = true) :
    Real.log ((p : ℝ) / q) ≤ ((TSPCheck.Elem.logRatHi (α := Fix 64) p q).1.m : ℝ) / 2 ^ 64 := by
  have := (Elem.logRatHi_sound (α := Fix 64) p q) h
  rw [fix_val_eq] at this
  exact this.2

/-- The rounding of the mean bound of `subMom`. -/
lemma muBound_le (S2 hExp hn sp tp : ℕ) (hL lL : ℤ) (htp : tp < sp) (hn0 : 0 < hn)
    (hS2 : 0 < S2) :
    (2 ^ hExp * (2 ^ 64 * ((sp : ℝ) - tp) + (tp * hL - sp * lL))) / (hn * 2 ^ 64 * (sp - tp)) ≤
      ((ceilDivI (((S2 * 2 ^ hExp : ℕ) : ℤ) * (((2 ^ 64 * (sp - tp) : ℕ) : ℤ) +
        ((tp : ℤ) * hL - (sp : ℤ) * lL))) (hn * 2 ^ 64 * (sp - tp))).toNat : ℝ) / S2 := by
  have hd : 0 < hn * 2 ^ 64 * (sp - tp) := by
    have : 0 < sp - tp := by omega
    positivity
  have h1 := ceilDivI_toNat_ge (((S2 * 2 ^ hExp : ℕ) : ℤ) * (((2 ^ 64 * (sp - tp) : ℕ) : ℤ) +
        ((tp : ℤ) * hL - (sp : ℤ) * lL))) hd
  have hS : (0 : ℝ) < S2 := by exact_mod_cast hS2
  rw [le_div_iff₀ hS]
  refine le_trans (le_of_eq ?_) h1
  push_cast [Nat.cast_sub htp.le]
  have : ((sp : ℝ) - tp) ≠ 0 := by
    have : (tp : ℝ) < sp := by exact_mod_cast htp
    linarith
  have : (hn : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  field_simp
  ring

/-- The rounding of the variance bound of `subMom`. -/
lemma varBound_le (hn hExp E sp tp D : ℕ) (htp : tp < sp) (hn0 : 0 < hn) :
    ((2 ^ hExp) ^ 2 * ((2 ^ 64) ^ 2 * ((sp : ℝ) - tp) ^ 2 -
        (((TSPCheck.Elem.logRatLo (α := Fix 64) sp D).1.m -
          (if tp = 0 then 0 else (TSPCheck.Elem.logRatHi (α := Fix 64) tp D).1.m)).toNat : ℝ) ^ 2 *
            sp * tp)) / (hn ^ 2 * (2 ^ 64) ^ 2 * ((sp : ℝ) - tp) ^ 2) ≤
      ((subMom hn hExp E sp tp D).var : ℝ) / (10 ^ E) ^ 2 := by
  unfold subMom
  dsimp only
  generalize (((TSPCheck.Elem.logRatLo (α := Fix 64) sp D).1.m -
    (if tp = 0 then 0 else (TSPCheck.Elem.logRatHi (α := Fix 64) tp D).1.m)).toNat) = dl
  have hd : 0 < hn ^ 2 * 2 ^ 128 * (sp - tp) ^ 2 := by
    have : 0 < sp - tp := by omega
    positivity
  have h1 := ceilDivI_toNat_ge ((((10 ^ E) ^ 2 * 2 ^ (2 * hExp) : ℕ) : ℤ) *
    (((2 ^ 128 * (sp - tp) ^ 2 : ℕ) : ℤ) - ((dl ^ 2 * sp * tp : ℕ) : ℤ))) hd
  have hS : (0 : ℝ) < ((10 : ℝ) ^ E) ^ 2 := by positivity
  rw [le_div_iff₀ hS]
  refine le_trans (le_of_eq ?_) h1
  push_cast [Nat.cast_sub htp.le]
  have : ((sp : ℝ) - tp) ≠ 0 := by
    have : (tp : ℝ) < sp := by exact_mod_cast htp
    linarith
  have : (hn : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  field_simp
  ring

/-- The mean bound of `subMom`: for `0 ≤ tp < sp ≤ D` with valid enclosures, the mean of
Lemma 9.3 in the normalised form `(1/h)(1 + (tp L' - sp L)/(sp - tp))` (`L = log (sp/D)`,
`L' = log (tp/D)`) is at most `mu / S`. -/
lemma subMom_mu_ge {hn hExp E sp tp D : ℕ} {h L' : ℝ} (hh : h = hn / 2 ^ hExp) (hn0 : 0 < hn)
    (htp : tp < sp) (hlo : (TSPCheck.Elem.logRatLo (α := Fix 64) sp D).2 = true)
    (hhi : tp = 0 ∨ ((TSPCheck.Elem.logRatHi (α := Fix 64) tp D).2 = true ∧
      L' = Real.log ((tp : ℝ) / D))) :
    (1 / h) * (1 + (tp * L' - sp * Real.log ((sp : ℝ) / D)) / (sp - tp)) ≤
      ((subMom hn hExp E sp tp D).mu : ℝ) / 10 ^ E := by
  have hlo' := logLo_le sp D hlo
  have h2 := muBound_le (10 ^ E) hExp hn sp tp
    (if tp = 0 then 0 else (TSPCheck.Elem.logRatHi (α := Fix 64) tp D).1.m)
    ((TSPCheck.Elem.logRatLo (α := Fix 64) sp D).1.m) htp hn0 (by positivity)
  push_cast at h2
  refine le_trans ?_ h2
  refine mean_bound hh hn0 (Nat.cast_nonneg _) (by exact_mod_cast htp) hlo' ?_
  rcases hhi with h0 | ⟨hf, hL'⟩
  · subst h0; simp
  · have hpos : 0 < tp := by
      rcases Nat.eq_zero_or_pos tp with h0 | h0
      · subst h0
        simp [TSPCheck.Elem.logRatHi] at hf
      · exact h0
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hpos), hL']
    exact mul_le_mul_of_nonneg_left (le_logHi tp D hf) (Nat.cast_nonneg _)

set_option maxRecDepth 4000 in
/-- The variance bound of `subMom`: with valid enclosures, the variance of Lemma 9.3 in the
normalised form `(1/h²)(1 - (L - L')² sp tp/(sp - tp)²)` is at most `var / S²`. (The linter of
this declaration needs a recursion depth above the default.) -/
lemma subMom_var_ge {hn hExp E sp tp D : ℕ} {h L' : ℝ} (hh : h = hn / 2 ^ hExp) (hn0 : 0 < hn)
    (htp : tp < sp) (hlo : (TSPCheck.Elem.logRatLo (α := Fix 64) sp D).2 = true)
    (hhi : tp = 0 ∨ ((TSPCheck.Elem.logRatHi (α := Fix 64) tp D).2 = true ∧
      L' = Real.log ((tp : ℝ) / D) ∧ L' ≤ Real.log ((sp : ℝ) / D))) :
    1 / h ^ 2 * (1 - (Real.log ((sp : ℝ) / D) - L') ^ 2 * (sp * tp) / (sp - tp) ^ 2) ≤
      ((subMom hn hExp E sp tp D).var : ℝ) / (10 ^ E) ^ 2 := by
  have hlo' := logLo_le sp D hlo
  have h2 := varBound_le hn hExp E sp tp D htp hn0
  set lL := (TSPCheck.Elem.logRatLo (α := Fix 64) sp D).1.m with hlL
  set hL : ℤ := if tp = 0 then 0 else (TSPCheck.Elem.logRatHi (α := Fix 64) tp D).1.m with hhL
  have hc : (0 : ℝ) < 2 ^ 64 := by positivity
  have hdl : (0 : ℝ) ≤ ((lL - hL).toNat : ℝ) := Nat.cast_nonneg _
  rcases hhi with h0 | ⟨hf, hL', hLL⟩
  · subst h0
    have e1 : (1 : ℝ) / h ^ 2 * (1 - (Real.log ((sp : ℝ) / D) - L') ^ 2 * (sp * ((0 : ℕ) : ℝ)) /
        (sp - ((0 : ℕ) : ℝ)) ^ 2) =
        1 / h ^ 2 * (1 - (Real.log ((sp : ℝ) / D) - (Real.log ((sp : ℝ) / D) -
          ((lL - hL).toNat : ℝ) / 2 ^ 64)) ^ 2 * (sp * ((0 : ℕ) : ℝ)) /
            (sp - ((0 : ℕ) : ℝ)) ^ 2) := by
      simp
    rw [e1]
    generalize (2 : ℝ) ^ 64 = c at hc h2 ⊢
    exact le_trans (var_bound hh hn0 hc (Nat.cast_nonneg _) (by exact_mod_cast htp) hdl
      (by linarith)) h2
  · have hpos : 0 < tp := by
      rcases Nat.eq_zero_or_pos tp with h0 | h0
      · subst h0
        simp [TSPCheck.Elem.logRatHi] at hf
      · exact h0
    have hhi' := le_logHi tp D hf
    have hhL' : hL = (TSPCheck.Elem.logRatHi (α := Fix 64) tp D).1.m := by
      rw [hhL, ite_eq_right (Nat.pos_iff_ne_zero.mp hpos)]
    have hle : ((lL - hL).toNat : ℝ) / 2 ^ 64 ≤ Real.log ((sp : ℝ) / D) - L' := by
      rcases le_or_gt 0 (lL - hL) with hnn | hneg
      · have h3 : ((lL - hL).toNat : ℤ) = lL - hL := Int.toNat_of_nonneg hnn
        have e2 : ((lL - hL).toNat : ℝ) = (lL : ℝ) - hL := by exact_mod_cast h3
        rw [e2, hL', sub_div]
        have : (hL : ℝ) = ((TSPCheck.Elem.logRatHi (α := Fix 64) tp D).1.m : ℝ) := by
          rw [hhL']
        rw [this]
        linarith
      · have : (lL - hL).toNat = 0 := Int.toNat_of_nonpos hneg.le
        rw [this]
        simp only [Nat.cast_zero, zero_div, sub_nonneg]
        exact hLL
    generalize (2 : ℝ) ^ 64 = c at hc h2 hle ⊢
    exact le_trans (var_bound hh hn0 hc (Nat.cast_nonneg _) (by exact_mod_cast htp) hdl hle) h2

variable {P : UInst} {G : StripGrid}

/-- The bounds of `subMom` for one sub-class: its mass, and upper bounds of its mean (scale `S`) and
variance (scale `S²`); the mean is nonnegative (Lemma 9.3). -/
theorem subMom_spec (hG : EqGrid P G) (S : SubGrid G) (hS : EqSub P S) (a : Fin G.Ng)
    (i : Fin (S.nSub a))
    (hok : (subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i)
      (survNum P.Ng P.m P.T a (i + 1)) (survDen P.Ng P.m P.T a)).ok = true) :
    G.gapLaw.real (S.subSet a i) = ((survNum P.Ng P.m P.T a i : ℝ) -
      survNum P.Ng P.m P.T a (i + 1)) / survDen P.Ng P.m P.T a ∧
    0 ≤ S.subMean a i ∧
    S.subMean a i ≤ ((subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i)
      (survNum P.Ng P.m P.T a (i + 1)) (survDen P.Ng P.m P.T a)).mu : ℝ) / 10 ^ P.scaleExp ∧
    S.subVar a i ≤ ((subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i)
      (survNum P.Ng P.m P.T a (i + 1)) (survDen P.Ng P.m P.T a)).var : ℝ) /
        (10 ^ P.scaleExp) ^ 2 := by
  have hm : 0 < P.m := hS.m_eq ▸ S.m_pos
  have ha : (a : ℕ) < P.Ng := hG.Ng_eq ▸ a.isLt
  have hi : (i : ℕ) < nSubOf P.Ng P.m P.T a := by
    have h1 := i.isLt
    have h2 := hS.n_eq a
    omega
  have hset := hS.set_eq a i
  generalize survNum P.Ng P.m P.T a i = sp at hset hok ⊢
  generalize survNum P.Ng P.m P.T a (i + 1) = tp at hset hok ⊢
  generalize survDen P.Ng P.m P.T a = D at hset hok ⊢
  simp only [subMom, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hlo, hhi⟩, htp⟩, hspD⟩, hn0⟩ := hok
  have hD : (0 : ℝ) < D := by
    have : 0 < D := by omega
    exact_mod_cast this
  have hlt : (tp : ℝ) < sp := by exact_mod_cast htp
  have hle : (sp : ℝ) ≤ D := by exact_mod_cast hspD
  have hsp0 : (0 : ℝ) < sp := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have hh : 0 < G.h := G.h_pos
  have hhG := hG.h_eq
  have hn0' : (0 : ℝ) < P.hNum := by exact_mod_cast hn0
  have hlo' := logLo_le sp D hlo
  have hs1 : (sp : ℝ) / D ≤ 1 := (div_le_one hD).mpr hle
  have hS0 : (0 : ℝ) < 10 ^ P.scaleExp := by positivity
  have hdd : ((sp - tp : ℕ) : ℝ) = (sp : ℝ) - tp := Nat.cast_sub htp.le
  rcases Nat.eq_zero_or_pos tp with h0 | h0
  · -- the last sub-class of the last gap class: `s' = 0`
    subst h0
    have hA : S.subSet a i = {x : ℝ | 0 ≤ x ∧ 0 < Real.exp (-(G.h * x)) ∧
        Real.exp (-(G.h * x)) ≤ (sp : ℝ) / D} := by
      rw [hset]; simp
    obtain ⟨hmass, hmean, hvar⟩ :=
      WP_U1.moments_surv_zero G (s := (sp : ℝ) / D) (by positivity) hs1 hA
    have hL : Real.log ((sp : ℝ) / D) ≤ 0 := Real.log_nonpos (by positivity) hs1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmass]; simp
    · unfold SubGrid.subMean
      rw [hmean]
      have : 0 ≤ -Real.log ((sp : ℝ) / D) / G.h := div_nonneg (by linarith) hh.le
      have : 0 ≤ 1 / G.h := by positivity
      linarith
    · unfold SubGrid.subMean
      rw [hmean]
      refine le_trans (le_of_eq ?_) (subMom_mu_ge (E := P.scaleExp) (L' := 0) hhG hn0 htp hlo
        (Or.inl rfl))
      have : (sp : ℝ) ≠ 0 := hsp0.ne'
      field_simp
      ring
    · unfold SubGrid.subVar SubGrid.subMean
      rw [hvar]
      refine le_trans (le_of_eq ?_) (subMom_var_ge (E := P.scaleExp) (L' := 0) hhG hn0 htp hlo
        (Or.inl rfl))
      simp
  · -- a sub-class with `s' > 0`
    have hs'0 : (0 : ℝ) < (tp : ℝ) / D := by
      have : (0 : ℝ) < tp := by exact_mod_cast h0
      positivity
    have hss : (tp : ℝ) / D < (sp : ℝ) / D := div_lt_div_of_pos_right hlt hD
    obtain ⟨hmass, hmean, hvar⟩ := WP_U1.moments_surv G hs'0 hss hs1 hset
    have hflag : (TSPCheck.Elem.logRatHi (α := Fix 64) tp D).2 = true := by
      rcases hhi with h | h
      · omega
      · exact h
    have hLL : Real.log ((tp : ℝ) / D) < Real.log ((sp : ℝ) / D) := Real.log_lt_log hs'0 hss
    have hLs : Real.log ((sp : ℝ) / D) ≤ 0 := Real.log_nonpos (by positivity) hs1
    have hd0 : (0 : ℝ) < (sp : ℝ) - tp := by linarith
    have hDne : (D : ℝ) ≠ 0 := hD.ne'
    have hhne : G.h ≠ 0 := hh.ne'
    have hdne : (sp : ℝ) - tp ≠ 0 := hd0.ne'
    have hmean' : ∫ x, x ∂(ProbabilityTheory.cond G.gapLaw (S.subSet a i)) =
        (1 / G.h) * (1 + (tp * Real.log ((tp : ℝ) / D) - sp * Real.log ((sp : ℝ) / D)) /
          (sp - tp)) := by
      rw [hmean]
      field_simp
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmass]; field_simp
    · unfold SubGrid.subMean
      rw [hmean']
      -- `(log s - log s') s' ≤ s - s'`, from `log x ≤ x - 1`
      have hq : 0 < (sp : ℝ) / tp := by
        have : (0 : ℝ) < tp := by exact_mod_cast h0
        positivity
      have hlog := Real.log_le_sub_one_of_pos hq
      have htp0 : (0 : ℝ) < tp := by exact_mod_cast h0
      have e : Real.log ((sp : ℝ) / tp) = Real.log ((sp : ℝ) / D) - Real.log ((tp : ℝ) / D) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp
      rw [e] at hlog
      have h1 : (sp : ℝ) * (Real.log ((sp : ℝ) / D) - Real.log ((tp : ℝ) / D)) ≤
          ((sp : ℝ) - tp) * sp / tp := by
        have := mul_le_mul_of_nonneg_left hlog hsp0.le
        calc (sp : ℝ) * (Real.log ((sp : ℝ) / D) - Real.log ((tp : ℝ) / D)) ≤
            sp * ((sp : ℝ) / tp - 1) := this
          _ = ((sp : ℝ) - tp) * sp / tp := by field_simp
      have h2 : (tp : ℝ) * (Real.log ((sp : ℝ) / D) - Real.log ((tp : ℝ) / D)) ≤ (sp : ℝ) - tp := by
        have := mul_le_mul_of_nonneg_left hlog htp0.le
        calc (tp : ℝ) * (Real.log ((sp : ℝ) / D) - Real.log ((tp : ℝ) / D)) ≤
            tp * ((sp : ℝ) / tp - 1) := this
          _ = (sp : ℝ) - tp := by field_simp
      have h3 : 0 ≤ 1 + (tp * Real.log ((tp : ℝ) / D) - sp * Real.log ((sp : ℝ) / D)) /
          ((sp : ℝ) - tp) := by
        have : (tp * Real.log ((tp : ℝ) / D) - sp * Real.log ((sp : ℝ) / D)) / ((sp : ℝ) - tp) =
            -Real.log ((sp : ℝ) / D) - tp * (Real.log ((sp : ℝ) / D) -
              Real.log ((tp : ℝ) / D)) / ((sp : ℝ) - tp) := by
          field_simp
          ring
        rw [this]
        have h4 : tp * (Real.log ((sp : ℝ) / D) - Real.log ((tp : ℝ) / D)) / ((sp : ℝ) - tp) ≤ 1 :=
          (div_le_one hd0).mpr h2
        linarith
      exact mul_nonneg (by positivity) h3
    · unfold SubGrid.subMean
      rw [hmean']
      exact subMom_mu_ge hhG hn0 htp hlo (Or.inr ⟨hflag, rfl⟩)
    · unfold SubGrid.subVar SubGrid.subMean
      rw [hvar]
      refine le_trans (le_of_eq ?_) (subMom_var_ge (E := P.scaleExp) hhG hn0 htp hlo
        (Or.inr ⟨hflag, rfl, hLL.le⟩))
      field_simp
      ring


/-- The class probabilities of the equal grid: `p_a = 1/N_g` (paper:3150). -/
theorem pGap_eq_inv (hG : EqGrid P G) (a : Fin G.Ng) : G.pGap a = 1 / G.Ng := by
  have hN : (0 : ℝ) < G.Ng := by exact_mod_cast G.Ng_pos
  have hh := G.h_pos
  have e : ∀ b : Fin G.Ng, Real.exp (-(G.h * G.q b)) = 1 - ((b : ℕ) : ℝ) / G.Ng := by
    intro b
    have hb : (0 : ℝ) < 1 - ((b : ℕ) : ℝ) / G.Ng := by
      have : ((b : ℕ) : ℝ) < G.Ng := by exact_mod_cast b.isLt
      rw [sub_pos, div_lt_one hN]; exact this
    rw [hG.q_eq b, show -(G.h * (-Real.log (1 - ((b : ℕ) : ℝ) / G.Ng) / G.h)) =
      Real.log (1 - ((b : ℕ) : ℝ) / G.Ng) by field_simp, Real.exp_log hb]
  rw [WP_U1.pGap_eq G a]
  split_ifs with ha
  · rw [e, e]
    push_cast
    field_simp
    ring
  · rw [e]
    have : (a : ℕ) + 1 = G.Ng := by have := a.isLt; omega
    have h2 : ((a : ℕ) : ℝ) = G.Ng - 1 := by
      have : ((a : ℕ) : ℝ) + 1 = G.Ng := by exact_mod_cast this
      linarith
    rw [h2]
    field_simp
    ring

/-- The conditional probability of a sub-class: `ω_{a,i} = wNumOf / wDenOf`. -/
theorem omega_spec (hG : EqGrid P G) (S : SubGrid G) (hS : EqSub P S) (a : Fin G.Ng)
    (i : Fin (S.nSub a))
    (hok : (subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i)
      (survNum P.Ng P.m P.T a (i + 1)) (survDen P.Ng P.m P.T a)).ok = true) :
    S.omega a i = (wNumOf P.Ng P.m P.T a i : ℝ) / wDenOf P.Ng P.m P.T a := by
  have hm : 0 < P.m := hS.m_eq ▸ S.m_pos
  have ha : (a : ℕ) < P.Ng := hG.Ng_eq ▸ a.isLt
  have hi : (i : ℕ) < nSubOf P.Ng P.m P.T a := by
    have h1 := i.isLt
    have h2 := hS.n_eq a
    omega
  have hNgR : (G.Ng : ℝ) = P.Ng := by exact_mod_cast hG.Ng_eq
  rw [WP_U1.omega_eq S a i, (subMom_spec hG S hS a i hok).1, pGap_eq_inv hG a, hNgR]
  have hN : (P.Ng : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ha).ne'
  unfold survNum survDen wNumOf wDenOf
  unfold nSubOf at hi
  split_ifs with h1
  · rw [ite_eq_left h1] at hi
    have hle : (i : ℕ) + 1 ≤ P.m * (P.Ng - a) :=
      le_trans hi (Nat.le_mul_of_pos_right P.m (by omega))
    rw [Nat.cast_sub hle, Nat.cast_sub (by omega : (i : ℕ) ≤ P.m * (P.Ng - a))]
    have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h1] at hi
    have hlast : (a : ℕ) + 1 = P.Ng := by omega
    have hT : P.T ≠ 0 := by tauto
    have hT' : (P.T : ℝ) ≠ 0 := by exact_mod_cast hT
    have hcube : (P.T - (i : ℕ) - 1) ^ 3 ≤ (P.T - (i : ℕ)) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    rw [Nat.cast_sub hcube]
    have hNa : P.Ng - (a : ℕ) = 1 := by omega
    rw [hNa, show P.T - (i : ℕ) - 1 = P.T - ((i : ℕ) + 1) by omega]
    push_cast [Nat.cast_sub hi.le, Nat.cast_sub (show (i : ℕ) + 1 ≤ P.T by omega)]
    field_simp

/-! ## Arrays, square roots and the height part -/

lemma getD_map_range {α : Type*} (f : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    ((Array.range n).map f).getD i d = f i := by
  simp [hi]

lemma getD_map_of_lt {α β : Type*} (f : α → β) (a : Array α) {i : ℕ} (hi : i < a.size)
    {d : β} {d' : α} : (a.map f).getD i d = f (a.getD i d') := by
  simp [Array.getElem?_eq_getElem hi]

lemma size_map_range {α : Type*} (f : ℕ → α) (n : ℕ) : ((Array.range n).map f).size = n := by
  simp

/-- `n ≤ (ceilSqrt n)²`. -/
theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  have := Nat.lt_succ_sqrt n
  simp only [Nat.succ_eq_add_one] at this
  split_ifs with h <;> omega

/-- The value of `isqrtUp` does not depend on its `Float` candidate: `isqrtUp n = ceilSqrt n`
for every value of the candidate (review of WP-U5, finding 1, Option 1). -/
theorem isqrtUp_eq_ceilSqrt (n : ℕ) : isqrtUp n = ceilSqrt n := by
  unfold isqrtUp
  generalize (Float.sqrt n.toUInt64.toFloat).toUInt64.toNat = f
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  unfold ceilSqrt
  generalize Nat.sqrt n = s at h1 h2 ⊢
  have lt_iff : ∀ a b : ℕ, a * a < b * b ↔ a < b := fun a b => Nat.mul_self_lt_mul_self_iff
  simp only
  split_ifs with ha hb hc hd he
  · rcases hb with hb | hb
    · subst hb
      have hs : s * s = 0 := by omega
      have : s = 0 := by simpa using hs
      omega
    · have e1 : f - 1 < s := (lt_iff _ _).1 (by omega)
      have e2 : s < f + 1 := (lt_iff _ _).1 (by nlinarith)
      omega
  · rcases hb with hb | hb
    · subst hb; omega
    · have e1 : f - 1 < s + 1 := (lt_iff _ _).1 (by nlinarith)
      have e2 : s < f := (lt_iff _ _).1 (by omega)
      omega
  · rfl
  · rfl
  · have e1 : f < s := (lt_iff _ _).1 (by omega)
    have e2 : s < f + 2 := (lt_iff _ _).1 (by nlinarith)
    omega
  · have e1 : f < s + 1 := (lt_iff _ _).1 (by nlinarith)
    have e2 : s < f + 1 := (lt_iff _ _).1 (by omega)
    omega
  · rfl
  · rfl

/-- `n ≤ (isqrtUp n)²`. -/
theorem le_isqrtUp_sq (n : ℕ) : n ≤ isqrtUp n * isqrtUp n := by
  rw [isqrtUp_eq_ceilSqrt]
  exact le_ceilSqrt_sq n

/-- `√x ≤ isqrtUp X / S` when `x ≤ X / S²`. -/
theorem sqrt_le_isqrtUp {x : ℝ} {X : ℕ} {S : ℝ} (hS : 0 < S) (hx : x ≤ X / S ^ 2) :
    Real.sqrt x ≤ (isqrtUp X : ℝ) / S := by
  have h1 : (X : ℝ) ≤ (isqrtUp X : ℝ) ^ 2 := by
    have := le_isqrtUp_sq X
    rw [sq]; exact_mod_cast this
  rw [Real.sqrt_le_left (by positivity)]
  calc x ≤ X / S ^ 2 := hx
    _ ≤ (isqrtUp X : ℝ) ^ 2 / S ^ 2 := by gcongr
    _ = ((isqrtUp X : ℝ) / S) ^ 2 := by ring

/-- The height part of Definition 9.5 for the equal grid is bounded by `hUpOf` at the index
difference `absDiff (b m + u) (b' m + v)`. -/
theorem height_le (hG : EqGrid P G) (S : SubGrid G) (hm : S.m = P.m) (b b' : Fin G.Ny)
    (u v : Fin S.m) :
    (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b' ≤
      (hUpOf P.hNum P.hExp P.scaleExp P.Ny P.m
        (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) : ℝ) / (10 ^ P.scaleExp) ^ 2 := by
  have hNy : (G.Ny : ℝ) = P.Ny := by exact_mod_cast hG.Ny_eq
  have hmR : (S.m : ℝ) = P.m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < G.Ny := by exact_mod_cast G.Ny_pos
  have hm0 : (0 : ℝ) < S.m := by exact_mod_cast S.m_pos
  have hh := hG.h_eq
  set n := absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)
  have hn : ((n : ℕ) : ℝ) ^ 2 = (((b : ℕ) * P.m + u : ℕ) - ((b' : ℕ) * P.m + v : ℕ) : ℝ) ^ 2 := by
    simp only [n, absDiff]
    split_ifs with h
    · rw [Nat.cast_sub h]
    · rw [Nat.cast_sub (by omega)]; ring
  have e : (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b' =
      G.h ^ 2 * (6 * (n : ℝ) ^ 2 + 1) / (6 * (G.Ny : ℝ) ^ 2 * (S.m : ℝ) ^ 2) := by
    rw [hn]
    simp only [SubGrid.hSubMid, SubGrid.hSubVar, hG.t_eq, Fin.val_castSucc, Fin.val_succ]
    push_cast
    rw [← hmR]
    field_simp
    ring
  rw [e]
  have hpos : 0 < 6 * P.Ny ^ 2 * P.m ^ 2 * 2 ^ (2 * P.hExp) := by
    have : 0 < P.Ny := hG.Ny_eq ▸ G.Ny_pos
    have : 0 < P.m := hm ▸ S.m_pos
    positivity
  have h2 := ceilDivN_ge ((10 ^ P.scaleExp) ^ 2 * P.hNum ^ 2 * (6 * n ^ 2 + 1)) hpos
  unfold hUpOf
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h2
  rw [hh, hNy, hmR]
  push_cast
  field_simp
  ring

/-! ## The class data arrays -/

section ClassDataArrays

variable (P : UInst)

lemma cd_nS {a : ℕ} (ha : a < P.Ng) : (classData P).nS.getD a 0 = nSubOf P.Ng P.m P.T a := by
  simp only [classData]; exact getD_map_range _ ha 0

lemma cd_wD {a : ℕ} (ha : a < P.Ng) : (classData P).wD.getD a 0 = wDenOf P.Ng P.m P.T a := by
  simp only [classData]; exact getD_map_range _ ha 0

lemma cd_hU {n : ℕ} (hn : n < P.Ny * P.m) :
    (classData P).hU.getD n 0 = hUpOf P.hNum P.hExp P.scaleExp P.Ny P.m n := by
  simp only [classData]; exact getD_map_range _ hn 0

lemma cd_wN {a i : ℕ} (ha : a < P.Ng) (hi : i < nSubOf P.Ng P.m P.T a) :
    ((classData P).wN.getD a #[]).getD i 0 = wNumOf P.Ng P.m P.T a i := by
  simp only [classData]; rw [getD_map_range _ ha]; exact getD_map_range _ hi 0

lemma subMoms_getElem {a i : ℕ} (hi : i < (subMoms P a).size) :
    (subMoms P a)[i] = subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i)
      (survNum P.Ng P.m P.T a (i + 1)) (survDen P.Ng P.m P.T a) := by
  simp [subMoms]

lemma subMoms_size (a : ℕ) : (subMoms P a).size = nSubOf P.Ng P.m P.T a := by
  simp [subMoms]

lemma cd_mu {a i : ℕ} (ha : a < P.Ng) (hi : i < nSubOf P.Ng P.m P.T a) :
    ((classData P).mu.getD a #[]).getD i 0 = (subMom P.hNum P.hExp P.scaleExp
      (survNum P.Ng P.m P.T a i) (survNum P.Ng P.m P.T a (i + 1))
        (survDen P.Ng P.m P.T a)).mu := by
  have h1 : i < (subMoms P a).size := by rw [subMoms_size]; exact hi
  simp only [classData, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ha,
    ite_true, Option.map_some, Option.getD_some, Array.getElem?_eq_getElem h1,
    subMoms_getElem P h1]

lemma cd_var {a i : ℕ} (ha : a < P.Ng) (hi : i < nSubOf P.Ng P.m P.T a) :
    ((classData P).var.getD a #[]).getD i 0 = (subMom P.hNum P.hExp P.scaleExp
      (survNum P.Ng P.m P.T a i) (survNum P.Ng P.m P.T a (i + 1))
        (survDen P.Ng P.m P.T a)).var := by
  have h1 : i < (subMoms P a).size := by rw [subMoms_size]; exact hi
  simp only [classData, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ha,
    ite_true, Option.map_some, Option.getD_some, Array.getElem?_eq_getElem h1,
    subMoms_getElem P h1]

lemma cd_ok {a i : ℕ} (hok : (classData P).ok = true) (ha : a < P.Ng)
    (hi : i < nSubOf P.Ng P.m P.T a) :
    (subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i) (survNum P.Ng P.m P.T a (i + 1))
      (survDen P.Ng P.m P.T a)).ok = true := by
  simp only [classData] at hok
  rw [Array.all_eq_true] at hok
  have ha' : a < ((Array.range P.Ng).map fun a => subMoms P a).size := by simpa using ha
  have h1 := hok a ha'
  simp only [Array.getElem_map, Array.getElem_range] at h1
  rw [Array.all_eq_true] at h1
  have h1i : i < (subMoms P a).size := by rw [subMoms_size]; exact hi
  have h2 := h1 i h1i
  rw [subMoms_getElem P h1i] at h2
  exact h2

end ClassDataArrays

/-! ## The sum over the sub-class tuples -/

lemma getD_set! (acc : Array ℕ) (i j v : ℕ) (hi : i < acc.size) :
    (acc.set! i v).getD j 0 = if j = i then v else acc.getD j 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

lemma innerV_eq (rr : Array ℕ) (x : ℕ) : ∀ n acc,
    innerV rr x n acc = acc + ∑ v ∈ Finset.range n, rr.getD (absDiff x v) 0
  | 0, acc => by simp [innerV]
  | n + 1, acc => by rw [innerV, innerV_eq rr x n, Finset.sum_range_succ]; ring

lemma innerU_eq (rr : Array ℕ) (m δ : ℕ) : ∀ n acc,
    innerU rr m δ n acc = acc + ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range m,
      rr.getD (absDiff (δ * m + u) v) 0
  | 0, acc => by simp [innerU]
  | n + 1, acc => by rw [innerU, innerU_eq rr m δ n, innerV_eq, Finset.sum_range_succ]; ring

lemma innerSum_eq (rr : Array ℕ) (m δ : ℕ) : innerSum rr m δ =
    ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range m, rr.getD (absDiff (δ * m + u) v) 0 := by
  simp [innerSum, innerU_eq]

lemma leafAdd_size (rr : Array ℕ) (m w : ℕ) : ∀ n acc, (leafAdd rr m w n acc).size = acc.size
  | 0, _ => rfl
  | n + 1, acc => by rw [leafAdd, leafAdd_size]; simp

lemma leafAdd_getD (rr : Array ℕ) (m w : ℕ) : ∀ n (acc : Array ℕ), n ≤ acc.size → ∀ δ,
    (leafAdd rr m w n acc).getD δ 0 = acc.getD δ 0 + if δ < n then w * innerSum rr m δ else 0
  | 0, acc, _, δ => by simp [leafAdd]
  | n + 1, acc, hn, δ => by
    rw [leafAdd, leafAdd_getD rr m w n _ (by simp; omega), getD_set! acc n δ _ (by omega)]
    by_cases h : δ = n
    · subst h; simp
    · simp only [h, ite_false]
      by_cases h2 : δ < n
      · simp [h2, show δ < n + 1 by omega]
      · simp [h2, show ¬ δ < n + 1 by omega]

lemma fold_vec (Ny : ℕ) (F : ℕ → Array ℕ → Array ℕ) (c : ℕ → ℕ → ℕ)
    (hsz : ∀ i acc, acc.size = Ny → (F i acc).size = Ny)
    (hF : ∀ i acc, acc.size = Ny → ∀ δ < Ny, (F i acc).getD δ 0 = acc.getD δ 0 + c i δ) :
    ∀ n (acc : Array ℕ), acc.size = Ny →
      (Nat.fold n (fun i _ a => F i a) acc).size = Ny ∧
      ∀ δ < Ny, (Nat.fold n (fun i _ a => F i a) acc).getD δ 0 =
        acc.getD δ 0 + ∑ i ∈ Finset.range n, c i δ
  | 0, acc, h => by simp [h]
  | n + 1, acc, h => by
    obtain ⟨h1, h2⟩ := fold_vec Ny F c hsz hF n acc h
    rw [Nat.fold_succ]
    refine ⟨hsz n _ h1, fun δ hδ => ?_⟩
    rw [hF n _ h1 δ hδ, h2 δ hδ, Finset.sum_range_succ]
    ring

variable (cd : ClassData) (Ny m : ℕ)

/-- The weighted sum of `kSum` over the tuples of sub-class indices (exact, in `ℕ`). -/
noncomputable def tupleTerm {k : ℕ} (gs : Fin k → ℕ) (MU VAR W δ : ℕ)
    (i : (l : Fin k) → Fin (cd.nS.getD (gs l) 0)) : ℕ :=
  W * (∏ l, (cd.wN.getD (gs l) #[]).getD (i l) 0) *
    innerSum (rrOf cd.hU (Ny * m) ((MU + ∑ l, (cd.mu.getD (gs l) #[]).getD (i l) 0) *
      (MU + ∑ l, (cd.mu.getD (gs l) #[]).getD (i l) 0) +
        (VAR + ∑ l, (cd.var.getD (gs l) #[]).getD (i l) 0))) m δ

theorem kSum_spec : ∀ (k : ℕ) (gs : Fin k → ℕ) (MU VAR W : ℕ) (acc : Array ℕ), acc.size = Ny →
    (kSum cd Ny m (List.ofFn gs) MU VAR W acc).size = Ny ∧
    ∀ δ < Ny, (kSum cd Ny m (List.ofFn gs) MU VAR W acc).getD δ 0 = acc.getD δ 0 +
      ∑ i, tupleTerm cd Ny m gs MU VAR W δ i
  | 0, gs, MU, VAR, W, acc, h => by
    simp only [List.ofFn_zero, kSum]
    refine ⟨by rw [leafAdd_size, h], fun δ hδ => ?_⟩
    rw [leafAdd_getD _ _ _ _ _ h.ge, ite_eq_left hδ]
    simp [tupleTerm]
  | k + 1, gs, MU, VAR, W, acc, h => by
    rw [List.ofFn_succ, kSum]
    have IH := fun MU' VAR' W' acc' h' =>
      kSum_spec k (fun l => gs l.succ) MU' VAR' W' acc' h'
    obtain ⟨hs, hv⟩ := fold_vec Ny _ (fun i δ => ∑ i', tupleTerm cd Ny m (fun l => gs l.succ)
        (MU + (cd.mu.getD (gs 0) #[]).getD i 0) (VAR + (cd.var.getD (gs 0) #[]).getD i 0)
        (W * (cd.wN.getD (gs 0) #[]).getD i 0) δ i')
      (fun i acc h' => (IH _ _ _ acc h').1) (fun i acc h' => (IH _ _ _ acc h').2)
      (cd.nS.getD (gs 0) 0) acc h
    refine ⟨hs, fun δ hδ => ?_⟩
    rw [hv δ hδ]
    congr 1
    rw [← (Fin.consEquiv (fun l : Fin (k + 1) => Fin (cd.nS.getD (gs l) 0))).sum_comp,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [tupleTerm, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    ring_nf

/-! ## The bound of `κ̄` by the table -/

/-- Horner form of a list of digits in base `Ng` (least significant first). -/
def encList (Ng : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + Ng * encList Ng ds

lemma digitsOf_encList (Ng : ℕ) : ∀ ds : List ℕ, (∀ d ∈ ds, d < Ng) →
    digitsOf Ng ds.length (encList Ng ds) = ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : d < Ng := h d (by simp)
    have hNg : 0 < Ng := by omega
    simp only [List.length_cons, digitsOf, encList]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hNg,
      Nat.div_eq_of_lt hd, zero_add, digitsOf_encList Ng ds (fun d' hd' => h d' (by simp [hd']))]

lemma encList_lt (Ng : ℕ) : ∀ ds : List ℕ, (∀ d ∈ ds, d < Ng) → encList Ng ds < Ng ^ ds.length
  | [], _ => by simp [encList]
  | d :: ds, h => by
    have hd : d < Ng := h d (by simp)
    have ih := encList_lt Ng ds (fun d' hd' => h d' (by simp [hd']))
    simp only [encList, List.length_cons, pow_succ]
    have : Ng * encList Ng ds + Ng ≤ Ng * Ng ^ ds.length := by
      have := Nat.mul_le_mul_left Ng ih
      rw [Nat.mul_succ] at this
      exact this
    nlinarith

lemma absDiff_add_add (x y c : ℕ) : absDiff (x + c) (y + c) = absDiff x y := by
  unfold absDiff
  split_ifs <;> omega

lemma absDiff_comm (x y : ℕ) : absDiff x y = absDiff y x := by
  unfold absDiff
  split_ifs <;> omega

lemma absDiff_lt {x y N : ℕ} (hx : x < N) (hy : y < N) : absDiff x y < N := by
  unfold absDiff
  split_ifs <;> omega

/-- The digits of the gap classes of an edge, as a list of natural numbers. -/
def gsList {G : StripGrid} {k : ℕ} (gs : Fin k → Fin G.Ng) : List ℕ := List.ofFn fun l => (gs l : ℕ)

set_option maxHeartbeats 1000000 in
-- the sum over the tuples of sub-classes, with several rewrites under binders
/-- **The table bounds `κ̄`** (Definition 9.5): for the classes and sub-classes of an instance,
`κ̄(k; gs; b, b') ≤ costRow[|b - b'|] / S`. -/
theorem kappaBar_le_costRow (hG : EqGrid P G) (S : SubGrid G) (hS : EqSub P S)
    (hok : (classData P).ok = true) (k : ℕ) (gs : Fin k → Fin G.Ng) (b b' : Fin G.Ny) :
    kappaBar S k gs b b' ≤
      ((costRow (classData P) P.Ng P.Ny P.m k (encList P.Ng (gsList gs))).getD
        (absDiff b b') 0 : ℝ) / 10 ^ P.scaleExp := by
  set cd := classData P with hcd
  have hm : 0 < P.m := hS.m_eq ▸ S.m_pos
  have hNy0 : 0 < P.Ny := hG.Ny_eq ▸ G.Ny_pos
  have hS10 : (0 : ℝ) < 10 ^ P.scaleExp := by positivity
  have hga : ∀ l, ((gs l : ℕ)) < P.Ng := fun l => hG.Ng_eq ▸ (gs l).isLt
  have hdig : digitsOf P.Ng k (encList P.Ng (gsList gs)) = gsList gs := by
    have := digitsOf_encList P.Ng (gsList gs) (by
      intro d hd
      simp only [gsList, List.mem_ofFn] at hd
      obtain ⟨l, rfl⟩ := hd
      exact hga l)
    simpa [gsList] using this
  set δ := absDiff (b : ℕ) b'
  have hδ : δ < P.Ny := absDiff_lt (hG.Ny_eq ▸ b.isLt) (hG.Ny_eq ▸ b'.isLt)
  -- the row of the table
  obtain ⟨hsz, hval⟩ := kSum_spec cd P.Ny P.m k (fun l => (gs l : ℕ)) 0 0 1
    (Array.replicate P.Ny 0) (by simp)
  set N := ∑ i, tupleTerm cd P.Ny P.m (fun l => (gs l : ℕ)) 0 0 1 δ i with hN
  set Dw : ℕ := ∏ l, wDenOf P.Ng P.m P.T (gs l) with hDw
  have hwD0 : ∀ a, 0 < wDenOf P.Ng P.m P.T a := by
    intro a; unfold wDenOf; split_ifs with h
    · exact hm
    · have : P.T ≠ 0 := by tauto
      positivity
  have hDw0 : 0 < Dw := Finset.prod_pos fun l _ => hwD0 _
  have hrow : (costRow cd P.Ng P.Ny P.m k (encList P.Ng (gsList gs))).getD δ 0 =
      ceilDivN N (Dw * (P.m * P.m)) := by
    unfold costRow
    rw [hdig]
    simp only [gsList]
    rw [getD_map_of_lt _ _ (by rw [hsz]; exact hδ), hval δ hδ]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hδ, ite_true,
      Option.getD_some, zero_add]
    congr 1
    rw [← List.prod_eq_foldl, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply]
    rw [hDw]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by
      rw [← Array.getD_eq_getD_getElem?]; exact cd_wD P (hga l)
  rw [hrow]
  refine le_trans ?_ (div_le_div_of_nonneg_right (ceilDivN_ge N (by positivity)) hS10.le)
  -- reindex the tuples of `κ̄` by the tuples of the table
  have hnS : ∀ l, S.nSub (gs l) = cd.nS.getD (gs l) 0 := fun l => by
    rw [hS.n_eq, cd_nS P (hga l)]
  let e : ((l : Fin k) → Fin (S.nSub (gs l))) ≃ ((l : Fin k) → Fin (cd.nS.getD (gs l) 0)) :=
    Equiv.piCongrRight fun l => finCongr (hnS l)
  have he : ∀ i l, ((e i l : ℕ)) = (i l : ℕ) := fun _ _ => rfl
  rw [hN, Nat.cast_sum, Finset.sum_div, Finset.sum_div, ← e.sum_comp]
  unfold kappaBar
  refine Finset.sum_le_sum fun i _ => ?_
  -- the bounds of the sub-classes of the tuple `i`
  have hi : ∀ l, ((i l : ℕ)) < nSubOf P.Ng P.m P.T (gs l) := fun l => by
    have h1 := (i l).isLt
    have h2 := hS.n_eq (gs l)
    omega
  have hokl := fun l => cd_ok P hok (hga l) (hi l)
  have hspec := fun l => subMom_spec hG S hS (gs l) (i l) (hokl l)
  have hom := fun l => omega_spec hG S hS (gs l) (i l) (hokl l)
  set MU := ∑ l, (cd.mu.getD (gs l) #[]).getD (e i l) 0 with hMU
  set VAR := ∑ l, (cd.var.getD (gs l) #[]).getD (e i l) 0 with hVAR
  set W := ∏ l, (cd.wN.getD (gs l) #[]).getD (e i l) 0 with hW
  have hMU' : (MU : ℝ) = ∑ l, ((subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T (gs l) (i l))
      (survNum P.Ng P.m P.T (gs l) (i l + 1)) (survDen P.Ng P.m P.T (gs l))).mu : ℝ) := by
    rw [hMU]; push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [he, cd_mu P (hga l) (hi l)]
  have hVAR' : (VAR : ℝ) = ∑ l, ((subMom P.hNum P.hExp P.scaleExp
      (survNum P.Ng P.m P.T (gs l) (i l)) (survNum P.Ng P.m P.T (gs l) (i l + 1))
        (survDen P.Ng P.m P.T (gs l))).var : ℝ) := by
    rw [hVAR]; push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [he, cd_var P (hga l) (hi l)]
  have hW' : (∏ l, S.omega (gs l) (i l)) = (W : ℝ) / Dw := by
    rw [hW, hDw]; push_cast
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun l _ => by rw [hom l, he, cd_wN P (hga l) (hi l)]
  -- the gap part: `A ≤ X / S²`
  set A := (∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) with hA
  set X := (0 + MU) * (0 + MU) + (0 + VAR) with hX
  have hAX : A ≤ (X : ℝ) / (10 ^ P.scaleExp) ^ 2 := by
    have h1 : 0 ≤ ∑ l, S.subMean (gs l) (i l) :=
      Finset.sum_nonneg fun l _ => (hspec l).2.1
    have h2 : ∑ l, S.subMean (gs l) (i l) ≤ (MU : ℝ) / 10 ^ P.scaleExp := by
      rw [hMU', Finset.sum_div]
      exact Finset.sum_le_sum fun l _ => (hspec l).2.2.1
    have h3 : ∑ l, S.subVar (gs l) (i l) ≤ (VAR : ℝ) / (10 ^ P.scaleExp) ^ 2 := by
      rw [hVAR', Finset.sum_div]
      exact Finset.sum_le_sum fun l _ => (hspec l).2.2.2
    have h4 : (∑ l, S.subMean (gs l) (i l)) ^ 2 ≤ ((MU : ℝ) / 10 ^ P.scaleExp) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    rw [hA, hX]
    push_cast
    rw [show ((0 + (MU : ℝ)) * (0 + MU) + (0 + VAR)) / (10 ^ P.scaleExp) ^ 2 =
      ((MU : ℝ) / 10 ^ P.scaleExp) ^ 2 + (VAR : ℝ) / (10 ^ P.scaleExp) ^ 2 by
        field_simp; ring]
    linarith
  -- one square root per pair of height sub-classes
  set rr := rrOf cd.hU (P.Ny * P.m) X with hrr
  have hmR : (S.m : ℝ) = P.m := by exact_mod_cast hS.m_eq
  have hbN : (b : ℕ) < P.Ny := hG.Ny_eq ▸ b.isLt
  have hb'N : (b' : ℕ) < P.Ny := hG.Ny_eq ▸ b'.isLt
  have hidx : ∀ (c : ℕ) (u : Fin S.m), c < P.Ny → c * P.m + u < P.Ny * P.m := by
    intro c u hc
    have hu : (u : ℕ) < P.m := hS.m_eq ▸ u.isLt
    nlinarith
  have hsq : ∀ u v : Fin S.m,
      Real.sqrt (A + ((S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b')) ≤
        (rr.getD (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) 0 : ℝ) / 10 ^ P.scaleExp := by
    intro u v
    have hn := absDiff_lt (hidx b u hbN) (hidx b' v hb'N)
    rw [hrr]
    unfold rrOf
    rw [getD_map_range _ hn, cd_hU P hn]
    apply sqrt_le_isqrtUp hS10
    have hH := height_le hG S hS.m_eq b b' u v
    push_cast
    rw [add_div]
    linarith
  -- the sum over the height sub-classes is `innerSum`
  have hsum : ∑ u : Fin S.m, ∑ v : Fin S.m,
      (rr.getD (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) 0 : ℝ) =
        (innerSum rr P.m δ : ℝ) := by
    rw [innerSum_eq]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun u => ∑ v : Fin S.m,
      (rr.getD (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) 0 : ℝ)) S.m]
    rw [Finset.sum_congr rfl fun (u : ℕ) _ => Fin.sum_univ_eq_sum_range (fun v =>
      (rr.getD (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) 0 : ℝ)) S.m]
    rw [hS.m_eq]
    rcases le_or_gt (b' : ℕ) b with hbb | hbb
    · have hδe : δ = b - b' := by simp only [δ, absDiff, hbb, ite_true]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hδe, show (b : ℕ) * P.m + u = ((b : ℕ) - b') * P.m + u + b' * P.m by
        rw [Nat.sub_mul]; have := Nat.mul_le_mul_right P.m hbb; omega,
        show (b' : ℕ) * P.m + v = v + b' * P.m by ring, absDiff_add_add]
    · have hδe : δ = b' - b := by
        simp only [δ, absDiff, show ¬ ((b' : ℕ) ≤ b) by omega, ite_false]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [absDiff_comm, hδe, show (b' : ℕ) * P.m + u = ((b' : ℕ) - b) * P.m + u + b * P.m by
        rw [Nat.sub_mul]; have := Nat.mul_le_mul_right P.m hbb.le; omega,
        show (b : ℕ) * P.m + v = v + b * P.m by ring, absDiff_add_add]
  -- combine
  have hc0 : 0 ≤ (∏ l, S.omega (gs l) (i l)) / (S.m : ℝ) ^ 2 := by
    rw [hW']; positivity
  calc ∑ u : Fin S.m, ∑ v : Fin S.m, (∏ l, S.omega (gs l) (i l)) / (S.m : ℝ) ^ 2 *
        Real.sqrt ((∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
          (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b')
      ≤ ∑ u : Fin S.m, ∑ v : Fin S.m, (∏ l, S.omega (gs l) (i l)) / (S.m : ℝ) ^ 2 *
          ((rr.getD (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) 0 : ℝ) /
            10 ^ P.scaleExp) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have := hsq u v
        rw [show (∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
          (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b' =
            A + ((S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b') by
              rw [hA]; ring]
        exact this
    _ = (∏ l, S.omega (gs l) (i l)) / (S.m : ℝ) ^ 2 / 10 ^ P.scaleExp *
          ∑ u : Fin S.m, ∑ v : Fin S.m,
            (rr.getD (absDiff ((b : ℕ) * P.m + u) ((b' : ℕ) * P.m + v)) 0 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
    _ = (tupleTerm cd P.Ny P.m (fun l => (gs l : ℕ)) 0 0 1 δ (e i) : ℝ) /
          ((Dw * (P.m * P.m) : ℕ) : ℝ) / 10 ^ P.scaleExp := by
        rw [hsum, hW', hmR]
        unfold tupleTerm
        push_cast
        have hDwR : (0 : ℝ) < Dw := by exact_mod_cast hDw0
        have hmR0 : (0 : ℝ) < P.m := by exact_mod_cast hm
        field_simp
        rw [hW]
        push_cast
        rfl

/-- The rows of `costTable`. -/
theorem costTable_getD (cd : ClassData) (w Ng Ny m : ℕ) {k g : ℕ} (hk : k ≤ w) (hg : g < Ng ^ k) :
    ((costTable cd w Ng Ny m).getD k #[]).getD g #[] = costRow cd Ng Ny m k g := by
  unfold costTable
  rw [getD_map_range _ (Nat.lt_succ_of_le hk), getD_map_range _ hg]

/-- The gap index of a tuple of classes is a valid row index. -/
theorem encList_gsList_lt {G : StripGrid} (hG : EqGrid P G) {k : ℕ} (gs : Fin k → Fin G.Ng) :
    encList P.Ng (gsList gs) < P.Ng ^ k := by
  have := encList_lt P.Ng (gsList gs) (by
    intro d hd
    simp only [gsList, List.mem_ofFn] at hd
    obtain ⟨l, rfl⟩ := hd
    exact hG.Ng_eq ▸ (gs l).isLt)
  simpa [gsList] using this

end WP_U5

end TSPConstant
