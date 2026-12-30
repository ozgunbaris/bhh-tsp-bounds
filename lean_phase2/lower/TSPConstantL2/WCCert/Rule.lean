/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.WCCert.Claims

/-!
# The claim bound of a fine cell (W3, checker part)

`fineLFC_sound`: for a shape of `𝒟₄` with six different distances and a size `r` with
`sm ≤ -c/r ≤ sp`, the mode-1 bound `TSPCheckL2.WC.fineLFC` of a fine record bounds `χ₄^C / r`
from below. This is the rule of `mft/impl/group/README.md` Section 3,

`Δ*_C ≥ min over f ∈ Φ_v × Φ_z of [Δ̲_{𝒯(f)} - Σ_x Ĉ_x(f)]`,

for the candidates `Φ_v`, `Φ_z` of phase 1 (`W.far`, ties dropped); the hypothesis `hF` (as in
phase-1 `fineLF_sound`) says that the true farthest points are candidates.

Steps:
* `uHat_hf`, `sHat_hf`, `addC_hf`: the rounding of the checker;
* `sHat_claim`, `cHat_hf`, `cdegC_hf`: `Ĉ_y(f)` bounds the claim `C(y) / r` from above for the
  true farthest points `f` (`Claims.lean`, `Decide.lean`);
* `minC_after`, `minC_before`: the loop over the combinations returns a lower bound of `χ₄^C / r`
  once the true combination is among the flagged ones;
* `fineLFC_core`, `fineLFC_sound`.
-/

open Finset

namespace TSPConstantL2.WCCert

open TSPConstant TSPConstant.WP_N9 TSPConstant.WP_N9b TSPConstant.WP_N11
open TSPCheck TSPCheck.FloatDir TSPCheck.WFast TSPCheckL2.WC
open BHHBounds (Pt euclidDist)

/-! ### The checker functions against phase 1 -/

theorem pid_eq (a b : Fin 4) (h : a ≠ b) : pid a.val b.val = pidx a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

theorem tIdx_eq {f2 f3 : Fin 4} (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3) :
    tIdx (vcode f2) (zcode f3) = tcode (decide (f2 = 0 ∨ f3 = 0)) (decide (f2 = 1 ∨ f3 = 1)) := by
  fin_cases f2 <;> fin_cases f3 <;> first | exact absurd rfl hf2 | exact absurd rfl hf3 | rfl

theorem fvOk_eq (R : W.FineRec Float) {f2 : Fin 4} (hf2 : f2 ≠ 2) :
    (ofRecC R).fvOk (vcode f2) = candV R.F f2 := by
  fin_cases f2 <;> first | exact absurd rfl hf2 | rfl

theorem fzOk_eq (R : W.FineRec Float) {f3 : Fin 4} (hf3 : f3 ≠ 3) :
    (ofRecC R).fzOk (zcode f3) = candZ R.F f3 := by
  fin_cases f3 <;> first | exact absurd rfl hf3 | rfl

/-- The array of the four values of `Δ̲` in `fineLFC`. -/
theorem getD_dT (w u : F6) {t : ℕ} (ht : t < 4) :
    (#[Thunk.mk fun _ => dT0 w u, Thunk.mk fun _ => dT1 w u, Thunk.mk fun _ => dT2 w u,
      Thunk.mk fun _ => dT3 w u].getD t (Thunk.pure zero)).get = dT w u t := by
  interval_cases t <;> rfl

/-! ### Float lemmas of the claim bound -/

section Float

variable {a b d : Float} {A X : ℝ}

theorem min2_mem {P : Float → Prop} (ha : P a) (hb : P b) : P (min2 a b) := by
  unfold min2; split_ifs <;> assumption

theorem hf_half : HF half (1 / 2) := fun _ => by rw [half_val]

theorem lf_minS_left (ha : LF a X) : LF (minS a d) X := fun h => by
  obtain ⟨f1, -, l1, -⟩ := minS_spec h
  exact l1.trans (ha f1)

theorem lf_minS_right (hd : LF d X) : LF (minS a d) X := fun h => by
  obtain ⟨-, f2, -, l2⟩ := minS_spec h
  exact l2.trans (hd f2)

/-- `uHat` bounds `T` from above when `T ≤ w̄_e` and `T ≤ (w̄_e - w̲_{p r})₊` for each flagged
partner `r`. -/
theorem uHat_hf (w u : F6) (fv fz y p : ℕ) {T We W1 W2 : ℝ}
    (hu : HF (u.get (pid y p)) We) (hw1 : LF (w.get (pid p (rest2 y p).1)) W1)
    (hw2 : LF (w.get (pid p (rest2 y p).2)) W2) (hT0 : T ≤ We)
    (hT1 : isPartner fv fz y p (rest2 y p).1 = true → T ≤ max (We - W1) 0)
    (hT2 : isPartner fv fz y p (rest2 y p).2 = true → T ≤ max (We - W2) 0) :
    HF (uHat w u fv fz y p) T := by
  have hd1 : HF (posHi (subUp (u.get (pid y p)) (w.get (pid p (rest2 y p).1))))
      (max (We - W1) 0) := hf_posHi (hf_subUp hu hw1)
  have hd2 : HF (posHi (subUp (u.get (pid y p)) (w.get (pid p (rest2 y p).2))))
      (max (We - W2) 0) := hf_posHi (hf_subUp hu hw2)
  unfold uHat
  dsimp only
  cases ha : isPartner fv fz y p (rest2 y p).1 <;> cases hb : isPartner fv fz y p (rest2 y p).2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hu.mono hT0
  · exact hd2.mono (hT2 hb)
  · exact hd1.mono (hT1 ha)
  · unfold min2
    split_ifs
    · exact hd1.mono (hT1 ha)
    · exact hd2.mono (hT2 hb)

/-- `sHat` bounds `(share2 / 2) T` from above. -/
theorem sHat_hf (w u : F6) (fv fz y p : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hU : HF (uHat w u fv fz y p) T) :
    HF (sHat w u fv fz y p) ((share2 fv fz y p : ℝ) / 2 * T) := by
  have h2 := share2_le fv fz y p
  unfold sHat
  dsimp only
  split_ifs with h0 h1
  · simp only [beq_iff_eq] at h0
    rw [h0]
    exact hf_zero (by simp)
  · simp only [beq_iff_eq] at h1
    rw [h1]
    exact (hf_mulUp hU hf_half hT (by norm_num)).mono (le_of_eq (by push_cast; ring))
  · simp only [beq_iff_eq] at h0 h1
    have : share2 fv fz y p = 2 := by omega
    rw [this]
    exact hU.mono (le_of_eq (by push_cast; ring))

theorem lf_ite {p : Prop} [Decidable p] (ha : p → LF a X) (hb : ¬p → LF b X) :
    LF (if p then a else b) X := by
  split_ifs with h
  · exact ha h
  · exact hb h

theorem fin_ite {p : Prop} [Decidable p] (ha : p → isFin a = true → 0 ≤ fval a)
    (hb : ¬p → isFin b = true → 0 ≤ fval b) :
    isFin (if p then a else b) = true → 0 ≤ fval (if p then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-- One step of `cdegC`: a term `c ≤ 0` is skipped, which is sound for any `C ≤ c`. -/
theorem addC_hf {acc c : Float} {A C : ℝ} (ha : HF acc A) (hc : HF c C) :
    HF (addC acc c) (A + C) := by
  unfold addC
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    have h1 := le_sound' _ _ h.1 zero_fin h.2
    rw [zero_val] at h1
    have h2 := hc h.1
    exact ha.mono (by linarith)
  · exact hf_addUp ha hc

end Float

/-! ### The claim bound against the claims of a shape -/

section Bound

variable {κ c r : ℝ} {x : Fin 4 → Pt} {f2 f3 : Fin 4} {w u : F6}

/-- The share of the checker is the share of Definition 5.1. -/
theorem share2_eq (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (hn2 : ∀ y, (sampleNear (dm x)).n2 y = (univ.erase y).erase (farF f2 f3 y)) {y p : Fin 4}
    (h : p ≠ y) :
    (share2 (vcode f2) (zcode f3) y.val p.val : ℝ) / 2 = (sampleNear (dm x)).share y p := by
  rw [share_eq hn2 h]
  unfold share2
  rw [farOf_eq f2 f3 hf2 hf3 y, farOf_eq f2 f3 hf2 hf3 p]
  by_cases c1 : farF f2 f3 y = p <;> by_cases c2 : farF f2 f3 p = y
  · have d1 : ((farF f2 f3 y).val == p.val) = true := beq_iff_eq.mpr (congrArg Fin.val c1)
    have d2 : ((farF f2 f3 p).val == y.val) = true := beq_iff_eq.mpr (congrArg Fin.val c2)
    simp only [d1, d2, c1, c2, ↓reduceIte]; norm_num
  · have d1 : ((farF f2 f3 y).val == p.val) = true := beq_iff_eq.mpr (congrArg Fin.val c1)
    have d2 : ((farF f2 f3 p).val == y.val) = false :=
      beq_eq_false_iff_ne.mpr fun h' => c2 (Fin.ext h')
    simp only [d1, d2, c1, c2, ↓reduceIte, Bool.false_eq_true]; norm_num
  · have d1 : ((farF f2 f3 y).val == p.val) = false :=
      beq_eq_false_iff_ne.mpr fun h' => c1 (Fin.ext h')
    have d2 : ((farF f2 f3 p).val == y.val) = true := beq_iff_eq.mpr (congrArg Fin.val c2)
    simp only [d1, d2, c1, c2, ↓reduceIte, Bool.false_eq_true]; norm_num
  · have d1 : ((farF f2 f3 y).val == p.val) = false :=
      beq_eq_false_iff_ne.mpr fun h' => c1 (Fin.ext h')
    have d2 : ((farF f2 f3 p).val == y.val) = false :=
      beq_eq_false_iff_ne.mpr fun h' => c2 (Fin.ext h')
    simp only [d1, d2, c1, c2, ↓reduceIte, Bool.false_eq_true]; norm_num

/-- A flagged partner of the checker is a partner of Definition 5.1. -/
theorem partner_of_flag (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (hn2 : ∀ y, (sampleNear (dm x)).n2 y = (univ.erase y).erase (farF f2 f3 y)) {y p p' : Fin 4}
    (hyp : y ≠ p) (hyp' : y ≠ p') (hpp : p ≠ p')
    (hf : isPartner (vcode f2) (zcode f3) y.val p.val p'.val = true) :
    p' ∈ (sampleNear (dm x)).partners y p := by
  obtain ⟨q, hqy, hqp, hqp', hall⟩ := fourth y p p' hyp hyp' hpp
  have hS : ({y, p, p'} : Finset (Fin 4)) = univ.erase q := by
    ext t
    simp only [mem_insert, mem_singleton, mem_erase, mem_univ, and_true]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Ne.symm hqy
      · exact Ne.symm hqp
      · exact Ne.symm hqp'
    · exact hall t
  rcases partner_bridge f2 f3 hf2 hf3 y p p' q hyp hyp' hpp hqy hqp hqp' hf with
    ⟨h1, h2⟩ | ⟨a, b, ha, hb, hab, hFa, hFb⟩
  · exact mem_partners_n2 hn2 (Ne.symm hyp) (Ne.symm hyp') (Ne.symm hpp) h1 h2
  · exact mem_partners_fam hn2 (Ne.symm hyp) (Ne.symm hyp') (Ne.symm hpp) hS ha hb hab hFa hFb

/-- **The bound `s_y(p) U_y(p)` of the checker** bounds the claim of `y` divided by `r`. -/
theorem sHat_claim (hr : 0 < r) (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (hn2 : ∀ y, (sampleNear (dm x)).n2 y = (univ.erase y).erase (farF f2 f3 y))
    (hwl : ∀ e < 6, LF (w.get e) (W6 κ c x e / r)) (hwu : ∀ e < 6, HF (u.get e) (W6 κ c x e / r))
    {y p : Fin 4} (hpy : p ≠ y) :
    HF (sHat w u (vcode f2) (zcode f3) y.val p.val)
      ((sampleNear (dm x)).claimTerm (wPair κ c (dm x)) y / r) := by
  obtain ⟨r1, r2, hr12, h1y, h1p, h2y, h2p, _⟩ := rest2_spec y p (Ne.symm hpy)
  have hwp : ∀ i j : Fin 4, i ≠ j → wPair κ c (dm x) i j / r = W6 κ c x (pid i.val j.val) / r :=
    fun i j hij => by rw [pid_eq i j hij, w_pidx κ c x i j hij]
  have hT := T_nonneg (κ := κ) (c := c) (x := x) y p
  have hU : HF (uHat w u (vcode f2) (zcode f3) y.val p.val) (Tc κ c x y p / r) := by
    refine uHat_hf w u _ _ _ _ (We := wPair κ c (dm x) y p / r)
      (W1 := wPair κ c (dm x) p r1 / r) (W2 := wPair κ c (dm x) p r2 / r) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hwp y p (Ne.symm hpy)]; exact hwu _ (pid_lt y p)
    · rw [hr12, hwp p r1 (Ne.symm h1p)]; exact hwl _ (pid_lt p r1)
    · rw [hr12, hwp p r2 (Ne.symm h2p)]; exact hwl _ (pid_lt p r2)
    · exact div_le_div_of_nonneg_right (T_le_w y p) hr.le
    · intro hf
      rw [hr12] at hf
      have hm := partner_of_flag (p' := r1) hf2 hf3 hn2 (Ne.symm hpy) (Ne.symm h1y)
        (Ne.symm h1p) hf
      have := div_le_div_of_nonneg_right (T_le_pair (κ := κ) (c := c) hm) hr.le
      rwa [← max_div_div_right hr.le, zero_div, sub_div] at this
    · intro hf
      rw [hr12] at hf
      have hm := partner_of_flag (p' := r2) hf2 hf3 hn2 (Ne.symm hpy) (Ne.symm h2y)
        (Ne.symm h2p) hf
      have := div_le_div_of_nonneg_right (T_le_pair (κ := κ) (c := c) hm) hr.le
      rwa [← max_div_div_right hr.le, zero_div, sub_div] at this
  refine (sHat_hf w u _ _ _ _ (div_nonneg hT hr.le) hU).mono ?_
  rw [share2_eq hf2 hf3 hn2 hpy, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (claim_le hpy) hr.le

/-- **`Ĉ_y(f)` bounds the claim of `y`** divided by `r`. -/
theorem cHat_hf (hr : 0 < r) (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (hn2 : ∀ y, (sampleNear (dm x)).n2 y = (univ.erase y).erase (farF f2 f3 y))
    (hwl : ∀ e < 6, LF (w.get e) (W6 κ c x e / r)) (hwu : ∀ e < 6, HF (u.get e) (W6 κ c x e / r))
    (y : Fin 4) :
    HF (cHat w u (vcode f2) (zcode f3) y.val)
      ((sampleNear (dm x)).claimTerm (wPair κ c (dm x)) y / r) := by
  obtain ⟨p0, p1, p2, e0, e1, e2, h0, h1, h2⟩ := cps_spec y
  unfold cHat
  dsimp only
  rw [e0, e1, e2]
  exact min2_mem (P := fun z => HF z _) (sHat_claim hr hf2 hf3 hn2 hwl hwu h0)
    (min2_mem (P := fun z => HF z _) (sHat_claim hr hf2 hf3 hn2 hwl hwu h1)
      (sHat_claim hr hf2 hf3 hn2 hwl hwu h2))

/-- **`Σ_x Ĉ_x(f)` bounds the sum of the claims** divided by `r`. -/
theorem cdegC_hf (hr : 0 < r) (hf2 : f2 ≠ 2) (hf3 : f3 ≠ 3)
    (hn2 : ∀ y, (sampleNear (dm x)).n2 y = (univ.erase y).erase (farF f2 f3 y))
    (hwl : ∀ e < 6, LF (w.get e) (W6 κ c x e / r)) (hwu : ∀ e < 6, HF (u.get e) (W6 κ c x e / r)) :
    HF (cdegC w u (vcode f2) (zcode f3))
      ((∑ y, (sampleNear (dm x)).claimTerm (wPair κ c (dm x)) y) / r) := by
  have hC := fun y => cHat_hf hr hf2 hf3 hn2 hwl hwu y
  unfold cdegC
  dsimp only
  have h := addC_hf (addC_hf (addC_hf (addC_hf (hf_zero (A := 0) le_rfl) (hC 0)) (hC 1)) (hC 2))
    (hC 3)
  refine h.mono (le_of_eq ?_)
  rw [Fin.sum_univ_four, add_div, add_div, add_div]
  simp only [zero_add]

end Bound

/-! ### The loop over the combinations -/

section Loop

variable (R : FRecC) (w u : F6) (D : Array (Thunk Float)) {X : ℝ}

/-- A result of `minC` that gives a lower bound of `X` after `posLo`. -/
def Good (X : ℝ) (o : Option Float) : Prop := ∀ m, o = some m → LF (posLo m) X

variable {R w u D}

theorem good_of_lf {a : Float} (ha : LF a X) (hX : 0 ≤ X) : Good X (some a) := by
  intro m hm
  obtain rfl := Option.some.inj hm
  exact (lf_posLo ha).mono (max_eq_left hX).le

theorem good_zero (hX : 0 ≤ X) : Good X (some zero) := good_of_lf (lf_zero hX) hX

/-- After a lower bound `a` of `X`, the loop returns a lower bound of `X`. -/
theorem minC_after (hX : 0 ≤ X) :
    ∀ (l : List (ℕ × ℕ)) (a : Float), LF a X → Good X (minC R w u D l (some a))
  | [], _, ha => good_of_lf ha hX
  | (fv, fz) :: l, a, ha => by
    simp only [minC]
    split_ifs
    · exact good_zero hX
    · exact good_zero hX
    · exact minC_after hX l _ (lf_minS_left ha)
    · exact minC_after hX l a ha

/-- When the flagged combination `c₀` with `subDn Δ̲ Σ Ĉ ≤ X` lies in the list, the loop returns a
lower bound of `X`. -/
theorem minC_before (hX : 0 ≤ X) {c0 : ℕ × ℕ} (hok : (R.fvOk c0.1 && R.fzOk c0.2) = true)
    (hd : LF (subDn (D.getD (tIdx c0.1 c0.2) (Thunk.pure zero)).get (cdegC w u c0.1 c0.2)) X) :
    ∀ (l : List (ℕ × ℕ)) (acc : Option Float), c0 ∈ l → Good X (minC R w u D l acc)
  | [], _, hm => absurd hm List.not_mem_nil
  | (fv, fz) :: l, acc, hm => by
    by_cases hc : (fv, fz) = c0
    · subst hc
      simp only [minC]
      rw [if_pos hok]
      dsimp only at hd
      split_ifs
      · exact good_zero hX
      · exact good_zero hX
      · cases acc with
        | none => exact minC_after hX l _ hd
        | some a => exact minC_after hX l _ (lf_minS_right hd)
    · have hl : c0 ∈ l := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm hc
        · exact h
      simp only [minC]
      split_ifs
      · exact good_zero hX
      · exact good_zero hX
      · exact minC_before hX hok hd l _ hl
      · exact minC_before hX hok hd l acc hl

end Loop

/-! ### The bound of a fine cell -/

section Fine

variable {κ c r : ℝ} {x : Fin 4 → Pt}

/-- The bound of a fine cell after the level test, for the values `w`, `u` of the pairs. -/
theorem fineLFC_core (hr : 0 < r) (hx : Distinct6 x) (hmax : ∀ i j, dm x i j ≤ dm x 0 1)
    (w u : F6) (hwl : ∀ e < 6, LF (w.get e) (W6 κ c x e / r))
    (hwu : ∀ e < 6, HF (u.get e) (W6 κ c x e / r)) (R : FRecC)
    (hF : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) →
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) → (R.fvOk (vcode f2) && R.fzOk (zcode f3)) = true) :
    Good (chi4C κ c x / r) (minC R w u #[Thunk.mk fun _ => dT0 w u, Thunk.mk fun _ => dT1 w u,
        Thunk.mk fun _ => dT2 w u, Thunk.mk fun _ => dT3 w u] combos none) := by
  have hX : 0 ≤ chi4C κ c x / r := div_nonneg (chi4C_nonneg κ c x) hr.le
  obtain ⟨f2, f3, hf2, hf3, hle2, hle3, hsub⟩ := famPlus_sub hx hmax
  have hn2 := n2_eq hx hmax hf2 hf3 hle2 hle3
  obtain ⟨q, hq, hpm⟩ := pathMin_eq κ c x
  set b0 := decide (f2 = 0 ∨ f3 = 0)
  set b1 := decide (f2 = 1 ∨ f3 = 1)
  have hD : LF (dT w u (tcode b0 b1)) ((pathMin (wPair κ c (dm x)) univ -
      ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
        minExcess (dm x) (pot κ c (dm x)) S) / r) := by
    intro fT
    rw [dT_eq] at fT ⊢
    have hq' : (q.1, q.2.1, q.2.2) ∈ pathsR := hq
    obtain ⟨fP, lP⟩ := minSL_le _ fT (pathV w u (tcode b0 b1) q.1 q.2.1 q.2.2)
      (List.mem_map_of_mem hq')
    have hP := pathV_lf (Wv := fun e => W6 κ c x e / r) hwl hwu hq' b0 b1 (X := (pathMin
      (wPair κ c (dm x)) univ - ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
        minExcess (dm x) (pot κ c (dm x)) S) / r) (by
      intro e0 he0 e1 he1
      have h := famSum_le κ c x hsub he0 he1
      have hsum3 : W6 κ c x q.1 + W6 κ c x q.2.1 + W6 κ c x q.2.2 -
          (if b0 = true then W6 κ c x e0 else 0) - (if b1 = true then W6 κ c x e1 else 0) ≤
          pathMin (wPair κ c (dm x)) univ - ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ),
            minExcess (dm x) (pot κ c (dm x)) S := by
        rw [hpm]; linarith
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hsum3 hr.le)
      split_ifs <;> ring) fP
    exact lP.trans hP
  have hd : LF (subDn (dT w u (tcode b0 b1)) (cdegC w u (vcode f2) (zcode f3)))
      (chi4C κ c x / r) := by
    refine (lf_subDn hD (cdegC_hf hr hf2 hf3 hn2 hwl hwu)).mono (le_of_eq ?_)
    have hchi : chi4C κ c x = pathMin (wPair κ c (dm x)) univ -
        ∑ S ∈ (sampleNear (dm x)).famPlus.filter (· ⊆ univ), minExcess (dm x) (pot κ c (dm x)) S -
        ∑ i, (sampleNear (dm x)).claimTerm (wPair κ c (dm x)) i := rfl
    rw [hchi]
    ring
  have hd' : LF (subDn ((#[Thunk.mk fun _ => dT0 w u, Thunk.mk fun _ => dT1 w u,
      Thunk.mk fun _ => dT2 w u, Thunk.mk fun _ => dT3 w u].getD
        (tIdx (vcode f2, zcode f3).1 (vcode f2, zcode f3).2) (Thunk.pure zero)).get)
      (cdegC w u (vcode f2, zcode f3).1 (vcode f2, zcode f3).2)) (chi4C κ c x / r) := by
    dsimp only
    rw [getD_dT w u (tIdx_lt _ _), tIdx_eq hf2 hf3]
    exact hd
  exact minC_before hX (c0 := (vcode f2, zcode f3)) (hF f2 f3 hf2 hf3 hle2 hle3) hd' combos
    none (mem_combos f2 f3 hf2 hf3)

/-- **The claim bound of a fine cell** (the analog of phase-1 `fineLF_sound` for mode `1`):
`fineLFC` bounds `χ₄^C / r` from below under the hypotheses of `fineLF_sound`. -/
theorem fineLFC_sound {ς : ℝ} (hr : 0 < r) (hx : Distinct6 x)
    (hmax : ∀ i j, dm x i j ≤ dm x 0 1) {aR : ℕ → ℝ}
    (hW : ∀ e < 6, W6 κ c x e / r = max (aR e - ς) 0)
    (R : W.FineRec Float) (hlo : ∀ e < 6, Elem.Lo (R.alo.get e) (aR e))
    (hhi : ∀ e < 6, Elem.Hi (R.ahi.get e) (aR e)) {sp sm : Float} (hsp : HF sp ς)
    (hsm : LF sm ς)
    (hF : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (∀ q, q ≠ 2 → dm x 2 q ≤ dm x 2 f2) →
      (∀ q, q ≠ 3 → dm x 3 q ≤ dm x 3 f3) → candV R.F f2 = true ∧ candZ R.F f3 = true) :
    LF (fineLFC (ofRecC R) sp sm) (chi4C κ c x / r) := by
  have hX : 0 ≤ chi4C κ c x / r := div_nonneg (chi4C_nonneg κ c x) hr.le
  have hl : ∀ e < 6, LF ((ofRecC R).lo.get e) (aR e) := lo_get_ofRec R hlo
  have hh : ∀ e < 6, HF ((ofRecC R).hi.get e) (aR e) := hi_get_ofRec R hhi
  have hwl : ∀ e < 6, LF (F6.get ⟨posLo (subDn (ofRecC R).lo.a0 sp),
      posLo (subDn (ofRecC R).lo.a1 sp), posLo (subDn (ofRecC R).lo.a2 sp),
      posLo (subDn (ofRecC R).lo.a3 sp), posLo (subDn (ofRecC R).lo.a4 sp),
      posLo (subDn (ofRecC R).lo.a5 sp)⟩ e) (W6 κ c x e / r) := by
    intro e he
    rw [hW e he]
    interval_cases e
    · exact lf_posLo (lf_subDn (hl 0 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 1 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 2 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 3 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 4 (by norm_num)) hsp)
    · exact lf_posLo (lf_subDn (hl 5 (by norm_num)) hsp)
  have hwu : ∀ e < 6, HF (F6.get ⟨posHi (subUp (ofRecC R).hi.a0 sm),
      posHi (subUp (ofRecC R).hi.a1 sm), posHi (subUp (ofRecC R).hi.a2 sm),
      posHi (subUp (ofRecC R).hi.a3 sm), posHi (subUp (ofRecC R).hi.a4 sm),
      posHi (subUp (ofRecC R).hi.a5 sm)⟩ e) (W6 κ c x e / r) := by
    intro e he
    rw [hW e he]
    interval_cases e
    · exact hf_posHi (hf_subUp (hh 0 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 1 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 2 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 3 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 4 (by norm_num)) hsm)
    · exact hf_posHi (hf_subUp (hh 5 (by norm_num)) hsm)
  unfold fineLFC
  refine lf_ite (fun _ => lf_zero hX) (fun _ => ?_)
  dsimp only
  split
  · next m hm =>
    exact fineLFC_core hr hx hmax _ _ hwl hwu (ofRecC R) (fun f2 f3 hf2 hf3 hl2 hl3 => by
      obtain ⟨c2, c3⟩ := hF f2 f3 hf2 hf3 hl2 hl3
      rw [fvOk_eq R hf2, fzOk_eq R hf3, c2, c3]
      rfl) m hm
  · exact lf_zero hX

/-- The bound of a fine cell is nonnegative when it is finite. -/
theorem fineLFC_nonneg (R : FRecC) (sp sm : Float) (h : isFin (fineLFC R sp sm) = true) :
    0 ≤ fval (fineLFC R sp sm) := by
  revert h
  unfold fineLFC
  refine fin_ite (fun _ _ => le_of_eq zero_val.symm) (fun _ => ?_)
  dsimp only
  split
  · next m _ => exact posLo_nonneg m
  · exact fun _ => le_of_eq zero_val.symm

end Fine

end TSPConstantL2.WCCert
