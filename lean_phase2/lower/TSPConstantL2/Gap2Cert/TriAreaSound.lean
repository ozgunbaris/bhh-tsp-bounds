/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriLensSlope

/-!
# G12 (iii): soundness of `areaGrad`

* `coreLow_empty`, `coreLow_disc`, `coreLow_lens`: what codes 1 to 3 of `coreLow` certify;
* `coreU_low`, `coreU_univ`: the codes of `coreU`;
* `slopes_gradOf`: the gradient `gradOf gradCert B (coreU B)` gives slopes;
* **`areaGrad_val`**, **`areaGrad_slopes`**: the value of `areaGrad gradCert B` encloses the area of
  every configuration of a box, and its gradient gives slopes unless the code is 5.
-/

open Set MeasureTheory Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB allPairG actStep actNum actIdx1 actIdx2 relCross relSep
  coreLow coreArcs core coreU Core codeNone codeEmpty codeDisc codeLens codeArcs codeUniv coreEmpty
  coreNone discG lensG zeroG badI gradOf gradCert univG ArcR lipG boxOk baseVal midVal mvVal areaGradPos
  areaGrad capIv midBox midsIn eulerIv valCert isPoint coincPossible raiseR raiseBox minA)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Codes 1 to 3 of `coreLow` -/

theorem coreLow_empty {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {C : Core α}
    (h : coreLow B = some C) (hc : C.code = codeEmpty) :
    C.G = zeroG ∧ ∀ x, InBox B x → triArea x = 0 := by
  unfold coreLow at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; try simp [coreEmpty, coreNone, codeDisc, codeEmpty, codeNone, codeLens] at hc)
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [Bool.or_eq_true] at c1
    have key : ∀ m, isNonpos (B.rr m).hi = true → triArea x = 0 := fun m hm =>
      triArea_zero_of_rr x m (((hx m 2).le_hi (hok m 2)).trans (isNonpos_sound hm).2)
    rcases c1 with (h | h) | h
    · exact key 0 h
    · exact key 1 h
    · exact key 2 h
  · refine ⟨rfl, fun x hx => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at c3
    rcases c3 with (h | h) | h
    · exact triArea_zero_of_sep x (by decide) (pairB_sep h hx)
    · exact triArea_zero_of_sep x (by decide) (pairB_sep h hx)
    · exact triArea_zero_of_sep x (by decide) (pairB_sep h hx)

theorem coreLow_disc {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {C : Core α}
    (h : coreLow B = some C) (hc : C.code = codeDisc) :
    ∃ i, C.G = discG B i ∧ ∀ x, InBox B x → triArea x = Real.pi * x.rr i ^ 2 := by
  unfold coreLow at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; try simp [coreEmpty, coreNone, codeDisc, codeEmpty, codeNone, codeLens] at hc)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
    Bool.and_eq_true] at c2
  generalize hact : actStep _ _ _ (actStep _ _ _ (actStep _ _ _ (true, true, true))) = a at c4 ⊢
  refine ⟨actIdx1 a, rfl, fun x hx => ?_⟩
  have r01 := relOk_of_box hx 0 1
  have r02 := relOk_of_box hx 0 2
  have r12 := relOk_of_box hx 1 2
  have hI : ∀ p, InAct x a p → InAct x (true, true, true) p := by
    rw [← hact]
    exact actStep_sub r01 r02 r12 _ (actStep_sub r01 r02 r12 _ (actStep_sub r01 r02 r12 _
      fun p h => h))
  have hn : actNum a = 1 := by simpa using c4
  refine triArea_disc (fun p hp => inAct_one hI hn hp) ?_
  generalize actIdx1 a = i
  have hpi : 0 < val (B.rr i).lo := by
    obtain ⟨⟨p0, p1⟩, p2⟩ := c2
    fin_cases i
    · exact (isPos_sound p0).2
    · exact (isPos_sound p1).2
    · exact (isPos_sound p2).2
  exact (hpi.trans_le ((hx i 2).lo_le (hok i 2))).le

/-- What code 3 of `coreLow` certifies. -/
def LensSpec (B : V9 (Ival α)) (C : Core α) (i j : Fin 3) : Prop :=
  i < j ∧ (pairB B i j).rel = relCross ∧ (allPairB B).get i j = pairB B i j ∧
    C.G = lensG B (allPairG B (allPairB B)) i j ∧
    (C.arcs.headD ⟨0, 1, false, 1, true⟩).i = i ∧ (C.arcs.headD ⟨0, 1, false, 1, true⟩).j0 = j ∧
    ∀ x, InBox B x → triArea x = lens (x.rr i) (x.rr j) (cdist x i j) ∧ OrEncl B x i j ∧
      OrEncl B x j i

theorem coreLow_lens {B : V9 (Ival α)} {C : Core α} (h : coreLow B = some C)
    (hc : C.code = codeLens) : ∃ i j, LensSpec B C i j := by
  unfold coreLow at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; try simp [coreEmpty, coreNone, codeDisc, codeEmpty, codeNone, codeLens] at hc)
  generalize hact : actStep _ _ _ (actStep _ _ _ (actStep _ _ _ (true, true, true))) = a at c4 c5 c6 ⊢
  have hA : ∀ y, InBox B y → triArea y =
      lens (y.rr (actIdx2 a).1) (y.rr (actIdx2 a).2) (cdist y (actIdx2 a).1 (actIdx2 a).2) := by
    intro y hy
    have r01 := relOk_of_box hy 0 1
    have r02 := relOk_of_box hy 0 2
    have r12 := relOk_of_box hy 1 2
    have hI : ∀ p, InAct y a p → InAct y (true, true, true) p := by
      rw [← hact]
      exact actStep_sub r01 r02 r12 _ (actStep_sub r01 r02 r12 _ (actStep_sub r01 r02 r12 _
        fun p h => h))
    have hn : actNum a = 2 := by simpa using c5
    exact triArea_lens fun p hp => inAct_two hI hn hp
  have hn : actNum a = 2 := by simpa using c5
  clear hact c4 c5
  obtain ⟨a0, a1, a2⟩ := a
  unfold actNum at hn
  cases a0 <;> cases a1 <;> cases a2 <;> simp at hn <;> simp only [actIdx2] at hA c6 ⊢
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hA c6 ⊢
    have hr := c6
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
    refine ⟨_, _, by decide, by exact hr, rfl, rfl, rfl, rfl, fun y hy => ⟨hA y hy, ?_, ?_⟩⟩
    · apply orEncl_fwd hy (by exact hr) <;> rfl
    · apply orEncl_bwd hy (by exact hr) <;> rfl

theorem coreLow_code {B : V9 (Ival α)} {C : Core α} (h : coreLow B = some C) :
    C.code = codeNone ∨ C.code = codeEmpty ∨ C.code = codeDisc ∨ C.code = codeLens := by
  unfold coreLow at h
  dsimp only at h
  split_ifs at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; simp [coreEmpty, coreNone])

theorem coreArcs_code (B : V9 (Ival α)) :
    (coreArcs B).code = codeNone ∨ (coreArcs B).code = codeArcs := by
  unfold coreArcs
  dsimp only
  split_ifs <;> simp [coreNone]

/-! ## The codes of `coreU` -/

theorem coreU_low {B : V9 (Ival α)}
    (hc : (coreU B).code = codeEmpty ∨ (coreU B).code = codeDisc ∨ (coreU B).code = codeLens) :
    coreLow B = some (coreU B) := by
  unfold coreU core at *
  rcases hL : coreLow B with _ | C'
  · simp only [hL] at hc ⊢
    exfalso
    rcases coreArcs_code B with e | e
    · simp only [e, beq_self_eq_true, if_true] at hc
      split at hc <;> simp_all [codeUniv, codeEmpty, codeDisc, codeLens, codeNone]
    · simp_all [codeArcs, codeNone, codeEmpty, codeDisc, codeLens]
  · simp only [hL] at hc ⊢
    by_cases e : C'.code = codeNone
    · exfalso
      simp only [e, beq_self_eq_true, if_true] at hc
      split at hc <;> simp_all [codeUniv, codeEmpty, codeDisc, codeLens, codeNone]
    · have e' : (C'.code == codeNone) = false := by simpa using e
      simp only [e', Bool.false_eq_true, if_false]

theorem core_code (B : V9 (Ival α)) : (core B).code ≠ codeUniv := by
  unfold core
  rcases hL : coreLow B with _ | C'
  · rcases coreArcs_code B with e | e <;> simp [e, codeNone, codeArcs, codeUniv]
  · rcases coreLow_code hL with e | e | e | e <;>
      simp [e, codeNone, codeEmpty, codeDisc, codeLens, codeUniv]

theorem coreU_univ {B : V9 (Ival α)} (hc : (coreU B).code = codeUniv) :
    univG B = some (coreU B).G := by
  simp only [coreU] at hc ⊢
  by_cases h0 : ((core B).code == codeNone) = true
  · rw [if_pos h0] at hc ⊢
    rcases hU : univG B with _ | G
    · simp only [hU] at hc
      exact absurd hc (core_code B)
    · rfl
  · rw [if_neg h0] at hc
    exact absurd hc (core_code B)

theorem coreU_code (B : V9 (Ival α)) :
    (coreU B).code = codeNone ∨ (coreU B).code = codeEmpty ∨ (coreU B).code = codeDisc ∨
      (coreU B).code = codeLens ∨ (coreU B).code = codeArcs ∨ (coreU B).code = codeUniv := by
  unfold coreU core
  rcases hL : coreLow B with _ | C'
  · simp only
    rcases coreArcs_code B with e | e
    · simp only [e, beq_self_eq_true, if_true]
      split <;> simp [e]
    · simp [e, codeNone, codeArcs]
  · simp only
    rcases coreLow_code hL with e | e | e | e
    · simp only [e, beq_self_eq_true, if_true]
      split <;> simp [e]
    all_goals simp [e, codeNone, codeEmpty, codeDisc, codeLens]

/-! ## The gradient -/

theorem boxOk_spec {B : V9 (Ival α)} (h : boxOk B = true) : ∀ i c, (B.ent i c).ok = true := by
  unfold boxOk at h
  simpa [List.all_eq_true] using h

theorem bad_ok (i c : Fin 3) : ((V9.ofFn fun _ _ => (badI : Ival α)).ent i c).ok = false := by
  rw [ent_ofFn9]; rfl

theorem gradOf_other {B : V9 (Ival α)} {C : Core α} (h0 : C.code ≠ codeNone) (h4 : C.code ≠ codeArcs) :
    gradOf gradCert B C = C.G := by
  unfold gradOf
  rw [if_neg (by simpa using h0), if_neg (by simpa using h4)]

/-- **The gradient of a box gives slopes.** -/
theorem slopes_gradOf {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) :
    TriSlopes B (gradOf gradCert B (coreU B)) := by
  by_cases h0 : (coreU B).code = codeNone
  · unfold gradOf; rw [if_pos (by simpa using h0)]; exact lipLG_slopes B
  by_cases h4 : (coreU B).code = codeArcs
  · unfold gradOf
    rw [if_neg (by simpa using h0), if_pos (by simpa using h4)]
    rcases hG : gradCert B with _ | G
    · rcases hU : univG B with _ | G'
      · exact lipLG_slopes B
      · exact univG_slopes hU
    · exact gradCert_slopes hG
  rw [gradOf_other h0 h4]
  rcases coreU_code B with e | e | e | e | e | e
  · exact absurd e h0
  · obtain ⟨hG, hz⟩ := coreLow_empty hok (coreU_low (Or.inl e)) e
    rw [hG]; exact slopes_of_zero hz zeroG_encl
  · obtain ⟨i, hG, hA⟩ := coreLow_disc hok (coreU_low (Or.inr (Or.inl e))) e
    rw [hG]; exact slopes_disc hA
  · obtain ⟨i, j, hij, hrel, -, hG, -, -, hA⟩ := coreLow_lens (coreU_low (Or.inr (Or.inr e))) e
    rw [hG]
    exact slopes_lens hij.ne hrel (fun y hy => ⟨(hA y hy).2.1, (hA y hy).2.2⟩) fun y hy => (hA y hy).1
  · exact absurd e h4
  · exact univG_slopes (coreU_univ e)

/-! ## Values -/

/-- Euler's relation for codes 1 to 3 of `coreU`. -/
theorem euler_low {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {x : V9 ℝ} (hx : InBox B x)
    (h : (coreU B).code = codeEmpty ∨ (coreU B).code = codeDisc ∨ (coreU B).code = codeLens) :
    Encl (eulerIv B (gradOf gradCert B (coreU B))) (triArea x) := by
  have hL := coreU_low h
  have h0 : (coreU B).code ≠ codeNone := by
    rcases h with e | e | e <;> rw [e] <;> decide
  have h4 : (coreU B).code ≠ codeArcs := by
    rcases h with e | e | e <;> rw [e] <;> decide
  rw [gradOf_other h0 h4]
  rcases h with e | e | e
  · obtain ⟨hG, hz⟩ := coreLow_empty hok hL e
    rw [hG]
    refine eulerIv_sound hx (V9.ofFn fun _ _ => (0 : ℝ)) (fun i c => ?_) fun qx qy => ?_
    · rw [ent_ofFn9]; exact zeroG_encl i c
    · rw [hz x hx]
      simp [V9.rr, V9.cx, V9.cy, ent_ofFn9]
  · obtain ⟨i, hG, hA⟩ := coreLow_disc hok hL e
    rw [hG]
    exact eulerIv_sound hx (gDisc x i) (discG_encl hx i) (euler_disc x i (hA x hx))
  · obtain ⟨i, j, hij, hrel, -, hG, -, -, hA⟩ := coreLow_lens hL e
    rw [hG]
    obtain ⟨hAx, hO, hO'⟩ := hA x hx
    refine eulerIv_sound hx (gL x i j) (lensG_encl hx hO hO') fun qx qy => ?_
    rw [hAx]
    exact euler_lens x hij (cross_of_rel hx hrel) qx qy

theorem baseVal_sound {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {x : V9 ℝ}
    (hx : InBox B x) (he : (coreU B).code ≠ codeEmpty) :
    Encl (baseVal B (coreU B) (gradOf gradCert B (coreU B))) (triArea x) := by
  unfold baseVal
  split_ifs with h0 h23 hpt
  · exact inclusion_sound hok hx
  · simp only [Bool.or_eq_true, beq_iff_eq] at h23
    exact (euler_low hok hx (Or.inr h23)).meet (cap_sound hok hx)
  · have hI := (inclusion_sound hok hx).meet (cap_sound hok hx)
    split
    · rename_i V hV
      exact hI.meet (valCert_sound hV hx)
    · exact hI
  · exact (inclusion_sound hok hx).meet (cap_sound hok hx)

theorem midBox_ok {B : V9 (Ival α)} (h : midsIn B = true) : ∀ i c, ((midBox B).ent i c).ok = true := by
  intro i c
  unfold midsIn at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true] at h
  rw [ent_midBox]
  exact (leFin_sound (h i c).1).2.1

theorem midVal_sound {M : V9 (Ival α)} (hok : ∀ i c, (M.ent i c).ok = true) {m : V9 ℝ}
    (hm : InBox M m) {V : Ival α} (hV : midVal gradCert M = some V) : Encl V (triArea m) := by
  unfold midVal at hV
  dsimp only at hV
  split_ifs at hV with h123
  · simp only [Option.some.injEq] at hV
    subst hV
    simp only [Bool.or_eq_true, beq_iff_eq] at h123
    rcases h123 with (e | e) | e
    · exact euler_low hok hm (Or.inl e)
    · exact euler_low hok hm (Or.inr (Or.inl e))
    · exact euler_low hok hm (Or.inr (Or.inr e))
  · exact valCert_sound hV hm

theorem mvVal_sound {B G : V9 (Ival α)} {C : Core α} {base : Ival α} (hS : TriSlopes B G)
    {x : V9 ℝ} (hx : InBox B x) (hbase : Encl base (triArea x)) :
    Encl (mvVal gradCert B C G base) (triArea x) := by
  unfold mvVal
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    have hmid := hc.2
    obtain ⟨hmB, hmM⟩ := midsIn_spec hmid
    split
    · rename_i V hV
      have hVm := midVal_sound (midBox_ok hmid) hmM hV
      obtain ⟨θ, hθ, he⟩ := TriSlopes.sum hS hmB hx
      refine hbase.meet ((mvSum_sound hVm hx hmM hθ).congr ?_)
      linarith
    · exact hbase
  · exact hbase

/-- **Soundness of `areaGradPos`.** -/
theorem areaGradPos_sound {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) :
    (∀ x, InBox B x → Encl (areaGradPos gradCert B).1 (triArea x)) ∧
      (areaGradPos gradCert B).2.1 = gradOf gradCert B (coreU B) := by
  unfold areaGradPos
  dsimp only
  split_ifs with he
  · rw [beq_iff_eq] at he
    obtain ⟨hG, hz⟩ := coreLow_empty hok (coreU_low (Or.inl he)) he
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hz x hx]
      exact Encl.mkChk fun _ hl hh => ⟨val_zeroDn_le hl, zero_le_val_zeroUp hh⟩
    · exact (gradOf_other (by rw [he]; decide) (by rw [he]; decide)).symm
  · rw [beq_iff_eq] at he
    exact ⟨fun x hx => clampLo_sound (mvVal_sound (slopes_gradOf hok) hx (baseVal_sound hok hx he))
      (triArea_nonneg x), rfl⟩

/-! ## `areaGrad` -/

theorem triArea_mono_rr {x y : V9 ℝ} (hc : ∀ i, csOf x i = csOf y i) (hr : ∀ i, x.rr i ≤ y.rr i) :
    triArea x ≤ triArea y := by
  unfold triArea tri3 area
  have hsub : ∀ i, cdisk (csOf x i) (x.rr i) ⊆ cdisk (csOf y i) (y.rr i) := fun i => by
    rw [hc i]; exact cdisk_subset_cdisk (by rw [BHHBounds.euclidDist_self]; linarith [hr i])
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top (volume_cdisk_ne_top (csOf y 0) (y.rr 0))
    (measure_mono (inter_subset_left.trans inter_subset_left))) (measure_mono ?_)
  exact inter_subset_inter (inter_subset_inter (hsub 0) (hsub 1)) (hsub 2)

/-- The configuration with the radii of `raiseR` raised to the upper ends. -/
def raiseX (B : V9 (Ival α)) (x : V9 ℝ) : V9 ℝ :=
  V9.ofFn fun i c => if c.val = 2 ∧ isPos (B.ent i c).lo = false then val (B.ent i c).hi else x.ent i c

theorem raiseBox_spec {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {x : V9 ℝ}
    (hx : InBox B x) :
    (∀ i c, ((raiseBox B).ent i c).ok = true) ∧ InBox (raiseBox B) (raiseX B x) ∧
      triArea x ≤ triArea (raiseX B x) := by
  refine ⟨fun i c => ?_, fun i c => ?_, ?_⟩
  · unfold raiseBox raiseR
    rw [ent_ofFn9]
    split_ifs
    · exact hok i c
    · simp only [Ival.mkChk, Bool.and_eq_true]
      exact ⟨⟨hok i c, (hx i c).fin_hi (hok i c)⟩, (hx i c).fin_hi (hok i c)⟩
    · exact hok i c
  · unfold raiseBox raiseX
    rw [ent_ofFn9, ent_ofFn9]
    by_cases hc : c.val = 2
    · rw [if_pos hc]
      unfold raiseR
      by_cases hp : isPos (B.ent i c).lo = true
      · rw [if_pos hp, if_neg (fun h => by rw [hp] at h; exact Bool.noConfusion h.2)]
        exact hx i c
      · rw [if_neg hp, if_pos ⟨hc, by simpa using hp⟩]
        exact Encl.mkChk fun _ _ _ => ⟨le_rfl, le_rfl⟩
    · rw [if_neg hc, if_neg (fun h => hc h.1)]
      exact hx i c
  · refine triArea_mono_rr (fun i => ?_) (fun i => ?_)
    · unfold csOf raiseX V9.cx V9.cy
      rw [ent_ofFn9, ent_ofFn9]
      simp
    · unfold raiseX V9.rr
      rw [ent_ofFn9]
      split_ifs
      · exact (hx i 2).le_hi (hok i 2)
      · exact le_rfl

/-- **The value of `areaGrad` encloses the area.** -/
theorem areaGrad_val (B : V9 (Ival α)) {x : V9 ℝ} (hx : InBox B x) :
    Encl (areaGrad gradCert B).1 (triArea x) := by
  unfold areaGrad
  split_ifs with hb hnp hpos
  · exact Encl.of_not_ok rfl
  · have hok := boxOk_spec (by simpa using hb)
    have hz : triArea x = 0 := by
      simp only [Bool.or_eq_true] at hnp
      have key : ∀ m, isNonpos (B.rr m).hi = true → triArea x = 0 := fun m hm =>
        triArea_zero_of_rr x m (((hx m 2).le_hi (hok m 2)).trans (isNonpos_sound hm).2)
      rcases hnp with (h | h) | h
      · exact key 0 h
      · exact key 1 h
      · exact key 2 h
    rw [hz]
    exact Encl.mkChk fun _ hl hh => ⟨val_zeroDn_le hl, zero_le_val_zeroUp hh⟩
  · exact (areaGradPos_sound (boxOk_spec (by simpa using hb))).1 x hx
  · have hok := boxOk_spec (by simpa using hb)
    obtain ⟨hok2, hx2, hmono⟩ := raiseBox_spec hok hx
    have h2 := (areaGradPos_sound hok2).1 _ hx2
    have hinc := inclusion_sound hok hx
    refine Encl.mkChk fun hio hl hh => ⟨(val_zeroDn_le hl).trans (triArea_nonneg x), ?_⟩
    split_ifs at hh ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      exact hmono.trans (h2.le_hi hc.1)
    · exact hinc.le_hi hio

/-- **The gradient of `areaGrad` gives slopes.** -/
theorem areaGrad_slopes (B : V9 (Ival α)) : TriSlopes B (areaGrad gradCert B).2.1 := by
  unfold areaGrad
  split_ifs with hb hnp hpos
  · exact slopes_of_bad bad_ok
  · have hok := boxOk_spec (by simpa using hb)
    refine slopes_of_zero (fun x hx => ?_) zeroG_encl
    simp only [Bool.or_eq_true] at hnp
    have key : ∀ m, isNonpos (B.rr m).hi = true → triArea x = 0 := fun m hm =>
      triArea_zero_of_rr x m (((hx m 2).le_hi (hok m 2)).trans (isNonpos_sound hm).2)
    rcases hnp with (h | h) | h
    · exact key 0 h
    · exact key 1 h
    · exact key 2 h
  · rw [(areaGradPos_sound (boxOk_spec (by simpa using hb))).2]
    exact slopes_gradOf (boxOk_spec (by simpa using hb))
  · exact lipG_slopes B

end T3

end Gap2

end

end TSPConstantL2
