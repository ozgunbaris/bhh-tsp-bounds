/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainTri
import TSPConstantL2.Gap2Cert.TriAreaSound

/-!
# G12 (iii): the two named hypotheses of `MainTri`

* **`MainCell.triAGHyp_holds : TriAGHyp α`**: the value of `triAreaGrad` encloses the area on
  every box, and its gradient gives slopes when the code is not 5 (`areaGrad_val`,
  `areaGrad_slopes`).
* **`MainCell.triHessHyp_holds : TriHessHyp α`**: when `triHess` certifies its Hessian, the gradient
  rows of `triVG` and the Hessian rows of `triHess` give the first and second derivatives along
  curves in the box: code 4 from `triD2_cert`, code 3 from `lensD2`, codes 1 and 2 (and boxes with
  a radius `≤ 0`) from the closed forms `0` and `π rᵢ²`. A box with a certificate gradient has three
  crossing pairs at each of its points, which rules out codes 1 to 3 there (`coreLow_cross`).
-/

open Set MeasureTheory Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB allPairG actStep actNum actIdx1 actIdx2 relCross relSep
  relInIJ relInJI coreLow coreU Core codeNone codeEmpty codeDisc codeLens codeArcs codeUniv coreEmpty
  coreNone discG lensG zeroG zeroH badI gradOf gradCert gradCert0 hessCertSym boxOk areaGrad
  areaGradPos triAreaGrad triHess hessArcs lensH9 crPair twoPiIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Boxes with a certificate gradient -/

theorem allCross_of_gradCert {B G : V9 (Ival α)} (hG : gradCert B = some G) {x : V9 ℝ}
    (hx : InBox B x) (i j : Fin 3) (hij : i < j) : Cross (cdist x i j) (x.rr i) (x.rr j) := by
  have h := gradCert_cross hG hx
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h 0
  · exact h 2
  · exact h 4

theorem nonpos_gradCert {B G : V9 (Ival α)} (hG : gradCert B = some G) {x : V9 ℝ} (hx : InBox B x)
    (hok : ∀ i c, (B.ent i c).ok = true)
    (hnp : (isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi) = true) : False := by
  have hX := allCross_of_gradCert hG hx
  simp only [Bool.or_eq_true] at hnp
  have key : ∀ m, isNonpos (B.rr m).hi = true → False := fun m hm => by
    have h1 : x.rr m ≤ 0 := ((hx m 2).le_hi (hok m 2)).trans (isNonpos_sound hm).2
    fin_cases m
    · exact absurd h1 (not_le.2 (hX 0 1 (by decide)).ri_pos)
    · exact absurd h1 (not_le.2 (hX 0 1 (by decide)).rj_pos)
    · exact absurd h1 (not_le.2 (hX 0 2 (by decide)).rj_pos)
  rcases hnp with (h | h) | h
  · exact key 0 h
  · exact key 1 h
  · exact key 2 h

/-- **Codes 1 to 3 of `coreLow` exclude three crossing pairs.** -/
theorem coreLow_cross {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {C : Core α}
    (h : coreLow B = some C) (hc : C.code = codeEmpty ∨ C.code = codeDisc ∨ C.code = codeLens)
    {x : V9 ℝ} (hx : InBox B x)
    (hX : ∀ i j : Fin 3, i < j → Cross (cdist x i j) (x.rr i) (x.rr j)) : False := by
  have nIJ : ∀ i j : Fin 3, i < j → (pairB B i j).rel ≠ relInIJ := fun i j hij hr => by
    have k1 := pairB_inIJ hr hx
    obtain ⟨-, k2, k3, -⟩ := hX i j hij
    linarith
  have nJI : ∀ i j : Fin 3, i < j → (pairB B i j).rel ≠ relInJI := fun i j hij hr => by
    have k1 := pairB_inJI hr hx
    obtain ⟨-, k2, k3, -⟩ := hX i j hij
    linarith
  have n1 : (allPairB B).p01.rel ≠ relInIJ := nIJ 0 1 (by decide)
  have n2 : (allPairB B).p01.rel ≠ relInJI := nJI 0 1 (by decide)
  have n3 : (allPairB B).p02.rel ≠ relInIJ := nIJ 0 2 (by decide)
  have n4 : (allPairB B).p02.rel ≠ relInJI := nJI 0 2 (by decide)
  have n5 : (allPairB B).p12.rel ≠ relInIJ := nIJ 1 2 (by decide)
  have n6 : (allPairB B).p12.rel ≠ relInJI := nJI 1 2 (by decide)
  have e : actStep (allPairB B).p01.rel (allPairB B).p02.rel (allPairB B).p12.rel (true, true, true) =
      (true, true, true) := by
    unfold actStep
    simp [n1, n2, n3, n4, n5, n6]
  have hX01 := hX 0 1 (by decide)
  have hX02 := hX 0 2 (by decide)
  have hX12 := hX 1 2 (by decide)
  unfold coreLow at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; try simp [coreEmpty, coreNone, codeDisc, codeEmpty, codeNone, codeLens] at hc)
  · simp only [Bool.or_eq_true] at c1
    have key : ∀ m, isNonpos (B.rr m).hi = true → x.rr m ≤ 0 := fun m hm =>
      ((hx m 2).le_hi (hok m 2)).trans (isNonpos_sound hm).2
    rcases c1 with (k | k) | k
    · exact absurd (key 0 k) (not_le.2 hX01.ri_pos)
    · exact absurd (key 1 k) (not_le.2 hX01.rj_pos)
    · exact absurd (key 2 k) (not_le.2 hX02.rj_pos)
  · simp only [Bool.or_eq_true, beq_iff_eq] at c3
    rcases c3 with (k | k) | k
    · have := pairB_sep k hx; linarith [hX01.2.2.2]
    · have := pairB_sep k hx; linarith [hX02.2.2.2]
    · have := pairB_sep k hx; linarith [hX12.2.2.2]
  · rw [e, e, e] at c4
    simp [actNum] at c4
  · rw [e, e, e] at c5
    simp [actNum] at c5

/-- Code 2 of `coreLow`, with the index of the disc. -/
theorem coreLow_disc_idx {B : V9 (Ival α)} (hok : ∀ i c, (B.ent i c).ok = true) {C : Core α}
    (h : coreLow B = some C) (hc : C.code = codeDisc) :
    C.G = discG B C.disc ∧ ∀ x, InBox B x → triArea x = Real.pi * x.rr C.disc ^ 2 := by
  unfold coreLow at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; try simp [coreEmpty, coreNone, codeDisc, codeEmpty, codeNone, codeLens] at hc)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
    Bool.and_eq_true] at c2
  generalize hact : actStep _ _ _ (actStep _ _ _ (actStep _ _ _ (true, true, true))) = a at c4 ⊢
  refine ⟨rfl, fun x hx => ?_⟩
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

theorem coreLow_pos {B : V9 (Ival α)} {C : Core α} (h : coreLow B = some C) (h0 : C.code ≠ codeNone)
    (hnp : (isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi) = false) :
    (isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo) = true := by
  by_contra hp
  have hp' : (isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo) = false := by
    simpa using hp
  unfold coreLow at h
  rw [if_neg (by rw [hnp]; decide), if_pos (by rw [hp']; rfl)] at h
  simp only [Option.some.injEq] at h
  subst h
  exact h0 rfl

theorem gradCert_of_hess {B : V9 (Ival α)} {H : V9 (V9 (Ival α))} (h : hessCertSym B = some H) :
    ∃ G, gradCert B = some G := by
  unfold hessCertSym at h
  unfold gradCert
  rcases h0 : gradCert0 B with _ | G
  · rw [h0] at h
    simp only at h ⊢
    split_ifs at h ⊢ with h4
    obtain ⟨⟨G, H'⟩, hs, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨G, by rw [hs]; rfl⟩
  · exact ⟨G, rfl⟩

/-- The gradient and code of `triAreaGrad` on a box with positive radii. -/
theorem triAreaGrad_pos {B : V9 (Ival α)} (hb : boxOk B = true)
    (hnp : (isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi) = false)
    (hp : (isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo) = true) :
    (triAreaGrad B).2.1 = gradOf gradCert B (coreU B) ∧ (triAreaGrad B).2.2 = (coreU B).code := by
  have e : triAreaGrad B = areaGradPos gradCert B := by
    unfold triAreaGrad areaGrad
    rw [if_neg (by simp [hb]), if_neg (by rw [hnp]; decide), if_pos hp]
  rw [e]
  refine ⟨(areaGradPos_sound (boxOk_spec hb)).2, ?_⟩
  unfold areaGradPos
  dsimp only
  split_ifs with h
  · exact (beq_iff_eq.1 h).symm
  · rfl

/-! ## Closed forms -/

theorem zeroH_encl (a b a' b' : Fin 3) : Encl (((zeroH : V9 (V9 (Ival α))).ent a b).ent a' b') 0 := by
  unfold zeroH; rw [ent_ofFn9]; exact zeroG_encl a' b'

/-- Area `0` on the box. -/
theorem triD2_zero {B G : V9 (Ival α)} {H : V9 (V9 (Ival α))} (hG : ∀ i c, Encl (G.ent i c) 0)
    (hH : ∀ a b a' b', Encl ((H.ent a b).ent a' b') 0) (hz : ∀ x, InBox B x → triArea x = 0) :
    MainCell.TriD2 B G H := by
  intro cfg vf a τ hbox hv ha
  have hf : (fun y => triArea (cfg y)) =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := hbox.mono fun y hy => hz _ hy
  have hdf : (fun y => deriv (fun s => triArea (cfg s)) y) =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
    filter_upwards [hf.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]; exact deriv_const y 0
  refine ⟨V9.ofFn fun _ _ => 0, V9.ofFn fun _ _ => 0, V9.ofFn fun _ _ => V9.ofFn fun _ _ => 0,
    fun i c => by rw [ent_ofFn9]; exact hG i c, fun i c => by rw [ent_ofFn9]; exact hG i c,
    fun a b a' b' => by rw [ent_ofFn9, ent_ofFn9]; exact hH a b a' b',
    fun _ _ _ _ => by simp only [ent_ofFn9], ?_, ?_⟩
  · refine ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hf).congr_deriv ?_
    simp [ent_ofFn9]
  · refine ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hdf).congr_deriv ?_
    simp [quad, ent_ofFn9]

/-- The Hessian of one disc. -/
def hDisc (i : Fin 3) : V9 (V9 ℝ) :=
  V9.ofFn fun a b => V9.ofFn fun a' b' =>
    if a = i && b.val = 2 && a' = i && b'.val = 2 then 2 * Real.pi else 0

/-- Area `π rᵢ²` on the box. -/
theorem triD2_disc {B : V9 (Ival α)} {i : Fin 3} {H : V9 (V9 (Ival α))}
    (hA : ∀ x, InBox B x → triArea x = Real.pi * x.rr i ^ 2)
    (hH : ∀ a b a' b', Encl ((H.ent a b).ent a' b') (((hDisc i).ent a b).ent a' b')) :
    MainCell.TriD2 B (discG B i) H := by
  intro cfg vf a τ hbox hv ha
  have hx := hbox.self_of_nhds
  have hf : (fun y => triArea (cfg y)) =ᶠ[𝓝 τ] fun y => Real.pi * (cfg y).rr i ^ 2 :=
    hbox.mono fun y hy => hA _ hy
  have hr : ∀ᶠ y in 𝓝 τ, HasDerivAt (fun s => Real.pi * (cfg s).rr i ^ 2)
      (Real.pi * (2 * (cfg y).rr i * (vf y).rr i)) y := hv.mono fun y hy => by
    have := ((hy i 2).pow 2).const_mul Real.pi
    refine this.congr_deriv ?_
    unfold V9.rr
    push_cast
    ring
  have d1 : HasDerivAt (fun y => triArea (cfg y)) (Real.pi * (2 * (cfg τ).rr i * (vf τ).rr i)) τ :=
    hr.self_of_nhds.congr_of_eventuallyEq hf
  have hdf : (fun y => deriv (fun s => triArea (cfg s)) y) =ᶠ[𝓝 τ]
      fun y => Real.pi * (2 * (cfg y).rr i * (vf y).rr i) := by
    filter_upwards [hr, hf.eventuallyEq_nhds] with y hy hfy
    rw [hfy.deriv_eq]; exact hy.deriv
  have hc : HasDerivAt (fun y => (cfg y).rr i) ((vf τ).rr i) τ := hv.self_of_nhds i 2
  have hvv : HasDerivAt (fun y => (vf y).rr i) (a.rr i) τ := ha i 2
  have d2 : HasDerivAt (fun y => deriv (fun s => triArea (cfg s)) y)
      (Real.pi * (2 * ((vf τ).rr i * (vf τ).rr i + (cfg τ).rr i * a.rr i))) τ := by
    have := ((hc.const_mul 2).mul hvv).const_mul Real.pi
    refine (this.congr_of_eventuallyEq hdf).congr_deriv ?_
    ring
  refine ⟨gDisc (cfg τ) i, gDisc (cfg τ) i, hDisc i, discG_encl hx i, discG_encl hx i, hH,
    fun a b a' b' => ?_, d1.congr_deriv ?_, d2.congr_deriv ?_⟩
  · unfold hDisc
    simp only [ent_ofFn9]
    split_ifs <;> simp_all
  · unfold gDisc V9.rr
    fin_cases i <;> simp [ent_ofFn9, Fin.sum_univ_three] <;> ring
  · unfold gDisc hDisc quad V9.rr
    fin_cases i <;> simp [ent_ofFn9, Fin.sum_univ_three] <;> ring

end T3

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (triVG)
open TSPCheckL2.Gap2.Tri (V9 coreLow coreU codeNone codeEmpty codeDisc codeLens codeArcs codeUniv
  zeroG zeroH gradOf gradCert hessCertSym boxOk areaGrad triAreaGrad triHess hessArcs lensH9 twoPiIv)
open TSPConstantL2.Gap2.T3

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **`TriAGHyp` holds.** -/
theorem triAGHyp_holds : TriAGHyp α :=
  ⟨fun B _ hx => areaGrad_val B hx, fun B _ => areaGrad_slopes B⟩

theorem triVG_cert {B G : V9 (Ival α)} (hG : gradCert B = some G) : (triVG B).2.1 = G := by
  unfold triVG
  rw [hG]
  simp only
  split
  · rfl
  · split <;> rfl

theorem triVG_none {B : V9 (Ival α)} (hG : gradCert B = none) (h5 : (triAreaGrad B).2.2 ≠ 5) :
    (triVG B).2.1 = (triAreaGrad B).2.1 := by
  unfold triVG
  rw [hG]
  simp only
  rw [if_neg (by simpa using h5)]

theorem triD2_of_point {B G : V9 (Ival α)} {H : V9 (V9 (Ival α))}
    (h : ∀ x, InBox B x → TriD2 B G H) : TriD2 B G H := fun cfg vf a τ hbox =>
  h _ hbox.self_of_nhds cfg vf a τ hbox

/-- **`TriHessHyp` holds.** -/
theorem triHessHyp_holds : TriHessHyp α := by
  intro B hf
  by_cases hb : boxOk B = true
  swap
  · exfalso
    unfold triHess at hf
    rw [if_pos (by simpa using hb)] at hf
    exact Bool.false_ne_true hf
  have hok := boxOk_spec hb
  by_cases hnp : (isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi) = true
  · have hz : ∀ x, InBox B x → triArea x = 0 := fun x hx => by
      simp only [Bool.or_eq_true] at hnp
      have key : ∀ m, isNonpos (B.rr m).hi = true → triArea x = 0 := fun m hm =>
        triArea_zero_of_rr x m (((hx m 2).le_hi (hok m 2)).trans (isNonpos_sound hm).2)
      rcases hnp with (h | h) | h
      · exact key 0 h
      · exact key 1 h
      · exact key 2 h
    have hH : (triHess B).2.1 = zeroH := by
      unfold triHess; rw [if_neg (by simp [hb]), if_pos hnp]
    rw [hH]
    rcases hG : gradCert B with _ | G
    · have hA : triAreaGrad B = (Ival.mkChk zeroDn zeroUp true, zeroG, codeEmpty) := by
        unfold triAreaGrad areaGrad; rw [if_neg (by simp [hb]), if_pos hnp]
      rw [triVG_none hG (by rw [hA]; exact (by decide : codeEmpty ≠ 5)), hA]
      exact triD2_zero zeroG_encl zeroH_encl hz
    · intro cfg vf a τ hbox
      exact (nonpos_gradCert hG hbox.self_of_nhds hok hnp).elim
  have hnp' : (isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi) = false := by
    simpa using hnp
  -- codes 1 to 3: no certificate gradient at a point of the box, and `triVG` is `(coreU B).G`
  have hlow : (coreU B).code = codeEmpty ∨ (coreU B).code = codeDisc ∨ (coreU B).code = codeLens →
      ∀ x, InBox B x → (triVG B).2.1 = (coreU B).G := by
    intro hc x hx
    have hL := coreU_low hc
    have h0 : (coreU B).code ≠ codeNone := by rcases hc with e | e | e <;> rw [e] <;> decide
    have h4 : (coreU B).code ≠ codeArcs := by rcases hc with e | e | e <;> rw [e] <;> decide
    have hp := coreLow_pos hL h0 hnp'
    obtain ⟨hg, hcode⟩ := triAreaGrad_pos hb hnp' hp
    rcases hG : gradCert B with _ | G
    · rw [triVG_none hG (by rw [hcode]; rcases hc with e | e | e <;> rw [e] <;> decide), hg,
        gradOf_other h0 h4]
    · exact (coreLow_cross hok hL hc hx (allCross_of_gradCert hG hx)).elim
  unfold triHess at hf ⊢
  rw [if_neg (by simp [hb]), if_neg (by rw [hnp']; decide)] at hf ⊢
  dsimp only at hf ⊢
  rcases coreU_code B with e | e | e | e | e | e
  · rw [if_pos (by rw [e]; rfl)] at hf
    simp at hf
  · -- code 1
    rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide),
      if_neg (by rw [e]; decide)] at hf ⊢
    have hA : hessArcs B (coreU B) = (zeroH, true) := by
      unfold hessArcs; rw [if_pos (by rw [e]; rfl)]
    rw [hA] at hf ⊢
    simp only [if_true]
    refine triD2_of_point fun x hx => ?_
    rw [hlow (Or.inl e) x hx]
    obtain ⟨hG0, hz⟩ := coreLow_empty hok (coreU_low (Or.inl e)) e
    rw [hG0]
    exact triD2_zero zeroG_encl zeroH_encl hz
  · -- code 2
    rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide),
      if_neg (by rw [e]; decide)] at hf ⊢
    have hA : hessArcs B (coreU B) = (V9.ofFn fun i c => V9.ofFn fun i' c' =>
        if i = (coreU B).disc && c.val = 2 && i' = (coreU B).disc && c'.val = 2 then twoPiIv
        else Ival.zero, true) := by
      unfold hessArcs; rw [if_neg (by rw [e]; decide), if_pos (by rw [e]; rfl)]
    rw [hA] at hf ⊢
    simp only [if_true]
    refine triD2_of_point fun x hx => ?_
    rw [hlow (Or.inr (Or.inl e)) x hx]
    obtain ⟨hG0, hz⟩ := coreLow_disc_idx hok (coreU_low (Or.inr (Or.inl e))) e
    rw [hG0]
    refine triD2_disc hz fun a b a' b' => ?_
    unfold hDisc
    simp only [ent_ofFn9]
    split_ifs
    · exact twoPiIv_encl
    · exact Encl.zero
  · -- code 3
    rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide),
      if_pos (by rw [e]; rfl)] at hf ⊢
    obtain ⟨i, j, hij, hrel, hPB, hGl, hi, hj, hA⟩ := coreLow_lens (coreU_low (Or.inr (Or.inr e))) e
    rw [hi, hj] at hf ⊢
    split_ifs at hf ⊢ with hH
    · refine triD2_of_point fun x hx => ?_
      rw [hlow (Or.inr (Or.inr e)) x hx, hGl]
      intro cfg vf a τ hbox hv ha
      have hx' := hbox.self_of_nhds
      obtain ⟨-, hO, hO'⟩ := hA _ hx'
      obtain ⟨d1, d2⟩ := lensD2 hij hrel (fun y hy => (hA y hy).1) hbox hv ha
      exact ⟨gL (cfg τ) i j, gL (cfg τ) i j, HrL (cfg τ) i j, lensG_encl hx' hO hO',
        lensG_encl hx' hO hO', lensH9_encl hx' hPB hO hH, HrL_symm _ hij.ne, d1, d2⟩
  · -- code 4
    rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_pos (by rw [e]; rfl)] at hf ⊢
    rcases hH : hessCertSym B with _ | H
    · rw [hH] at hf
      simp at hf
    · obtain ⟨G, hG⟩ := gradCert_of_hess hH
      rw [triVG_cert hG]
      exact triD2_cert hG hH
  · rw [if_neg (by rw [e]; decide), if_pos (by rw [e]; rfl)] at hf
    simp at hf

end MainCell

end Gap2

end

end TSPConstantL2
