/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivStep

/-!
# G12 (iii): slopes of the area along the coordinates of a box

* `TriSlopes B G`: moving entry `(i, c)` of a configuration of the box `B` by `t` (staying in the
  box) changes `triArea` by `θ t` with `θ` in `G.ent i c` (the semantics `JSlopes` of the consumer,
  on the nine coordinates);
* `triSlopes_of_deriv`: pointwise derivatives enclosed on the box give slopes (mean value theorem);
* **`univG_slopes`**: code 5 (`univG B = some G`) gives `TriSlopes B G`;
* `TriSlopes.sum`: slopes between two points of the box (the form of the consumer's `TriAGHyp`).
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB allPairG nxt prv univD univCirc univG boxOk)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Moving one entry -/

theorem V9.ext_ent {x y : V9 ℝ} (h : ∀ i c, x.ent i c = y.ent i c) : x = y := by
  cases x; cases y
  simp only [V9.mk.injEq]
  exact ⟨h 0 0, h 0 1, h 0 2, h 1 0, h 1 1, h 1 2, h 2 0, h 2 1, h 2 2⟩

theorem ent_addE (x : V9 ℝ) (i c : Fin 3) (s : ℝ) (i' c' : Fin 3) :
    (addE x i c s).ent i' c' = if i' = i ∧ c' = c then x.ent i' c' + s else x.ent i' c' := by
  unfold addE; rw [ent_ofFn9]

theorem addE_zero (x : V9 ℝ) (i c : Fin 3) : addE x i c 0 = x :=
  V9.ext_ent fun i' c' => by rw [ent_addE]; split_ifs <;> simp

theorem addE_addE (x : V9 ℝ) (i c : Fin 3) (s h : ℝ) :
    addE (addE x i c s) i c h = addE x i c (s + h) :=
  V9.ext_ent fun i' c' => by
    rw [ent_addE, ent_addE, ent_addE]; split_ifs <;> ring

theorem encl_between {I : Ival α} {a b y : ℝ} (ha : Encl I a) (hb : Encl I b) (h1 : a ≤ y)
    (h2 : y ≤ b) : Encl I y := fun hok =>
  ⟨(ha hok).1, (ha hok).2.1, (ha hok).2.2.1.trans h1, h2.trans (hb hok).2.2.2⟩

/-- The segment from `x` to `addE x i c t` stays in the box. -/
theorem inBox_addE_seg {B : V9 (Ival α)} {x : V9 ℝ} (hx : InBox B x) {i c : Fin 3} {t : ℝ}
    (ht : InBox B (addE x i c t)) {s : ℝ} (hs : s ∈ uIcc 0 t) : InBox B (addE x i c s) := by
  intro i' c'
  have h1 := hx i' c'
  have h2 := ht i' c'
  rw [ent_addE] at h2 ⊢
  split_ifs at h2 ⊢ with h
  · rcases le_total 0 t with h0 | h0
    · rw [uIcc_of_le h0] at hs
      exact encl_between h1 h2 (by linarith [hs.1]) (by linarith [hs.2])
    · rw [uIcc_of_ge h0] at hs
      exact encl_between h2 h1 (by linarith [hs.1]) (by linarith [hs.2])
  · exact h1

/-! ## Slopes -/

/-- **Slopes of the area on a box**: moving entry `(i, c)` by `t` inside the box changes the area
by `θ t` with `θ` in `G.ent i c`. -/
def TriSlopes (B G : V9 (Ival α)) : Prop :=
  ∀ x, InBox B x → ∀ i c t, InBox B (addE x i c t) →
    ∃ θ, Encl (G.ent i c) θ ∧ triArea (addE x i c t) - triArea x = θ * t

/-- **Enclosed derivatives give slopes** (mean value theorem along the segment). -/
theorem triSlopes_of_deriv {B G : V9 (Ival α)} (g : V9 ℝ → Fin 3 → Fin 3 → ℝ)
    (hD : ∀ x, InBox B x → ∀ i c,
      HasDerivAt (fun s => triArea (addE x i c s)) (g x i c) 0 ∧ Encl (G.ent i c) (g x i c)) :
    TriSlopes B G := by
  intro x hx i c t ht
  set f : ℝ → ℝ := fun s => triArea (addE x i c s) with hf
  have hseg := fun {s : ℝ} (hs : s ∈ uIcc 0 t) => inBox_addE_seg hx ht hs
  have hder : ∀ s ∈ uIcc 0 t, HasDerivAt f (g (addE x i c s) i c) s := by
    intro s hs
    have h0 := (hD _ (hseg hs) i c).1
    have hsub : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
    have hc := h0.comp_of_eq s hsub (by ring)
    rw [mul_one] at hc
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [hf, Function.comp, addE_addE]
    ring_nf
  have f0 : f 0 = triArea x := by simp only [hf, addE_zero]
  rcases lt_trichotomy t 0 with htn | htz | htp
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f (fun s => g (addE x i c s) i c) htn
      (fun s hs => (hder s (by rw [uIcc_of_ge htn.le]; exact hs)).continuousAt.continuousWithinAt)
      (fun s hs => hder s (by rw [uIcc_of_ge htn.le]; exact Ioo_subset_Icc_self hs))
    have hξ' : ξ ∈ uIcc 0 t := by rw [uIcc_of_ge htn.le]; exact Ioo_subset_Icc_self hξ
    refine ⟨_, (hD _ (hseg hξ') i c).2, ?_⟩
    rw [e, ← f0]
    field_simp
    ring
  · subst htz
    refine ⟨g x i c, (hD x hx i c).2, ?_⟩
    rw [addE_zero]; ring
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f (fun s => g (addE x i c s) i c) htp
      (fun s hs => (hder s (by rw [uIcc_of_le htp.le]; exact hs)).continuousAt.continuousWithinAt)
      (fun s hs => hder s (by rw [uIcc_of_le htp.le]; exact Ioo_subset_Icc_self hs))
    have hξ' : ξ ∈ uIcc 0 t := by rw [uIcc_of_le htp.le]; exact Ioo_subset_Icc_self hξ
    refine ⟨_, (hD _ (hseg hξ') i c).2, ?_⟩
    rw [e, ← f0, sub_zero, div_mul_cancel₀ _ htp.ne']

/-! ## Code 5 -/

/-- The checks of `univG`. -/
theorem univG_spec {B G : V9 (Ival α)} (hG : univG B = some G) :
    UnivOk B ∧ (∀ i, (univD (allPairB B) i).ok = true) ∧
      G = V9.ofFn fun i c =>
        (B.rr i).mul (uc c (univCirc (allPairG B (allPairB B)) i (univD (allPairB B) i))) := by
  unfold univG at hG
  dsimp only at hG
  split_ifs at hG with h1 h2 h3 h4 h5
  simp only [Option.some.injEq] at hG
  subst hG
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1 h2 h3 h4 h5
  have hok : ∀ i c : Fin 3, (B.ent i c).ok = true := by
    intro i c
    unfold boxOk at h2
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at h2
    exact h2 i c
  have hr : ∀ i : Fin 3, 0 < val (B.rr i).lo := by
    intro i
    obtain ⟨⟨a0, a1⟩, a2⟩ := h1
    fin_cases i
    · exact (isPos_sound a0).2
    · exact (isPos_sound a1).2
    · exact (isPos_sound a2).2
  refine ⟨⟨hok, hr, fun i j hij => ?_⟩, fun i => ?_, ?_⟩
  · obtain ⟨⟨d0, d1⟩, d2⟩ := h3
    obtain ⟨⟨o0, o1⟩, o2⟩ := h4
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨o0, (isPos_sound d0).2⟩
    · exact ⟨o1, (isPos_sound d1).2⟩
    · exact ⟨o2, (isPos_sound d2).2⟩
  · obtain ⟨⟨D0, D1⟩, D2⟩ := h5
    fin_cases i
    · exact D0
    · exact D1
    · exact D2
  · congr 1
    funext i c
    unfold uc
    fin_cases i <;> fin_cases c <;> rfl

/-- The centres of a configuration of a `UnivOk` box are distinct. -/
theorem cdist_pos_of_univOk {B : V9 (Ival α)} (hU : UnivOk B) {x : V9 ℝ} (hx : InBox B x) :
    ∀ i j : Fin 3, i ≠ j → 0 < cdist x i j := by
  have lt : ∀ i j : Fin 3, i < j → 0 < cdist x i j := fun i j hij =>
    (hU.2.2 i j hij).2.trans_le ((pairB_sound hx i j).2.2.lo_le (hU.2.2 i j hij).1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt i j h
  · rw [cdist_comm]; exact lt j i h

theorem circNe_of_cdist {x : V9 ℝ} {i j : Fin 3} (h : 0 < cdist x i j) : CircNe x i j := by
  left
  intro e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [csOf] at e1 e2
  unfold cdist at h
  rw [e1, e2, sub_self, sub_self] at h
  norm_num at h

/-- **Code 5 gives slopes**: on a box with `univG B = some G`, moving entry `(i, c)` inside the box
changes the area by `θ t` with `θ` in `G.ent i c`. -/
theorem univG_slopes {B G : V9 (Ival α)} (hG : univG B = some G) : TriSlopes B G := by
  obtain ⟨hU, hD, hGe⟩ := univG_spec hG
  refine triSlopes_of_deriv gradT fun x hx i c => ⟨?_, ?_⟩
  · have hp := cdist_pos_of_univOk hU hx
    exact hasDerivAt_triArea_coord x i c
      ((hU.2.1 i).trans_le ((hx i 2).lo_le (hU.1 i 2)))
      (circNe_of_cdist (hp _ _ (Ne.symm (nxt_ne i))))
      (circNe_of_cdist (hp _ _ (Ne.symm (prv_ne i))))
  · rw [hGe, ent_ofFn9]
    exact univI_sound hx hU (cdist_pos_of_univOk hU hx) i (hD i) c

/-! ## Slopes between two points of the box -/

/-- The configuration with the entries of `S` from `x'` and the others from `x`. -/
def mixS (x x' : V9 ℝ) (S : Finset (Fin 3 × Fin 3)) : V9 ℝ :=
  V9.ofFn fun i c => if (i, c) ∈ S then x'.ent i c else x.ent i c

theorem inBox_mixS {B : V9 (Ival α)} {x x' : V9 ℝ} (hx : InBox B x) (hx' : InBox B x')
    (S : Finset (Fin 3 × Fin 3)) : InBox B (mixS x x' S) := by
  intro i c
  unfold mixS; rw [ent_ofFn9]
  split_ifs
  · exact hx' i c
  · exact hx i c

theorem mixS_insert (x x' : V9 ℝ) {S : Finset (Fin 3 × Fin 3)} {k : Fin 3 × Fin 3} (hk : k ∉ S) :
    mixS x x' (insert k S) = addE (mixS x x' S) k.1 k.2 (x'.ent k.1 k.2 - x.ent k.1 k.2) := by
  obtain ⟨k1, k2⟩ := k
  refine V9.ext_ent fun i c => ?_
  unfold mixS; rw [ent_addE, ent_ofFn9, ent_ofFn9]
  by_cases h : i = k1 ∧ c = k2
  · obtain ⟨rfl, rfl⟩ := h
    simp [hk]
  · have hne : (i, c) ≠ (k1, k2) := fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    simp [Finset.mem_insert, hne, h]

theorem mixS_univ (x x' : V9 ℝ) : mixS x x' Finset.univ = x' :=
  V9.ext_ent fun i c => by unfold mixS; rw [ent_ofFn9]; simp

theorem mixS_empty (x x' : V9 ℝ) : mixS x x' ∅ = x :=
  V9.ext_ent fun i c => by unfold mixS; rw [ent_ofFn9]; simp

/-- **Slopes between two points of the box** (the form of the consumer's `TriAGHyp`): move one entry
at a time from `x` to `x'`. -/
theorem TriSlopes.sum {B G : V9 (Ival α)} (h : TriSlopes B G) {x x' : V9 ℝ} (hx : InBox B x)
    (hx' : InBox B x') :
    ∃ θ : V9 ℝ, (∀ i c, Encl (G.ent i c) (θ.ent i c)) ∧
      triArea x' - triArea x = ∑ i, ∑ c, θ.ent i c * (x'.ent i c - x.ent i c) := by
  have key : ∀ S : Finset (Fin 3 × Fin 3), ∃ θ : Fin 3 × Fin 3 → ℝ,
      (∀ k ∈ S, Encl (G.ent k.1 k.2) (θ k)) ∧
      triArea (mixS x x' S) - triArea x = ∑ k ∈ S, θ k * (x'.ent k.1 k.2 - x.ent k.1 k.2) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp [mixS_empty]⟩
    | insert k S hk ih =>
      obtain ⟨θ, hθ, he⟩ := ih
      obtain ⟨t, ht, hte⟩ := h _ (inBox_mixS hx hx' S) k.1 k.2 (x'.ent k.1 k.2 - x.ent k.1 k.2)
        (by rw [← mixS_insert x x' hk]; exact inBox_mixS hx hx' _)
      refine ⟨Function.update θ k t, fun k' hk' => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hk' with rfl | hk'
        · rw [Function.update_self]; exact ht
        · have hne : k' ≠ k := fun e => hk (by rw [← e]; exact hk')
          rw [Function.update_of_ne hne]; exact hθ k' hk'
      · rw [Finset.sum_insert hk, Function.update_self, mixS_insert x x' hk]
        have hs : ∑ k' ∈ S, Function.update θ k t k' * (x'.ent k'.1 k'.2 - x.ent k'.1 k'.2) =
            ∑ k' ∈ S, θ k' * (x'.ent k'.1 k'.2 - x.ent k'.1 k'.2) :=
          Finset.sum_congr rfl fun k' hk' => by
            have hne : k' ≠ k := fun e => hk (by rw [← e]; exact hk')
            rw [Function.update_of_ne hne]
        rw [hs]
        linarith
  obtain ⟨θ, hθ, he⟩ := key Finset.univ
  refine ⟨V9.ofFn fun i c => θ (i, c), fun i c => by rw [ent_ofFn9]; exact hθ (i, c) (Finset.mem_univ _),
    ?_⟩
  rw [mixS_univ] at he
  rw [he, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [ent_ofFn9]

end T3

end Gap2

end

end TSPConstantL2
