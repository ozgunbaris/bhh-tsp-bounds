/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriCodeLow
import TSPConstantL2.Gap2Cert.TriHessCert

/-!
# G12 (iii): slopes of the certificate gradient

* `slopes_of_line`: if the partial derivatives `gradT` exist on the box (positive radii, distinct
  circles) and `G` encloses them wherever the coordinate line stays in the box, `G` gives slopes;
* `gradCert_cross`: on a box with `gradCert B = some G` every pair of discs crosses;
* **`gradCert_slopes`**: `gradCert B = some G` gives `TriSlopes B G`.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 nxt prv gradCert gradCert0 gradCertQ arrCert crPair certLeaf certSplit
  splitDepth core codeArcs)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Slopes from enclosed partial derivatives -/

theorem hasDerivAt_line {x : V9 ℝ} {i c : Fin 3} {s d : ℝ}
    (h : HasDerivAt (fun u => triArea (addE (addE x i c s) i c u)) d 0) :
    HasDerivAt (fun u => triArea (addE x i c u)) d s := by
  have hsub : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
  have hc := h.comp_of_eq s hsub (by ring)
  rw [mul_one] at hc
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [Function.comp, addE_addE]
  ring_nf

/-- **Slopes from enclosed partial derivatives.** -/
theorem slopes_of_line {B G : V9 (Ival α)}
    (hreg : ∀ y, InBox B y → ∀ i, 0 < y.rr i ∧ CircNe y i (nxt i) ∧ CircNe y i (prv i))
    (henc : ∀ y, InBox B y → ∀ i c, (∀ᶠ u in 𝓝 (0 : ℝ), InBox B (addE y i c u)) →
      Encl (G.ent i c) (gradT y i c))
    (hne : ∀ y, InBox B y → ∀ i c, ∃ θ, Encl (G.ent i c) θ) : TriSlopes B G := by
  intro x hx i c t ht
  set f : ℝ → ℝ := fun s => triArea (addE x i c s) with hf
  have hseg := fun {s : ℝ} (hs : s ∈ uIcc 0 t) => inBox_addE_seg hx ht hs
  have hder : ∀ s ∈ uIcc 0 t, HasDerivAt f (gradT (addE x i c s) i c) s := by
    intro s hs
    obtain ⟨hr, hj, hk⟩ := hreg _ (hseg hs) i
    exact hasDerivAt_line (hasDerivAt_triArea_coord _ i c hr hj hk)
  have hin : ∀ s ∈ Ioo (min 0 t) (max 0 t), ∀ᶠ u in 𝓝 (0 : ℝ),
      InBox B (addE (addE x i c s) i c u) := by
    intro s hs
    have ho : IsOpen {u : ℝ | s + u ∈ Ioo (min 0 t) (max 0 t)} :=
      isOpen_Ioo.preimage (continuous_const.add continuous_id)
    filter_upwards [ho.mem_nhds (by simpa using hs)] with u hu
    rw [addE_addE]
    exact hseg (Ioo_subset_Icc_self hu)
  have f0 : f 0 = triArea x := by simp only [hf, addE_zero]
  rcases lt_trichotomy t 0 with htn | htz | htp
  · have hI : uIcc 0 t = Icc t 0 := uIcc_of_ge htn.le
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f (fun s => gradT (addE x i c s) i c) htn
      (fun s hs => (hder s (by rw [hI]; exact hs)).continuousAt.continuousWithinAt)
      (fun s hs => hder s (by rw [hI]; exact Ioo_subset_Icc_self hs))
    have hξ' : ξ ∈ uIcc 0 t := by rw [hI]; exact Ioo_subset_Icc_self hξ
    have hξo : ξ ∈ Ioo (min 0 t) (max 0 t) := by
      rw [min_eq_right htn.le, max_eq_left htn.le]; exact hξ
    refine ⟨_, henc _ (hseg hξ') i c (hin ξ hξo), ?_⟩
    rw [e, ← f0]
    field_simp
    ring
  · subst htz
    obtain ⟨θ, hθ⟩ := hne x hx i c
    exact ⟨θ, hθ, by rw [addE_zero]; ring⟩
  · have hI : uIcc 0 t = Icc 0 t := uIcc_of_le htp.le
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f (fun s => gradT (addE x i c s) i c) htp
      (fun s hs => (hder s (by rw [hI]; exact hs)).continuousAt.continuousWithinAt)
      (fun s hs => hder s (by rw [hI]; exact Ioo_subset_Icc_self hs))
    have hξ' : ξ ∈ uIcc 0 t := by rw [hI]; exact Ioo_subset_Icc_self hξ
    have hξo : ξ ∈ Ioo (min 0 t) (max 0 t) := by
      rw [min_eq_left htp.le, max_eq_right htp.le]; exact hξ
    refine ⟨_, henc _ (hseg hξ') i c (hin ξ hξo), ?_⟩
    rw [e, ← f0, sub_zero, div_mul_cancel₀ _ htp.ne']

/-! ## The certificate gradient -/

theorem cdist_rotRQ (x : V9 ℝ) : ∀ (q : ℕ) (i j : Fin 3), cdist (rotRQ q x) i j = cdist x i j
  | 0, _, _ => rfl
  | q + 1, i, j => by
    show cdist (rotR1 (rotRQ q x)) i j = cdist x i j
    rw [← cdist_rotRQ x q i j]
    have hi := csOf_rotR1 (rotRQ q x) i
    have hj := csOf_rotR1 (rotRQ q x) j
    unfold csOf qturn at hi hj
    simp only [Prod.mk.injEq] at hi hj
    unfold cdist
    rw [hi.1, hi.2, hj.1, hj.2]
    congr 1; ring

theorem rr_rotRQ (x : V9 ℝ) : ∀ (q : ℕ) (i : Fin 3), (rotRQ q x).rr i = x.rr i
  | 0, _ => rfl
  | q + 1, i => by
    show (rotR1 (rotRQ q x)).rr i = x.rr i
    rw [rr_rotR1, rr_rotRQ x q i]

theorem gradCert0_cross {B G : V9 (Ival α)} (hG : gradCert0 B = some G) {x : V9 ℝ} (hx : InBox B x) :
    ∀ c : Fin 6, Cross (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2) := by
  unfold gradCert0 at hG
  split at hG
  · simp at hG
  rename_i D hD
  obtain ⟨G', hG', -⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨-, -, hcr, -⟩ := cert_pt hD hG' hx
  intro c
  have := hcr c
  rwa [cdist_rotRQ, rr_rotRQ, rr_rotRQ] at this

/-- **On a box with a certificate gradient every pair of discs crosses.** -/
theorem gradCert_cross {B G : V9 (Ival α)} (hG : gradCert B = some G) {x : V9 ℝ} (hx : InBox B x) :
    ∀ c : Fin 6, Cross (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2) := by
  unfold gradCert at hG
  split at hG
  · rename_i G0 h0
    exact gradCert0_cross h0 hx
  split_ifs at hG
  obtain ⟨R, hR, -⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨S, r, hl, hxS, -, -⟩ := certSplit_leaf _ hR hx
  obtain ⟨G', H', hG', -, -⟩ := certLeaf_spec hl
  exact gradCert0_cross hG' hxS

theorem regular_of_cross {x : V9 ℝ}
    (h : ∀ c : Fin 6, Cross (cdist x (crPair c).1 (crPair c).2) (x.rr (crPair c).1) (x.rr (crPair c).2))
    (i : Fin 3) : 0 < x.rr i ∧ CircNe x i (nxt i) ∧ CircNe x i (prv i) := by
  have h0 := h 0
  have h2 := h 2
  have h4 := h 4
  simp only [crPair] at h0 h2 h4
  norm_num at h0 h2 h4
  have p01 := h0.1
  have p02 := h2.1
  have p12 := h4.1
  fin_cases i
  · refine ⟨h0.ri_pos, circNe_of_cdist ?_, circNe_of_cdist ?_⟩
    · exact p01
    · exact p02
  · refine ⟨h4.ri_pos, circNe_of_cdist ?_, circNe_of_cdist ?_⟩
    · exact p12
    · rw [cdist_comm]; exact p01
  · refine ⟨h2.symm.ri_pos, circNe_of_cdist ?_, circNe_of_cdist ?_⟩
    · rw [cdist_comm]; exact p02
    · rw [cdist_comm]; exact p12

/-- **The certificate gradient gives slopes.** -/
theorem gradCert_slopes {B G : V9 (Ival α)} (hG : gradCert B = some G) : TriSlopes B G := by
  refine slopes_of_line (fun y hy => regular_of_cross (gradCert_cross hG hy)) ?_ ?_
  · intro y hy i c hline
    obtain ⟨g, hg, hd⟩ := gradCert_sound hG hy
    have hv : ∀ i' c', HasDerivAt (fun u => (addE y i c u).ent i' c')
        ((V9.ofFn fun i'' c'' => if i'' = i ∧ c'' = c then (1 : ℝ) else 0).ent i' c') 0 := by
      intro i' c'
      simp only [ent_addE, ent_ofFn9]
      split_ifs
      · exact (hasDerivAt_id (0 : ℝ)).const_add _
      · exact hasDerivAt_const _ _
    have h1 := hd (cfg := fun u => addE y i c u) (τ := 0) (addE_zero y i c) hline hv
    obtain ⟨hr, hj, hk⟩ := regular_of_cross (gradCert_cross hG hy) i
    have h2 := hasDerivAt_triArea_coord y i c hr hj hk
    have e := h1.unique h2
    have es : ∑ i', ∑ c', g.ent i' c' *
        (V9.ofFn fun i'' c'' => if i'' = i ∧ c'' = c then (1 : ℝ) else 0).ent i' c' = g.ent i c := by
      simp only [ent_ofFn9, mul_ite, mul_one, mul_zero, ite_and]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [es] at e
    rw [← e]
    exact hg i c
  · intro y hy i c
    obtain ⟨g, hg, -⟩ := gradCert_sound hG hy
    exact ⟨_, hg i c⟩

end T3

end Gap2

end

end TSPConstantL2
