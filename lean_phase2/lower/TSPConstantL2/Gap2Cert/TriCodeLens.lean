/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriCertSlope
import TSPConstantL2.Gap2.LensDeriv

/-!
# G12 (iii): slopes of code 3 (a lens)

On a box where `coreLow` reports code 3 with the crossing pair `(i, j)`, the third disc contains
the lens of `i` and `j` at every point of the box, so the area is `lens rᵢ rⱼ |cᵢ - cⱼ|`
(`triArea_lens`). Its partial derivatives (phase-2 `hasDerivAt_lens_comp`) are the chord vector
`2 h u` for the centres, `2 rᵢ δᵢⱼ` for the radii and `0` for the third disc; `lensG` encloses
them (`lensG_encl`). `slopes_of_eqOn` turns this into `TriSlopes`.

* **`slopes_coreLow_lens`**: code 3 of `coreLow` gives slopes.
-/

open Set MeasureTheory Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 pairB allPairB allPairG actStep actNum actIdx2 relCross
  coreLow codeLens codeDisc codeEmpty codeNone coreEmpty coreNone lensG fullArcN hOf uOf delOf wOf
  aOf two Pairs Core)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Slopes from a function equal to the area on the box -/

theorem slopes_of_eqOn {B G : V9 (Ival α)} (F : V9 ℝ → ℝ) (hF : ∀ y, InBox B y → triArea y = F y)
    (g : V9 ℝ → Fin 3 → Fin 3 → ℝ)
    (hD : ∀ x, InBox B x → ∀ i c,
      HasDerivAt (fun s => F (addE x i c s)) (g x i c) 0 ∧ Encl (G.ent i c) (g x i c)) :
    TriSlopes B G := by
  intro x hx i c t ht
  rw [hF _ ht, hF _ hx]
  set f : ℝ → ℝ := fun s => F (addE x i c s) with hf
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
  have f0 : f 0 = F x := by simp only [hf, addE_zero]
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

/-! ## Derivatives along a coordinate line -/

/-- The unit vector of entry `(i, c)`. -/
def eU (i c a b : Fin 3) : ℝ := if a = i ∧ b = c then 1 else 0

theorem hasDerivAt_ent_addE (y : V9 ℝ) (i c a b : Fin 3) :
    HasDerivAt (fun u => (addE y i c u).ent a b) (eU i c a b) 0 := by
  unfold eU
  simp only [ent_addE]
  split_ifs
  · exact (hasDerivAt_id (0 : ℝ)).const_add _
  · exact hasDerivAt_const _ _

theorem hasDerivAt_cdist_line (y : V9 ℝ) (i j i' c : Fin 3) (hd : 0 < cdist y i j) :
    HasDerivAt (fun u => cdist (addE y i' c u) i j)
      (((y.cx j - y.cx i) * (eU i' c j 0 - eU i' c i 0) +
        (y.cy j - y.cy i) * (eU i' c j 1 - eU i' c i 1)) / cdist y i j) 0 := by
  have hQ : HasDerivAt (fun u => ((addE y i' c u).ent j 0 - (addE y i' c u).ent i 0) ^ 2 +
      ((addE y i' c u).ent j 1 - (addE y i' c u).ent i 1) ^ 2)
      (2 * (y.ent j 0 - y.ent i 0) * (eU i' c j 0 - eU i' c i 0) +
        2 * (y.ent j 1 - y.ent i 1) * (eU i' c j 1 - eU i' c i 1)) 0 := by
    have h1 := ((hasDerivAt_ent_addE y i' c j 0).sub (hasDerivAt_ent_addE y i' c i 0)).pow 2
    have h2 := ((hasDerivAt_ent_addE y i' c j 1).sub (hasDerivAt_ent_addE y i' c i 1)).pow 2
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.sub_apply, addE_zero]
    norm_num
    try ring
  have hpos : 0 < (y.cx j - y.cx i) ^ 2 + (y.cy j - y.cy i) ^ 2 := Real.sqrt_pos.mp hd
  have hq := hQ.sqrt (by simp only [addE_zero]; exact hpos.ne')
  have hs : √((y.cx j - y.cx i) ^ 2 + (y.cy j - y.cy i) ^ 2) ≠ 0 := hd.ne'
  unfold cdist
  refine hq.congr_deriv ?_
  simp only [addE_zero]
  unfold V9.cx V9.cy at hs ⊢
  field_simp
  try ring

/-! ## The real gradient of the lens -/

theorem trK_eq_lensP {d ri rj : ℝ} (h : Cross d ri rj) : trK d ri rj = lensP ri rj d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold trK lensP
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem lensCross_of_cross {d ri rj : ℝ} (h : Cross d ri rj) : LensCross ri rj d :=
  ⟨h.ri_pos, h.rj_pos, abs_sub_lt_iff.mpr ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- The partial derivatives of the lens area of the pair `(i, j)`, in the layout of `lensG`. -/
def gL (y : V9 ℝ) (i j : Fin 3) : V9 ℝ :=
  let d := cdist y i j
  let h := trH d (y.rr i) (y.rr j)
  let ux := (y.cx j - y.cx i) / d
  let uy := (y.cy j - y.cy i) / d
  V9.ofFn fun a b =>
    if a = i then (if b.val = 0 then 2 * h * ux else if b.val = 1 then 2 * h * uy
      else y.rr i * (2 * Real.arccos (trGam d (y.rr i) (y.rr j))))
    else if a = j then (if b.val = 0 then -(2 * h * ux) else if b.val = 1 then -(2 * h * uy)
      else y.rr j * (2 * Real.arccos (trGam d (y.rr j) (y.rr i))))
    else 0

theorem hasDerivAt_lens_line (y : V9 ℝ) {i j : Fin 3} (hij : i ≠ j)
    (hc : Cross (cdist y i j) (y.rr i) (y.rr j)) (i' c : Fin 3) :
    HasDerivAt (fun u => lens ((addE y i' c u).rr i) ((addE y i' c u).rr j)
      (cdist (addE y i' c u) i j)) ((gL y i j).ent i' c) 0 := by
  have hs := hasDerivAt_ent_addE y i' c i 2
  have ht := hasDerivAt_ent_addE y i' c j 2
  have hd := hasDerivAt_cdist_line y i j i' c hc.1
  have hl := hasDerivAt_lens_comp hs ht hd (by simp only [addE_zero]; exact lensCross_of_cross hc)
  refine hl.congr_deriv ?_
  simp only [addE_zero]
  have hd0 : cdist y i j ≠ 0 := hc.1.ne'
  have hK : trK (cdist y i j) (y.ent i 2) (y.ent j 2) = lensP (y.ent i 2) (y.ent j 2) (cdist y i j) :=
    trK_eq_lensP hc
  have hA1 : lensAng (y.ent i 2) (y.ent j 2) (cdist y i j) =
      Real.arccos (trGam (cdist y i j) (y.ent i 2) (y.ent j 2)) := rfl
  have hA2 : lensAng (y.ent j 2) (y.ent i 2) (cdist y i j) =
      Real.arccos (trGam (cdist y i j) (y.ent j 2) (y.ent i 2)) := rfl
  rw [hA1, hA2]
  simp only [gL, trH]
  rw [ent_ofFn9]
  unfold V9.rr V9.cx V9.cy
  rw [hK]
  unfold eU
  by_cases h1 : i' = i
  · subst h1
    fin_cases c <;> simp (config := {decide := true}) [hij, Ne.symm hij] <;> field_simp <;> ring
  · by_cases h2 : i' = j
    · subst h2
      fin_cases c <;> simp (config := {decide := true}) [hij, Ne.symm hij, h1] <;> field_simp <;>
        simp
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-! ## `lensG` encloses the lens gradient -/

theorem lensG_encl {B : V9 (Ival α)} {y : V9 ℝ} (hy : InBox B y) {i j : Fin 3}
    (hO : OrEncl B y i j) (hO' : OrEncl B y j i) (a b : Fin 3) :
    Encl ((lensG B (allPairG B (allPairB B)) i j).ent a b) ((gL y i j).ent a b) := by
  obtain ⟨-, -, u1, u2, -, hh, hd⟩ := hO
  obtain ⟨-, -, -, -, -, -, hd'⟩ := hO'
  rw [cdist_comm y j i] at hd'
  have hn1 : Encl (fullArcN (allPairG B (allPairB B)) i j).1
      (2 * trH (cdist y i j) (y.rr i) (y.rr j) * ((y.cx j - y.cx i) / cdist y i j)) := by
    unfold fullArcN; exact (encl_two.mul hh).mul u1
  have hn2 : Encl (fullArcN (allPairG B (allPairB B)) i j).2
      (2 * trH (cdist y i j) (y.rr i) (y.rr j) * ((y.cy j - y.cy i) / cdist y i j)) := by
    unfold fullArcN; exact (encl_two.mul hh).mul u2
  have hLi : Encl (Ival.max Ival.zero (two.mul (delOf (allPairG B (allPairB B)) i j)))
      (2 * Real.arccos (trGam (cdist y i j) (y.rr i) (y.rr j))) :=
    (Encl.zero.max (encl_two.mul hd)).congr
      (max_eq_right (mul_nonneg zero_le_two (Real.arccos_nonneg _)))
  have hLj : Encl (Ival.max Ival.zero (two.mul (delOf (allPairG B (allPairB B)) j i)))
      (2 * Real.arccos (trGam (cdist y i j) (y.rr j) (y.rr i))) :=
    (Encl.zero.max (encl_two.mul hd')).congr
      (max_eq_right (mul_nonneg zero_le_two (Real.arccos_nonneg _)))
  simp only [lensG, gL]
  rw [ent_ofFn9, ent_ofFn9]
  split_ifs
  · exact hn1
  · exact hn2
  · exact (hy i 2).mul hLi
  · exact hn1.neg
  · exact hn2.neg
  · exact (hy j 2).mul hLj
  · exact Encl.zero

/-- **Slopes of a lens**: where the area is the lens of the crossing pair `(i, j)` on the box,
`lensG` gives slopes. -/
theorem slopes_lens {B : V9 (Ival α)} {i j : Fin 3} (hij : i ≠ j)
    (hrel : (pairB B i j).rel = relCross)
    (hO : ∀ y, InBox B y → OrEncl B y i j ∧ OrEncl B y j i)
    (hA : ∀ y, InBox B y → triArea y = lens (y.rr i) (y.rr j) (cdist y i j)) :
    TriSlopes B (lensG B (allPairG B (allPairB B)) i j) := by
  refine slopes_of_eqOn (fun y => lens (y.rr i) (y.rr j) (cdist y i j)) hA
    (fun y a b => (gL y i j).ent a b) fun y hy a b => ⟨?_, lensG_encl hy (hO y hy).1 (hO y hy).2 a b⟩
  have hc : Cross (cdist y i j) (y.rr i) (y.rr j) := cross_of_rel hy hrel
  exact hasDerivAt_lens_line y hij hc a b

/-! ## Code 3 of `coreLow` -/

theorem triArea_lens {x : V9 ℝ} {i j : Fin 3}
    (h : ∀ p, p ∈ cdisk (csOf x i) (x.rr i) ∩ cdisk (csOf x j) (x.rr j) →
      InAct x (true, true, true) p) :
    triArea x = lens (x.rr i) (x.rr j) (cdist x i j) := by
  unfold triArea tri3
  have e : cdisk (csOf x 0) (x.rr 0) ∩ cdisk (csOf x 1) (x.rr 1) ∩ cdisk (csOf x 2) (x.rr 2) =
      cdisk (csOf x i) (x.rr i) ∩ cdisk (csOf x j) (x.rr j) := by
    apply Subset.antisymm
    · exact subset_inter (tri_sub_disc x i) (tri_sub_disc x j)
    · intro p hp
      obtain ⟨h0, h1, h2⟩ := h p hp
      exact ⟨⟨h0 rfl, h1 rfl⟩, h2 rfl⟩
  rw [e, area_cdisk_inter, euclid_csOf]

theorem inAct_two {x : V9 ℝ} {a : Bool × Bool × Bool} {p : Pt}
    (hI : ∀ p, InAct x a p → InAct x (true, true, true) p) (h2 : actNum a = 2)
    (hp : p ∈ cdisk (csOf x (actIdx2 a).1) (x.rr (actIdx2 a).1) ∩
      cdisk (csOf x (actIdx2 a).2) (x.rr (actIdx2 a).2)) : InAct x (true, true, true) p := by
  apply hI
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨hp1, hp2⟩ := hp
  unfold actNum at h2
  unfold actIdx2 at hp1 hp2
  cases a0 <;> cases a1 <;> cases a2 <;> simp_all [InAct]

/-- **Code 3 gives slopes.** -/
theorem slopes_coreLow_lens {B : V9 (Ival α)} {C : Core α}
    (h : coreLow B = some C) (hc : C.code = codeLens) : TriSlopes B C.G := by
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
    exact slopes_lens (by decide) (by exact hr)
      (fun y hy => ⟨by apply orEncl_fwd hy (by exact hr) <;> rfl,
        by apply orEncl_bwd hy (by exact hr) <;> rfl⟩) hA

end T3

end Gap2

end

end TSPConstantL2
