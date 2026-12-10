/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Degree
import TSPConstant.Geom.Lens.Area

/-!
# Symmetry classes of the degree term

Frozen statements (BLUEPRINT.md Sections 1.4 item 4 and 5.3, FX:130-150), owned by WP-N8. The
paper's run sums one pair of squares per class times the size of the class (paper:2338, :2391); the
soundness of the check produces the cells of the other members of a class from these two lemmas.
The closed squares `csqr` of `MCell.adm` make the reflection map cells to cells.

Proof: the disks of a cell are permuted (exchange) or reflected (reflection); `Ψ` does not change
because the Venn atoms and the union areas are areas of permuted or reflected sets
(`WP_N8.Psi_permD`, `WP_N8.Psi_reflD`), and the conditions of `MDisks.Admissible` hold for the
moved points because they depend only on distances and on disk inclusions. The half-open squares of
`μ1_le`, `μ2_le` reflect onto squares open at the bottom, which differ from the half-open grid
squares by a horizontal segment of zero area (`WP_N8.area_sqr_inter_le_refl`).
-/

namespace TSPConstant

open MeasureTheory Set
open BHHBounds (Pt euclidDist)

namespace WP_N8

noncomputable section

/-- The reflection in the first axis. -/
def refl (z : Pt) : Pt := (z.1, -z.2)

@[simp] theorem refl_refl (z : Pt) : refl (refl z) = z := by simp [refl]

theorem euclidDist_refl (p q : Pt) : euclidDist (refl p) (refl q) = euclidDist p q := by
  simp only [refl, euclidDist, BHHBounds.sqDist]
  ring_nf

/-- The reflection as a measurable equivalence. -/
def reflME : Pt ≃ᵐ Pt :=
  BHHBounds.Geometry.reflYLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem volume_preimage_refl (A : Set Pt) : volume (refl ⁻¹' A) = volume A := by
  have h : MeasurePreserving reflME volume volume := BHHBounds.Geometry.measurePreserving_reflY
  exact h.measure_preimage_equiv A

theorem area_preimage_refl (A : Set Pt) : area (refl ⁻¹' A) = area A := by
  rw [area, area, volume_preimage_refl]

theorem preimage_refl_cdisk (p : Pt) (r : ℝ) : refl ⁻¹' cdisk p r = cdisk (refl p) r := by
  ext q
  simp only [mem_preimage, cdisk, mem_ofPred_eq]
  rw [← euclidDist_refl q (refl p), refl_refl]

theorem refl_origin : refl (0, 0) = (0, 0) := by simp [refl]

theorem refl_one : refl (1, 0) = (1, 0) := by simp [refl]

/-! ### Disks permuted and reflected -/

/-- The disks with the sites permuted by `σ`. -/
def permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) : MDisks :=
  ⟨D.a ∘ σ, D.rLow ∘ σ, D.rUp ∘ σ, D.kLow ∘ σ, D.kUp ∘ σ⟩

/-- The disks with all centres reflected in the first axis. -/
def reflD (D : MDisks) : MDisks := ⟨refl ∘ D.a, D.rLow, D.rUp, D.kLow, D.kUp⟩

theorem set_permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool) (j : Fin 3) :
    (permD D σ).set e j = D.set (e ∘ σ.symm) (σ j) := by
  simp [MDisks.set, permD]

theorem lim_permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool) (j : Fin 3) :
    (permD D σ).lim e j = D.lim (e ∘ σ.symm) (σ j) := by
  simp [MDisks.lim, permD]

theorem alpha_permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool)
    (I : Finset (Fin 3)) :
    (permD D σ).alpha e I = D.alpha (e ∘ σ.symm) (I.map σ.toEmbedding) := by
  unfold MDisks.alpha
  congr 1
  ext p
  simp only [set_permD, mem_ofPred_eq]
  constructor
  · intro h k
    have := h (σ.symm k)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, Finset.mem_map_equiv]
  · intro h j
    rw [h (σ j), Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem Ueps_permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → Bool) :
    (permD D σ).Ueps e = D.Ueps (e ∘ σ.symm) := by
  unfold MDisks.Ueps
  simp only [set_permD]
  have h := σ.iSup_comp (g := fun j => D.set (e ∘ ⇑σ.symm) j)
  exact congrArg (fun S : Set Pt => area (cdisk (0, 0) 1 ∪ S)) h

/-- The permutation of the nonempty index sets induced by `σ`. -/
def permI (σ : Equiv.Perm (Fin 3)) :
    {I : Finset (Fin 3) // I.Nonempty} ≃ {I : Finset (Fin 3) // I.Nonempty} :=
  Equiv.subtypeEquiv (Equiv.finsetCongr σ) (fun I => by simp)

theorem permI_val (σ : Equiv.Perm (Fin 3)) (I : {I : Finset (Fin 3) // I.Nonempty}) :
    (permI σ I).1 = I.1.map σ.toEmbedding := by
  simp [permI, Equiv.finsetCongr_apply]

open Classical in
/-- The sum over the count vectors at one sign pattern. -/
def inner (D : MDisks) (Dlo : ℝ) (Dhi : Option ℝ) (e : Fin 3 → Bool) : ℝ :=
  ∑ m : {I : Finset (Fin 3) // I.Nonempty} → Fin 3,
      if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter
          (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1), (m I : ℕ) : ℕ) : ℤ) ≤ D.lim e j
      then (∏ I, D.alpha e I.1 ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ)) *
        IpBin (2 * (∑ I, (m I : ℕ)) + 7) (D.Ueps e) Dlo Dhi
      else 0

theorem Psi_eq_inner (D : MDisks) (Dlo : ℝ) (Dhi : Option ℝ) :
    D.Psi Dlo Dhi = max 0 (∑ e : Fin 3 → Bool,
      (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card * inner D Dlo Dhi e) := by
  unfold MDisks.Psi inner
  congr

theorem inner_permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) (Dlo : ℝ) (Dhi : Option ℝ)
    (e : Fin 3 → Bool) : inner (permD D σ) Dlo Dhi e = inner D Dlo Dhi (e ∘ σ.symm) := by
  classical
  unfold inner
  set e' := e ∘ σ.symm
  let ρ := permI σ
  rw [eq_comm, ← (Equiv.arrowCongr ρ (Equiv.refl (Fin 3))).sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  symm
  have hm : ∀ I, (Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) (ρ I) = m I := by
    intro I; simp
  -- the products and the total count
  have hprod : (∏ I, (permD D σ).alpha e I.1 ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ)) =
      ∏ J, D.alpha e' J.1 ^ ((Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) J : ℕ) /
        (((Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) J : ℕ).factorial : ℝ) := by
    rw [eq_comm, ← ρ.prod_comp]
    refine Finset.prod_congr rfl fun I _ => ?_
    rw [hm, alpha_permD, ← permI_val]
  have hsum : (∑ I, (m I : ℕ)) = ∑ J, ((Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) J : ℕ) := by
    rw [eq_comm, ← ρ.sum_comp]
    exact Finset.sum_congr rfl fun I _ => by rw [hm]
  have hcnt : ∀ j : Fin 3, (∑ I ∈ Finset.univ.filter
      (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1), (m I : ℕ)) =
      ∑ J ∈ Finset.univ.filter (fun J : {I : Finset (Fin 3) // I.Nonempty} => σ j ∈ J.1),
        ((Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) J : ℕ) := by
    intro j
    rw [Finset.sum_filter, Finset.sum_filter, eq_comm, ← ρ.sum_comp]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hm, permI_val]
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hcond : (∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter
      (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1), (m I : ℕ) : ℕ) : ℤ) ≤
        (permD D σ).lim e j) ↔
      (∀ k : Fin 3, ((∑ J ∈ Finset.univ.filter
      (fun J : {I : Finset (Fin 3) // I.Nonempty} => k ∈ J.1),
        ((Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) J : ℕ) : ℕ) : ℤ) ≤ D.lim e' k) := by
    simp only [hcnt, lim_permD]
    exact σ.forall_congr_right (q := fun k => ((∑ J ∈ Finset.univ.filter
      (fun J : {I : Finset (Fin 3) // I.Nonempty} => k ∈ J.1),
        ((Equiv.arrowCongr ρ (Equiv.refl (Fin 3)) m) J : ℕ) : ℕ) : ℤ) ≤ D.lim e' k)
  rw [Ueps_permD, hprod, hsum]
  exact if_congr hcond rfl rfl

theorem Psi_permD (D : MDisks) (σ : Equiv.Perm (Fin 3)) (Dlo : ℝ) (Dhi : Option ℝ) :
    (permD D σ).Psi Dlo Dhi = D.Psi Dlo Dhi := by
  rw [Psi_eq_inner, Psi_eq_inner]
  refine congrArg (max 0) ?_
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_permD]
  have he : (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) e = e ∘ σ := by
    ext j; simp
  rw [he]
  have hcard : (Finset.univ.filter fun i => (e ∘ σ) i = true).card =
      (Finset.univ.filter fun i => e i = true).card := by
    rw [← Finset.card_map σ.toEmbedding]
    congr 1
    ext k
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.apply_symm_apply]
  have hcomp : (e ∘ σ) ∘ σ.symm = e := by ext j; simp
  rw [hcard, hcomp]

theorem set_reflD (D : MDisks) (e : Fin 3 → Bool) (j : Fin 3) :
    (reflD D).set e j = refl ⁻¹' D.set e j := by
  simp only [MDisks.set, reflD, preimage_sdiff]
  rw [preimage_refl_cdisk, refl_origin]
  split_ifs <;> simp [preimage_refl_cdisk]

theorem alpha_reflD (D : MDisks) : (reflD D).alpha = D.alpha := by
  funext e I
  unfold MDisks.alpha
  simp only [set_reflD]
  exact area_preimage_refl {p | ∀ j, p ∈ D.set e j ↔ j ∈ I}

theorem Ueps_reflD (D : MDisks) : (reflD D).Ueps = D.Ueps := by
  funext e
  unfold MDisks.Ueps
  simp only [set_reflD]
  have hB : refl ⁻¹' cdisk (0, 0) 1 = cdisk (0, 0) 1 := by
    rw [preimage_refl_cdisk, refl_origin]
  rw [← preimage_iUnion]
  conv_lhs => rw [← hB]
  rw [← preimage_union, area_preimage_refl]

theorem Psi_reflD (D : MDisks) (Dlo : ℝ) (Dhi : Option ℝ) :
    (reflD D).Psi Dlo Dhi = D.Psi Dlo Dhi := by
  unfold MDisks.Psi
  rw [alpha_reflD, Ueps_reflD]
  rfl

/-! ### Admissibility under the two symmetries -/

theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

theorem card3_swap (p b c y : Pt) (s : ℝ) :
    (Finset.univ.filter fun i : Fin 3 => euclidDist (![p, b, c] i) y ≤ s).card =
      (Finset.univ.filter fun i : Fin 3 => euclidDist (![p, c, b] i) y ≤ s).card := by
  simp only [Finset.card_filter, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ac_rfl

theorem admissible_swap {κ c : ℝ} {D : MDisks} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (h : D.Admissible κ c ξ2 ξ1 η Dsz) :
    (permD D (Equiv.swap 0 1)).Admissible κ c ξ1 ξ2 η Dsz := by
  have hs0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hs1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  obtain ⟨h3, hn, hl, hu⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [permD, Function.comp_apply, hs2]; exact h3
  · intro j; exact hn _
  · intro j
    have := hl (Equiv.swap 0 1 j)
    rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [permD, Function.comp_apply, hs0, hs1, hs2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceAdd, Fin.isValue] at this ⊢
      rw [card3_swap] at this
      exact this
  · intro j
    have := hu (Equiv.swap 0 1 j)
    rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [permD, Function.comp_apply, hs0, hs1, hs2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceAdd, Fin.isValue] at this ⊢
      rw [card3_swap, min_comm] at this
      exact this

theorem dist_refl_l0 (p : Pt) : euclidDist (refl p) (0, 0) = euclidDist p (0, 0) := by
  simp only [refl, euclidDist, BHHBounds.sqDist]; ring_nf

theorem dist_refl_r0 (p : Pt) : euclidDist (0, 0) (refl p) = euclidDist (0, 0) p := by
  simp only [refl, euclidDist, BHHBounds.sqDist]; ring_nf

theorem dist_refl_l1 (p : Pt) : euclidDist (refl p) (1, 0) = euclidDist p (1, 0) := by
  simp only [refl, euclidDist, BHHBounds.sqDist]; ring_nf

theorem dist_refl_r1 (p : Pt) : euclidDist (1, 0) (refl p) = euclidDist (1, 0) p := by
  simp only [refl, euclidDist, BHHBounds.sqDist]; ring_nf

theorem refl_surj : Function.Surjective refl := fun z => ⟨refl z, refl_refl z⟩

theorem cdisk_subset_refl_iff (p a : Pt) (s r : ℝ) :
    cdisk p s ⊆ cdisk (refl a) r ↔ cdisk (refl p) s ⊆ cdisk a r := by
  rw [← preimage_refl_cdisk a, ← refl_refl p, ← preimage_refl_cdisk (refl p), refl_refl,
    preimage_subset_preimage_iff (by rw [refl_surj.range_eq]; exact subset_univ _)]

theorem refl_cdisk_subset_iff (p a : Pt) (s r : ℝ) :
    cdisk (refl a) r ⊆ cdisk p s ↔ cdisk a r ⊆ cdisk (refl p) s := by
  rw [← preimage_refl_cdisk a, ← refl_refl p, ← preimage_refl_cdisk (refl p), refl_refl,
    preimage_subset_preimage_iff (by rw [refl_surj.range_eq]; exact subset_univ _)]

theorem admissible_reflect {κ c : ℝ} {D : MDisks} {ξ1 ξ2 : Pt} {η Dsz : ℝ}
    (h : D.Admissible κ c (refl ξ1) (refl ξ2) η Dsz) :
    (reflD D).Admissible κ c ξ1 ξ2 η Dsz := by
  obtain ⟨h3, hn, hl, hu⟩ := h
  refine ⟨?_, hn, ?_, ?_⟩
  · simp only [reflD, Function.comp_apply, h3, refl_one]
  · intro j
    have := hl j
    rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [reflD, Function.comp_apply, h3, refl_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceAdd, Fin.isValue, cdisk_subset_refl_iff, euclidDist_refl, dist_refl_l0,
        dist_refl_r0, dist_refl_l1, dist_refl_r1, Finset.card_filter,
        Fin.sum_univ_three] at this ⊢
      exact this
  · intro j
    have := hu j
    rcases fin3_cases j with rfl | rfl | rfl <;>
    · simp only [reflD, Function.comp_apply, h3, refl_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceAdd, Fin.isValue, refl_cdisk_subset_iff, euclidDist_refl, dist_refl_l0,
        dist_refl_r0, dist_refl_l1, dist_refl_r1, Finset.card_filter,
        Fin.sum_univ_three] at this ⊢
      exact this

/-! ### Squares under the reflection -/

theorem volume_hline (y : ℝ) : volume {q : Pt | q.2 = y} = 0 := by
  have : {q : Pt | q.2 = y} = univ ×ˢ {y} := by ext q; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem preimage_refl_sqr_subset (x y h : ℝ) :
    refl ⁻¹' sqr x y h ⊆ sqr x (-y - h) h ∪ {q : Pt | q.2 = -y} := by
  intro q hq
  simp only [sqr, refl, mem_preimage, mem_prod, mem_Ico] at hq
  rcases lt_or_ge q.2 (-y) with h1 | h1
  · left
    simp only [sqr, mem_prod, mem_Ico]
    exact ⟨hq.1, by linarith, by linarith⟩
  · right
    simp only [mem_ofPred_eq]
    linarith

theorem area_sqr_inter_le_refl (x y h : ℝ) :
    area (sqr x y h ∩ cdisk (0, 0) 1) ≤ area (sqr x (-y - h) h ∩ cdisk (0, 0) 1) := by
  have hB : refl ⁻¹' cdisk (0, 0) 1 = cdisk (0, 0) 1 := by
    rw [preimage_refl_cdisk, refl_origin]
  rw [← area_preimage_refl, preimage_inter, hB, area, area]
  refine ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right
    (WP_N3a.volume_cdisk_ne_top _ _)) ?_
  calc volume (refl ⁻¹' sqr x y h ∩ cdisk (0, 0) 1)
      ≤ volume (sqr x (-y - h) h ∩ cdisk (0, 0) 1 ∪ {q : Pt | q.2 = -y}) := by
        refine measure_mono fun q hq => ?_
        rcases preimage_refl_sqr_subset x y h hq.1 with h1 | h1
        · exact Or.inl ⟨h1, hq.2⟩
        · exact Or.inr h1
    _ ≤ volume (sqr x (-y - h) h ∩ cdisk (0, 0) 1) + volume {q : Pt | q.2 = -y} :=
        measure_union_le _ _
    _ = volume (sqr x (-y - h) h ∩ cdisk (0, 0) 1) := by rw [volume_hline, add_zero]

theorem refl_mem_csqr {x y h : ℝ} {q : Pt} (hq : q ∈ csqr x (-y - h) h ∩ cdisk (0, 0) 1) :
    refl q ∈ csqr x y h ∩ cdisk (0, 0) 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  simp only [mem_Icc] at h1 h2
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · simp only [refl, mem_Icc]
    constructor <;> linarith
  · simp only [cdisk, mem_ofPred_eq] at h3 ⊢
    rw [dist_refl_l0]
    exact h3

end

end WP_N8

/-- Exchange of the two squares, with sites 1 and 2 of the disks exchanged (paper:2375-2376). -/
theorem MCell.exists_swap {κ c : ℝ} (C : MCell κ c) :
    ∃ C' : MCell κ c, C'.x1 = C.x2 ∧ C'.y1 = C.y2 ∧ C'.x2 = C.x1 ∧ C'.y2 = C.y1 ∧
      C'.h = C.h ∧ C'.μ1 = C.μ2 ∧ C'.μ2 = C.μ1 ∧ C'.ηlo = C.ηlo ∧ C'.ηhi = C.ηhi ∧
      C'.Dlo = C.Dlo ∧ C'.Dhi = C.Dhi ∧ C'.Ψ = C.Ψ := by
  refine ⟨⟨C.x2, C.y2, C.x1, C.y1, C.h, C.μ2, C.μ1, C.ηlo, C.ηhi, C.Dlo, C.Dhi, C.Ψ, C.h_pos,
    C.η_le, C.D_pos, C.μ2_le, C.μ1_le, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ξ1 h1 ξ2 h2 η hη
  obtain ⟨D, hD, hΨ⟩ := C.adm ξ2 h2 ξ1 h1 η hη
  refine ⟨WP_N8.permD D (Equiv.swap 0 1), fun Dsz h3 h4 => WP_N8.admissible_swap (hD Dsz h3 h4),
    ?_⟩
  rw [WP_N8.Psi_permD]
  exact hΨ

/-- Reflection of both squares and all disks in the first axis (paper:2377-2378). The closed
square `csqr x y h` reflects onto `csqr x (-y - h) h`; the half-open `sqr` does not reflect onto a
half-open square of the grid, which is why `adm` uses `csqr`. -/
theorem MCell.exists_reflect {κ c : ℝ} (C : MCell κ c) :
    ∃ C' : MCell κ c, C'.x1 = C.x1 ∧ C'.y1 = -C.y1 - C.h ∧ C'.x2 = C.x2 ∧
      C'.y2 = -C.y2 - C.h ∧ C'.h = C.h ∧ C'.μ1 = C.μ1 ∧ C'.μ2 = C.μ2 ∧ C'.ηlo = C.ηlo ∧
      C'.ηhi = C.ηhi ∧ C'.Dlo = C.Dlo ∧ C'.Dhi = C.Dhi ∧ C'.Ψ = C.Ψ := by
  refine ⟨⟨C.x1, -C.y1 - C.h, C.x2, -C.y2 - C.h, C.h, C.μ1, C.μ2, C.ηlo, C.ηhi, C.Dlo, C.Dhi,
    C.Ψ, C.h_pos, C.η_le, C.D_pos,
    ⟨C.μ1_le.1, C.μ1_le.2.trans (WP_N8.area_sqr_inter_le_refl _ _ _)⟩,
    ⟨C.μ2_le.1, C.μ2_le.2.trans (WP_N8.area_sqr_inter_le_refl _ _ _)⟩, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ξ1 h1 ξ2 h2 η hη
  obtain ⟨D, hD, hΨ⟩ := C.adm (WP_N8.refl ξ1) (WP_N8.refl_mem_csqr h1) (WP_N8.refl ξ2)
    (WP_N8.refl_mem_csqr h2) η hη
  refine ⟨WP_N8.reflD D, fun Dsz h3 h4 => WP_N8.admissible_reflect (hD Dsz h3 h4), ?_⟩
  rw [WP_N8.Psi_reflD]
  exact hΨ

end TSPConstant
