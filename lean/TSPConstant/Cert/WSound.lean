/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPConstant.Limit.GroupFacts
import TSPConstant.Geom.Group4
import TSPCheck.Lower.W

/-!
# Soundness of the check of `W`

Frozen statement (BLUEPRINT.md Section 5.6), owned by WP-N9: Proposition 8.47 (`prop:cells4`,
paper:2841-2882) with Lemmas 8.42 to 8.46; Lemma 8.46 (`lem:sym4`) holds for `chi4` almost
everywhere (`chi4_comp_perm`, `volume_not_distinct6`). The proof uses the frozen facts of
`Limit/GroupFacts` (WP-T8): `chi4_nonneg`, `W_def_nonneg`, `integrableOn_W_size`,
`integrableOn_W_shape`, `volume_not_distinct6`, `chi4_comp_perm`.

* Lemma 8.46: the generators `G1`, `G2`, `G3` of `Σ` preserve the measure, `𝒟₄` and, almost
  everywhere, the shape integrand `gR` (`gR_G1`, `gR_G2`, `gR_G3`, `int_G`).
* Orbits (`orb`, `mult_eq`, `orb_disjoint`, `orbit_sum_le`): for cells that are the smallest of
  their orbits, `∑ |Σ C| ∫_{C ∩ 𝒟₄} gR ≤ ∫_{𝒟₄} gR`.
* `shards_le`, `W_def_ge_of_ranges`: the checks of disjoint ranges of first squares add up to a
  lower bound of `W_def`.
-/

open Finset

namespace TSPConstant.WP_N9

noncomputable section

open BHHBounds (Pt euclidDist)

local notation "vl" => TSPConstant.DirArithModel.val
local notation "fin" => TSPCheck.DirArith.isFin

/-! ### Symmetries (Lemma 8.46 for `chi4` almost everywhere) -/

section Sym

open MeasureTheory Set

/-- The term `χ₄` as a function of the distance matrix. -/
noncomputable def chi4F (κ c : ℝ) (d : Fin 4 → Fin 4 → ℝ) : ℝ :=
  pathMin (wPair κ c d) Finset.univ -
    ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ), minExcess d (pot κ c d) S -
    ∑ i, (sampleNear d).degTerm (wPair κ c d) i

theorem chi4_eq_F (κ c : ℝ) (x : Fin 4 → Pt) : chi4 κ c x = chi4F κ c (dm x) := rfl

/-- `χ₄` depends only on the distances. -/
theorem chi4_isom (κ c : ℝ) {f : Pt → Pt} (hf : ∀ a b, euclidDist (f a) (f b) = euclidDist a b)
    (x : Fin 4 → Pt) : chi4 κ c (f ∘ x) = chi4 κ c x := by
  rw [chi4_eq_F, chi4_eq_F]
  congr 1
  funext i j
  exact hf _ _

theorem preimage_cdisk_isom {f : Pt → Pt} (hf : ∀ a b, euclidDist (f a) (f b) = euclidDist a b)
    (hinv : ∀ a, f (f a) = a) (p : Pt) (r : ℝ) : f ⁻¹' cdisk p r = cdisk (f p) r := by
  ext q
  simp only [Set.mem_preimage, cdisk, Set.mem_ofPred_eq]
  rw [← hf q (f p), hinv]

/-- `U₄` is invariant under a measure-preserving involutive isometry. -/
theorem U4_isom {f : Pt → Pt} (hf : ∀ a b, euclidDist (f a) (f b) = euclidDist a b)
    (hinv : ∀ a, f (f a) = a) (hmp : MeasurePreserving f volume volume) (x : Fin 4 → Pt) :
    U4 (f ∘ x) = U4 x := by
  unfold U4 area
  have hrad : ∀ i, (Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist ((f ∘ x) i)
      ((f ∘ x) j)) = Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x i) (x j) :=
    fun i => by simp only [Function.comp, hf]
  simp only [hrad]
  have hset : (⋃ i, cdisk ((f ∘ x) i) (Finset.univ.sup' Finset.univ_nonempty fun j =>
      euclidDist (x i) (x j))) = f ⁻¹' ⋃ i, cdisk (x i) (Finset.univ.sup' Finset.univ_nonempty
        fun j => euclidDist (x i) (x j)) := by
    rw [preimage_iUnion]
    simp only [preimage_cdisk_isom hf hinv, Function.comp]
  rw [hset, hmp.measure_preimage (MeasurableSet.iUnion fun i =>
    WP_N3a.measurableSet_cdisk _ _).nullMeasurableSet]

/-- `U₄` does not depend on the order of the points. -/
theorem U4_perm (x : Fin 4 → Pt) (σ : Equiv.Perm (Fin 4)) : U4 (x ∘ σ) = U4 x := by
  unfold U4
  congr 1
  have hrad : ∀ i, (Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist ((x ∘ σ) i)
      ((x ∘ σ) j)) = Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x (σ i)) (x j) :=
    fun i => by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' (fun j => euclidDist (x (σ i)) (x j))
        (Finset.mem_univ (σ j))
    · refine Finset.sup'_le _ _ fun j _ => ?_
      have := Finset.le_sup' (fun j => euclidDist ((x ∘ σ) i) ((x ∘ σ) j))
        (Finset.mem_univ (σ.symm j))
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      exact this
  simp only [hrad]
  exact σ.iSup_comp (g := fun i => cdisk (x i) (Finset.univ.sup' Finset.univ_nonempty
    fun j => euclidDist (x i) (x j)))

/-- The reflection in the line `x = 1/2`. -/
def refl2 (q : Pt) : Pt := (1 - q.1, q.2)

theorem refl1_inv (q : Pt) : refl1 (refl1 q) = q := by simp [refl1]

theorem refl2_inv (q : Pt) : refl2 (refl2 q) = q := by simp [refl2]

theorem dist_refl2 (a b : Pt) : euclidDist (refl2 a) (refl2 b) = euclidDist a b := by
  simp only [euclidDist, BHHBounds.sqDist, refl2]
  ring_nf

theorem refl2_mp : MeasurePreserving refl2 volume volume := by
  rw [show refl2 = Prod.map (fun t : ℝ => 1 - t) id from rfl, Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).prod
    (MeasurePreserving.id (volume : Measure ℝ))

end Sym

section Sym2

open MeasureTheory Set

/-- The generators of `Σ` on shapes. -/
def G1 (p : Pt × Pt) : Pt × Pt := (refl1 p.1, refl1 p.2)
/-- The exchange of `v` and `z`. -/
def G2 (p : Pt × Pt) : Pt × Pt := (p.2, p.1)
/-- The reflection `ρ₂` on both points. -/
def G3 (p : Pt × Pt) : Pt × Pt := (refl2 p.1, refl2 p.2)

/-- `ρ₂` for the group of size `r`. -/
def refl2r (r : ℝ) (q : Pt) : Pt := (r - q.1, q.2)

theorem dist_refl2r (r : ℝ) (a b : Pt) : euclidDist (refl2r r a) (refl2r r b) = euclidDist a b := by
  simp only [euclidDist, BHHBounds.sqDist, refl2r]
  ring_nf

theorem shp_G1 (p : Pt × Pt) : shp (G1 p) = refl1 ∘ shp p := by
  funext i; fin_cases i <;> simp [shp, G1, refl1]

theorem spts_G1 (r : ℝ) (p : Pt × Pt) : spts r (G1 p) = refl1 ∘ spts r p := by
  funext i; fin_cases i <;> simp [spts, G1, refl1]

theorem shp_G2 (p : Pt × Pt) : shp (G2 p) = shp p ∘ Equiv.swap 2 3 := by
  funext i; fin_cases i <;> simp [shp, G2, Equiv.swap_apply_of_ne_of_ne]

theorem spts_G2 (r : ℝ) (p : Pt × Pt) : spts r (G2 p) = spts r p ∘ Equiv.swap 2 3 := by
  funext i; fin_cases i <;> simp [spts, G2, Equiv.swap_apply_of_ne_of_ne]

theorem shp_G3 (p : Pt × Pt) : shp (G3 p) = refl2 ∘ (shp p ∘ Equiv.swap 0 1) := by
  funext i; fin_cases i <;> simp [shp, G3, refl2]

theorem spts_G3 (r : ℝ) (p : Pt × Pt) :
    spts r (G3 p) = refl2r r ∘ (spts r p ∘ Equiv.swap 0 1) := by
  funext i; fin_cases i <;> simp [spts, G3, refl2, refl2r] <;> ring

theorem gR_congr {κ c : ℝ} {p p' : Pt × Pt} (h1 : U4 (shp p') = U4 (shp p))
    (h2 : ∀ r, 0 < r → chi4 κ c (spts r p') = chi4 κ c (spts r p)) : gR κ c p' = gR κ c p := by
  unfold gR
  rw [h1]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
    rw [h2 r hr]

theorem gR_G1 (κ c : ℝ) (p : Pt × Pt) : gR κ c (G1 p) = gR κ c p :=
  gR_congr (by rw [shp_G1, U4_isom dist_refl1 refl1_inv refl1_mp])
    fun r _ => by rw [spts_G1, chi4_isom κ c dist_refl1]

theorem gR_G2 (κ c : ℝ) {p : Pt × Pt} (hd : Distinct6 (shp p)) : gR κ c (G2 p) = gR κ c p :=
  gR_congr (by rw [shp_G2, U4_perm])
    fun r hr => by rw [spts_G2, chi4_comp_perm _ (distinct6_spts hr hd)]

theorem gR_G3 (κ c : ℝ) {p : Pt × Pt} (hd : Distinct6 (shp p)) : gR κ c (G3 p) = gR κ c p :=
  gR_congr (by rw [shp_G3, U4_isom dist_refl2 refl2_inv refl2_mp, U4_perm])
    fun r hr => by
      rw [spts_G3, chi4_isom κ c (dist_refl2r r), chi4_comp_perm _ (distinct6_spts hr hd)]

theorem measurable_refl1 : Measurable refl1 := by unfold refl1; fun_prop
theorem measurable_refl2 : Measurable refl2 := by unfold refl2; fun_prop

/-- `refl1` as a measurable equivalence. -/
def refl1E : Pt ≃ᵐ Pt where
  toFun := refl1
  invFun := refl1
  left_inv := refl1_inv
  right_inv := refl1_inv
  measurable_toFun := measurable_refl1
  measurable_invFun := measurable_refl1

/-- `refl2` as a measurable equivalence. -/
def refl2E : Pt ≃ᵐ Pt where
  toFun := refl2
  invFun := refl2
  left_inv := refl2_inv
  right_inv := refl2_inv
  measurable_toFun := measurable_refl2
  measurable_invFun := measurable_refl2

theorem G1_emb : MeasurableEmbedding G1 := (refl1E.prodCongr refl1E).measurableEmbedding
theorem G2_emb : MeasurableEmbedding G2 := MeasurableEquiv.prodComm.measurableEmbedding
theorem G3_emb : MeasurableEmbedding G3 := (refl2E.prodCongr refl2E).measurableEmbedding

theorem G1_mp : MeasurePreserving G1 volume volume := by
  rw [show G1 = Prod.map refl1 refl1 from rfl, Measure.volume_eq_prod (α := Pt) (β := Pt)]
  exact refl1_mp.prod refl1_mp

theorem G2_mp : MeasurePreserving G2 volume volume := by
  rw [show G2 = Prod.swap from rfl, Measure.volume_eq_prod (α := Pt) (β := Pt)]
  exact Measure.measurePreserving_swap

theorem G3_mp : MeasurePreserving G3 volume volume := by
  rw [show G3 = Prod.map refl2 refl2 from rfl, Measure.volume_eq_prod (α := Pt) (β := Pt)]
  exact refl2_mp.prod refl2_mp

theorem dist_refl1_o (a : Pt) : euclidDist (refl1 a) (0, 0) = euclidDist a (0, 0) := by
  simp only [euclidDist, BHHBounds.sqDist, refl1]
  ring_nf

theorem dist_refl1_e (a : Pt) : euclidDist (refl1 a) (1, 0) = euclidDist a (1, 0) := by
  simp only [euclidDist, BHHBounds.sqDist, refl1]
  ring_nf

theorem dist_refl2_o (a : Pt) : euclidDist (refl2 a) (0, 0) = euclidDist a (1, 0) := by
  simp only [euclidDist, BHHBounds.sqDist, refl2]
  ring_nf

theorem dist_refl2_e (a : Pt) : euclidDist (refl2 a) (1, 0) = euclidDist a (0, 0) := by
  simp only [euclidDist, BHHBounds.sqDist, refl2]
  ring_nf

theorem D4_G1 : G1 ⁻¹' shapeD4 = shapeD4 := by
  ext p
  simp only [shapeD4, Set.mem_preimage, Set.mem_ofPred_eq, G1, dist_refl1_o, dist_refl1_e,
    dist_refl1]

theorem D4_G2 : G2 ⁻¹' shapeD4 = shapeD4 := by
  ext p
  simp only [shapeD4, Set.mem_preimage, Set.mem_ofPred_eq, G2]
  rw [dist_comm p.2 p.1]
  tauto

theorem D4_G3 : G3 ⁻¹' shapeD4 = shapeD4 := by
  ext p
  simp only [shapeD4, Set.mem_preimage, Set.mem_ofPred_eq, G3, dist_refl2_o, dist_refl2_e,
    dist_refl2]
  tauto

/-- The integral over the preimage of a set under a generator equals the integral over the
set, inside `𝒟₄`. -/
theorem int_G {κ c : ℝ} {G : Pt × Pt → Pt × Pt} (hG : MeasurePreserving G volume volume)
    (hemb : MeasurableEmbedding G) (hD : G ⁻¹' shapeD4 = shapeD4)
    (hg : ∀ᵐ p : Pt × Pt, gR κ c (G p) = gR κ c p) {S : Set (Pt × Pt)} (hS : MeasurableSet S) :
    ∫ p in G ⁻¹' S ∩ shapeD4, gR κ c p = ∫ p in S ∩ shapeD4, gR κ c p := by
  rw [show G ⁻¹' S ∩ shapeD4 = G ⁻¹' (S ∩ shapeD4) by rw [preimage_inter, hD],
    ← hG.setIntegral_preimage_emb hemb (gR κ c) (S ∩ shapeD4)]
  exact setIntegral_congr_ae (hemb.measurable (hS.inter measurableSet_shapeD4))
    (hg.mono fun p hp _ => hp.symm)

end Sym2

/-! ### Orbits of cells (Proposition 8.47: the set `𝓡` and the factor `|Σ C|`) -/

section Orbit

open MeasureTheory Set TSPCheck.Group4

/-- The closed cell of an index. -/
def cellOf (n : ℕ) (C : Idx) : Set (Pt × Pt) := ccell n C.1 C.2.1 C.2.2.1 C.2.2.2

/-- The half-open cell of an index. -/
def hcellOf (n : ℕ) (C : Idx) : Set (Pt × Pt) := hcell n C.1 C.2.1 C.2.2.1 C.2.2.2

theorem sq_flip1 {n : ℕ} (hn : 0 < n) (i j : ℤ) : sqN n i (-1 - j) = refl1 ⁻¹' sqN n i j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext q
  simp only [sqN, Set.mem_preimage, refl1, Set.mem_prod, Set.mem_Icc, div_le_iff₀ hn',
    le_div_iff₀ hn']
  push_cast
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨a, b⟩, ?_, ?_⟩ <;> nlinarith

theorem sq_flip2 {n : ℕ} (hn : 0 < n) (i j : ℤ) : sqN n (n - 1 - i) j = refl2 ⁻¹' sqN n i j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext q
  simp only [sqN, Set.mem_preimage, refl2, Set.mem_prod, Set.mem_Icc, div_le_iff₀ hn',
    le_div_iff₀ hn']
  push_cast
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, c, d⟩ <;> nlinarith

theorem cell_flip1 {n : ℕ} (hn : 0 < n) (C : Idx) : cellOf n (flip1 C) = G1 ⁻¹' cellOf n C := by
  simp only [cellOf, ccell, flip1, sq_flip1 hn]
  rfl

theorem cell_swap (n : ℕ) (C : Idx) : cellOf n (swapVZ C) = G2 ⁻¹' cellOf n C := by
  simp only [cellOf, ccell, swapVZ]
  ext p
  simp [G2, and_comm]

theorem cell_flip2 {n : ℕ} (hn : 0 < n) (C : Idx) :
    cellOf n (flip2 n C) = G3 ⁻¹' cellOf n C := by
  simp only [cellOf, ccell, flip2, sq_flip2 hn]
  rfl

theorem measurableSet_cellOf (n : ℕ) (C : Idx) : MeasurableSet (cellOf n C) :=
  measurableSet_ccell _ _ _ _ _

/-- The integral of `gR` over a cell inside `𝒟₄`. -/
noncomputable def cellInt (κ c : ℝ) (n : ℕ) (C : Idx) : ℝ := ∫ p in cellOf n C ∩ shapeD4, gR κ c p

theorem cellInt_img {κ c : ℝ} {n : ℕ} (hn : 0 < n) (m : ℕ) (C : Idx) :
    cellInt κ c n (img n m C) = cellInt κ c n C := by
  have e1 : ∀ D, cellInt κ c n (flip1 D) = cellInt κ c n D := fun D => by
    unfold cellInt
    rw [cell_flip1 hn]
    exact int_G G1_mp G1_emb D4_G1 (Filter.Eventually.of_forall fun p => gR_G1 κ c p)
      (measurableSet_cellOf n D)
  have e2 : ∀ D, cellInt κ c n (swapVZ D) = cellInt κ c n D := fun D => by
    unfold cellInt
    rw [cell_swap]
    exact int_G G2_mp G2_emb D4_G2 (ae_distinct6.mono fun p hp => gR_G2 κ c hp)
      (measurableSet_cellOf n D)
  have e3 : ∀ D, cellInt κ c n (flip2 n D) = cellInt κ c n D := fun D => by
    unfold cellInt
    rw [cell_flip2 hn]
    exact int_G G3_mp G3_emb D4_G3 (ae_distinct6.mono fun p hp => gR_G3 κ c hp)
      (measurableSet_cellOf n D)
  unfold img
  dsimp only
  split_ifs <;> simp only [e1, e2, e3]

theorem img_invol (n : ℤ) {m : ℕ} (hm : m < 8) (C : Idx) : img n m (img n m C) = C := by
  obtain ⟨a, b, c, d⟩ := C
  interval_cases m <;> simp [img, flip1, swapVZ, flip2]

theorem img_comp (n : ℤ) {m m' : ℕ} (hm : m < 8) (hm' : m' < 8) (C : Idx) :
    ∃ m'' < 8, img n m' (img n m C) = img n m'' C := by
  obtain ⟨a, b, c, d⟩ := C
  refine ⟨m ^^^ m', ?_, ?_⟩
  · interval_cases m <;> interval_cases m' <;> decide
  · interval_cases m <;> interval_cases m' <;> simp [img, flip1, swapVZ, flip2]

theorem keyLe_antisymm {x y : Idx} (h1 : keyLe x y = true) (h2 : keyLe y x = true) : x = y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  simp only [Prod.mk.injEq]
  omega

/-- The orbit of a cell. -/
def orb (n : ℤ) (C : Idx) : Finset Idx := (images n C).toFinset

theorem mem_orb {n : ℤ} {C D : Idx} : D ∈ orb n C ↔ ∃ m < 8, img n m C = D := by
  simp [orb, images, List.mem_map, List.mem_range]

theorem countNew_eq (l : List Idx) : countNew l = l.toFinset.card := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [countNew, List.toFinset_cons]
    by_cases h : x ∈ l
    · have hc : l.contains x = true := List.elem_iff.mpr h
      rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr h), ← ih, hc]
      simp
    · have hc : l.contains x = false := Bool.eq_false_iff.mpr fun h' => h (List.elem_iff.mp h')
      rw [Finset.card_insert_of_notMem (by simpa using h), ← ih, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

theorem mult_eq (n : ℤ) (C : Idx) : mult n C = (orb n C).card := countNew_eq _

theorem orb_disjoint {n : ℤ} {C D : Idx} (hC : isRep n C = true) (hD : isRep n D = true)
    (hne : C ≠ D) : Disjoint (orb n C) (orb n D) := by
  rw [Finset.disjoint_left]
  intro E hEC hED
  obtain ⟨m, hm, rfl⟩ := mem_orb.mp hEC
  obtain ⟨m', hm', he⟩ := mem_orb.mp hED
  -- `D` lies in the orbit of `C` and `C` in that of `D`
  have h1 : D = img n m' (img n m C) := by rw [← he, img_invol n hm']
  have h2 : C = img n m (img n m' D) := by rw [he, img_invol n hm]
  obtain ⟨k, hk, hk'⟩ := img_comp n hm hm' C
  obtain ⟨k2, hk2, hk2'⟩ := img_comp n hm' hm D
  have hCD : keyLe C D = true := by
    simp only [isRep, List.all_eq_true] at hC
    exact hC D (by rw [h1, hk']; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  have hDC : keyLe D C = true := by
    simp only [isRep, List.all_eq_true] at hD
    exact hD C (by rw [h2, hk2']; exact List.mem_map.mpr ⟨k2, List.mem_range.mpr hk2, rfl⟩)
  exact hne (keyLe_antisymm hCD hDC)

theorem cellOf_ae_hcell (n : ℕ) (C : Idx) :
    cellOf n C ∩ shapeD4 =ᵐ[volume] hcellOf n C ∩ shapeD4 := by
  refine Filter.EventuallyEqSet.inter ?_ (Filter.Eventually.of_forall fun _ => Iff.rfl)
  simp only [cellOf, hcellOf, ccell, hcell, sqN, hsq]
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq (Measure.set_prod_ae_eq Ico_ae_eq_Icc.symm Ico_ae_eq_Icc.symm)
    (Measure.set_prod_ae_eq Ico_ae_eq_Icc.symm Ico_ae_eq_Icc.symm)

/-- **The orbit sum**: for a finite set of cells each smallest in its orbit,
`∑ |Σ C| ∫_{C ∩ 𝒟₄} gR ≤ ∫_{𝒟₄} gR`. -/
theorem orbit_sum_le {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {n : ℕ} (hn : 0 < n)
    (A : Finset Idx) (hA : ∀ C ∈ A, isRep n C = true) :
    ∑ C ∈ A, (mult n C : ℝ) * cellInt κ c n C ≤ ∫ p in shapeD4, gR κ c p := by
  have h1 : ∀ C ∈ A, (mult n C : ℝ) * cellInt κ c n C = ∑ D ∈ orb n C, cellInt κ c n D := by
    intro C _
    rw [Finset.sum_congr rfl (g := fun _ => cellInt κ c n C) fun D hD => by
      obtain ⟨m, hm, rfl⟩ := mem_orb.mp hD
      exact cellInt_img (κ := κ) (c := c) hn m C]
    rw [Finset.sum_const, nsmul_eq_mul, mult_eq]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion fun C hC D hD hne =>
    orb_disjoint (hA C hC) (hA D hD) hne]
  have h2 : ∀ D, cellInt κ c n D = ∫ p in hcellOf n D ∩ shapeD4, gR κ c p := fun D =>
    setIntegral_congr_set (cellOf_ae_hcell n D)
  simp only [h2]
  exact sum_setIntegral_le _ _ (fun D _ => (measurableSet_hcell _ _ _ _ _).inter
    measurableSet_shapeD4) (fun D _ D' _ hne => Disjoint.mono inter_subset_left
      inter_subset_left (hcell_disjoint hn (by
        obtain ⟨a, b, c', d⟩ := D
        obtain ⟨a', b', c'', d'⟩ := D'
        exact hne)))
    (fun D _ => inter_subset_right) (gR_integrable hκ hκ1 hc)
    (Filter.Eventually.of_forall fun p => gR_nonneg hκ hκ1 hc p)

end Orbit

/-! ### The sum over the shards (Proposition 8.47) -/

section Final

open MeasureTheory Set TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem TSPCheck.Group4

variable {α : Type} [DirArith α] [DirArithModel α]


/-- The cell of the pair of square indices `(t, u)` of the loops of `vsquare`. -/
def cellTU (n : ℕ) (t u : ℕ) : Idx :=
  (((t / (2 * n) : ℕ) : ℤ), ((t % (2 * n) : ℕ) : ℤ) - n, ((u / (2 * n) : ℕ) : ℤ),
    ((u % (2 * n) : ℕ) : ℤ) - n)

/-- The test of the loops of `vsquare` for the pair `(t, u)`. -/
def condTU (n : ℕ) (t u : ℕ) : Bool :=
  let C := cellTU n t u
  (decide (C.1 < n) && nearLens n C.1 C.2.1) &&
    (nearLens n C.2.2.1 C.2.2.2 && nearPair n C.1 C.2.1 C.2.2.1 C.2.2.2 && isRep n C)

theorem condTU_eq (n t u : ℕ) : condTU n t u =
    ((decide (((t / (2 * n) : ℕ) : ℤ) < n) &&
      nearLens n ((t / (2 * n) : ℕ) : ℤ) (((t % (2 * n) : ℕ) : ℤ) - n)) &&
    (nearLens n ((u / (2 * n) : ℕ) : ℤ) (((u % (2 * n) : ℕ) : ℤ) - n) &&
      nearPair n ((t / (2 * n) : ℕ) : ℤ) (((t % (2 * n) : ℕ) : ℤ) - n) ((u / (2 * n) : ℕ) : ℤ)
        (((u % (2 * n) : ℕ) : ℤ) - n) && isRep n (cellTU n t u))) := rfl

/-- The real number of `vsquare`. -/
noncomputable def vsT (κα : α) (g : WGrid) (bs : List (W.Bin α)) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (2 * g.n * g.n),
    if condTU g.n t u then (mult g.n (cellTU g.n t u) : ℝ) * cellTarget κα g bs (cellTU g.n t u)
    else 0

theorem vsT_nonneg (κα : α) (g : WGrid) (bs : List (W.Bin α)) (t : ℕ) : 0 ≤ vsT κα g bs t :=
  Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (cellTarget_nonneg _ _ _ _)
    · exact le_rfl

theorem vsquare_lo (κα : α) (g : WGrid) (bs : List (W.Bin α)) (t : ℕ) :
    Lo (W.vsquare κα g bs t) (vsT κα g bs t) := by
  unfold W.vsquare vsT
  dsimp only
  split_ifs with h1
  · refine (lo_sumLoN _ (fun u => if condTU g.n t u then (mult g.n (cellTU g.n t u) : ℝ) *
      cellTarget κα g bs (cellTU g.n t u) else 0) 0 (2 * g.n * g.n) fun i _ => ?_).mono
      (le_of_eq (by simp only [zero_add]))
    simp only [zero_add, condTU, cellTU, h1, Bool.true_and]
    split_ifs
    · exact lo_mul (lo_nat _) (cellSum_lo _ _ _ _) (Nat.cast_nonneg _)
        (cellTarget_nonneg _ _ _ _)
    · exact lo_zLo (α := α) le_rfl
  · refine lo_zLo (le_of_eq (Finset.sum_eq_zero fun u _ => ?_).symm)
    rw [show condTU g.n t u = false by
      rw [condTU_eq, Bool.eq_false_iff.mpr h1, Bool.false_and]]
    rfl

theorem cellTU_inj {n : ℕ} (_hn : 0 < n) {t u t' u' : ℕ} (h : cellTU n t u = cellTU n t' u') :
    (t, u) = (t', u') := by
  simp only [cellTU, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : t / (2 * n) = t' / (2 * n) := by exact_mod_cast h1
  have e2 : t % (2 * n) = t' % (2 * n) := by
    have : ((t % (2 * n) : ℕ) : ℤ) = ((t' % (2 * n) : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  have e3 : u / (2 * n) = u' / (2 * n) := by exact_mod_cast h3
  have e4 : u % (2 * n) = u' % (2 * n) := by
    have : ((u % (2 * n) : ℕ) : ℤ) = ((u' % (2 * n) : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  rw [Prod.mk.injEq]
  exact ⟨by rw [← Nat.div_add_mod t (2 * n), e1, e2, Nat.div_add_mod],
    by rw [← Nat.div_add_mod u (2 * n), e3, e4, Nat.div_add_mod]⟩

/-- **The shards together**: the sum of the real numbers of the shards over the indices of
`[a, b)`, times `(π/4) (n q s)⁻⁴`, is at most `W_def`. -/
theorem shards_le {κα cα : α} {κ c : ℝ} (hκv : vl κα = κ) (hcv : vl cα = c)
    (hcf : DirArith.isFin cα = true) (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {g : WGrid}
    (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s) (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo)
    (hbok : binsOk (W.bins cα g) = true) (a b : ℕ) :
    Real.pi / 2 * ((∑ t ∈ Finset.Ico a b, vsT κα g (W.bins cα g) t) *
      (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) ≤ W_def κ c := by
  rw [W_def_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set K := 1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4
  set S := (Finset.Ico a b ×ˢ Finset.range (2 * g.n * g.n)).filter fun tu => condTU g.n tu.1 tu.2
  have hstep : (∑ t ∈ Finset.Ico a b, vsT κα g (W.bins cα g) t) * K ≤
      ∑ tu ∈ S, (mult g.n (cellTU g.n tu.1 tu.2) : ℝ) * cellInt κ c g.n (cellTU g.n tu.1 tu.2) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold vsT
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hc'
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact cell_lower hκv hcv hcf hκ hκ1 hc hn hq hs he0 hbok _ (areaHi_sound hn _)
    · simp
  refine hstep.trans ?_
  rw [← Finset.sum_image (f := fun C => (mult g.n C : ℝ) * cellInt κ c g.n C)
    (fun x _ y _ hxy => cellTU_inj hn hxy)]
  refine orbit_sum_le hκ hκ1 hc hn _ fun C hC => ?_
  obtain ⟨tu, htu, rfl⟩ := Finset.mem_image.mp hC
  have := (Finset.mem_filter.mp htu).2
  simp only [condTU, Bool.and_eq_true] at this
  exact this.2.2

end Final

end

end TSPConstant.WP_N9



namespace TSPConstant

open TSPCheck TSPCheck.W TSPCheck.Elem TSPConstant.Elem DirArithModel WP_N9


/-- Proposition 8.47: checked ranges of coarse cells bound `W` from below. -/
theorem W_def_ge_of_ranges {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : WGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.W.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∑ k ∈ Finset.range K, val (b k) ≤ W_def kappa0 c0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using W_def_nonneg kappa0_pos kappa0_lt_one c0_neg
  -- the grid facts, from the first check
  have h0 := hchk 0 hK
  unfold TSPCheck.W.range at h0
  dsimp only at h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hq⟩, hs⟩, -⟩, hcf⟩, he0⟩, hbok⟩, -⟩, -⟩ := h0
  have he0' : 0 < val (Ival.ofRat g.r0 : Ival α).lo := (Elem.pos_spec he0).2
  -- each shard
  set N4 : ℕ := (g.n * g.q * g.s) ^ 4
  have hk : ∀ k < K, val (b k) ≤ Real.pi / 2 *
      ((∑ t ∈ Finset.Ico (cut k) (cut (k + 1)), vsT κ g (TSPCheck.W.bins c g) t) *
        (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) := by
    intro k hk
    have h := hchk k hk
    unfold TSPCheck.W.range at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, hv⟩, hle⟩ := h
    have hlo := lo_divNat (lo_divNat (lo_mul piHalfLo_sound (lo_sumLoN _ _ (cut k)
      (cut (k + 1) - cut k) fun i _ => vsquare_lo κ g (TSPCheck.W.bins c g) (cut k + i))
      Real.pi_div_two_pos.le
      (Finset.sum_nonneg fun t _ => vsT_nonneg _ _ _ _)) (mul_nonneg Real.pi_div_two_pos.le
        (Finset.sum_nonneg fun t _ => vsT_nonneg _ _ _ _)) (by norm_num : (0 : ℕ) < 2))
      (div_nonneg (mul_nonneg Real.pi_div_two_pos.le (Finset.sum_nonneg fun t _ =>
        vsT_nonneg _ _ _ _)) (by norm_num)) (pow_pos (Nat.mul_pos (Nat.mul_pos hn hq) hs) 4)
    obtain ⟨-, -, hb⟩ := Elem.leC_spec hle
    refine hb.trans ((hlo hv).2.trans (le_of_eq ?_))
    rw [Finset.sum_Ico_eq_sum_range]
    push_cast
    ring
  have htel : ∀ L ≤ K, ∑ k ∈ Finset.range L,
      ∑ t ∈ Finset.Ico (cut k) (cut (k + 1)), vsT κ g (TSPCheck.W.bins c g) t =
      ∑ t ∈ Finset.Ico (cut 0) (cut L), vsT κ g (TSPCheck.W.bins c g) t := by
    intro L _
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_Ico_consecutive _
        (hmono (Nat.zero_le L)) (hmono (Nat.le_succ L))]
  calc ∑ k ∈ Finset.range K, val (b k)
      ≤ ∑ k ∈ Finset.range K, Real.pi / 2 *
        ((∑ t ∈ Finset.Ico (cut k) (cut (k + 1)), vsT κ g (TSPCheck.W.bins c g) t) *
          (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) :=
        Finset.sum_le_sum fun k hk' => hk k (Finset.mem_range.mp hk')
    _ = Real.pi / 2 * ((∑ t ∈ Finset.Ico (cut 0) (cut K), vsT κ g (TSPCheck.W.bins c g) t) *
          (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, htel K le_rfl]
    _ ≤ W_def kappa0 c0 := shards_le hκ hc hcf kappa0_pos kappa0_lt_one c0_neg hn hq hs he0'
        hbok _ _

end TSPConstant
