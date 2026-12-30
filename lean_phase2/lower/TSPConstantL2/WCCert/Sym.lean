/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.WSound
import TSPConstantL2.GroupC.Restrict

/-!
# The shape integrand of `W_C` and its symmetries (W3)

The phase-1 steps of `TSPConstant.WP_N9` (`Cert/WSound.lean`, Lemma 8.46 and the orbit sum of
Proposition 8.47) with `χ₄^C` in place of `χ₄`:

* `chi4C_comp_perm`: off ties, `χ₄^C` does not depend on the order of the points (through
  `GroupCS4.groupTermC_map`);
* `gRC` (the shape integrand of `WC_def`), `WC_def_eq`, `gRC_nonneg`, `gRC_integrable`;
* `gRC_G1`, `gRC_G2`, `gRC_G3`, `int_GC`, `cellIntC_img`: the generators of `Σ`;
* `orbit_sum_leC`: for cells that are the smallest of their orbits,
  `∑ |Σ C| ∫_{C ∩ 𝒟₄} gRC ≤ ∫_{𝒟₄} gRC`.
-/

open Finset

namespace TSPConstantL2.WCCert

open TSPConstant TSPConstant.WP_N9 TSPCheck.Group4
open BHHBounds (Pt euclidDist)
open MeasureTheory Set

noncomputable section

/-- Off ties, `χ₄^C` does not depend on the order of the four points. -/
theorem chi4C_comp_perm (κ c : ℝ) {x : Fin 4 → Pt} (hx : Distinct6 x) (σ : Equiv.Perm (Fin 4)) :
    chi4C κ c (x ∘ σ) = chi4C κ c x := by
  rw [GroupCS4.chi4C_eq_groupTermC, GroupCS4.chi4C_eq_groupTermC]
  have h := GroupCS4.groupTermC_map (n := 4) (m := 4) (by norm_num)
    (d := fun i j => euclidDist (x i) (x j))
    (d' := fun a b => euclidDist (x (σ a)) (x (σ b))) σ.toEmbedding κ c (fun _ _ => rfl)
    (fun a => third_comp_perm (fun i j => euclidDist (x i) (x j)) σ a)
    (fun i => WP_P2a.nearest_comp_perm (d := fun i j => euclidDist (x i) (x j)) σ
      (fun a b ha hb hab => ties_of_Distinct6 hx (σ i) a b ha hb hab) 2)
    (fun i => WP_P2a.nearest_comp_perm (d := fun i j => euclidDist (x i) (x j)) σ
      (fun a b ha hb hab => ties_of_Distinct6 hx (σ i) a b ha hb hab) 3)
  rw [Finset.map_univ_equiv] at h
  exact h.symm

/-- `χ₄^C` depends only on the distances. -/
theorem chi4C_isom (κ c : ℝ) {f : Pt → Pt} (hf : ∀ a b, euclidDist (f a) (f b) = euclidDist a b)
    (x : Fin 4 → Pt) : chi4C κ c (f ∘ x) = chi4C κ c x :=
  GroupCS4.chi4C_congr fun _ _ => hf _ _

/-- The shape integrand of `WC_def`. -/
def gRC (κ c : ℝ) (p : Pt × Pt) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ 5 * chi4C κ c (spts r p) * Real.exp (-(r ^ 2 * U4 (shp p)))

theorem WC_def_eq (κ c : ℝ) : WC_def κ c = Real.pi / 2 * ∫ p in shapeD4, gRC κ c p := rfl

theorem gRC_nonneg (κ c : ℝ) (p : Pt × Pt) : 0 ≤ gRC κ c p :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr =>
    mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) 5) (chi4C_nonneg κ c _)) (Real.exp_pos _).le

theorem gRC_integrable {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) : IntegrableOn (gRC κ c) shapeD4 :=
  GroupCS4.integrableOn_WC_shape hκ hc

theorem gRC_congr {κ c : ℝ} {p p' : Pt × Pt} (h1 : U4 (shp p') = U4 (shp p))
    (h2 : ∀ r, 0 < r → chi4C κ c (spts r p') = chi4C κ c (spts r p)) :
    gRC κ c p' = gRC κ c p := by
  unfold gRC
  rw [h1]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
    rw [h2 r hr]

theorem gRC_G1 (κ c : ℝ) (p : Pt × Pt) : gRC κ c (G1 p) = gRC κ c p :=
  gRC_congr (by rw [shp_G1, U4_isom dist_refl1 refl1_inv refl1_mp])
    fun r _ => by rw [spts_G1, chi4C_isom κ c dist_refl1]

theorem gRC_G2 (κ c : ℝ) {p : Pt × Pt} (hd : Distinct6 (shp p)) : gRC κ c (G2 p) = gRC κ c p :=
  gRC_congr (by rw [shp_G2, U4_perm])
    fun r hr => by rw [spts_G2, chi4C_comp_perm _ _ (distinct6_spts hr hd)]

theorem gRC_G3 (κ c : ℝ) {p : Pt × Pt} (hd : Distinct6 (shp p)) : gRC κ c (G3 p) = gRC κ c p :=
  gRC_congr (by rw [shp_G3, U4_isom dist_refl2 refl2_inv refl2_mp, U4_perm])
    fun r hr => by
      rw [spts_G3, chi4C_isom κ c (dist_refl2r r), chi4C_comp_perm _ _ (distinct6_spts hr hd)]

/-- The integral over the preimage of a set under a generator equals the integral over the
set, inside `𝒟₄` (`int_G` of phase 1). -/
theorem int_GC {κ c : ℝ} {G : Pt × Pt → Pt × Pt} (hG : MeasurePreserving G volume volume)
    (hemb : MeasurableEmbedding G) (hD : G ⁻¹' shapeD4 = shapeD4)
    (hg : ∀ᵐ p : Pt × Pt, gRC κ c (G p) = gRC κ c p) {S : Set (Pt × Pt)} (hS : MeasurableSet S) :
    ∫ p in G ⁻¹' S ∩ shapeD4, gRC κ c p = ∫ p in S ∩ shapeD4, gRC κ c p := by
  rw [show G ⁻¹' S ∩ shapeD4 = G ⁻¹' (S ∩ shapeD4) by rw [preimage_inter, hD],
    ← hG.setIntegral_preimage_emb hemb (gRC κ c) (S ∩ shapeD4)]
  exact setIntegral_congr_ae (hemb.measurable (hS.inter WP_N9.measurableSet_shapeD4))
    (hg.mono fun p hp _ => hp.symm)

/-- The integral of `gRC` over a cell inside `𝒟₄`. -/
def cellIntC (κ c : ℝ) (n : ℕ) (C : Idx) : ℝ := ∫ p in cellOf n C ∩ shapeD4, gRC κ c p

theorem cellIntC_img {κ c : ℝ} {n : ℕ} (hn : 0 < n) (m : ℕ) (C : Idx) :
    cellIntC κ c n (img n m C) = cellIntC κ c n C := by
  have e1 : ∀ D, cellIntC κ c n (flip1 D) = cellIntC κ c n D := fun D => by
    unfold cellIntC
    rw [cell_flip1 hn]
    exact int_GC G1_mp G1_emb D4_G1 (Filter.Eventually.of_forall fun p => gRC_G1 κ c p)
      (measurableSet_cellOf n D)
  have e2 : ∀ D, cellIntC κ c n (swapVZ D) = cellIntC κ c n D := fun D => by
    unfold cellIntC
    rw [cell_swap]
    exact int_GC G2_mp G2_emb D4_G2 (ae_distinct6.mono fun p hp => gRC_G2 κ c hp)
      (measurableSet_cellOf n D)
  have e3 : ∀ D, cellIntC κ c n (flip2 n D) = cellIntC κ c n D := fun D => by
    unfold cellIntC
    rw [cell_flip2 hn]
    exact int_GC G3_mp G3_emb D4_G3 (ae_distinct6.mono fun p hp => gRC_G3 κ c hp)
      (measurableSet_cellOf n D)
  unfold img
  dsimp only
  split_ifs <;> simp only [e1, e2, e3]

/-- **The orbit sum** for `gRC` (`orbit_sum_le` of phase 1). -/
theorem orbit_sum_leC {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {n : ℕ} (hn : 0 < n)
    (A : Finset Idx) (hA : ∀ C ∈ A, isRep n C = true) :
    ∑ C ∈ A, (mult n C : ℝ) * cellIntC κ c n C ≤ ∫ p in shapeD4, gRC κ c p := by
  have h1 : ∀ C ∈ A, (mult n C : ℝ) * cellIntC κ c n C = ∑ D ∈ orb n C, cellIntC κ c n D := by
    intro C _
    rw [Finset.sum_congr rfl (g := fun _ => cellIntC κ c n C) fun D hD => by
      obtain ⟨m, hm, rfl⟩ := mem_orb.mp hD
      exact cellIntC_img (κ := κ) (c := c) hn m C]
    rw [Finset.sum_const, nsmul_eq_mul, mult_eq]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion fun C hC D hD hne =>
    orb_disjoint (hA C hC) (hA D hD) hne]
  have h2 : ∀ D, cellIntC κ c n D = ∫ p in hcellOf n D ∩ shapeD4, gRC κ c p := fun D =>
    setIntegral_congr_set (cellOf_ae_hcell n D)
  simp only [h2]
  exact sum_setIntegral_le _ _ (fun D _ => (measurableSet_hcell _ _ _ _ _).inter
    WP_N9.measurableSet_shapeD4) (fun D _ D' _ hne => Disjoint.mono inter_subset_left
      inter_subset_left (hcell_disjoint hn (by
        obtain ⟨a, b, c', d⟩ := D
        obtain ⟨a', b', c'', d'⟩ := D'
        exact hne)))
    (fun D _ => inter_subset_right) (gRC_integrable hκ hc)
    (Filter.Eventually.of_forall fun p => gRC_nonneg κ c p)

end

end TSPConstantL2.WCCert
