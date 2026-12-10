/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Basic

/-!
# Counts of the free points in torus images of plane regions

Helper module of `Prob/Poisson/Open` (package WP-P5b, BLUEPRINT.md Section 4.1). The finite-n
events of Sections 8.3 and 8.4 of the paper are conditions on the numbers of the `m` free points
of a sample of `k + m + 1` points (`Prob/Marked`) in the torus images `torImage (k + m + 1) X` of
plane sets `X`: disks around the marked points and their Boolean combinations. This module collects
the facts that turn such events into count events on disjoint regions, for which `Prob/Counts`
(WP-P4) gives the Poisson limit:

* counts in unions and subsets (`countIn_mono`, `countIn_union`, `countIn_union_eq_zero_iff`);
* in the planar regime (all sets inside `cubeQ n`, where `iota n` is injective), torus images of
  disjoint plane sets are disjoint (`disjoint_torImage`), so the count in the image of `X` splits
  along any plane set (`countIn_torImage_split`), and with no free point in the image of `V` the
  count in the image of `X` is that in the image of `X \ V` (`countIn_torImage_sdiff_of_zero`);
* `tendsto_torPi_regions`: for pairwise disjoint bounded measurable plane sets `R I`, the joint law
  of the counts in their torus images tends on every set of count vectors to independent Poisson
  counts with the areas of the `R I` as means (from `tendsto_torPi_countVec_free`, WP-P4, and
  `volume_torImage`, WP-P1);
* additivity of `area` for disjoint bounded sets, measurability and boundedness of disks and
  rings, and the measurability of the counts and of the count events for large `m`.

All declarations are in the namespace `TSPConstant.WP_P5b`. The facts have no paper label; they
replace the independence of Poisson counts in disjoint regions (paper:384), as Lemmas 8.7, 8.8,
8.13 and 8.14 use it.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_P5b

/-! ### The planar regime -/

/-- A bounded plane set lies in `cubeQ n` for large `n`. -/
theorem eventually_subset_cubeQ {R : Set Pt} (hb : Bornology.IsBounded R) :
    ∀ᶠ n : ℕ in atTop, R ⊆ cubeQ n := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pt)).mp hb
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop (2 * C)] with n hn
  intro p hp
  have hp' := hC hp
  rw [mem_closedBall_zero_iff] at hp'
  have h1 : |p.1| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le p).trans hp'
  have h2 : |p.2| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le p).trans hp'
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The sample size `k + m + 1` tends to infinity with the number `m` of free points. -/
theorem tendsto_size (k : ℕ) : Tendsto (fun m : ℕ => k + m + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩

/-- A bounded plane set lies in `cubeQ (k + m + 1)` for large `m`. -/
theorem eventually_subset_cubeQ_size (k : ℕ) {R : Set Pt} (hb : Bornology.IsBounded R) :
    ∀ᶠ m : ℕ in atTop, R ⊆ cubeQ (k + m + 1) :=
  (tendsto_size k).eventually (eventually_subset_cubeQ hb)

/-! ### Counts in unions and subsets -/

theorem countIn_mono {m : ℕ} (w : Fin m → Tor) {A B : Set Tor} (h : A ⊆ B) :
    countIn w A ≤ countIn w B := by
  classical
  unfold countIn
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h hi

theorem countIn_union {m : ℕ} (w : Fin m → Tor) {A B : Set Tor} (h : Disjoint A B) :
    countIn w (A ∪ B) = countIn w A + countIn w B := by
  classical
  unfold countIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_union]
  · rw [Finset.disjoint_filter]
    intro i _ hA hB
    exact Set.disjoint_left.mp h hA hB

theorem countIn_union_eq_zero_iff {m : ℕ} (w : Fin m → Tor) (A B : Set Tor) :
    countIn w (A ∪ B) = 0 ↔ countIn w A = 0 ∧ countIn w B = 0 := by
  simp only [countIn_eq_zero_iff, mem_union, not_or, forall_and]

/-! ### Torus images of plane sets -/

theorem torImage_union (n : ℕ) (A B : Set Pt) :
    torImage n (A ∪ B) = torImage n A ∪ torImage n B :=
  image_union _ _ _

theorem torImage_mono (n : ℕ) {A B : Set Pt} (h : A ⊆ B) : torImage n A ⊆ torImage n B :=
  image_mono h

/-- In the planar regime the torus images of disjoint plane sets are disjoint. -/
theorem disjoint_torImage {n : ℕ} (hn : n ≠ 0) {A B : Set Pt} (hA : A ⊆ cubeQ n)
    (hB : B ⊆ cubeQ n) (h : Disjoint A B) : Disjoint (torImage n A) (torImage n B) :=
  h.image (injOn_iota hn) hA hB

theorem countIn_torImage_mono {m : ℕ} (n : ℕ) (w : Fin m → Tor) {A B : Set Pt} (h : A ⊆ B) :
    countIn w (torImage n A) ≤ countIn w (torImage n B) :=
  countIn_mono w (torImage_mono n h)

theorem countIn_torImage_union_eq_zero_iff {m : ℕ} (n : ℕ) (w : Fin m → Tor) (A B : Set Pt) :
    countIn w (torImage n (A ∪ B)) = 0 ↔
      countIn w (torImage n A) = 0 ∧ countIn w (torImage n B) = 0 := by
  rw [torImage_union, countIn_union_eq_zero_iff]

/-- In the planar regime the count in the torus image of `X` splits along any plane set `Y`. -/
theorem countIn_torImage_split {m n : ℕ} (hn : n ≠ 0) (w : Fin m → Tor) {X : Set Pt}
    (hX : X ⊆ cubeQ n) (Y : Set Pt) :
    countIn w (torImage n X) =
      countIn w (torImage n (X ∩ Y)) + countIn w (torImage n (X \ Y)) := by
  conv_lhs => rw [← inter_union_sdiff X Y]
  rw [torImage_union]
  exact countIn_union w (disjoint_torImage hn (inter_subset_left.trans hX)
    (sdiff_subset.trans hX) disjoint_sdiff_inter.symm)

/-- With no free point in the torus image of `V`, the count in the image of `X` is the count in
the image of `X \ V` (planar regime). -/
theorem countIn_torImage_sdiff_of_zero {m n : ℕ} (hn : n ≠ 0) (w : Fin m → Tor) {X V : Set Pt}
    (hX : X ⊆ cubeQ n) (hV : countIn w (torImage n V) = 0) :
    countIn w (torImage n X) = countIn w (torImage n (X \ V)) := by
  rw [countIn_torImage_split hn w hX V]
  have h := countIn_torImage_mono n w (inter_subset_right : X ∩ V ⊆ V)
  omega

/-! ### The Poisson limit of the counts in disjoint plane regions -/

/-- **Counts in disjoint plane regions**: for pairwise disjoint bounded measurable plane sets
`R I`, the joint law of the numbers of the `m` free points of a sample of `k + m + 1` points in
the torus images of the `R I` tends, on every set `E` of count vectors, to independent Poisson
counts with the areas of the `R I` as means. -/
theorem tendsto_torPi_regions {q : ℕ} (k : ℕ) (R : Fin q → Set Pt)
    (hR : ∀ I, MeasurableSet (R I)) (hb : ∀ I, Bornology.IsBounded (R I))
    (hdisj : Pairwise (Function.onFun Disjoint R)) (E : Set (Fin q → ℕ)) :
    Tendsto (fun m : ℕ => torPi m
        {w | (fun I => countIn w (torImage (k + m + 1) (R I))) ∈ E}) atTop
      (𝓝 (poiVec (fun I => (volume (R I)).toNNReal) E)) := by
  have hsub : ∀ᶠ n : ℕ in atTop, ∀ I, R I ⊆ cubeQ n :=
    eventually_all.mpr fun I => eventually_subset_cubeQ (hb I)
  have hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (torImage n (R I)) := by
    filter_upwards [hsub, eventually_ne_atTop 0] with n hn hn0 I
    exact measurableSet_torImage hn0 (hR I) (hn I)
  have hdisj' : ∀ᶠ n : ℕ in atTop,
      Pairwise (Function.onFun Disjoint fun I => torImage n (R I)) := by
    filter_upwards [hsub, eventually_ne_atTop 0] with n hn hn0 I J hIJ
    exact disjoint_torImage hn0 (hn I) (hn J) (hdisj hIJ)
  have harea : ∀ᶠ n : ℕ in atTop, ∀ I,
      (n : ℝ≥0∞) * volume (torImage n (R I)) = ((volume (R I)).toNNReal : ℝ≥0∞) := by
    filter_upwards [eventually_all.mpr fun I => volume_torImage (hR I) (hb I)] with n hn I
    rw [hn I, ENNReal.coe_toNNReal (hb I).measure_lt_top.ne]
  exact tendsto_torPi_countVec_free k _ (fun n I => torImage n (R I)) hA hdisj' harea E

/-- The means of `tendsto_torPi_regions` are the areas. -/
theorem coe_toNNReal_volume {R : Set Pt} :
    (((volume R).toNNReal : ℝ≥0) : ℝ) = area R :=
  ENNReal.coe_toNNReal_eq_toReal _

/-! ### Areas, disks and measurability -/

/-- `area` is additive on disjoint bounded sets. -/
theorem area_union_eq {A B : Set Pt} (hB : MeasurableSet B) (hd : Disjoint A B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    area (A ∪ B) = area A + area B := by
  unfold area
  rw [measure_union hd hB, ENNReal.toReal_add hAb.measure_lt_top.ne hBb.measure_lt_top.ne]

/-- `area` is additive along a split `X = Y ∪ Z` into disjoint bounded sets. -/
theorem area_eq_add {X Y Z : Set Pt} (hXYZ : X = Y ∪ Z) (hZ : MeasurableSet Z)
    (hd : Disjoint Y Z) (hYb : Bornology.IsBounded Y) (hZb : Bornology.IsBounded Z) :
    area X = area Y + area Z := by
  rw [hXYZ, area_union_eq hZ hd hYb hZb]

theorem measurableSet_cdisk (p : Pt) (r : ℝ) : MeasurableSet (cdisk p r) :=
  measurableSet_le
    (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

theorem isBounded_cdisk (p : Pt) (r : ℝ) : Bornology.IsBounded (cdisk p r) := by
  refine (Metric.isBounded_closedBall (x := p) (r := r)).subset fun q hq => ?_
  have hq' : euclidDist q p ≤ r := hq
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le ((WP_P1.abs_fst_sub_le_euclidDist q p).trans hq')
    ((WP_P1.abs_snd_sub_le_euclidDist q p).trans hq')

theorem cdisk_mono (p : Pt) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : cdisk p ρ ⊆ cdisk p ρ' :=
  fun _ hq => le_trans hq h

/-- The annulus `s < |q - p| ≤ s'` is the larger disk without the smaller one. -/
theorem annulus_eq_sdiff (p : Pt) (s s' : ℝ) : annulus p s s' = cdisk p s' \ cdisk p s := by
  ext q
  simp only [annulus, cdisk, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
  exact and_comm

theorem measurableSet_annulus (p : Pt) (s s' : ℝ) : MeasurableSet (annulus p s s') := by
  rw [annulus_eq_sdiff]
  exact (measurableSet_cdisk p s').diff (measurableSet_cdisk p s)

theorem isBounded_annulus (p : Pt) (s s' : ℝ) : Bornology.IsBounded (annulus p s s') := by
  rw [annulus_eq_sdiff]
  exact (isBounded_cdisk p s').subset sdiff_subset

/-- The count in the torus image of a bounded measurable plane set is measurable for large `m`. -/
theorem eventually_measurable_countIn (k : ℕ) {X : Set Pt} (hX : MeasurableSet X)
    (hb : Bornology.IsBounded X) :
    ∀ᶠ m : ℕ in atTop,
      Measurable fun w : Fin m → Tor => countIn w (torImage (k + m + 1) X) := by
  filter_upwards [eventually_subset_cubeQ_size k hb] with m hm
  exact measurable_countIn (measurableSet_torImage (by omega) hX hm)

/-- A condition on the count in the torus image of a bounded measurable plane set is a measurable
event for large `m`; conjunctions of such events are intersections (`MeasurableSet.inter`). -/
theorem eventually_measurableSet_count (k : ℕ) {X : Set Pt} (hX : MeasurableSet X)
    (hb : Bornology.IsBounded X) (S : Set ℕ) :
    ∀ᶠ m : ℕ in atTop,
      MeasurableSet {w : Fin m → Tor | countIn w (torImage (k + m + 1) X) ∈ S} := by
  filter_upwards [eventually_measurable_countIn k hX hb] with m hm
  exact hm MeasurableSet.of_discrete

end WP_P5b

end

end TSPConstant
