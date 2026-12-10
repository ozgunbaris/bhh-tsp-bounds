/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Pieces.Arrivals

/-!
# The coupling of `M` infinite strips with a Poisson number of points

Owned by WP-U6a, helper of `Upper/Spur/Pieces` (item 5, step 2 of the route of Theorem 9.11 in
`lean_work/wp/WP-U6a.md`; Section 9.8 of the paper): the arrivals in `(0, M h]` of `M`
independent infinite strips, carried to the strips of the unit square, are a Poisson number of
mean `M · M h²` of independent uniform points of the unit square. Because the strips are
infinite, no truncation at `K` gaps is needed, so this coupling has no Chernoff term (compare
WP-U4's `expectedTourLength_finite_bound`).

* `preimage_arrEvent_of_lt`, `arrPts_truncStrip_of_lt`: WP-U4's arrival event and arrival points
  of the first `K` gaps, for `k < K`, are those of the infinite strip.
* `iMulti G M`: `M` independent infinite strips; `iMultiEvent G M k`: strip `s` has exactly
  `k s` arrivals for every `s`; `iMultiPts G M k e`: all arrivals, numbered by `e`.
* `iMulti_hist_sum`: WP-U4's `multiStrip_hist_sum` for infinite strips.
* `pairwise_disjoint_iMultiEvent`, `ae_mem_iUnion_iMultiEvent`, `lintegral_iMulti_eq_tsum`: the
  events partition almost every sample.
* `tsum_poissonProb_lintegral_eq`: for symmetric measurable `F r`,
  `∑_r P(Poisson(M · M h²) = r) ∫ F r d(unif [0,1]²)^r = ∫ F(all arrivals) d(iMulti G M)`.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal

namespace TSPConstant.WP_U6a

noncomputable section

open BHHBounds (Pt)

/-- For `k < K`, WP-U4's event of `k` arrivals among the first `K` gaps is the event of `k`
arrivals of the infinite strip. -/
theorem preimage_arrEvent_of_lt (G : StripGrid) (M : ℕ) {K k : ℕ} (hk : k < K) :
    truncStrip K ⁻¹' WP_U4.arrEvent G M K k = iArrEvent G M k := by
  ext ω
  change ((∀ l : Fin K, l.val ≤ k → 0 < (truncStrip K ω).1 l) ∧
      (WP_U3.stripPoint (truncStrip K ω) k).1 ≤ M * G.h ∧
      M * G.h < (WP_U3.stripPoint (truncStrip K ω) (k + 1)).1) ↔ _
  rw [stripPoint_truncStrip _ _ (by omega), stripPoint_truncStrip _ _ (by omega)]
  exact and_congr ⟨fun h l hl => h ⟨l, by omega⟩ hl, fun h l hl => h l.val hl⟩ Iff.rfl

/-- For `k < K`, WP-U4's arrival points of the first `K` gaps are those of the infinite strip. -/
theorem arrPts_truncStrip_of_lt (G : StripGrid) (M : ℕ) (s : Fin M) {K k : ℕ} (hk : k < K)
    (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    WP_U4.arrPts G M s k (truncStrip K ω) = iArrPts G M s k ω := by
  funext i
  unfold WP_U4.arrPts WP_U4.unitPt iArrPts
  rw [stripPoint_truncStrip _ _ (by have := i.isLt; omega)]

/-- `M` independent infinite strips. -/
def iMulti (G : StripGrid) (M : ℕ) : Measure (Fin M → (ℕ → ℝ) × (ℕ → ℝ)) :=
  Measure.pi fun _ : Fin M => iStrip G

instance isProbabilityMeasure_iMulti (G : StripGrid) (M : ℕ) :
    IsProbabilityMeasure (iMulti G M) := by
  unfold iMulti
  infer_instance

/-- Strip `s` has exactly `k s` arrivals in `(0, M h]`, for every `s`. -/
def iMultiEvent (G : StripGrid) (M : ℕ) (k : Fin M → ℕ) :
    Set (Fin M → (ℕ → ℝ) × (ℕ → ℝ)) :=
  Set.pi Set.univ fun s => iArrEvent G M (k s)

theorem measurableSet_iMultiEvent (G : StripGrid) (M : ℕ) (k : Fin M → ℕ) :
    MeasurableSet (iMultiEvent G M k) :=
  MeasurableSet.univ_pi fun s => measurableSet_iArrEvent G M (k s)

/-- The arrivals of all `M` strips, numbered by `e`. -/
def iMultiPts (G : StripGrid) (M : ℕ) (k : Fin M → ℕ) {r : ℕ}
    (e : (Σ s : Fin M, Fin (k s)) ≃ Fin r) (ω : Fin M → (ℕ → ℝ) × (ℕ → ℝ)) : Fin r → Pt :=
  fun i => iArrPts G M (e.symm i).1 (k (e.symm i).1) (ω (e.symm i).1) (e.symm i).2

/-- Measurability of a function of the arrivals of `M` strips of `K` gaps. -/
theorem measurable_multiArrPts (G : StripGrid) (M K : ℕ) (k : Fin M → ℕ) {r : ℕ}
    (e : (Σ s : Fin M, Fin (k s)) ≃ Fin r) (F : (Fin r → Pt) → ℝ≥0∞) (hF : Measurable F) :
    Measurable fun ω : Fin M → (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
      F (fun i => WP_U4.arrPts G M (e.symm i).1 (k (e.symm i).1) (ω (e.symm i).1)
        (e.symm i).2) :=
  hF.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply (e.symm i).2).comp
    ((WP_U4.measurable_arrPts G M _ K _).comp (measurable_pi_apply _)))

/-- WP-U4's `multiStrip_hist_sum` for `M` infinite strips (Section 9.8): for a histogram `k` with
`∑ s, k s = r`, the Poisson weight times the sum over the assignments of the `r` points to the
strips with histogram `k` equals the integral of `F` of the arrivals on the event that strip `s`
has `k s` arrivals. -/
theorem iMulti_hist_sum (G : StripGrid) {M : ℕ} (hM : 0 < M) (r : ℕ)
    (k : Fin M → ℕ) (hr : ∑ s : Fin M, k s = r)
    (e : (Σ s : Fin M, Fin (k s)) ≃ Fin r)
    (F : (Fin r → Pt) → ℝ≥0∞) (hF : Measurable F)
    (hFsym : ∀ σ : Equiv.Perm (Fin r), ∀ x, F (x ∘ σ) = F x) :
    ENNReal.ofReal (BHHBounds.Upper.poissonProb ((M : ℝ) * ((M : ℝ) * G.h ^ 2)) r) *
      ∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => BHHBounds.Upper.hist a = k),
        ∫⁻ x : Fin r → Pt,
            F x ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure M (a i)) =
    ∫⁻ ω in iMultiEvent G M k, F (iMultiPts G M k e ω) ∂(iMulti G M) := by
  have hk : ∀ s, k s < r + 1 := fun s => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ s)
    omega
  rw [WP_U4.multiStrip_hist_sum G hM (r + 1) r k hk hr e F hF hFsym]
  have hmp : MeasurePreserving
      (fun (ω : Fin M → (ℕ → ℝ) × (ℕ → ℝ)) s => truncStrip (r + 1) (ω s)) (iMulti G M)
      (Measure.pi fun _ : Fin M => WP_U3.stripMeasure G (r + 1)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_truncStrip G (r + 1)
  have hpre : (fun (ω : Fin M → (ℕ → ℝ) × (ℕ → ℝ)) s => truncStrip (r + 1) (ω s)) ⁻¹'
      Set.pi Set.univ (fun s : Fin M => WP_U4.arrEvent G M (r + 1) (k s)) =
      iMultiEvent G M k := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, iMultiEvent]
    refine forall_congr' fun s => ?_
    rw [← preimage_arrEvent_of_lt G M (hk s)]
    rfl
  rw [← hmp.setLIntegral_comp_preimage
    (MeasurableSet.univ_pi fun s => WP_U4.measurableSet_arrEvent G M (r + 1) (k s))
    (measurable_multiArrPts G M (r + 1) k e F hF), hpre]
  refine setLIntegral_congr_fun (measurableSet_iMultiEvent G M k) fun ω _ => ?_
  simp only [arrPts_truncStrip_of_lt G M _ (hk _)]
  rfl

/-- The events of different histograms are disjoint. -/
theorem pairwise_disjoint_iMultiEvent (G : StripGrid) (M : ℕ) :
    Pairwise (Function.onFun Disjoint (iMultiEvent G M)) := by
  intro k k' hne
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
  refine Set.disjoint_left.mpr fun ω h h' => ?_
  exact Set.disjoint_left.mp (pairwise_disjoint_iArrEvent G M hs) (h s (Set.mem_univ s))
    (h' s (Set.mem_univ s))

/-- Almost every sample of `M` infinite strips has a finite histogram of arrivals. -/
theorem ae_mem_iUnion_iMultiEvent (G : StripGrid) {M : ℕ} (hM : 0 < M) :
    ∀ᵐ ω ∂(iMulti G M), ω ∈ ⋃ k, iMultiEvent G M k := by
  have hs : ∀ s : Fin M, ∀ᵐ ω ∂(iMulti G M), ω s ∈ ⋃ k, iArrEvent G M k := fun s =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => iStrip G) (i := s)).eventually
      (ae_mem_iUnion_iArrEvent G hM)
  filter_upwards [ae_all_iff.mpr hs] with ω hω
  choose k hk using fun s => Set.mem_iUnion.mp (hω s)
  exact Set.mem_iUnion.mpr ⟨k, fun s _ => hk s⟩

/-- An integral over `M` infinite strips is the sum of its parts on the histogram events. -/
theorem lintegral_iMulti_eq_tsum (G : StripGrid) {M : ℕ} (hM : 0 < M)
    (Φ : (Fin M → (ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞) :
    ∫⁻ ω, Φ ω ∂(iMulti G M) = ∑' k, ∫⁻ ω in iMultiEvent G M k, Φ ω ∂(iMulti G M) := by
  rw [← lintegral_iUnion (measurableSet_iMultiEvent G M) (pairwise_disjoint_iMultiEvent G M),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_iUnion_iMultiEvent G hM)]

/-- **Coupling without truncation** (Section 9.8, Theorem 9.11): for symmetric measurable
`F r`, the Poisson mixture of mean `M · M h²` of `∫ F r` over `r` independent uniform points of
the unit square equals the integral over `M` infinite strips of any `Φ` that equals `F` of the
arrivals (numbered by `e k`) on every histogram event. -/
theorem tsum_poissonProb_lintegral_eq (G : StripGrid) {M : ℕ} (hM : 0 < M)
    (F : (r : ℕ) → (Fin r → Pt) → ℝ≥0∞) (hF : ∀ r, Measurable (F r))
    (hFsym : ∀ r, ∀ σ : Equiv.Perm (Fin r), ∀ x, F r (x ∘ σ) = F r x)
    (e : ∀ k : Fin M → ℕ, (Σ s : Fin M, Fin (k s)) ≃ Fin (∑ s, k s))
    (Φ : (Fin M → (ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞)
    (hΦ : ∀ k, ∀ ω ∈ iMultiEvent G M k, Φ ω = F (∑ s, k s) (iMultiPts G M k (e k) ω)) :
    ∑' r, ENNReal.ofReal (BHHBounds.Upper.poissonProb ((M : ℝ) * ((M : ℝ) * G.h ^ 2)) r) *
        ∫⁻ x, F r x ∂(BHHBounds.unitSquarePi r) =
      ∫⁻ ω, Φ ω ∂(iMulti G M) := by
  classical
  set P : ℕ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (BHHBounds.Upper.poissonProb ((M : ℝ) * ((M : ℝ) * G.h ^ 2)) r) with hPdef
  set T : ℕ → (Fin M → ℕ) → ℝ≥0∞ := fun r k =>
    P r * ∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => BHHBounds.Upper.hist a = k),
      ∫⁻ x : Fin r → Pt,
        F r x ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure M (a i)) with hTdef
  have hrow : ∀ r, P r * ∫⁻ x, F r x ∂(BHHBounds.unitSquarePi r) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple M r, T r k := by
    intro r
    rw [BHHBounds.Upper.unitSquarePi_eq_sum_assignments hM r, lintegral_finsetSum_measure]
    simp only [hTdef]
    rw [← Finset.mul_sum]
    congr 1
    refine (Finset.sum_fiberwise_of_maps_to (g := BHHBounds.Upper.hist) ?_ _).symm
    intro a _
    exact Finset.Nat.mem_antidiagonalTuple.mpr (BHHBounds.Upper.sum_hist a)
  have hfib : ∀ r, ∑ k ∈ Finset.Nat.antidiagonalTuple M r, T r k =
      ∑' k : (fun k : Fin M → ℕ => ∑ s, k s) ⁻¹' {r}, T (∑ s, (k : Fin M → ℕ) s) k := by
    intro r
    have hset : (fun k : Fin M → ℕ => ∑ s, k s) ⁻¹' {r} =
        ((Finset.Nat.antidiagonalTuple M r : Finset (Fin M → ℕ)) : Set (Fin M → ℕ)) := by
      ext k
      simp [Finset.Nat.mem_antidiagonalTuple]
    have h1 : ∀ k : (fun k : Fin M → ℕ => ∑ s, k s) ⁻¹' {r},
        T (∑ s, (k : Fin M → ℕ) s) k = T r k := fun k => by
      have hk : ∑ s, (k : Fin M → ℕ) s = r := k.2
      rw [hk]
    rw [tsum_congr h1, _root_.tsum_subtype, hset, ← sum_eq_tsum_indicator]
  have hcell : ∀ k : Fin M → ℕ, T (∑ s, k s) k =
      ∫⁻ ω in iMultiEvent G M k, Φ ω ∂(iMulti G M) := by
    intro k
    rw [setLIntegral_congr_fun (measurableSet_iMultiEvent G M k) (hΦ k)]
    exact iMulti_hist_sum G hM (∑ s, k s) k rfl (e k) (F _) (hF _) (hFsym _)
  refine (tsum_congr fun r => (hrow r).trans (hfib r)).trans ?_
  rw [tsum_fiberwise (fun k : Fin M → ℕ => T (∑ s, k s) k) (fun k => ∑ s, k s),
    lintegral_iMulti_eq_tsum G hM]
  exact tsum_congr hcell

end

end TSPConstant.WP_U6a
