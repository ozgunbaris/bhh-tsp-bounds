/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Pieces.IStrip
import TSPConstant.Upper.Superposition

/-!
# Arrivals of an infinite strip

Owned by WP-U6a, helper of `Upper/Spur/Pieces` (item 1 and item 2 of the route of Theorem 9.11
in `lean_work/wp/WP-U6a.md`; Lemma 9.2 `ub:lem:strip`): the vertices of an infinite strip that
lie in `(0, M h]`, the renewal identity of WP-U4 (`lintegral_arrEvent`) for the infinite strip,
and the partition of the infinite strip by the number of arrivals. With infinite strips no
truncation at `K` gaps is needed, so the coupling of Section 9.8 has no Chernoff term.

* `iPoint ω j`: the vertex `j` of the infinite strip `ω` (first coordinate `X_j = ∑_{l<j} ω.1 l`,
  height `ω.2 j`); `stripPoint_truncStrip`: it agrees with WP-U3's `stripPoint` of the first `K`
  gaps for `j ≤ K`.
* `iArrEvent G M k`: exactly the vertices `1, ..., k` lie in `(0, M h]`; `iArrPts G M s k`: these
  `k` arrivals as points of strip `s` of the unit square.
* `lintegral_iArrEvent`: on `iArrEvent G M k`, a symmetric function of the arrivals has the
  integral `P(Poisson(M h²) = k) M^k ∫ F` over `k` independent points of Lebesgue measure on
  strip `s`.
* `iStrip_iArrEvent`, `pairwise_disjoint_iArrEvent`, `ae_mem_iUnion_iArrEvent`,
  `lintegral_iStrip_eq_tsum`: the events have the probabilities `P(Poisson(M h²) = k)`, are
  disjoint and cover almost every infinite strip, so an integral over the infinite strip is the
  sum of its parts on the events.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6a

noncomputable section

open BHHBounds (Pt)

/-- The vertex `j` of the infinite strip `ω`: first coordinate `∑_{l<j} ω.1 l`, height
`ω.2 j` (Lemma 9.2). -/
def iPoint (ω : (ℕ → ℝ) × (ℕ → ℝ)) (j : ℕ) : Pt :=
  (∑ l ∈ range j, ω.1 l, ω.2 j)

theorem continuous_iPoint (j : ℕ) : Continuous fun ω : (ℕ → ℝ) × (ℕ → ℝ) => iPoint ω j := by
  unfold iPoint
  refine Continuous.prodMk ?_ ((continuous_apply j).comp continuous_snd)
  exact continuous_finsetSum _ fun l _ => (continuous_apply l).comp continuous_fst

/-- The vertices of the first `K` gaps agree with the vertices of the infinite strip. -/
theorem stripPoint_truncStrip (K : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) {j : ℕ} (hj : j ≤ K) :
    WP_U3.stripPoint (truncStrip K ω) j = iPoint ω j := by
  unfold WP_U3.stripPoint iPoint
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [WP_U3.extR_of_lt _ (by have := Finset.mem_range.mp hl; omega)]
    rfl
  · rw [WP_U3.extR_of_lt _ (by omega)]
    rfl

/-- Exactly the vertices `1, ..., k` of the infinite strip lie in `(0, M h]`: the first `k + 1`
gaps are positive and `X_k ≤ M h < X_{k+1}`. -/
def iArrEvent (G : StripGrid) (M k : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {ω | (∀ l ≤ k, 0 < ω.1 l) ∧ (iPoint ω k).1 ≤ M * G.h ∧ M * G.h < (iPoint ω (k + 1)).1}

/-- The `k` arrivals of the infinite strip `ω` as points of strip `s` of the unit square. -/
def iArrPts (G : StripGrid) (M : ℕ) (s : Fin M) (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    Fin k → Pt :=
  fun i => ((iPoint ω (i.val + 1)).1 / (M * G.h),
    ((s : ℝ) + (iPoint ω (i.val + 1)).2 / G.h) / M)

theorem preimage_arrEvent (G : StripGrid) (M k : ℕ) :
    truncStrip (k + 1) ⁻¹' WP_U4.arrEvent G M (k + 1) k = iArrEvent G M k := by
  ext ω
  change ((∀ l : Fin (k + 1), l.val ≤ k → 0 < (truncStrip (k + 1) ω).1 l) ∧
      (WP_U3.stripPoint (truncStrip (k + 1) ω) k).1 ≤ M * G.h ∧
      M * G.h < (WP_U3.stripPoint (truncStrip (k + 1) ω) (k + 1)).1) ↔ _
  rw [stripPoint_truncStrip _ _ (by omega), stripPoint_truncStrip _ _ le_rfl]
  refine and_congr ⟨fun h l hl => h ⟨l, by omega⟩ hl, fun h l hl => h l.val hl⟩ Iff.rfl

theorem arrPts_truncStrip (G : StripGrid) (M : ℕ) (s : Fin M) (k : ℕ)
    (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    WP_U4.arrPts G M s k (truncStrip (k + 1) ω) = iArrPts G M s k ω := by
  funext i
  unfold WP_U4.arrPts WP_U4.unitPt iArrPts
  rw [stripPoint_truncStrip _ _ (by omega)]

theorem measurableSet_iArrEvent (G : StripGrid) (M k : ℕ) :
    MeasurableSet (iArrEvent G M k) := by
  rw [← preimage_arrEvent]
  exact measurable_truncStrip _ (WP_U4.measurableSet_arrEvent G M (k + 1) k)

theorem measurable_iArrPts (G : StripGrid) (M : ℕ) (s : Fin M) (k : ℕ) :
    Measurable (iArrPts G M s k) := by
  have h : iArrPts G M s k = WP_U4.arrPts G M s k ∘ truncStrip (k + 1) :=
    funext fun ω => (arrPts_truncStrip G M s k ω).symm
  rw [h]
  exact (WP_U4.measurable_arrPts G M s (k + 1) k).comp (measurable_truncStrip _)

/-- **The renewal identity of the infinite strip** (WP-U4's `lintegral_arrEvent` without
truncation; Lemma 9.2): on the event of exactly `k` arrivals in `(0, M h]`, a symmetric function
of the arrivals carried to strip `s` has the integral `P(Poisson(M h²) = k) M^k ∫ F` over `k`
independent points of Lebesgue measure on strip `s`. -/
theorem lintegral_iArrEvent (G : StripGrid) {M : ℕ} (hM : 0 < M) (k : ℕ) (s : Fin M)
    (F : (Fin k → Pt) → ℝ≥0∞) (hF : Measurable F)
    (hFsym : ∀ σ : Equiv.Perm (Fin k), ∀ x, F (x ∘ σ) = F x) :
    ∫⁻ ω in iArrEvent G M k, F (iArrPts G M s k ω) ∂(iStrip G) =
      ENNReal.ofReal (BHHBounds.Upper.poissonProb (M * G.h ^ 2) k * (M : ℝ) ^ k) *
        ∫⁻ x, F x ∂(Measure.pi fun _ : Fin k => BHHBounds.Upper.stripBoxMeasure M s) := by
  rw [← WP_U4.lintegral_arrEvent G hM (Nat.lt_succ_self k) s F hF hFsym,
    ← preimage_arrEvent]
  simp_rw [← arrPts_truncStrip G M s k]
  exact (measurePreserving_truncStrip G (k + 1)).setLIntegral_comp_preimage
    (WP_U4.measurableSet_arrEvent G M (k + 1) k)
    (hF.comp (WP_U4.measurable_arrPts G M s (k + 1) k))

/-- The probability of `k` arrivals in `(0, M h]` is `P(Poisson(M h²) = k)`. -/
theorem iStrip_iArrEvent (G : StripGrid) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    iStrip G (iArrEvent G M k) =
      ENNReal.ofReal (BHHBounds.Upper.poissonProb (M * G.h ^ 2) k) := by
  have h := lintegral_iArrEvent G hM k ⟨0, hM⟩ (fun _ => 1) measurable_const (fun _ _ => rfl)
  rw [setLIntegral_const, one_mul, lintegral_const, one_mul, Measure.pi_univ] at h
  rw [h]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    BHHBounds.Upper.stripBoxMeasure_univ hM]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [ENNReal.ofReal_mul (BHHBounds.Upper.poissonProb_nonneg (by positivity) k), mul_assoc,
    ENNReal.ofReal_pow hMr.le, ← mul_pow, ENNReal.ofReal_natCast,
    ENNReal.mul_inv_cancel (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M), one_pow,
    mul_one]

theorem pairwise_disjoint_iArrEvent (G : StripGrid) (M : ℕ) :
    Pairwise (Function.onFun Disjoint (iArrEvent G M)) := by
  have key : ∀ k k' : ℕ, k < k' → Disjoint (iArrEvent G M k) (iArrEvent G M k') := by
    intro k k' hkk'
    refine Set.disjoint_left.mpr fun ω hk hk' => ?_
    have hmono : (iPoint ω (k + 1)).1 ≤ (iPoint ω k').1 := by
      unfold iPoint
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hkk')
        fun l hl _ => (hk'.1 l (by have := Finset.mem_range.mp hl; omega)).le
    linarith [hk.2.2, hk'.2.1]
  intro k k' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k k' h
  · exact (key k' k h).symm

/-- Almost every infinite strip has a finite number of arrivals in `(0, M h]`: the events
`iArrEvent G M k` cover the infinite strip up to a null set, because their probabilities
`P(Poisson(M h²) = k)` sum to `1`. -/
theorem ae_mem_iUnion_iArrEvent (G : StripGrid) {M : ℕ} (hM : 0 < M) :
    ∀ᵐ ω ∂(iStrip G), ω ∈ ⋃ k, iArrEvent G M k := by
  have hU : iStrip G (⋃ k, iArrEvent G M k) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_iArrEvent G M) (measurableSet_iArrEvent G M)]
    simp_rw [iStrip_iArrEvent G hM]
    have hlam : (0 : ℝ) ≤ M * G.h ^ 2 := by positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (BHHBounds.Upper.poissonProb_nonneg hlam)
      (BHHBounds.Upper.summable_poissonProb _),
      (BHHBounds.Upper.hasSum_poissonProb _).tsum_eq, ENNReal.ofReal_one]
  rw [ae_iff, ← compl_def]
  rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion (measurableSet_iArrEvent G M))]
  exact hU

/-- An integral over the infinite strip is the sum of its parts on the events of `k`
arrivals in `(0, M h]`. -/
theorem lintegral_iStrip_eq_tsum (G : StripGrid) {M : ℕ} (hM : 0 < M)
    (Φ : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ ω, Φ ω ∂(iStrip G) = ∑' k, ∫⁻ ω in iArrEvent G M k, Φ ω ∂(iStrip G) := by
  rw [← lintegral_iUnion (measurableSet_iArrEvent G M) (pairwise_disjoint_iArrEvent G M),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_iUnion_iArrEvent G hM)]

end

end TSPConstant.WP_U6a
