/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Pieces.Arrivals

/-!
# Vertices of an infinite strip in a window of any length

Owned by WP-U6a, helper of `Upper/Spur/Pieces` (item 1 of the route of Theorem 9.11 in
`lean_work/wp/WP-U6a.md`; Lemma 9.2 and the first step of Lemma 9.12 `ub:lem:pieces`): the
renewal identity of WP-U4 (`lintegral_arrEvent`) for a window `(0, T]` of any length `T > 0`,
in the raw form "rescaled positions in the ordered simplex, heights independent with law
`heightLaw`". The pieces of a spur are windows `(X_n, X_n + q_a]` of the neighbour strips, so
their lengths are not multiples of `h`.

* `iWinEvent T k`: exactly the vertices `1, ..., k` of the infinite strip lie in `(0, T]`;
  `iArrEvent_eq_iWinEvent`: WP-U4's window is `T = M h`.
* `winProj k`: the first `k + 1` gaps and the heights of the vertices `1, ..., k`;
  `measurePreserving_winProj`: their law is a product.
* `lintegral_iWinEvent`: the integral over `iWinEvent T k` of a function of `X_i / T` and the
  heights is `e^{-hT} (hT)^k` times its integral over the ordered simplex and the heights.
* `lintegral_iWinEvent_sym`: for a function invariant under a common permutation of positions
  and heights, `k!` times that integral is `e^{-hT} (hT)^k` times its integral over `k`
  independent uniform positions in `(0, 1]` and `k` independent heights.
* `lintegral_iWinEvent_pi`: the same with `P(Poisson(h T) = k)` and `k` i.i.d. pairs with law
  `Unif(0, 1] ⊗ heightLaw`.
* `iStrip_iWinEvent`, `pairwise_disjoint_iWinEvent`, `ae_mem_iUnion_iWinEvent`,
  `lintegral_iStrip_eq_tsum_win`: the count in `(0, T]` is Poisson with mean `h T`, and an
  integral over the infinite strip is the sum of its parts on the events of `k` vertices.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6a

noncomputable section

open BHHBounds (Pt)

/-- Exactly the vertices `1, ..., k` of the infinite strip lie in `(0, T]`. -/
def iWinEvent (T : ℝ) (k : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {ω | (∀ l ≤ k, 0 < ω.1 l) ∧ (iPoint ω k).1 ≤ T ∧ T < (iPoint ω (k + 1)).1}

/-- WP-U4's window `(0, M h]` is the window of length `T = M h`. -/
theorem iArrEvent_eq_iWinEvent (G : StripGrid) (M k : ℕ) :
    iArrEvent G M k = iWinEvent (M * G.h) k := rfl

/-- The first `k + 1` gaps and the heights of the vertices `1, ..., k`. -/
def winProj (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : (Fin (k + 1) → ℝ) × (Fin k → ℝ) :=
  (fun i => ω.1 i.val, fun i => ω.2 (i.val + 1))

/-- The first `k + 1` gaps and the heights `1, ..., k` of the infinite strip are independent
with the laws `gapLaw` and `heightLaw` (Lemma 9.2). -/
theorem measurePreserving_winProj (G : StripGrid) (k : ℕ) :
    MeasurePreserving (winProj k) (iStrip G)
      ((Measure.pi fun _ : Fin (k + 1) => G.gapLaw).prod
        (Measure.pi fun _ : Fin k => G.heightLaw)) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  let embY : Fin k ↪ Fin (k + 1 + 1) := ⟨fun i => ⟨i.val + 1, by omega⟩, fun a b hab => by
    simpa [Fin.ext_iff] using hab⟩
  have h2 : MeasurePreserving (Prod.map (fun g : Fin (k + 1) → ℝ => g)
      (fun y : Fin (k + 1 + 1) → ℝ => fun i => y (embY i))) (WP_U3.stripMeasure G (k + 1))
      ((Measure.pi fun _ : Fin (k + 1) => G.gapLaw).prod
        (Measure.pi fun _ : Fin k => G.heightLaw)) :=
    (MeasurePreserving.id _).prod
      (BHHBounds.Upper.measurePreserving_pi_emb_gen (fun _ => G.heightLaw) embY)
  exact h2.comp (measurePreserving_truncStrip G (k + 1))

/-- `iWinEvent T k` in terms of WP-U4's `gapEvent` of the first `k + 1` gaps. -/
theorem mem_iWinEvent_iff (T : ℝ) (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    ω ∈ iWinEvent T k ↔ (winProj k ω).1 ∈ WP_U4.gapEvent k T := by
  simp only [iWinEvent, WP_U4.gapEvent, winProj, iPoint, Set.mem_ofPred_eq]
  rw [Fin.sum_univ_eq_sum_range (fun l => ω.1 l) (k + 1)]
  have hk : ∑ i : Fin k, ω.1 (Fin.castSucc i).val = ∑ l ∈ range k, ω.1 l := by
    simp only [Fin.val_castSucc]
    exact Fin.sum_univ_eq_sum_range (fun l => ω.1 l) k
  rw [hk]
  exact and_congr ⟨fun h i => h i.val (Nat.lt_succ_iff.mp i.isLt),
    fun h l hl => h ⟨l, by omega⟩⟩ Iff.rfl

/-- `winProj k` is measurable. -/
theorem measurable_winProj (k : ℕ) : Measurable (winProj k) := by
  unfold winProj
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_fst
  · exact Measurable.of_eval fun i => (measurable_pi_apply (i.val + 1)).comp measurable_snd

/-- `iWinEvent T k` is measurable. -/
theorem measurableSet_iWinEvent (T : ℝ) (k : ℕ) : MeasurableSet (iWinEvent T k) := by
  have h : iWinEvent T k = (fun ω => (winProj k ω).1) ⁻¹' WP_U4.gapEvent k T := by
    ext ω
    exact mem_iWinEvent_iff T k ω
  rw [h]
  exact (measurable_fst.comp (measurable_winProj k)) (WP_U4.measurableSet_gapEvent k T)

/-- The integrand of `lintegral_iWinEvent` on the gaps and heights. -/
def winIntegrand (T : ℝ) (k : ℕ) (φ : (Fin k → ℝ) × (Fin k → ℝ) → ℝ≥0∞)
    (q : (Fin (k + 1) → ℝ) × (Fin k → ℝ)) : ℝ≥0∞ :=
  (WP_U4.gapEvent k T).indicator
    (fun E => φ (BHHBounds.Upper.partialSumsDiv k T (fun j => E j.castSucc), q.2)) q.1

/-- `winIntegrand T k φ` is measurable for measurable `φ`. -/
theorem measurable_winIntegrand (T : ℝ) (k : ℕ) (φ : (Fin k → ℝ) × (Fin k → ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) : Measurable (winIntegrand T k φ) := by
  have hpair : Measurable (fun q : (Fin (k + 1) → ℝ) × (Fin k → ℝ) =>
      φ (BHHBounds.Upper.partialSumsDiv k T (fun j => q.1 j.castSucc), q.2)) := by
    refine hφ.comp (Measurable.prodMk ?_ measurable_snd)
    exact (BHHBounds.Upper.measurable_partialSumsDiv k _).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j.castSucc).comp measurable_fst)
  have h2 := hpair.indicator ((WP_U4.measurableSet_gapEvent k T).prod MeasurableSet.univ)
  convert h2 using 1
  funext q
  unfold winIntegrand
  by_cases hq : q.1 ∈ WP_U4.gapEvent k T
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ q.2))]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem fun h => hq (Set.mem_prod.mp h).1]

/-- **Renewal identity on a window of any length** (Lemma 9.2; generalises WP-U4's
`lintegral_arrEvent`): on the event of exactly `k` vertices in `(0, T]`, a function of the
rescaled positions `X_i / T` and the heights has the integral `e^{-hT} (hT)^k` times its
integral over the ordered simplex and `k` independent heights. -/
theorem lintegral_iWinEvent (G : StripGrid) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (φ : (Fin k → ℝ) × (Fin k → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω in iWinEvent T k,
        φ (fun i => (iPoint ω (i.val + 1)).1 / T, fun i => (iPoint ω (i.val + 1)).2)
        ∂(iStrip G) =
      ENNReal.ofReal (Real.exp (-(G.h * T)) * (G.h * T) ^ k) *
        ∫⁻ Y, (∫⁻ t in BHHBounds.Upper.orderedSimplex k, φ (t, Y))
          ∂(Measure.pi fun _ : Fin k => G.heightLaw) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hΨ := measurable_winIntegrand T k φ hφ
  have hcomp : ∀ ω, (iWinEvent T k).indicator (fun ω =>
      φ (fun i => (iPoint ω (i.val + 1)).1 / T, fun i => (iPoint ω (i.val + 1)).2)) ω =
      winIntegrand T k φ (winProj k ω) := by
    intro ω
    by_cases hω : ω ∈ iWinEvent T k
    · rw [Set.indicator_of_mem hω]
      unfold winIntegrand
      rw [Set.indicator_of_mem ((mem_iWinEvent_iff T k ω).mp hω)]
      refine congrArg φ (Prod.ext (funext fun i => ?_) rfl)
      change (∑ l ∈ range (i.val + 1), ω.1 l) / T =
        (∑ j : Fin k, if j ≤ i then ω.1 (Fin.castSucc j).val else 0) / T
      rw [WP_U4.sum_range_succ_eq_sum_ite (ω.1) i]
      rfl
    · rw [Set.indicator_of_notMem hω]
      unfold winIntegrand
      rw [Set.indicator_of_notMem (mt (mem_iWinEvent_iff T k ω).mpr hω)]
  rw [← lintegral_indicator (measurableSet_iWinEvent T k)]
  simp_rw [hcomp]
  rw [(measurePreserving_winProj G k).lintegral_comp hΨ, lintegral_prod_symm _ hΨ.aemeasurable]
  have hstep : ∀ Y : Fin k → ℝ, ∫⁻ E, winIntegrand T k φ (E, Y)
      ∂(Measure.pi fun _ : Fin (k + 1) => G.gapLaw) =
      ENNReal.ofReal (Real.exp (-(G.h * T)) * (G.h * T) ^ k) *
        ∫⁻ t in BHHBounds.Upper.orderedSimplex k, φ (t, Y) := fun Y => by
    unfold winIntegrand
    exact WP_U4.lintegral_gapEvent G hT k (fun t => φ (t, Y))
      (hφ.comp (measurable_id.prodMk measurable_const))
  simp_rw [hstep]
  have hm : Measurable fun Y : Fin k → ℝ =>
      ∫⁻ t in BHHBounds.Upper.orderedSimplex k, φ (t, Y) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (BHHBounds.Upper.orderedSimplex k))
      (f := fun p : (Fin k → ℝ) × (Fin k → ℝ) => φ (p.2, p.1)) (hφ.comp measurable_swap)
  rw [lintegral_const_mul _ hm]

/-- Lemma 9.2 for a window `(0, T]` in symmetric form (step 2 of item 1 of the route of
Theorem 9.11): for a function of the rescaled positions and the heights that is invariant under
a common permutation, `k!` times its integral over `iWinEvent T k` is `e^{-hT} (hT)^k` times its
integral over `k` independent positions uniform on `(0, 1]` and `k` independent heights. -/
theorem lintegral_iWinEvent_sym (G : StripGrid) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (φ : (Fin k → ℝ) × (Fin k → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (hsym : ∀ σ : Equiv.Perm (Fin k), ∀ t Y, φ (t ∘ σ, Y ∘ σ) = φ (t, Y)) :
    (k.factorial : ℝ≥0∞) * ∫⁻ ω in iWinEvent T k,
        φ (fun i => (iPoint ω (i.val + 1)).1 / T, fun i => (iPoint ω (i.val + 1)).2)
        ∂(iStrip G) =
      ENNReal.ofReal (Real.exp (-(G.h * T)) * (G.h * T) ^ k) *
        ∫⁻ t in Set.pi Set.univ (fun _ : Fin k => Ioc (0 : ℝ) 1),
          (∫⁻ Y, φ (t, Y) ∂(Measure.pi fun _ : Fin k => G.heightLaw)) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  rw [lintegral_iWinEvent G hT k φ hφ]
  have hswap : ∫⁻ Y, (∫⁻ t in BHHBounds.Upper.orderedSimplex k, φ (t, Y))
        ∂(Measure.pi fun _ : Fin k => G.heightLaw) =
      ∫⁻ t in BHHBounds.Upper.orderedSimplex k,
        (∫⁻ Y, φ (t, Y) ∂(Measure.pi fun _ : Fin k => G.heightLaw)) := by
    refine lintegral_lintegral_swap (f := fun Y t => φ (t, Y)) ?_
    exact (hφ.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
  rw [hswap, mul_left_comm]
  congr 1
  refine BHHBounds.Upper.lintegral_orderedSimplex_mul_factorial k _
    hφ.lintegral_prod_right' fun σ t => ?_
  have hmpσ : MeasurePreserving (fun Y : Fin k → ℝ => fun i => Y (σ.symm i))
      (Measure.pi fun _ : Fin k => G.heightLaw) (Measure.pi fun _ : Fin k => G.heightLaw) :=
    BHHBounds.Upper.measurePreserving_pi_equiv σ.symm (fun _ => G.heightLaw)
  have hm : Measurable (fun Y : Fin k → ℝ => φ (t, Y)) :=
    hφ.comp (measurable_const.prodMk measurable_id)
  rw [← hmpσ.lintegral_comp hm]
  refine lintegral_congr fun Y => ?_
  have h := hsym σ t (fun i => Y (σ.symm i))
  have hY : ((fun i => Y (σ.symm i)) ∘ σ) = Y := by
    funext i
    simp
  rw [hY] at h
  exact h

/-- Lemma 9.2 for a window `(0, T]` with i.i.d. pairs: for a symmetric function of the pairs
(rescaled position, height) of the vertices `1, ..., k`, its integral over `iWinEvent T k` is
`P(Poisson(h T) = k)` times its integral over `k` independent pairs with law
`Unif(0, 1] ⊗ heightLaw`. -/
theorem lintegral_iWinEvent_pi (G : StripGrid) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (φ : (Fin k → ℝ × ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (hsym : ∀ σ : Equiv.Perm (Fin k), ∀ x, φ (x ∘ σ) = φ x) :
    ∫⁻ ω in iWinEvent T k,
        φ (fun i => ((iPoint ω (i.val + 1)).1 / T, (iPoint ω (i.val + 1)).2)) ∂(iStrip G) =
      ENNReal.ofReal (BHHBounds.Upper.poissonProb (G.h * T) k) *
        ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin k =>
          ((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  set ψ : (Fin k → ℝ) × (Fin k → ℝ) → ℝ≥0∞ := fun z => φ (fun i => (z.1 i, z.2 i)) with hψ
  have hψm : Measurable ψ :=
    hφ.comp (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm.measurable
  have hψs : ∀ σ : Equiv.Perm (Fin k), ∀ t Y, ψ (t ∘ σ, Y ∘ σ) = ψ (t, Y) := by
    intro σ t Y
    simp only [hψ]
    exact hsym σ (fun i => (t i, Y i))
  have h := lintegral_iWinEvent_sym G hT k ψ hψm hψs
  have hbox : (volume : Measure (Fin k → ℝ)).restrict (Set.pi Set.univ fun _ => Ioc (0 : ℝ) 1) =
      Measure.pi fun _ : Fin k => (volume : Measure ℝ).restrict (Ioc 0 1) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
    (fun _ => (volume : Measure ℝ).restrict (Ioc 0 1)) (fun _ => G.heightLaw)
  have hR : ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin k =>
        ((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw) =
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin k => Ioc (0 : ℝ) 1),
        (∫⁻ Y, ψ (t, Y) ∂(Measure.pi fun _ : Fin k => G.heightLaw)) := by
    rw [hbox, ← lintegral_prod _ hψm.aemeasurable, ← hmp.lintegral_comp hψm]
    rfl
  have hLHS : ∫⁻ ω in iWinEvent T k,
        φ (fun i => ((iPoint ω (i.val + 1)).1 / T, (iPoint ω (i.val + 1)).2)) ∂(iStrip G) =
      ∫⁻ ω in iWinEvent T k,
        ψ (fun i => (iPoint ω (i.val + 1)).1 / T, fun i => (iPoint ω (i.val + 1)).2)
        ∂(iStrip G) := rfl
  have hk : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkt : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hLHS, hR]
  calc _ = (k.factorial : ℝ≥0∞)⁻¹ * ((k.factorial : ℝ≥0∞) * ∫⁻ ω in iWinEvent T k,
        ψ (fun i => (iPoint ω (i.val + 1)).1 / T, fun i => (iPoint ω (i.val + 1)).2)
        ∂(iStrip G)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hk hkt, one_mul]
    _ = _ := by
        rw [h, ← mul_assoc]
        congr 1
        unfold BHHBounds.Upper.poissonProb
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv,
          mul_comm]

/-- The number of vertices of the infinite strip in `(0, T]` is Poisson with mean `h T`. -/
theorem iStrip_iWinEvent (G : StripGrid) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    iStrip G (iWinEvent T k) = ENNReal.ofReal (BHHBounds.Upper.poissonProb (G.h * T) k) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have h := lintegral_iWinEvent_pi G hT k (fun _ => 1) measurable_const (fun _ _ => rfl)
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at h
  rw [h, Measure.pi_univ]
  simp [← Set.univ_prod_univ, Measure.prod_prod, Real.volume_Ioc]

/-- The events of `k` vertices in `(0, T]` are disjoint. -/
theorem pairwise_disjoint_iWinEvent (T : ℝ) :
    Pairwise (Function.onFun Disjoint (iWinEvent T)) := by
  have key : ∀ k k' : ℕ, k < k' → Disjoint (iWinEvent T k) (iWinEvent T k') := by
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

/-- Almost every infinite strip has a finite number of vertices in `(0, T]`. -/
theorem ae_mem_iUnion_iWinEvent (G : StripGrid) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂(iStrip G), ω ∈ ⋃ k, iWinEvent T k := by
  have hU : iStrip G (⋃ k, iWinEvent T k) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_iWinEvent T) (measurableSet_iWinEvent T)]
    simp_rw [iStrip_iWinEvent G hT]
    have hlam : (0 : ℝ) ≤ G.h * T := by
      have := G.h_pos
      positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (BHHBounds.Upper.poissonProb_nonneg hlam)
      (BHHBounds.Upper.summable_poissonProb _),
      (BHHBounds.Upper.hasSum_poissonProb _).tsum_eq, ENNReal.ofReal_one]
  rw [ae_iff, ← compl_def]
  rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion (measurableSet_iWinEvent T))]
  exact hU

/-- An integral over the infinite strip is the sum of its parts on the events of `k`
vertices in `(0, T]`. -/
theorem lintegral_iStrip_eq_tsum_win (G : StripGrid) {T : ℝ} (hT : 0 < T)
    (Φ : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞) :
    ∫⁻ ω, Φ ω ∂(iStrip G) = ∑' k, ∫⁻ ω in iWinEvent T k, Φ ω ∂(iStrip G) := by
  rw [← lintegral_iUnion (measurableSet_iWinEvent T) (pairwise_disjoint_iWinEvent T),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_iUnion_iWinEvent G hT)]

end

end TSPConstant.WP_U6a
