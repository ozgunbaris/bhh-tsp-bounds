/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Pieces.Split

/-!
# The split of Lemma 9.12 with cells of mass zero

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Lemma 9.12 `ub:lem:pieces`, used in the
proof of Proposition 9.16). WP-U6a's `lintegral_iStrip_split` assumes that every cell has
positive mass. The windows of the pieces of a strip can have length zero (the first gap class
starts at `0`), so this file proves the same statements without that assumption: the
conditional law of a cell of mass zero is the zero measure, and its Poisson count is `0`.

* `restrict_eq_smul_cond`: `ν|U = ν U • ν[|U]` for every set `U` of a finite measure.
* `lintegral_pi_restrict_cells0`, `lintegral_pi_eq_sum_hist0`,
  `tsum_poissonProb_lintegral_split0`, `lintegral_iStrip_split0`: WP-U6a's statements without
  the positivity of the cell masses; the last one also allows the identification of the
  function on the window events to hold only almost everywhere.
* `tsum_lintegral_drop_last`: a function that does not depend on the points of the last cell
  integrates as if that cell were absent, when the counts of the last cell have total mass `1`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

noncomputable section

open BHHBounds.Upper (hist poissonProb)

/-- The restriction of a finite measure to a set is the mass of the set times the conditional
law (both sides vanish when the set has mass zero). -/
theorem restrict_eq_smul_cond {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (U : Set α) : ν.restrict U = ν U • ν[|U] := by
  by_cases h : ν U = 0
  · rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
  · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top ν _),
      one_smul]

/-- WP-U6a's `pi_restrict_eq_smul_pi_cond` without the positivity of the cell masses. -/
theorem pi_restrict_eq_smul_pi_cond0 {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (U : ι → Set α) {k : ℕ} (a : Fin k → ι) :
    Measure.pi (fun i => ν.restrict (U (a i))) =
      (∏ i, ν (U (a i))) • Measure.pi fun i => ν[|U (a i)] := by
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [restrict_eq_smul_cond ν (U (a i)), smul_apply, smul_eq_mul]

/-- WP-U6a's `lintegral_pi_restrict_cells` without the positivity of the cell masses. -/
theorem lintegral_pi_restrict_cells0 {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) [IsFiniteMeasure ν] (U : ι → Set α) {r : ℕ}
    (a : Fin r → ι) (j : ι → ℕ) (e : ∀ c, {i // a i = c} ≃ Fin (j c))
    (F : ((c : ι) → Fin (j c) → α) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (fun c l => x ((e c).symm l).1) ∂(Measure.pi fun i => ν.restrict (U (a i))) =
      (∏ i, ν (U (a i))) *
        ∫⁻ y, F y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) := by
  rw [pi_restrict_eq_smul_pi_cond0 ν U a, lintegral_smul_measure, smul_eq_mul]
  congr 1
  obtain ⟨E, hE⟩ : ∃ E : (Σ c, Fin (j c)) ≃ Fin r, ∀ c l, E ⟨c, l⟩ = ((e c).symm l).1 :=
    ⟨(Equiv.sigmaCongrRight fun c => (e c).symm).trans (Equiv.sigmaFiberEquiv a),
      fun _ _ => rfl⟩
  have hE' : ∀ c l, a (E ⟨c, l⟩) = c := fun c l => by
    rw [hE]
    exact ((e c).symm l).2
  have hmp1 : MeasurePreserving (fun x : Fin r → α => fun σ => x (E σ))
      (Measure.pi fun i => ν[|U (a i)])
      (Measure.pi fun σ : Σ c, Fin (j c) => ν[|U (a (E σ))]) :=
    BHHBounds.Upper.measurePreserving_pi_equiv E _
  have hmp2 : MeasurePreserving (fun x : (Σ c, Fin (j c)) → α => fun c l => x ⟨c, l⟩)
      (Measure.pi fun σ : Σ c, Fin (j c) => ν[|U (a (E σ))])
      (Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) :=
    WP_U6a.measurePreserving_sigmaCurry (fun σ : Σ c, Fin (j c) => ν[|U (a (E σ))])
      (fun c _ => ν[|U c]) fun c l => by simp only [hE']
  have h := (hmp2.comp hmp1).lintegral_comp hF
  refine Eq.trans ?_ h
  refine lintegral_congr fun x => ?_
  simp only [Function.comp_apply, hE]

/-- WP-U6a's `lintegral_pi_eq_sum_hist` without the positivity of the cell masses. -/
theorem lintegral_pi_eq_sum_hist0 {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {M : ℕ} (U : Fin M → Set α) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ)
    (r : ℕ) (f : (Fin r → α) → ℝ≥0∞)
    (F : (j : Fin M → ℕ) → ((c : Fin M) → Fin (j c) → α) → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (e : ∀ (a : Fin r → Fin M) (c : Fin M), {i // a i = c} ≃ Fin (hist a c))
    (hf : ∀ a x, (∀ i, x i ∈ U (a i)) → f x = F (hist a) (fun c l => x ((e a c).symm l).1)) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin r => ν) =
      ∑ a : Fin r → Fin M, (∏ i, ν (U (a i))) *
        ∫⁻ y, F (hist a) y
          ∂(Measure.pi fun c => Measure.pi fun _ : Fin (hist a c) => ν[|U c]) := by
  rw [WP_U6a.lintegral_pi_eq_sum_restrict ν U hU hdisj hcov r f]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lintegral_pi_restrict_cells0 ν U a (hist a) (e a) (F (hist a)) (hF _)]
  refine lintegral_congr_ae ?_
  filter_upwards [WP_U6a.ae_pi_restrict_mem ν U hU a] with x hx using hf a x hx

/-- WP-U6a's `tsum_poissonProb_lintegral_split` (Lemma 9.12) without the positivity of the cell
masses. -/
theorem tsum_poissonProb_lintegral_split0 {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {M : ℕ} (U : Fin M → Set α) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ)
    {lam : ℝ} (hlam : 0 ≤ lam) (f : (r : ℕ) → (Fin r → α) → ℝ≥0∞)
    (F : (j : Fin M → ℕ) → ((c : Fin M) → Fin (j c) → α) → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (e : ∀ (r : ℕ) (a : Fin r → Fin M) (c : Fin M), {i // a i = c} ≃ Fin (hist a c))
    (hf : ∀ r a x, (∀ i, x i ∈ U (a i)) →
      f r x = F (hist a) (fun c l => x ((e r a c).symm l).1)) :
    ∑' r, ENNReal.ofReal (poissonProb lam r) *
        ∫⁻ x, f r x ∂(Measure.pi fun _ : Fin r => ν) =
      ∑' j : Fin M → ℕ,
        ENNReal.ofReal (∏ c, poissonProb (lam * (ν (U c)).toReal) (j c)) *
          ∫⁻ y, F j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) := by
  classical
  set p : Fin M → ℝ := fun c => (ν (U c)).toReal with hpdef
  have hpnn : ∀ c, 0 ≤ p c := fun c => ENNReal.toReal_nonneg
  have hνp : ∀ c, ν (U c) = ENNReal.ofReal (p c) :=
    fun c => (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hp1 : ∑ c, p c = 1 := by
    have h := measure_biUnion_finset (μ := ν) (s := Finset.univ) (f := U)
      (fun c _ d _ hcd => hdisj hcd) (fun c _ => hU c)
    simp only [Finset.mem_univ, Set.iUnion_true, hcov, measure_univ] at h
    rw [hpdef]
    dsimp only
    rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top ν _), ← h, ENNReal.toReal_one]
  set I : (j : Fin M → ℕ) → ℝ≥0∞ := fun j =>
    ∫⁻ y, F j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) with hIdef
  set P : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (poissonProb lam r) with hPdef
  set T : ℕ → (Fin M → ℕ) → ℝ≥0∞ := fun r j =>
    P r * ((∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => hist a = j),
      ∏ i, ν (U (a i))) * I j) with hTdef
  have hrow : ∀ r, P r * ∫⁻ x, f r x ∂(Measure.pi fun _ : Fin r => ν) =
      ∑ j ∈ Finset.Nat.antidiagonalTuple M r, T r j := by
    intro r
    rw [lintegral_pi_eq_sum_hist0 ν U hU hdisj hcov r (f r) F hF (e r) (hf r)]
    simp only [hTdef]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := hist) (t := Finset.Nat.antidiagonalTuple M r)
      (fun a _ => Finset.Nat.mem_antidiagonalTuple.mpr (BHHBounds.Upper.sum_hist a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : hist a = j := (Finset.mem_filter.mp ha).2
    simp only [hIdef]
    rw [ha']
  have hfib : ∀ r, ∑ j ∈ Finset.Nat.antidiagonalTuple M r, T r j =
      ∑' j : (fun j : Fin M → ℕ => ∑ s, j s) ⁻¹' {r}, T (∑ s, (j : Fin M → ℕ) s) j := by
    intro r
    have hset : (fun j : Fin M → ℕ => ∑ s, j s) ⁻¹' {r} =
        ((Finset.Nat.antidiagonalTuple M r : Finset (Fin M → ℕ)) : Set (Fin M → ℕ)) := by
      ext j
      simp [Finset.Nat.mem_antidiagonalTuple]
    have h1 : ∀ j : (fun j : Fin M → ℕ => ∑ s, j s) ⁻¹' {r},
        T (∑ s, (j : Fin M → ℕ) s) j = T r j := fun j => by
      have hj : ∑ s, (j : Fin M → ℕ) s = r := j.2
      rw [hj]
    rw [tsum_congr h1, _root_.tsum_subtype, hset, ← sum_eq_tsum_indicator]
  have hcell : ∀ j : Fin M → ℕ, T (∑ s, j s) j =
      ENNReal.ofReal (∏ c, poissonProb (lam * p c) (j c)) * I j := by
    intro j
    simp only [hTdef, hPdef]
    rw [← mul_assoc]
    congr 1
    have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin (∑ s, j s) → Fin M => hist a = j),
        ∏ i, ν (U (a i)) =
        ENNReal.ofReal (∑ a ∈ Finset.univ.filter
          (fun a : Fin (∑ s, j s) → Fin M => hist a = j), ∏ i, p (a i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.prod_nonneg fun i _ => hpnn _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hpnn _]
      exact Finset.prod_congr rfl fun i _ => hνp _
    rw [hsum, ← ENNReal.ofReal_mul (BHHBounds.Upper.poissonProb_nonneg hlam _),
      WP_U6a.poissonProb_mul_sum_hist lam p hp1 j]
  refine (tsum_congr fun r => (hrow r).trans (hfib r)).trans ?_
  rw [tsum_fiberwise (fun j : Fin M → ℕ => T (∑ s, j s) j) (fun j => ∑ s, j s)]
  exact tsum_congr hcell

/-- WP-U6a's `lintegral_iStrip_split` (Lemma 9.12 for the window `(0, T]` of an infinite strip)
without the positivity of the cell masses, and with the identification of the function on the
window events only for almost every sample. -/
theorem lintegral_iStrip_split0 (G : StripGrid) {T : ℝ} (hT : 0 < T) {M : ℕ}
    (U : Fin M → Set (ℝ × ℝ)) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ)
    (Φ : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞) (f : (r : ℕ) → (Fin r → ℝ × ℝ) → ℝ≥0∞)
    (hfm : ∀ r, Measurable (f r)) (hfs : ∀ r, ∀ σ : Equiv.Perm (Fin r), ∀ x, f r (x ∘ σ) = f r x)
    (hΦ : ∀ k, ∀ᵐ ω ∂(WP_U6a.iStrip G), ω ∈ WP_U6a.iWinEvent T k →
      Φ ω = f k (WP_U6a.winPairs T k ω))
    (F : (j : Fin M → ℕ) → ((c : Fin M) → Fin (j c) → ℝ × ℝ) → ℝ≥0∞)
    (hF : ∀ j, Measurable (F j))
    (e : ∀ (r : ℕ) (a : Fin r → Fin M) (c : Fin M), {i // a i = c} ≃ Fin (hist a c))
    (hf : ∀ r a x, (∀ i, x i ∈ U (a i)) →
      f r x = F (hist a) (fun c l => x ((e r a c).symm l).1)) :
    ∫⁻ ω, Φ ω ∂(WP_U6a.iStrip G) =
      ∑' j : Fin M → ℕ,
        ENNReal.ofReal (∏ c, poissonProb
          (G.h * T * (((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw (U c)).toReal)
          (j c)) *
          ∫⁻ y, F j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) =>
            (((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw)[|U c]) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hP : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hlam : 0 ≤ G.h * T := by
    have := G.h_pos
    positivity
  rw [WP_U6a.lintegral_iStrip_eq_tsum_win G hT Φ]
  have hk : ∀ k, ∫⁻ ω in WP_U6a.iWinEvent T k, Φ ω ∂(WP_U6a.iStrip G) =
      ENNReal.ofReal (poissonProb (G.h * T) k) *
        ∫⁻ x, f k x ∂(Measure.pi fun _ : Fin k =>
          ((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw) := by
    intro k
    rw [setLIntegral_congr_fun_ae (WP_U6a.measurableSet_iWinEvent T k) (hΦ k)]
    exact WP_U6a.lintegral_iWinEvent_pi G hT k (f k) (hfm k) (hfs k)
  rw [tsum_congr hk]
  exact tsum_poissonProb_lintegral_split0 _ U hU hdisj hcov hlam f F hF e hf

/-- A function that does not depend on the points of the last cell (Lemma 9.12, the cell outside
the windows): if the weights of the counts of the last cell, times the total masses, sum to `1`,
the sum over the counts of all cells is the sum over the counts of the other cells. -/
theorem tsum_lintegral_drop_last {α : Type*} [MeasurableSpace α] {K : ℕ}
    (wt : Fin (K + 1) → ℕ → ℝ≥0∞) (μ : Fin (K + 1) → Measure α) [∀ c, IsFiniteMeasure (μ c)]
    (hlast : ∑' k, wt (Fin.last K) k * μ (Fin.last K) univ ^ k = 1)
    (F : (j : Fin K → ℕ) → ((v : Fin K) → Fin (j v) → α) → ℝ≥0∞) (hF : ∀ j, Measurable (F j)) :
    ∑' j : Fin (K + 1) → ℕ, (∏ c, wt c (j c)) *
        ∫⁻ y, F (fun v => j ((Fin.last K).succAbove v)) (fun v => y ((Fin.last K).succAbove v))
          ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => μ c) =
      ∑' j : Fin K → ℕ, (∏ v, wt ((Fin.last K).succAbove v) (j v)) *
        ∫⁻ y, F j y ∂(Measure.pi fun v => Measure.pi fun _ : Fin (j v) =>
          μ ((Fin.last K).succAbove v)) := by
  set H : ℕ → (Fin K → ℕ) → ℝ≥0∞ := fun k j' =>
    (wt (Fin.last K) k * μ (Fin.last K) univ ^ k) *
      ((∏ v, wt ((Fin.last K).succAbove v) (j' v)) *
        ∫⁻ y, F j' y ∂(Measure.pi fun v => Measure.pi fun _ : Fin (j' v) =>
          μ ((Fin.last K).succAbove v))) with hHdef
  have hterm : ∀ j : Fin (K + 1) → ℕ, (∏ c, wt c (j c)) *
      ∫⁻ y, F (fun v => j ((Fin.last K).succAbove v)) (fun v => y ((Fin.last K).succAbove v))
        ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => μ c) =
      H (j (Fin.last K)) (fun v => j ((Fin.last K).succAbove v)) := by
    intro j
    set ν : (c : Fin (K + 1)) → Measure (Fin (j c) → α) :=
      fun c => Measure.pi fun _ : Fin (j c) => μ c with hνdef
    have hmp := measurePreserving_piFinSuccAbove ν (Fin.last K)
    have hFm : Measurable fun p : (Fin (j (Fin.last K)) → α) ×
        ((v : Fin K) → Fin (j ((Fin.last K).succAbove v)) → α) =>
          F (fun v => j ((Fin.last K).succAbove v)) p.2 := (hF _).comp measurable_snd
    have h1 := hmp.lintegral_comp hFm
    have h2 : ∫⁻ y, F (fun v => j ((Fin.last K).succAbove v))
          (fun v => y ((Fin.last K).succAbove v)) ∂(Measure.pi ν) =
        ∫⁻ y, F (fun v => j ((Fin.last K).succAbove v))
          ((MeasurableEquiv.piFinSuccAbove (fun c => Fin (j c) → α) (Fin.last K)) y).2
          ∂(Measure.pi ν) := rfl
    rw [h2, h1, lintegral_prod _ hFm.aemeasurable]
    simp only [lintegral_const]
    rw [Fin.prod_univ_succAbove _ (Fin.last K)]
    have hν : ν (Fin.last K) univ = μ (Fin.last K) univ ^ j (Fin.last K) := by
      rw [hνdef]
      dsimp only
      rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hν, hHdef]
    dsimp only
    ring
  rw [tsum_congr hterm]
  set e : ℕ × (Fin K → ℕ) ≃ (Fin (K + 1) → ℕ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℕ) (Fin.last K)).symm.toEquiv
    with hedef
  rw [← e.tsum_eq (fun j => H (j (Fin.last K)) (fun v => j ((Fin.last K).succAbove v)))]
  have hcomp : ∀ p : ℕ × (Fin K → ℕ),
      H (e p (Fin.last K)) (fun v => e p ((Fin.last K).succAbove v)) = H p.1 p.2 := by
    intro p
    have h1 : e p = Fin.insertNth (Fin.last K) p.1 p.2 := rfl
    rw [h1]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [tsum_congr hcomp, tsum_prod]
  simp only [hHdef]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, hlast, one_mul]

end

end TSPConstant.WP_U6c
