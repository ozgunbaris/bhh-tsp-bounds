/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Torus
import Mathlib.Probability.Distributions.Poisson.Basic
import TSPConstant.Prob.Counts.Hist

/-!
# Counts in disjoint sets and their Poisson limit

Frozen definitions and statements (BLUEPRINT.md Section 5.2, AP:190-220, FX:209-215), owned by
WP-P4: the multinomial law of the counts of `m` uniform torus points in pairwise disjoint sets,
and its Poisson limit for every set of count vectors when the sets have areas `a I / n`. The limit
takes the measurability and disjointness of the sets eventually, because torus images of fixed
plane regions overlap for small `n` (BLUEPRINT.md Section 1.4, item 7).

These results have no paper label; they replace the counts of the Poisson process in the paper
(the count property of paper:384, as every count event of Theorem 4.1, Proposition 5.1
`prop:Jformula`, Lemma 6.1 `lem:pieces` and Section 8 uses it).

Results:
* `torPi_countVec_eq`: the exact multinomial law. The proof sends each point to the index of the
  set that contains it (`WP_P4.cellIdx`), so that the counts are the histogram of an assignment of
  the points to `q + 1` cells, and counts the assignments with a given histogram by O'Keefe's
  `card_hist_mul_fact` (helper module `Prob/Counts/Hist`).
* `tendsto_torPi_countVec`: the Poisson limit for every set `E` of count vectors. The weights of
  single count vectors converge, because `(n - k)!/(n - k - s)! ~ n^s` and
  `(1 - P/n)^(n - k - s) → e^(-P)`; on the countable space of count vectors this gives convergence
  on every set, from below through finite subsets of `E` and from above through the complement,
  because both laws have mass `1`.
* Special cases for the term packages WP-T1 to WP-T3 (one set, no disjointness needed): the void
  probability `torPi_countIn_eq_zero`, `torPi_void_toReal` and its limit `tendsto_torPi_void`
  (`(1 - a/n)^(n - k) → e^(-a)`), the binomial law of the count in one set `torPi_countIn_eq`, its
  lower tail `torPi_countIn_le`, and their Poisson limits `tendsto_torPi_countIn_eq`,
  `tendsto_torPi_countIn_le` (for `≤ 2` this is the limit `e^(-πs²)(1 + πs² + π²s⁴/2)` of
  Theorem 4.1).
* The same limits along the number `m` of free points of a sample of `k + m + 1` points, the
  indexing of the marked-point tools of `Prob/Marked`: `tendsto_torPi_countVec_free`,
  `tendsto_torPi_countIn_eq_free`, `tendsto_torPi_void_free`, `tendsto_torPi_countIn_le_free`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open Classical in
/-- The number of points of `z` in `A`. -/
def countIn {m : ℕ} (z : Fin m → Tor) (A : Set Tor) : ℕ :=
  (Finset.univ.filter fun i => z i ∈ A).card

/-- The vector of counts of `z` in the sets `A I`. -/
def countVec {m q : ℕ} (z : Fin m → Tor) (A : Fin q → Set Tor) : Fin q → ℕ :=
  fun I => countIn z (A I)

/-- Independent Poisson counts with means `a I`. -/
def poiVec {q : ℕ} (a : Fin q → ℝ≥0) : Measure (Fin q → ℕ) :=
  Measure.pi fun I => ProbabilityTheory.poissonMeasure (a I)

/-! ### Basic facts about counts and the Poisson law -/

theorem measurable_countIn {m : ℕ} {B : Set Tor} (hB : MeasurableSet B) :
    Measurable fun z : Fin m → Tor => countIn z B := by
  classical
  unfold countIn
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurable_pi_apply i hB) measurable_const measurable_const

theorem measurable_countVec {m q : ℕ} {A : Fin q → Set Tor} (hA : ∀ I, MeasurableSet (A I)) :
    Measurable fun z : Fin m → Tor => countVec z A := by
  rw [measurable_pi_iff]
  exact fun I => measurable_countIn (hA I)

theorem countIn_le {m : ℕ} (z : Fin m → Tor) (A : Set Tor) : countIn z A ≤ m := by
  classical
  unfold countIn
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem countIn_eq_zero_iff {m : ℕ} (z : Fin m → Tor) (A : Set Tor) :
    countIn z A = 0 ↔ ∀ i, z i ∉ A := by
  classical
  unfold countIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- The weight of one count vector under independent Poisson counts. -/
theorem poiVec_singleton {q : ℕ} (a : Fin q → ℝ≥0) (c : Fin q → ℕ) :
    poiVec a {c} =
      ∏ I, ENNReal.ofReal (Real.exp (-(a I : ℝ)) * (a I : ℝ) ^ c I / (c I).factorial) := by
  unfold poiVec
  rw [Measure.pi_singleton]
  simp only [ProbabilityTheory.poissonMeasure_singleton]

theorem isProbabilityMeasure_poiVec {q : ℕ} (a : Fin q → ℝ≥0) :
    IsProbabilityMeasure (poiVec a) := by
  unfold poiVec
  infer_instance

/-! ### Helpers of this package -/

namespace WP_P4

/-! #### Limits of real sequences and of measures on a countable space -/

/-- `(n - k)!/(n - k - s)!` divided by `n^s` tends to `1`. -/
theorem tendsto_descFactorial_sub_div_pow (k s : ℕ) :
    Tendsto (fun n : ℕ => ((n - k).descFactorial s : ℝ) / (n : ℝ) ^ s) atTop (𝓝 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : Tendsto (fun n : ℕ => ((n - k - s : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - ((k + s : ℕ) : ℝ) / n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_div_atTop_nhds_zero_nat ((k + s : ℕ) : ℝ))
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (k + s + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact this.ne'
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp
      push_cast
      ring
    have h3 := h1.mul ih
    rw [one_mul] at h3
    refine h3.congr' (Eventually.of_forall fun n => ?_)
    simp only
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- `(1 - P/n)^(n - j)` tends to `e^(-P)`. -/
theorem tendsto_one_sub_div_pow_sub (P : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => (1 - P / n) ^ (n - j)) atTop (𝓝 (Real.exp (-P))) := by
  have h1 : Tendsto (fun n : ℕ => (1 - P / n) ^ n) atTop (𝓝 (Real.exp (-P))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-P)
  have h0 : Tendsto (fun n : ℕ => 1 - P / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat P)
  have h2 : Tendsto (fun n : ℕ => (1 - P / n) ^ j) atTop (𝓝 1) := by
    simpa using h0.pow j
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  have hne : ∀ᶠ n : ℕ in atTop, 1 - P / n ≠ 0 := h0.eventually_ne one_ne_zero
  filter_upwards [hne, eventually_ge_atTop j] with n hn hjn
  simp only [Pi.div_apply]
  rw [div_eq_iff (pow_ne_zero _ hn), ← pow_add, Nat.sub_add_cancel hjn]

/-- On a countable space, measures that converge on every singleton converge from below on every
set: a finite subset of `E` carries almost all of `ν E`. -/
theorem eventually_lt_measure {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : ℕ → Measure α} {ν : Measure α}
    (h : ∀ x, Tendsto (fun n => μ n {x}) atTop (𝓝 (ν {x}))) (E : Set α) {b : ℝ≥0∞}
    (hb : b < ν E) : ∀ᶠ n in atTop, b < μ n E := by
  have hE : MeasurableSet E := E.to_countable.measurableSet
  rw [← Measure.tsum_indicator_apply_singleton ν E hE, tsum_eq_iSup_sum] at hb
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp hb
  have hlim : Tendsto (fun n => ∑ x ∈ F, E.indicator (fun x => μ n {x}) x) atTop
      (𝓝 (∑ x ∈ F, E.indicator (fun x => ν {x}) x)) := by
    refine tendsto_finsetSum F fun x _ => ?_
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx]
      exact h x
    · simp only [Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  filter_upwards [hlim.eventually (lt_mem_nhds hF)] with n hn
  calc b < _ := hn
    _ ≤ ∑' x, E.indicator (fun x => μ n {x}) x := sum_le_tsum F
    _ = μ n E := Measure.tsum_indicator_apply_singleton (μ n) E hE

/-- On a countable space, probability measures that converge on every singleton converge on
every set; the upper bound comes from the lower bound for the complement. -/
theorem tendsto_measure_of_tendsto_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {μ : ℕ → Measure α} {ν : Measure α}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (h : ∀ x, Tendsto (fun n => μ n {x}) atTop (𝓝 (ν {x}))) (E : Set α) :
    Tendsto (fun n => μ n E) atTop (𝓝 (ν E)) := by
  have hE : MeasurableSet E := E.to_countable.measurableSet
  refine tendsto_order.2 ⟨fun b hb => eventually_lt_measure h E hb, fun b hb => ?_⟩
  by_cases hb1 : 1 < b
  · exact Eventually.of_forall fun n => lt_of_le_of_lt prob_le_one hb1
  have hb1' : b ≤ 1 := not_lt.mp hb1
  have hbt : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hb1'
  have hsum : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ], ρ E + ρ Eᶜ = 1 := fun ρ _ => by
    rw [measure_add_measure_compl hE, measure_univ]
  have hcb : (1 - b) + b = 1 := tsub_add_cancel_of_le hb1'
  have hc : 1 - b < ν Eᶜ := by
    by_contra hcon
    have hle : ν Eᶜ ≤ 1 - b := not_lt.mp hcon
    have hlt : ν E + ν Eᶜ < b + (1 - b) :=
      ENNReal.add_lt_add_of_lt_of_le (measure_ne_top ν _) hb hle
    rw [hsum ν, add_comm, hcb] at hlt
    exact lt_irrefl _ hlt
  filter_upwards [eventually_lt_measure h Eᶜ hc] with n hn
  by_contra hcon
  have hle : b ≤ μ n E := not_lt.mp hcon
  have hlt : b + (1 - b) < μ n E + μ n Eᶜ := ENNReal.add_lt_add_of_le_of_lt hbt hle hn
  rw [hsum (μ n), add_comm, hcb] at hlt
  exact lt_irrefl _ hlt

/-- A limit along `n` of a quantity of the `n - (k + 1)` free points is the limit along `m` of
the same quantity for `n = k + m + 1`, the indexing of the marked-point tools of `Prob/Marked`. -/
theorem tendsto_free {k : ℕ} (g : ℕ → ℕ → ℝ≥0∞) {L : ℝ≥0∞}
    (h : Tendsto (fun n => g n (n - (k + 1))) atTop (𝓝 L)) :
    Tendsto (fun m => g (k + m + 1) m) atTop (𝓝 L) := by
  have ht : Tendsto (fun m : ℕ => k + m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ k + m + 1 by omega) tendsto_id
  refine (h.comp ht).congr fun m => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

/-! #### The cell of a point and the histogram of the counts -/

open Classical in
/-- The index of the set `A I` that contains `x`, and `Fin.last q` if `x` lies in none of them. -/
def cellIdx {q : ℕ} (A : Fin q → Set Tor) (x : Tor) : Fin (q + 1) :=
  if h : ∃ I, x ∈ A I then (Classical.choose h).castSucc else Fin.last q

variable {q : ℕ} {A : Fin q → Set Tor}

theorem cellIdx_eq_castSucc_iff (hdisj : Pairwise (Function.onFun Disjoint A)) (x : Tor)
    (I : Fin q) : cellIdx A x = I.castSucc ↔ x ∈ A I := by
  unfold cellIdx
  split_ifs with h
  · rw [Fin.castSucc_inj]
    constructor
    · intro e
      exact e ▸ Classical.choose_spec h
    · intro hx
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec h) hx
  · constructor
    · intro e
      exact absurd e.symm (Fin.castSucc_ne_last I)
    · intro hx
      exact absurd ⟨I, hx⟩ h

theorem cellIdx_eq_last_iff (x : Tor) : cellIdx A x = Fin.last q ↔ ∀ I, x ∉ A I := by
  unfold cellIdx
  split_ifs with h
  · obtain ⟨I, hI⟩ := h
    simp only [Fin.castSucc_ne_last, false_iff, not_forall, not_not]
    exact ⟨I, hI⟩
  · simp only [true_iff]
    intro I hI
    exact h ⟨I, hI⟩

theorem measurable_cellIdx (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) : Measurable (cellIdx A) := by
  refine measurable_to_countable' fun J => ?_
  induction J using Fin.lastCases with
  | last =>
    have e : cellIdx A ⁻¹' {Fin.last q} = ⋂ I, (A I)ᶜ := by
      ext x
      simp [cellIdx_eq_last_iff]
    rw [e]
    exact MeasurableSet.iInter fun I => (hA I).compl
  | cast I =>
    have e : cellIdx A ⁻¹' {I.castSucc} = A I := by
      ext x
      simp [cellIdx_eq_castSucc_iff hdisj]
    rw [e]
    exact hA I

theorem countVec_eq_hist (hdisj : Pairwise (Function.onFun Disjoint A)) {m : ℕ}
    (z : Fin m → Tor) (I : Fin q) :
    countVec z A I = hist (fun i => cellIdx A (z i)) I.castSucc := by
  classical
  unfold countVec countIn hist
  exact congrArg Finset.card
    (Finset.filter_congr fun i _ => (cellIdx_eq_castSucc_iff hdisj (z i) I).symm)

/-- The histogram over `Fin (q + 1)` that extends `c` by the number of the remaining points. -/
def fullHist (m : ℕ) (c : Fin q → ℕ) : Fin (q + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) c (m - ∑ I, c I)

theorem sum_fullHist {m : ℕ} {c : Fin q → ℕ} (hc : ∑ I, c I ≤ m) :
    ∑ J, fullHist m c J = m := by
  rw [Fin.sum_univ_castSucc]
  simp only [fullHist, Fin.snoc_castSucc, Fin.snoc_last]
  omega

theorem prod_factorial_fullHist (m : ℕ) (c : Fin q → ℕ) :
    ∏ J, (fullHist m c J).factorial = (∏ I, (c I).factorial) * (m - ∑ I, c I).factorial := by
  rw [Fin.prod_univ_castSucc]
  simp only [fullHist, Fin.snoc_castSucc, Fin.snoc_last]

theorem hist_castSucc_iff {m : ℕ} {c : Fin q → ℕ} (hc : ∑ I, c I ≤ m)
    (w : Fin m → Fin (q + 1)) : (∀ I, hist w I.castSucc = c I) ↔ hist w = fullHist m c := by
  constructor
  · intro h
    funext J
    induction J using Fin.lastCases with
    | last =>
      have hs := sum_hist w
      rw [Fin.sum_univ_castSucc] at hs
      simp only [h] at hs
      simp only [fullHist, Fin.snoc_last]
      omega
    | cast I =>
      simp only [fullHist, Fin.snoc_castSucc, h I]
  · intro h I
    rw [h]
    simp only [fullHist, Fin.snoc_castSucc]

/-- A product over the points regrouped by the histogram of their cells. -/
theorem prod_eq_prod_pow_hist {M : Type*} [CommMonoid M] {m : ℕ} (w : Fin m → Fin (q + 1))
    (g : Fin (q + 1) → M) : ∏ i, g (w i) = ∏ J, g J ^ hist w J := by
  rw [← Finset.prod_fiberwise Finset.univ w (fun i => g (w i))]
  refine Finset.prod_congr rfl fun J _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g J)
      (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const]
  rfl

/-- The law of the cell index of one uniform torus point. -/
def cellLaw (A : Fin q → Set Tor) : Measure (Fin (q + 1)) :=
  (volume : Measure Tor).map (cellIdx A)

theorem cellLaw_castSucc (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (I : Fin q) :
    cellLaw A {I.castSucc} = volume (A I) := by
  rw [cellLaw, Measure.map_apply (measurable_cellIdx hA hdisj) (measurableSet_singleton _)]
  congr 1
  ext x
  simp [cellIdx_eq_castSucc_iff hdisj]

theorem sum_volume_eq (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∑ I, volume (A I) = volume (⋃ I, A I) := by
  rw [measure_iUnion hdisj hA, tsum_fintype]

theorem cellLaw_last (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    cellLaw A {Fin.last q} = 1 - ∑ I, volume (A I) := by
  rw [cellLaw, Measure.map_apply (measurable_cellIdx hA hdisj) (measurableSet_singleton _)]
  have e : cellIdx A ⁻¹' {Fin.last q} = (⋃ I, A I)ᶜ := by
    ext x
    simp [cellIdx_eq_last_iff]
  rw [e, prob_compl_eq_one_sub (MeasurableSet.iUnion hA), sum_volume_eq hA hdisj]

/-! #### The multinomial law -/

/-- The multinomial law in `ℝ≥0∞`, with the number of assignments of a given histogram. -/
theorem torPi_countVec_eq_card (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) {m : ℕ} (c : Fin q → ℕ)
    (hc : ∑ I, c I ≤ m) :
    torPi m {z | countVec z A = c} =
      ((Finset.univ.filter fun w : Fin m → Fin (q + 1) => hist w = fullHist m c).card : ℝ≥0∞) *
        ((∏ I, volume (A I) ^ c I) * (1 - ∑ I, volume (A I)) ^ (m - ∑ I, c I)) := by
  set T := Finset.univ.filter fun w : Fin m → Fin (q + 1) => hist w = fullHist m c
  have : IsProbabilityMeasure (cellLaw A) := by
    unfold cellLaw
    infer_instance
  have hset : {z : Fin m → Tor | countVec z A = c} =
      (fun z i => cellIdx A (z i)) ⁻¹' (T : Set (Fin m → Fin (q + 1))) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.coe_filter, Finset.mem_univ, true_and,
      T]
    rw [← hist_castSucc_iff hc, funext_iff]
    simp only [countVec_eq_hist hdisj]
  have hmp : MeasurePreserving (fun z : Fin m → Tor => fun i => cellIdx A (z i)) (torPi m)
      (Measure.pi fun _ : Fin m => cellLaw A) := by
    rw [torPi_eq]
    exact measurePreserving_pi _ _ fun _ => (measurable_cellIdx hA hdisj).measurePreserving _
  rw [hset, hmp.measure_preimage (T : Set _).toFinite.measurableSet.nullMeasurableSet,
    ← sum_measure_singleton]
  have hw : ∀ w ∈ T, (Measure.pi fun _ : Fin m => cellLaw A) {w} =
      (∏ I, volume (A I) ^ c I) * (1 - ∑ I, volume (A I)) ^ (m - ∑ I, c I) := by
    intro w hwT
    have hh : hist w = fullHist m c := (Finset.mem_filter.mp hwT).2
    rw [Measure.pi_singleton, prod_eq_prod_pow_hist w (fun J => cellLaw A {J}), hh,
      Fin.prod_univ_castSucc]
    simp only [fullHist, Fin.snoc_castSucc, Fin.snoc_last, cellLaw_castSucc hA hdisj,
      cellLaw_last hA hdisj]
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul]

/-- The multinomial law in the form of the frozen statement `torPi_countVec_eq`. -/
theorem torPi_countVec_eq_aux (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) {m : ℕ} (c : Fin q → ℕ)
    (hc : ∑ I, c I ≤ m) :
    (torPi m {z | countVec z A = c}).toReal =
      ((m.factorial : ℝ) / ((∏ I, ((c I).factorial : ℝ)) * ((m - ∑ I, c I).factorial : ℝ))) *
        (∏ I, (volume (A I)).toReal ^ c I) *
        (1 - ∑ I, (volume (A I)).toReal) ^ (m - ∑ I, c I) := by
  rw [torPi_countVec_eq_card hA hdisj c hc]
  set T := Finset.univ.filter fun w : Fin m → Fin (q + 1) => hist w = fullHist m c
  have hcard : (T.card : ℝ) =
      m.factorial / ((∏ I, ((c I).factorial : ℝ)) * ((m - ∑ I, c I).factorial : ℝ)) := by
    have h := card_hist_mul_fact (q + 1) m (fullHist m c) (sum_fullHist hc)
    rw [prod_factorial_fullHist] at h
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h
  have hle : ∑ I, volume (A I) ≤ 1 := by
    rw [sum_volume_eq hA hdisj]
    exact prob_le_one
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hcard, ENNReal.toReal_prod,
    ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
    ENNReal.toReal_sum (fun I _ => measure_ne_top _ _)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_one]
  ring

/-! #### The Poisson limit -/

/-- The pointwise Poisson limit of the multinomial weights: the probability of one count vector
`c` tends to its weight under independent Poisson counts. -/
theorem tendsto_torPi_countVec_singleton (k : ℕ) (a : Fin q → ℝ≥0) (A : ℕ → Fin q → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I) (c : Fin q → ℕ) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | countVec z (A n) = c}) atTop
      (𝓝 (poiVec a {c})) := by
  have hG : Tendsto (fun n : ℕ =>
      ((n - k).descFactorial (∑ I, c I) : ℝ) / (n : ℝ) ^ (∑ I, c I) *
        ((∏ I, (a I : ℝ) ^ c I) / ∏ I, ((c I).factorial : ℝ)) *
        (1 - (∑ I, (a I : ℝ)) / n) ^ (n - k - ∑ I, c I)) atTop
      (𝓝 (1 * ((∏ I, (a I : ℝ) ^ c I) / ∏ I, ((c I).factorial : ℝ)) *
        Real.exp (-∑ I, (a I : ℝ)))) := by
    refine ((tendsto_descFactorial_sub_div_pow k _).mul tendsto_const_nhds).mul ?_
    simpa only [Nat.sub_sub] using tendsto_one_sub_div_pow_sub (∑ I, (a I : ℝ)) (k + ∑ I, c I)
  have hlim : poiVec a {c} = ENNReal.ofReal (1 * ((∏ I, (a I : ℝ) ^ c I) /
      ∏ I, ((c I).factorial : ℝ)) * Real.exp (-∑ I, (a I : ℝ))) := by
    rw [poiVec_singleton, ← ENNReal.ofReal_prod_of_nonneg (fun I _ => by positivity)]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    ring
  rw [hlim]
  refine (ENNReal.tendsto_ofReal hG).congr' ?_
  filter_upwards [hA, hdisj, harea, eventually_ge_atTop (k + ∑ I, c I + 1)]
    with n hAn hdn han hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  have hp : ∀ I, (volume (A n I)).toReal = (a I : ℝ) / n := by
    intro I
    have h := congrArg ENNReal.toReal (han I)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at h
    rw [eq_div_iff hn0, ← h]
    ring
  have hc : ∑ I, c I ≤ n - k := by omega
  have hfact : ((n - k).factorial : ℝ) =
      ((n - k - ∑ I, c I).factorial : ℝ) * ((n - k).descFactorial (∑ I, c I) : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hc).symm
  rw [← ENNReal.ofReal_toReal (measure_ne_top (torPi (n - k)) _),
    torPi_countVec_eq_aux hAn hdn c hc]
  congr 1
  simp only [hp]
  rw [hfact, ← Finset.sum_div,
    Finset.prod_congr rfl (fun I _ => div_pow (a I : ℝ) (n : ℝ) (c I)),
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hf1 : ((n - k - ∑ I, c I).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ∏ I, ((c I).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The Poisson limit for every set of count vectors in the form of the frozen statement
`tendsto_torPi_countVec`: the laws of the count vectors converge on singletons, hence on every
set. -/
theorem tendsto_torPi_countVec_aux (k : ℕ) (a : Fin q → ℝ≥0) (A : ℕ → Fin q → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    (E : Set (Fin q → ℕ)) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | countVec z (A n) ∈ E}) atTop (𝓝 (poiVec a E)) := by
  have hμ : ∀ᶠ n in atTop, ∀ S : Set (Fin q → ℕ),
      (torPi (n - k)).map (fun z => countVec z (A n)) S =
        torPi (n - k) {z | countVec z (A n) ∈ S} := by
    filter_upwards [hA] with n hAn
    intro S
    rw [Measure.map_apply (measurable_countVec hAn) S.to_countable.measurableSet]
    rfl
  have := isProbabilityMeasure_poiVec a
  have hsing : ∀ c, Tendsto (fun n => (torPi (n - k)).map (fun z => countVec z (A n)) {c})
      atTop (𝓝 (poiVec a {c})) := by
    intro c
    refine (tendsto_torPi_countVec_singleton k a A hA hdisj harea c).congr' ?_
    filter_upwards [hμ] with n hn
    rw [hn]
    rfl
  refine (tendsto_measure_of_tendsto_singleton hsing E).congr' ?_
  filter_upwards [hμ] with n hn
  exact hn E

/-! #### One set -/

theorem countVec_const_eq_iff {m : ℕ} (z : Fin m → Tor) (B : Set Tor) (j : ℕ) :
    countVec z (fun _ : Fin 1 => B) = (fun _ => j) ↔ countIn z B = j := by
  rw [funext_iff]
  simp [countVec]

theorem setOf_countIn_le_eq (m j : ℕ) (B : Set Tor) :
    {z : Fin m → Tor | countIn z B ≤ j} =
      ⋃ i ∈ Finset.range (j + 1), {z : Fin m → Tor | countIn z B = i} := by
  ext z
  simp

end WP_P4

/-! ### The frozen statements -/

/-- **Multinomial law** of the counts in pairwise disjoint sets. -/
theorem torPi_countVec_eq {m q : ℕ} (A : Fin q → Set Tor) (hA : ∀ I, MeasurableSet (A I))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (c : Fin q → ℕ) (hc : ∑ I, c I ≤ m) :
    (torPi m {z | countVec z A = c}).toReal =
      ((m.factorial : ℝ) / ((∏ I, ((c I).factorial : ℝ)) * ((m - ∑ I, c I).factorial : ℝ))) *
        (∏ I, (volume (A I)).toReal ^ c I) *
        (1 - ∑ I, (volume (A I)).toReal) ^ (m - ∑ I, c I) :=
  WP_P4.torPi_countVec_eq_aux hA hdisj c hc

/-- **Poisson limit for every set of count vectors** (pointwise limit of the multinomial weights,
then `liminf ≥` by finite truncation and `limsup ≤` by complements, since both laws have mass 1).
`k` is the number of marked points; `hA` and `hdisj` hold eventually (FX:209). -/
theorem tendsto_torPi_countVec {q : ℕ} (k : ℕ) (a : Fin q → ℝ≥0) (A : ℕ → Fin q → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    (E : Set (Fin q → ℕ)) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | countVec z (A n) ∈ E}) atTop (𝓝 (poiVec a E)) :=
  WP_P4.tendsto_torPi_countVec_aux k a A hA hdisj harea E

/-! ### Special cases for the term packages: the count in one set

These forms serve the first term (Theorem 4.1 `thm:bound`: at most two points in a disk), the
void probabilities of the closed term (Lemma 6.1 `lem:pieces`: no point in a union of disks) and
the one-region factors of Proposition 5.1 (`prop:Jformula`). The set needs no disjointness. -/

/-- The void probability in count form: no point of the sample lies in `A`. -/
theorem torPi_countIn_eq_zero (m : ℕ) (A : Set Tor) (hA : MeasurableSet A) :
    torPi m {z | countIn z A = 0} = (1 - volume A) ^ m := by
  simp_rw [countIn_eq_zero_iff]
  exact torPi_void m A hA

/-- The void probability in real form: `P(no point in A) = (1 - |A|)^m`. -/
theorem torPi_void_toReal (m : ℕ) (A : Set Tor) (hA : MeasurableSet A) :
    (torPi m {z | ∀ i, z i ∉ A}).toReal = (1 - (volume A).toReal) ^ m := by
  rw [torPi_void m A hA, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- The law of the count in one set: the binomial law with success probability `volume A`. For
`j > m` both sides are `0`. -/
theorem torPi_countIn_eq (m j : ℕ) (A : Set Tor) (hA : MeasurableSet A) :
    (torPi m {z | countIn z A = j}).toReal =
      (m.choose j : ℝ) * (volume A).toReal ^ j * (1 - (volume A).toReal) ^ (m - j) := by
  rcases le_or_gt j m with hj | hj
  · have h := torPi_countVec_eq (fun _ : Fin 1 => A) (fun _ => hA) Subsingleton.pairwise
      (m := m) (fun _ => j) (by simpa using hj)
    simp only [WP_P4.countVec_const_eq_iff] at h
    rw [h, Nat.cast_choose ℝ hj]
    simp
  · have hempty : {z : Fin m → Tor | countIn z A = j} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := countIn_le z A
      omega
    rw [hempty, measure_empty, ENNReal.toReal_zero, Nat.choose_eq_zero_of_lt hj]
    simp

/-- The law of "at most `j` points in `A`" (the lower tail of the binomial law). -/
theorem torPi_countIn_le (m j : ℕ) (A : Set Tor) (hA : MeasurableSet A) :
    (torPi m {z | countIn z A ≤ j}).toReal =
      ∑ i ∈ Finset.range (j + 1),
        (m.choose i : ℝ) * (volume A).toReal ^ i * (1 - (volume A).toReal) ^ (m - i) := by
  rw [WP_P4.setOf_countIn_le_eq,
    measure_biUnion_finset (f := fun i => {z : Fin m → Tor | countIn z A = i})
      (fun i _ i' _ hii' => Set.disjoint_left.mpr fun z (h1 : _ = i) (h2 : _ = i') =>
        hii' (h1.symm.trans h2))
      (fun i _ => measurable_countIn hA (measurableSet_singleton i)),
    ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => torPi_countIn_eq m i A hA

/-- The Poisson limit of the count in one set of area `a / n`, for the `n - k` points that are
not marked: `P(j points in A n) → e^(-a) a^j / j!`. -/
theorem tendsto_torPi_countIn_eq (k j : ℕ) (a : ℝ≥0) (A : ℕ → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (A n))
    (harea : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (A n) = a) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | countIn z (A n) = j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(a : ℝ)) * (a : ℝ) ^ j / j.factorial))) := by
  have h := WP_P4.tendsto_torPi_countVec_singleton k (fun _ : Fin 1 => a)
    (fun n _ => A n) (hA.mono fun n hn _ => hn)
    (Eventually.of_forall fun _ => Subsingleton.pairwise) (harea.mono fun n hn _ => hn)
    (fun _ => j)
  simp only [WP_P4.countVec_const_eq_iff, poiVec_singleton, Finset.univ_unique,
    Finset.prod_singleton] at h
  exact h

/-- The Poisson limit of the void probability: `(1 - a/n)^(n - k) → e^(-a)`. -/
theorem tendsto_torPi_void (k : ℕ) (a : ℝ≥0) (A : ℕ → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (A n))
    (harea : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (A n) = a) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | ∀ i, z i ∉ A n}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(a : ℝ))))) := by
  have h := tendsto_torPi_countIn_eq k 0 a A hA harea
  simp only [countIn_eq_zero_iff, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one] at h
  exact h

/-- The Poisson limit of "at most `j` points in a set of area `a / n`"; for `j = 2` and
`a = π s²` it is the limit `e^(-πs²)(1 + πs² + π²s⁴/2)` of Theorem 4.1 (`thm:bound`). -/
theorem tendsto_torPi_countIn_le (k j : ℕ) (a : ℝ≥0) (A : ℕ → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (A n))
    (harea : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (A n) = a) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | countIn z (A n) ≤ j}) atTop
      (𝓝 (ENNReal.ofReal (∑ i ∈ Finset.range (j + 1),
        Real.exp (-(a : ℝ)) * (a : ℝ) ^ i / i.factorial))) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  refine (tendsto_finsetSum _ fun i _ => tendsto_torPi_countIn_eq k i a A hA harea).congr' ?_
  filter_upwards [hA] with n hAn
  rw [WP_P4.setOf_countIn_le_eq,
    measure_biUnion_finset (f := fun i => {z : Fin (n - k) → Tor | countIn z (A n) = i})
      (fun i _ i' _ hii' => Set.disjoint_left.mpr fun z (h1 : _ = i) (h2 : _ = i') =>
        hii' (h1.symm.trans h2))
      (fun i _ => measurable_countIn hAn (measurableSet_singleton i))]

/-! ### The limits in the indexing of the marked-point tools

`le_liminf_tuples` and its variants (`Prob/Marked`) take lower limits along the number `m` of free
points of a sample of `k + m + 1` points: the origin, `k` marked points and `m` free points. The
sets of the count events are torus images in the rescaled coordinates of `n = k + m + 1`. -/

/-- The Poisson limit of `tendsto_torPi_countVec` for the `m` free points of a sample of
`k + m + 1` points, with sets that depend on `n = k + m + 1`. -/
theorem tendsto_torPi_countVec_free {q : ℕ} (k : ℕ) (a : Fin q → ℝ≥0)
    (A : ℕ → Fin q → Set Tor) (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    (E : Set (Fin q → ℕ)) :
    Tendsto (fun m : ℕ => torPi m {z | countVec z (A (k + m + 1)) ∈ E}) atTop
      (𝓝 (poiVec a E)) :=
  WP_P4.tendsto_free (fun n j => torPi j {z | countVec z (A n) ∈ E})
    (tendsto_torPi_countVec (k + 1) a A hA hdisj harea E)

/-- `tendsto_torPi_countIn_eq` for the `m` free points of a sample of `k + m + 1` points. -/
theorem tendsto_torPi_countIn_eq_free (k j : ℕ) (a : ℝ≥0) (A : ℕ → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (A n))
    (harea : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (A n) = a) :
    Tendsto (fun m : ℕ => torPi m {z | countIn z (A (k + m + 1)) = j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(a : ℝ)) * (a : ℝ) ^ j / j.factorial))) :=
  WP_P4.tendsto_free (fun n i => torPi i {z | countIn z (A n) = j})
    (tendsto_torPi_countIn_eq (k + 1) j a A hA harea)

/-- `tendsto_torPi_void` for the `m` free points of a sample of `k + m + 1` points. -/
theorem tendsto_torPi_void_free (k : ℕ) (a : ℝ≥0) (A : ℕ → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (A n))
    (harea : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (A n) = a) :
    Tendsto (fun m : ℕ => torPi m {z | ∀ i, z i ∉ A (k + m + 1)}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(a : ℝ))))) :=
  WP_P4.tendsto_free (fun n j => torPi j {z | ∀ i, z i ∉ A n})
    (tendsto_torPi_void (k + 1) a A hA harea)

/-- `tendsto_torPi_countIn_le` for the `m` free points of a sample of `k + m + 1` points. -/
theorem tendsto_torPi_countIn_le_free (k j : ℕ) (a : ℝ≥0) (A : ℕ → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (A n))
    (harea : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (A n) = a) :
    Tendsto (fun m : ℕ => torPi m {z | countIn z (A (k + m + 1)) ≤ j}) atTop
      (𝓝 (ENNReal.ofReal (∑ i ∈ Finset.range (j + 1),
        Real.exp (-(a : ℝ)) * (a : ℝ) ^ i / i.factorial))) :=
  WP_P4.tendsto_free (fun n i => torPi i {z | countIn z (A n) ≤ j})
    (tendsto_torPi_countIn_le (k + 1) j a A hA harea)

end

end TSPConstant
