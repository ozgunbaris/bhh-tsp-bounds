/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Closed
import TSPConstant.Prob.SampleExt

/-!
# The open triples at finite `n`: functionals of ordered triples

Helper module of `Terms/Open1` (package WP-T45). For a family `E n t` of sample events of an
ordered triple `t` (relabelled with the points and invariant under common translations), the triple
term of the set of `t` on `E n t` is a functional of ordered triples for `le_liminf_tuples`, with
the layer cake in the level (paper:729), the conditional probabilities `evP` at the marked points,
their lower limit `evLam` and its integral over the levels `evPhi` (`arch_probability.md`
Sections 3.3, 3.4, 5.5 and 5.6). This is WP-T3's construction for the event `C` with a general
event.

The events of the open triples are `openSet2 k` (the event `O_k` of Section 8.3 with open vertex
`t k`, paper:1320) and `openSet3 k` (the event `Q_k`), both with the sorted labelling. The sum over
the ordered triples of the closed term and of the terms of `O_k` and `Q_k` is at most `famSum`
(`sum_famF_le`, Lemma 8.48 through `sum_strictEvents_le_famSum`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

/-- A family of sample events of ordered triples. -/
abbrev EvFam := ∀ n : ℕ, Tuple 2 n → Set (Fin n → Tor)

variable (E : EvFam)

/-- The functional of ordered triples of an event family: the triple term of the set of `t` on the
samples of `E n t`, and `0` elsewhere. -/
def evF (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 2 n) : ℝ≥0∞ :=
  (E n t).indicator
    (fun x => ENNReal.ofReal (minExcess (Dn x) (pot κ c (Dn x)) (Finset.univ.map t))) x

/-- The joint event of a sample and a level: the sample is in `E n t` and the triple term exceeds
the level. -/
def evEv (κ c : ℝ) (n : ℕ) (t : Tuple 2 n) : Set ((Fin n → Tor) × ℝ) :=
  {p | p.1 ∈ E n t ∧ p.2 < minExcess (Dn p.1) (pot κ c (Dn p.1)) (Finset.univ.map t)}

/-- The conditional probability of the joint event at the marked points `v` and the level `y`. -/
def evP (κ c : ℝ) (m : ℕ) (v : Fin 2 → Pt) (y : ℝ) : ℝ≥0∞ :=
  torPi m {w | (marked (2 + m + 1) v w, y) ∈ evEv E κ c (2 + m + 1) (stdTuple 2 m)}

/-- The lower limit of the conditional probabilities. -/
def evLam (κ c : ℝ) (v : Fin 2 → Pt) (y : ℝ) : ℝ≥0∞ :=
  liminf (fun m => evP E κ c m v y) atTop

/-- The function `φ` of `le_liminf_tuples` for an event family. -/
def evPhi (κ c : ℝ) (v : Fin 2 → Pt) : ℝ≥0∞ := ∫⁻ y in Ioi (0 : ℝ), evLam E κ c v y

variable {E}

theorem measurable_evF (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (n : ℕ) (t : Tuple 2 n) :
    Measurable fun x => evF E κ c n x t :=
  (measurable_minExcess_Dn κ c _).ennreal_ofReal.indicator (hE n t)

theorem evF_perm (hE : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 2 n),
      x ∘ σ ∈ E n t ↔ x ∈ E n (t.trans σ.toEmbedding))
    (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 2 n) :
    evF E κ c n (x ∘ σ) t = evF E κ c n x (t.trans σ.toEmbedding) := by
  have hmap : (Finset.univ.map t).map σ.toEmbedding = Finset.univ.map (t.trans σ.toEmbedding) :=
    Finset.map_map _ _ _
  unfold evF
  by_cases h : x ∘ σ ∈ E n t
  · rw [indicator_of_mem h, indicator_of_mem ((hE n x σ t).mp h), minExcess_Dn_comp_perm, hmap]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hE n x σ t).mpr h')]

theorem evF_trans (hE : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple 2 n),
      (fun i => x i + a) ∈ E n t ↔ x ∈ E n t)
    (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 2 n) :
    evF E κ c n (fun i => x i + a) t = evF E κ c n x t := by
  unfold evF
  by_cases h : x ∈ E n t
  · rw [indicator_of_mem ((hE n x a t).mpr h), indicator_of_mem h, Dn_add_const]
  · rw [indicator_of_notMem (fun h' => h ((hE n x a t).mp h')), indicator_of_notMem h]

theorem measurableSet_evEv (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (n : ℕ)
    (t : Tuple 2 n) : MeasurableSet (evEv E κ c n t) := by
  rw [show evEv E κ c n t = Prod.fst ⁻¹' E n t ∩
    {p : (Fin n → Tor) × ℝ | p.2 < minExcess (Dn p.1) (pot κ c (Dn p.1)) (Finset.univ.map t)}
    from rfl]
  exact (measurable_fst (hE n t)).inter
    (measurableSet_lt measurable_snd ((measurable_minExcess_Dn κ c _).comp measurable_fst))

/-- Layer cake in the level (paper:729). -/
theorem evF_eq_lintegral (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (n : ℕ)
    (x : Fin n → Tor) (t : Tuple 2 n) :
    evF E κ c n x t = ∫⁻ y in Ioi (0 : ℝ), (evEv E κ c n t).indicator 1 (x, y) := by
  unfold evF
  by_cases h : x ∈ E n t
  · rw [indicator_of_mem h, WP_T3.ofReal_eq_lintegral_Iio]
    congr 1
    funext y
    simp only [indicator, evEv, mem_ofPred_eq, mem_Iio, h, true_and, Pi.one_apply]
  · rw [indicator_of_notMem h]
    symm
    refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun y => ?_)
    · exact (measurable_one.indicator (measurableSet_evEv hE κ c n t)).comp
        (measurable_const.prodMk measurable_id)
    · simp only [Pi.zero_apply]
      exact indicator_of_notMem (fun (h' : (x, y) ∈ evEv E κ c n t) => h h'.1) _

theorem measurable_evP (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (m : ℕ) :
    Measurable fun p : (Fin 2 → Pt) × ℝ => evP E κ c m p.1 p.2 := by
  have hm : Measurable fun q : ((Fin 2 → Pt) × ℝ) × (Fin m → Tor) =>
      (marked (2 + m + 1) q.1.1 q.2, q.1.2) :=
    ((WP_P3.measurable_marked (2 + m + 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  exact measurable_measure_prodMk_left (hm (measurableSet_evEv hE κ c _ _))

theorem measurable_evP_level (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (m : ℕ)
    (v : Fin 2 → Pt) : Measurable fun y => evP E κ c m v y := by
  have hm : Measurable fun q : ℝ × (Fin m → Tor) => (marked (2 + m + 1) v q.2, q.1) :=
    ((WP_P3.measurable_marked (2 + m + 1)).comp
      ((measurable_const (a := v)).prodMk measurable_snd)).prodMk measurable_fst
  exact measurable_measure_prodMk_left (hm (measurableSet_evEv hE κ c _ _))

theorem condInt_evF_eq (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (m : ℕ)
    (v : Fin 2 → Pt) :
    ∫⁻ w, evF E κ c (2 + m + 1) (marked (2 + m + 1) v w) (stdTuple 2 m) ∂torPi m =
      ∫⁻ y in Ioi (0 : ℝ), evP E κ c m v y := by
  have hml : Measurable fun w : Fin m → Tor => marked (2 + m + 1) v w :=
    (WP_P3.measurable_marked (2 + m + 1)).comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable fun q : (Fin m → Tor) × ℝ =>
      (evEv E κ c (2 + m + 1) (stdTuple 2 m)).indicator
        (1 : (Fin (2 + m + 1) → Tor) × ℝ → ℝ≥0∞) (marked (2 + m + 1) v q.1, q.2) :=
    (measurable_one.indicator (measurableSet_evEv hE κ c _ _)).comp
      ((hml.comp measurable_fst).prodMk measurable_snd)
  simp_rw [evF_eq_lintegral hE]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hs : MeasurableSet {w : Fin m → Tor |
      (marked (2 + m + 1) v w, y) ∈ evEv E κ c (2 + m + 1) (stdTuple 2 m)} :=
    (hml.prodMk measurable_const) (measurableSet_evEv hE κ c _ _)
  unfold evP
  rw [← lintegral_indicator_one hs]
  rfl

theorem measurable_evLam (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) :
    Measurable fun p : (Fin 2 → Pt) × ℝ => evLam E κ c p.1 p.2 :=
  Measurable.liminf fun m => measurable_evP hE κ c m

theorem measurable_evPhi (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) :
    Measurable (evPhi E κ c) :=
  (measurable_evLam hE κ c).lintegral_prod_right'

/-- `hφ` of `le_liminf_tuples` for `φ = evPhi` (Fatou's lemma in the level). -/
theorem evPhi_le_liminf (hE : ∀ n t, MeasurableSet (E n t)) (κ c : ℝ) (v : Fin 2 → Pt) :
    evPhi E κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, evF E κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) ∂torPi m) atTop := by
  rw [show (fun m : ℕ => ∫⁻ z, evF E κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m)
      ∂torPi m) = fun m : ℕ => ∫⁻ y in Ioi (0 : ℝ), evP E κ c m v y
    from funext fun m => condInt_evF_eq hE κ c m v]
  exact lintegral_liminf_le fun m => measurable_evP_level hE κ c m v

/-! ### The events `O_k` and `Q_k` with the sorted labelling -/

/-- The event `O_k` of Section 8.3 (paper:1320) for the sorted triple `t` with open vertex `t k`. -/
def openSet2 (k : Fin 3) : EvFam := fun _ t =>
  {x | WP_T3.SortedT (Dn x) t ∧ strictO (Dn x) (Finset.univ.map t) (t k)}

/-- The event `Q_k` of Section 8.3 (paper:1320) for the sorted triple `t` with open vertex `t k`. -/
def openSet3 (k : Fin 3) : EvFam := fun _ t =>
  {x | WP_T3.SortedT (Dn x) t ∧ strictQ (Dn x) (Finset.univ.map t) (t k)}

theorem measurableSet_sortedT {n : ℕ} (t : Tuple 2 n) :
    MeasurableSet {x : Fin n → Tor | WP_T3.SortedT (Dn x) t} := by
  rw [show {x : Fin n → Tor | WP_T3.SortedT (Dn x) t} =
    {x | Dn x (t 0) (t 2) < Dn x (t 1) (t 2)} ∩ {x | Dn x (t 1) (t 2) < Dn x (t 0) (t 1)}
    from rfl]
  exact (measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _)).inter
    (measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _))

theorem measurableSet_openSet2 (k : Fin 3) (n : ℕ) (t : Tuple 2 n) :
    MeasurableSet (openSet2 k n t) :=
  (measurableSet_sortedT t).inter (measurableSet_strictO_Dn _ _)

theorem measurableSet_openSet3 (k : Fin 3) (n : ℕ) (t : Tuple 2 n) :
    MeasurableSet (openSet3 k n t) :=
  (measurableSet_sortedT t).inter (measurableSet_strictQ_Dn _ _)

theorem map_trans {n : ℕ} (t : Tuple 2 n) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.map t).map σ.toEmbedding = Finset.univ.map (t.trans σ.toEmbedding) :=
  Finset.map_map _ _ _

theorem openSet2_perm (k : Fin 3) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (t : Tuple 2 n) : x ∘ σ ∈ openSet2 k n t ↔ x ∈ openSet2 k n (t.trans σ.toEmbedding) := by
  simp only [openSet2, mem_ofPred_eq]
  rw [← map_trans]
  exact and_congr Iff.rfl (strictO_Dn_comp_perm x σ _ _)

theorem openSet3_perm (k : Fin 3) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (t : Tuple 2 n) : x ∘ σ ∈ openSet3 k n t ↔ x ∈ openSet3 k n (t.trans σ.toEmbedding) := by
  simp only [openSet3, mem_ofPred_eq]
  rw [← map_trans]
  exact and_congr Iff.rfl (strictQ_Dn_comp_perm x σ _ _)

theorem openSet2_trans (k : Fin 3) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 2 n) :
    (fun i => x i + a) ∈ openSet2 k n t ↔ x ∈ openSet2 k n t := by
  simp only [openSet2, mem_ofPred_eq, Dn_add_const]

theorem openSet3_trans (k : Fin 3) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 2 n) :
    (fun i => x i + a) ∈ openSet3 k n t ↔ x ∈ openSet3 k n t := by
  simp only [openSet3, mem_ofPred_eq, Dn_add_const]

/-! ### The functional of `famSum` and its pathwise bound -/

/-- The functional of ordered triples for `famSum`: the closed term and the terms of the events
`O_k`, `Q_k` for the three open vertices. -/
def famF (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 2 n) : ℝ≥0∞ :=
  WP_T3.closedF κ c n x t + ∑ k, evF (openSet2 k) κ c n x t + ∑ k, evF (openSet3 k) κ c n x t

theorem measurable_famF (κ c : ℝ) (n : ℕ) (t : Tuple 2 n) :
    Measurable fun x => famF κ c n x t :=
  ((WP_T3.measurable_closedF κ c n t).add (Finset.measurable_sum _ fun k _ =>
    measurable_evF (measurableSet_openSet2 k) κ c n t)).add
    (Finset.measurable_sum _ fun k _ => measurable_evF (measurableSet_openSet3 k) κ c n t)

theorem famF_perm (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (t : Tuple 2 n) : famF κ c n (x ∘ σ) t = famF κ c n x (t.trans σ.toEmbedding) := by
  unfold famF
  rw [WP_T3.closedF_perm]
  simp only [evF_perm (openSet2_perm _), evF_perm (openSet3_perm _)]

theorem famF_trans (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 2 n) :
    famF κ c n (fun i => x i + a) t = famF κ c n x t := by
  unfold famF
  rw [WP_T3.closedF_trans]
  simp only [evF_trans (openSet2_trans _), evF_trans (openSet3_trans _)]

/-- The summand of `sum_strictEvents_le_famSum` as an extended real. -/
def famG (κ c : ℝ) {n : ℕ} (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal ((if strictC d S then minExcess d (pot κ c d) S else 0) +
    ∑ q ∈ S, (if strictO d S q then minExcess d (pot κ c d) S else 0) +
    ∑ q ∈ S, (if strictQ d S q then minExcess d (pot κ c d) S else 0))

theorem ite_nonneg_of {p : Prop} [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ if p then a else 0 := by
  split_ifs
  · exact ha
  · exact le_rfl

open Classical in
theorem famF_eq (κ c : ℝ) {n : ℕ} (x : Fin n → Tor) (t : Tuple 2 n) :
    famF κ c n x t =
      if WP_T3.SortedT (Dn x) t then famG κ c (Dn x) (Finset.univ.map t) else 0 := by
  set S := Finset.univ.map t with hS
  set γ := minExcess (Dn x) (pot κ c (Dn x)) S with hγ
  have hγ0 : 0 ≤ γ := minExcess_nonneg _ _ _
  unfold famF WP_T3.closedF evF
  by_cases hs : WP_T3.SortedT (Dn x) t
  · rw [ite_eq_left hs]
    have h1 : (WP_T3.closedSet n t).indicator (fun x => ENNReal.ofReal
        (minExcess (Dn x) (pot κ c (Dn x)) (Finset.univ.map t))) x =
        ENNReal.ofReal (if strictC (Dn x) S then γ else 0) := by
      by_cases h : strictC (Dn x) S
      · rw [indicator_of_mem (show x ∈ WP_T3.closedSet n t from ⟨hs, h⟩), ite_eq_left h]
      · rw [indicator_of_notMem (fun h' : x ∈ WP_T3.closedSet n t => h h'.2), ite_eq_right h,
          ENNReal.ofReal_zero]
    have h2 : ∀ k, (openSet2 k n t).indicator (fun x => ENNReal.ofReal
        (minExcess (Dn x) (pot κ c (Dn x)) (Finset.univ.map t))) x =
        ENNReal.ofReal (if strictO (Dn x) S (t k) then γ else 0) := by
      intro k
      by_cases h : strictO (Dn x) S (t k)
      · rw [indicator_of_mem (show x ∈ openSet2 k n t from ⟨hs, h⟩), ite_eq_left h]
      · rw [indicator_of_notMem (fun h' : x ∈ openSet2 k n t => h h'.2), ite_eq_right h,
          ENNReal.ofReal_zero]
    have h3 : ∀ k, (openSet3 k n t).indicator (fun x => ENNReal.ofReal
        (minExcess (Dn x) (pot κ c (Dn x)) (Finset.univ.map t))) x =
        ENNReal.ofReal (if strictQ (Dn x) S (t k) then γ else 0) := by
      intro k
      by_cases h : strictQ (Dn x) S (t k)
      · rw [indicator_of_mem (show x ∈ openSet3 k n t from ⟨hs, h⟩), ite_eq_left h]
      · rw [indicator_of_notMem (fun h' : x ∈ openSet3 k n t => h h'.2), ite_eq_right h,
          ENNReal.ofReal_zero]
    rw [h1]
    simp only [h2, h3]
    unfold famG
    rw [ENNReal.ofReal_add (add_nonneg (ite_nonneg_of hγ0)
        (Finset.sum_nonneg fun q _ => ite_nonneg_of hγ0))
        (Finset.sum_nonneg fun q _ => ite_nonneg_of hγ0),
      ENNReal.ofReal_add (ite_nonneg_of hγ0) (Finset.sum_nonneg fun q _ => ite_nonneg_of hγ0),
      ENNReal.ofReal_sum_of_nonneg fun q _ => ite_nonneg_of hγ0,
      ENNReal.ofReal_sum_of_nonneg fun q _ => ite_nonneg_of hγ0, hS, Finset.sum_map,
      Finset.sum_map]
  · rw [ite_eq_right hs]
    have h1 : x ∉ WP_T3.closedSet n t := fun h => hs h.1
    have h2 : ∀ k, x ∉ openSet2 k n t := fun k h => hs h.1
    have h3 : ∀ k, x ∉ openSet3 k n t := fun k h => hs h.1
    rw [indicator_of_notMem h1]
    simp only [indicator_of_notMem (h2 _), indicator_of_notMem (h3 _), Finset.sum_const_zero,
      add_zero]

open Classical in
/-- **The pathwise bound of `famSum`** (Lemma 8.48 with Lemma 8.5): the sum over the ordered
triples of the closed term and the terms of `O_k` and `Q_k` is at most `famSum`. -/
theorem sum_famF_le (κ c : ℝ) {n : ℕ} (x : Fin n → Tor) :
    ∑ t : Tuple 2 n, famF κ c n x t ≤ ENNReal.ofReal (famSum κ c (Dn x)) := by
  classical
  set g : Finset (Fin n) → ℝ≥0∞ := famG κ c (Dn x) with hg
  have hsum : ∑ t : Tuple 2 n, famF κ c n x t =
      ∑ t ∈ Finset.univ.filter (fun t : Tuple 2 n => WP_T3.SortedT (Dn x) t),
        g (Finset.univ.map t) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => famF_eq κ c x t
  have hinj : Set.InjOn (fun t : Tuple 2 n => Finset.univ.map t)
      (Finset.univ.filter (fun t : Tuple 2 n => WP_T3.SortedT (Dn x) t) : Set (Tuple 2 n)) := by
    intro t ht t' ht' htt'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at ht ht'
    exact WP_T3.sortedT_inj (Dn_symm x) ht ht' htt'
  rw [hsum, ← Finset.sum_image (f := g) hinj]
  have hsub : (Finset.univ.filter (fun t : Tuple 2 n => WP_T3.SortedT (Dn x) t)).image
      (fun t : Tuple 2 n => Finset.univ.map t) ⊆ Finset.univ.powersetCard 3 := by
    intro S hS
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hnn : ∀ S : Finset (Fin n),
      0 ≤ (if strictC (Dn x) S then minExcess (Dn x) (pot κ c (Dn x)) S else 0) +
        ∑ q ∈ S, (if strictO (Dn x) S q then minExcess (Dn x) (pot κ c (Dn x)) S else 0) +
        ∑ q ∈ S, (if strictQ (Dn x) S q then minExcess (Dn x) (pot κ c (Dn x)) S else 0) :=
    fun S => add_nonneg (add_nonneg (ite_nonneg_of (minExcess_nonneg _ _ _))
      (Finset.sum_nonneg fun q _ => ite_nonneg_of (minExcess_nonneg _ _ _)))
      (Finset.sum_nonneg fun q _ => ite_nonneg_of (minExcess_nonneg _ _ _))
  calc ∑ S ∈ (Finset.univ.filter (fun t : Tuple 2 n => WP_T3.SortedT (Dn x) t)).image
          (fun t : Tuple 2 n => Finset.univ.map t), g S
      ≤ ∑ S ∈ Finset.univ.powersetCard 3, g S := Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ S ∈ Finset.univ.powersetCard 3,
          ((if strictC (Dn x) S then minExcess (Dn x) (pot κ c (Dn x)) S else 0) +
          ∑ q ∈ S, (if strictO (Dn x) S q then minExcess (Dn x) (pot κ c (Dn x)) S else 0) +
          ∑ q ∈ S, (if strictQ (Dn x) S q then minExcess (Dn x) (pot κ c (Dn x)) S else 0))) :=
        (ENNReal.ofReal_sum_of_nonneg fun S _ => hnn S).symm
    _ ≤ ENNReal.ofReal (famSum κ c (Dn x)) :=
        ENNReal.ofReal_le_ofReal (sum_strictEvents_le_famSum κ c (Dn x))


/-! ### The function `φ` of `famF` -/

/-- The lower limit of a sum of three sequences is at least the sum of the lower limits. -/
theorem le_liminf_sum_fin3 (a : Fin 3 → ℕ → ℝ≥0∞) :
    ∑ k, liminf (a k) atTop ≤ liminf (fun i => ∑ k, a k i) atTop := by
  simp only [Fin.sum_univ_three]
  exact (add_le_add (WP_T3.le_liminf_add_nat _ _) le_rfl).trans (WP_T3.le_liminf_add_nat _ _)

/-- The function `φ` of `le_liminf_tuples` for `famF`. -/
def famPhi (κ c : ℝ) (v : Fin 2 → Pt) : ℝ≥0∞ :=
  WP_T3.closedPhi κ c v + ∑ k, evPhi (openSet2 k) κ c v + ∑ k, evPhi (openSet3 k) κ c v

theorem measurable_famPhi (κ c : ℝ) : Measurable (famPhi κ c) :=
  ((WP_T3.measurable_closedPhi κ c).add (Finset.measurable_sum _ fun k _ =>
    measurable_evPhi (measurableSet_openSet2 k) κ c)).add
    (Finset.measurable_sum _ fun k _ => measurable_evPhi (measurableSet_openSet3 k) κ c)

/-- `hφ` of `le_liminf_tuples` for `famF` and `famPhi`. -/
theorem famPhi_le_liminf (κ c : ℝ) (v : Fin 2 → Pt) :
    famPhi κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, famF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) ∂torPi m) atTop := by
  have hml : ∀ m : ℕ, Measurable fun w : Fin m → Tor => marked (2 + m + 1) v w := fun m =>
    (WP_P3.measurable_marked (2 + m + 1)).comp (measurable_const.prodMk measurable_id)
  have hsplit : ∀ m : ℕ,
      ∫⁻ z, famF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) ∂torPi m =
        (∫⁻ z, WP_T3.closedF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) ∂torPi m) +
        (∑ k, ∫⁻ z, evF (openSet2 k) κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m)
          ∂torPi m) +
        ∑ k, ∫⁻ z, evF (openSet3 k) κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m)
          ∂torPi m := by
    intro m
    have h1 : ∀ k, Measurable fun z =>
        evF (openSet2 k) κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) := fun k => by
      have h := (measurable_evF (measurableSet_openSet2 k) κ c (2 + m + 1)
        (stdTuple 2 m)).comp (hml m)
      exact h
    have h2 : ∀ k, Measurable fun z =>
        evF (openSet3 k) κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) := fun k => by
      have h := (measurable_evF (measurableSet_openSet3 k) κ c (2 + m + 1)
        (stdTuple 2 m)).comp (hml m)
      exact h
    have h0 : Measurable fun z =>
        WP_T3.closedF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) := by
      have h := (WP_T3.measurable_closedF κ c (2 + m + 1) (stdTuple 2 m)).comp (hml m)
      exact h
    have h01 : Measurable fun z =>
        WP_T3.closedF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) +
          ∑ k, evF (openSet2 k) κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) :=
      h0.add (Finset.measurable_sum _ fun k _ => h1 k)
    unfold famF
    rw [lintegral_add_left h01,
      lintegral_add_left h0, lintegral_finsetSum _ fun k _ => h1 k,
      lintegral_finsetSum _ fun k _ => h2 k]
  simp_rw [hsplit]
  unfold famPhi
  refine (add_le_add (add_le_add (WP_T3.closedPhi_le_liminf κ c v)
    ((Finset.sum_le_sum fun k _ => evPhi_le_liminf (measurableSet_openSet2 k) κ c v).trans
      (le_liminf_sum_fin3 _)))
    ((Finset.sum_le_sum fun k _ => evPhi_le_liminf (measurableSet_openSet3 k) κ c v).trans
      (le_liminf_sum_fin3 _))).trans ?_
  exact (add_le_add (WP_T3.le_liminf_add_nat _ _) le_rfl).trans (WP_T3.le_liminf_add_nat _ _)

/-- The integral of `famPhi` splits into the closed term and the terms of `O_k` and `Q_k`. -/
theorem lintegral_famPhi (κ c : ℝ) :
    ∫⁻ v, famPhi κ c v = (∫⁻ v, WP_T3.closedPhi κ c v) +
      (∑ k, ∫⁻ v, evPhi (openSet2 k) κ c v) + ∑ k, ∫⁻ v, evPhi (openSet3 k) κ c v := by
  have h0 : Measurable fun v => WP_T3.closedPhi κ c v := WP_T3.measurable_closedPhi κ c
  have h1 : ∀ k, Measurable fun v => evPhi (openSet2 k) κ c v := fun k =>
    measurable_evPhi (measurableSet_openSet2 k) κ c
  have h2 : ∀ k, Measurable fun v => evPhi (openSet3 k) κ c v := fun k =>
    measurable_evPhi (measurableSet_openSet3 k) κ c
  have h01 : Measurable fun v =>
      WP_T3.closedPhi κ c v + ∑ k, evPhi (openSet2 k) κ c v :=
    h0.add (Finset.measurable_sum _ fun k _ => h1 k)
  unfold famPhi
  rw [lintegral_add_left h01, lintegral_add_left h0,
    lintegral_finsetSum _ fun k _ => h1 k, lintegral_finsetSum _ fun k _ => h2 k]

end WP_T45

end

end TSPConstant
