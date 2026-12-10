/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstant.Prob.Marked

/-!
# The closed triples at finite `n`: a functional of ordered triples

Helper module of `Terms/Closed` (package WP-T3). The closed term of Theorem 4.1, Step 4
(paper:550-563) is bounded below, for every sample, by a sum over ordered triples of indices
(`arch_probability.md` Sections 3.2, 3.3 and 5.4):

* `closedF κ c n x t` is the triple term `minExcess` of the set of the triple `t`, times the
  indicator of the event `C` (`strictC`, the condition `t_i > m_i` of paper:716) and of the sorted
  labelling `SortedT` (side `t₀t₁` longest, `t₁t₂` middle, `t₀t₂` shortest), so that every
  three-point set with three different side lengths is counted once;
* `sum_closedF_le`: the sum over the ordered triples is at most `closedSum` (Lemma 2.3 through
  `closed_of_strict`);
* `closedF_perm`, `closedF_trans`, `measurable_closedF`: the hypotheses `hperm`, `htrans`, `hmeas`
  of `le_liminf_tuples`;
* the layer-cake form in the level `x` of (6.1) (paper:729) and the conditional probabilities
  `closedP` at the marked points, with their lower limit `closedLam` and its integral over the
  level, `closedPhi`, which is the function `φ` of `le_liminf_tuples` (`closedPhi_le_liminf`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T3

variable {n : ℕ}

/-! ### The functional of ordered triples -/

/-- The sorted labelling of an ordered triple (`arch_probability.md` Section 3.3): side `t₀t₁`
longest, side `t₁t₂` middle, side `t₀t₂` shortest. -/
def SortedT (d : Fin n → Fin n → ℝ) (t : Tuple 2 n) : Prop :=
  d (t 0) (t 2) < d (t 1) (t 2) ∧ d (t 1) (t 2) < d (t 0) (t 1)

/-- The samples on which the triple `t` is sorted and its set satisfies the event `C`. -/
def closedSet (n : ℕ) (t : Tuple 2 n) : Set (Fin n → Tor) :=
  {x | SortedT (Dn x) t ∧ strictC (Dn x) (Finset.univ.map t)}

/-- The functional of ordered triples for the closed term: the triple term of the set of `t` on
the samples of `closedSet n t`, and `0` elsewhere. -/
def closedF (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 2 n) : ℝ≥0∞ :=
  (closedSet n t).indicator
    (fun x => ENNReal.ofReal (minExcess (Dn x) (pot κ c (Dn x)) (Finset.univ.map t))) x

theorem measurableSet_closedSet (n : ℕ) (t : Tuple 2 n) : MeasurableSet (closedSet n t) := by
  have h1 : MeasurableSet {x : Fin n → Tor | SortedT (Dn x) t} := by
    rw [show {x : Fin n → Tor | SortedT (Dn x) t} =
      {x | Dn x (t 0) (t 2) < Dn x (t 1) (t 2)} ∩ {x | Dn x (t 1) (t 2) < Dn x (t 0) (t 1)}
      from rfl]
    exact (measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _)).inter
      (measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _))
  rw [show closedSet n t = {x | SortedT (Dn x) t} ∩ {x | strictC (Dn x) (Finset.univ.map t)}
    from rfl]
  exact h1.inter (measurableSet_strictC_Dn _)

/-- `hmeas` of `le_liminf_tuples`. -/
theorem measurable_closedF (κ c : ℝ) (n : ℕ) (t : Tuple 2 n) :
    Measurable fun x => closedF κ c n x t :=
  (measurable_minExcess_Dn κ c _).ennreal_ofReal.indicator (measurableSet_closedSet n t)

/-- `hperm` of `le_liminf_tuples`: relabelling the points moves the triple. -/
theorem closedF_perm (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (t : Tuple 2 n) : closedF κ c n (x ∘ σ) t = closedF κ c n x (t.trans σ.toEmbedding) := by
  have hmap : (Finset.univ.map t).map σ.toEmbedding = Finset.univ.map (t.trans σ.toEmbedding) :=
    Finset.map_map _ _ _
  have hmem : x ∘ σ ∈ closedSet n t ↔ x ∈ closedSet n (t.trans σ.toEmbedding) := by
    simp only [closedSet, mem_ofPred_eq]
    rw [← hmap]
    exact and_congr Iff.rfl (strictC_comp_perm (Dn x) σ _)
  unfold closedF
  by_cases h : x ∘ σ ∈ closedSet n t
  · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h), minExcess_Dn_comp_perm, hmap]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hmem.mpr h')]

/-- `htrans` of `le_liminf_tuples`: a common translation changes nothing. -/
theorem closedF_trans (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 2 n) :
    closedF κ c n (fun i => x i + a) t = closedF κ c n x t := by
  unfold closedF
  have hmem : (fun i => x i + a) ∈ closedSet n t ↔ x ∈ closedSet n t := by
    simp only [closedSet, mem_ofPred_eq, Dn_add_const]
  by_cases h : x ∈ closedSet n t
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, Dn_add_const]
  · rw [indicator_of_notMem (fun h' => h (hmem.mp h')), indicator_of_notMem h]

/-! ### Each three-point set has at most one sorted labelling -/

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Two sorted triples of a symmetric matrix with the same set are equal. -/
theorem sortedT_inj {d : Fin n → Fin n → ℝ} (hd : ∀ a b, d a b = d b a) {t t' : Tuple 2 n}
    (ht : SortedT d t) (ht' : SortedT d t')
    (h : Finset.univ.map t = Finset.univ.map t') : t = t' := by
  have hmem : ∀ j, t' j = t 0 ∨ t' j = t 1 ∨ t' j = t 2 := by
    intro j
    have hj : t' j ∈ Finset.univ.map t := h ▸ Finset.mem_map_of_mem t' (Finset.mem_univ j)
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hj
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  have s01 := hd (t 0) (t 1)
  have s02 := hd (t 0) (t 2)
  have s12 := hd (t 1) (t 2)
  have m01 : t' 0 ≠ t' 1 := t'.injective.ne (by decide)
  have m02 : t' 0 ≠ t' 2 := t'.injective.ne (by decide)
  have m12 : t' 1 ≠ t' 2 := t'.injective.ne (by decide)
  unfold SortedT at ht ht'
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨h1', h2'⟩ := ht'
  have hvals : t' 0 = t 0 ∧ t' 1 = t 1 ∧ t' 2 = t 2 := by
    rcases hmem 0 with e0 | e0 | e0 <;> rcases hmem 1 with e1 | e1 | e1 <;>
      rcases hmem 2 with e2 | e2 | e2 <;>
      first
      | exact absurd (e0.trans e1.symm) m01
      | exact absurd (e0.trans e2.symm) m02
      | exact absurd (e1.trans e2.symm) m12
      | exact ⟨e0, e1, e2⟩
      | (rw [e0, e1, e2] at h1' h2'; linarith)
  ext j
  rcases fin3_cases j with rfl | rfl | rfl
  · exact congrArg Fin.val hvals.1.symm
  · exact congrArg Fin.val hvals.2.1.symm
  · exact congrArg Fin.val hvals.2.2.symm

/-- **The sum over ordered triples is at most the closed term** (Theorem 4.1, Step 1 with
Lemma 2.3): each three-point set on the event `C` is a closed triple (`closed_of_strict`), and it
has at most one sorted labelling. -/
theorem sum_closedF_le (hn : 4 ≤ n) (κ c : ℝ) (x : Fin n → Tor) :
    ∑ t : Tuple 2 n, closedF κ c n x t ≤ ENNReal.ofReal (closedSum κ c (Dn x)) := by
  classical
  set g : Finset (Fin n) → ℝ := fun S => minExcess (Dn x) (pot κ c (Dn x)) S with hg
  have hsum : ∑ t : Tuple 2 n, closedF κ c n x t =
      ∑ t ∈ Finset.univ.filter (fun t : Tuple 2 n => x ∈ closedSet n t),
        ENNReal.ofReal (g (Finset.univ.map t)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold closedF
    by_cases h : x ∈ closedSet n t
    · rw [indicator_of_mem h, ite_eq_left h]
    · rw [indicator_of_notMem h, ite_eq_right h]
  have hinj : Set.InjOn (fun t : Tuple 2 n => Finset.univ.map t)
      (Finset.univ.filter (fun t : Tuple 2 n => x ∈ closedSet n t) : Set (Tuple 2 n)) := by
    intro t ht t' ht' htt'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at ht ht'
    exact sortedT_inj (Dn_symm x) ht.1 ht'.1 htt'
  rw [hsum, ← Finset.sum_image (f := fun S => ENNReal.ofReal (g S)) hinj]
  have hsub : (Finset.univ.filter (fun t : Tuple 2 n => x ∈ closedSet n t)).image
      (fun t : Tuple 2 n => Finset.univ.map t) ⊆
      (Finset.univ.powersetCard 3).filter (fun S : Finset (Fin n) => strictC (Dn x) S) := by
    intro S hS
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ht.2⟩
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  calc ∑ S ∈ (Finset.univ.filter (fun t : Tuple 2 n => x ∈ closedSet n t)).image
          (fun t : Tuple 2 n => Finset.univ.map t), ENNReal.ofReal (g S)
      ≤ ∑ S ∈ (Finset.univ.powersetCard 3).filter (fun S : Finset (Fin n) => strictC (Dn x) S),
          ENNReal.ofReal (g S) := Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal (∑ S ∈ (Finset.univ.powersetCard 3).filter
          (fun S : Finset (Fin n) => strictC (Dn x) S), g S) :=
        (ENNReal.ofReal_sum_of_nonneg fun S _ => minExcess_nonneg _ _ _).symm
    _ ≤ ENNReal.ofReal (closedSum κ c (Dn x)) :=
        ENNReal.ofReal_le_ofReal (sum_strictC_le_closedSum hn κ c (Dn x))

/-! ### The level variable (layer cake) and the conditional probabilities -/

/-- The joint event of a sample and a level `x`: the triple `t` is sorted, on the event `C`, and its
triple term exceeds `x` (paper:726). -/
def closedEv (κ c : ℝ) (n : ℕ) (t : Tuple 2 n) : Set ((Fin n → Tor) × ℝ) :=
  {p | p.1 ∈ closedSet n t ∧ p.2 < minExcess (Dn p.1) (pot κ c (Dn p.1)) (Finset.univ.map t)}

theorem measurableSet_closedEv (κ c : ℝ) (n : ℕ) (t : Tuple 2 n) :
    MeasurableSet (closedEv κ c n t) := by
  rw [show closedEv κ c n t = Prod.fst ⁻¹' closedSet n t ∩
    {p : (Fin n → Tor) × ℝ | p.2 < minExcess (Dn p.1) (pot κ c (Dn p.1)) (Finset.univ.map t)}
    from rfl]
  exact (measurable_fst (measurableSet_closedSet n t)).inter
    (measurableSet_lt measurable_snd ((measurable_minExcess_Dn κ c _).comp measurable_fst))

/-- `ofReal a` as the length of the levels in `(0, a)`. -/
theorem ofReal_eq_lintegral_Iio (a : ℝ) :
    ENNReal.ofReal a = ∫⁻ y in Ioi (0 : ℝ), (Iio a).indicator 1 y := by
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

/-- **Layer cake in the level** (paper:729): the functional is the integral over the levels
`x > 0` of the indicator of the joint event. -/
theorem closedF_eq_lintegral (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 2 n) :
    closedF κ c n x t = ∫⁻ y in Ioi (0 : ℝ), (closedEv κ c n t).indicator 1 (x, y) := by
  unfold closedF
  by_cases h : x ∈ closedSet n t
  · rw [indicator_of_mem h, ofReal_eq_lintegral_Iio]
    congr 1
    funext y
    simp only [indicator, closedEv, mem_ofPred_eq, mem_Iio, h, true_and, Pi.one_apply]
  · rw [indicator_of_notMem h]
    symm
    refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun y => ?_)
    · exact (measurable_one.indicator (measurableSet_closedEv κ c n t)).comp
        (measurable_const.prodMk measurable_id)
    · simp only [Pi.zero_apply]
      exact indicator_of_notMem (fun (h' : (x, y) ∈ closedEv κ c n t) => h h'.1) _

/-- The conditional probability at the marked points `v` (with the origin) that the standard
triple of a sample of `2 + m + 1` points is sorted, on the event `C`, and has triple term above
the level `y`. -/
def closedP (κ c : ℝ) (m : ℕ) (v : Fin 2 → Pt) (y : ℝ) : ℝ≥0∞ :=
  torPi m {w | (marked (2 + m + 1) v w, y) ∈ closedEv κ c (2 + m + 1) (stdTuple 2 m)}

theorem measurableSet_closedP_set (κ c : ℝ) (m : ℕ) :
    MeasurableSet {q : ((Fin 2 → Pt) × ℝ) × (Fin m → Tor) |
      (marked (2 + m + 1) q.1.1 q.2, q.1.2) ∈ closedEv κ c (2 + m + 1) (stdTuple 2 m)} := by
  have hm : Measurable fun q : ((Fin 2 → Pt) × ℝ) × (Fin m → Tor) =>
      (marked (2 + m + 1) q.1.1 q.2, q.1.2) :=
    ((WP_P3.measurable_marked (2 + m + 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  exact hm (measurableSet_closedEv κ c _ _)

/-- `closedP` is jointly measurable in the marked points and the level. -/
theorem measurable_closedP (κ c : ℝ) (m : ℕ) :
    Measurable fun p : (Fin 2 → Pt) × ℝ => closedP κ c m p.1 p.2 :=
  measurable_measure_prodMk_left (measurableSet_closedP_set κ c m)

/-- `closedP` is measurable in the level. -/
theorem measurable_closedP_level (κ c : ℝ) (m : ℕ) (v : Fin 2 → Pt) :
    Measurable fun y => closedP κ c m v y := by
  have hm : Measurable fun q : ℝ × (Fin m → Tor) => (marked (2 + m + 1) v q.2, q.1) :=
    ((WP_P3.measurable_marked (2 + m + 1)).comp
      ((measurable_const (a := v)).prodMk measurable_snd)).prodMk measurable_fst
  exact measurable_measure_prodMk_left (hm (measurableSet_closedEv κ c _ _))

/-- The conditional expectation of `closedF` at the marked points is the integral of `closedP`
over the levels. -/
theorem condInt_closedF_eq (κ c : ℝ) (m : ℕ) (v : Fin 2 → Pt) :
    ∫⁻ w, closedF κ c (2 + m + 1) (marked (2 + m + 1) v w) (stdTuple 2 m) ∂torPi m =
      ∫⁻ y in Ioi (0 : ℝ), closedP κ c m v y := by
  have hmeas : Measurable fun q : (Fin m → Tor) × ℝ =>
      (closedEv κ c (2 + m + 1) (stdTuple 2 m)).indicator
        (1 : (Fin (2 + m + 1) → Tor) × ℝ → ℝ≥0∞) (marked (2 + m + 1) v q.1, q.2) :=
    (measurable_one.indicator (measurableSet_closedEv κ c _ _)).comp
      (((WP_P3.measurable_marked (2 + m + 1)).comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  simp_rw [closedF_eq_lintegral]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hs : MeasurableSet {w : Fin m → Tor |
      (marked (2 + m + 1) v w, y) ∈ closedEv κ c (2 + m + 1) (stdTuple 2 m)} :=
    ((measurable_marked_left m v).prodMk measurable_const) (measurableSet_closedEv κ c _ _)
  unfold closedP
  rw [← lintegral_indicator_one hs]
  rfl
where
  measurable_marked_left (m : ℕ) (v : Fin 2 → Pt) :
      Measurable fun w : Fin m → Tor => marked (2 + m + 1) v w :=
    (WP_P3.measurable_marked (2 + m + 1)).comp (measurable_const.prodMk measurable_id)

/-- The lower limit of the conditional probabilities. -/
def closedLam (κ c : ℝ) (v : Fin 2 → Pt) (y : ℝ) : ℝ≥0∞ :=
  liminf (fun m => closedP κ c m v y) atTop

theorem measurable_closedLam (κ c : ℝ) :
    Measurable fun p : (Fin 2 → Pt) × ℝ => closedLam κ c p.1 p.2 :=
  Measurable.liminf fun m => measurable_closedP κ c m

/-- The function `φ` of `le_liminf_tuples` for the closed term: the integral over the levels of
the lower limit of the conditional probabilities. -/
def closedPhi (κ c : ℝ) (v : Fin 2 → Pt) : ℝ≥0∞ := ∫⁻ y in Ioi (0 : ℝ), closedLam κ c v y

theorem measurable_closedPhi (κ c : ℝ) : Measurable (closedPhi κ c) :=
  (measurable_closedLam κ c).lintegral_prod_right'

/-- `hφ` of `le_liminf_tuples` for `φ = closedPhi` (Fatou's lemma in the level). -/
theorem closedPhi_le_liminf (κ c : ℝ) (v : Fin 2 → Pt) :
    closedPhi κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, closedF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m) ∂torPi m) atTop := by
  rw [show (fun m : ℕ => ∫⁻ z, closedF κ c (2 + m + 1) (marked (2 + m + 1) v z) (stdTuple 2 m)
      ∂torPi m) = fun m : ℕ => ∫⁻ y in Ioi (0 : ℝ), closedP κ c m v y
    from funext fun m => condInt_closedF_eq κ c m v]
  unfold closedPhi closedLam
  exact lintegral_liminf_le fun m => measurable_closedP_level κ c m v

end WP_T3

end

end TSPConstant
