/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.ForwardCert
import TSPConstant.Upper.Completion
import TSPConstant.OKeefe.Upper.StripDPGeneric

/-!
# One strip without spurs

Proposition 9.16 (`ub:prop:spurstrip`, paper:3629-3640) without spurs (`k_e = 0`) in the renewal
model of O'Keefe's fixed-n route (BLUEPRINT.md Sections 2.5 and 4.3, `okeefe_upper.md` Section 2),
the generalisation of O'Keefe's `strip_expected_path_le` (`BHHBounds/Upper/StripDPBound.lean:855`)
to the objects of `Upper/Statements`. Owned by WP-U3; the file has no frozen declaration. All
declarations are in the namespace `TSPConstant.WP_U3`.

The renewal model of a strip with `K` gaps (Lemma 9.2, `ub:lem:strip`): independent gaps
`g_0, ..., g_{K-1}` with the exponential law `G.gapLaw` of rate `h` and independent heights
`y_0, ..., y_K` with the uniform law `G.heightLaw` on `[0, h)` (`stripMeasure G K`). The vertex
`k ≤ K` is the point `stripPoint p k = (g_0 + ... + g_{k-1}, y_k)`, so the vertex `0` lies on the
left side of the strip, as O'Keefe's anchor vertex, and the vertices `1, 2, ...` are the arrivals.

* `wordOf`, `binMeasure`, `lintegral_stripMeasure`, `ae_wordOf`: the classes of the gaps and the
  heights, and the law of the strip as the mixture over the class words of the product of the
  class laws (the replacement of Lemma 9.4 `ub:lem:U1` by mixtures, BLUEPRINT.md Section 4.3, as
  in O'Keefe's `stripFullMeasure_eq_avg`).
* `IsEdgeBound.nonneg`: the costs of an edge bound are nonnegative.
* `lintegral_edge_le`, `lintegral_choiceLen_le`, `Rule.lintegral_walkLen_le`: given the classes,
  the expected length of the edges that a rule adds is at most their cost bound `c̄` (Lemma 9.6
  `ub:lem:U2` through `IsEdgeBound`, Step 2 of the proof of Proposition 9.16).
* `windowDiam`, `lintegral_completion_le`: the completion edges (Lemma 9.8 `ub:lem:complete`)
  and their expected cost `(w - 1)(w/h + h)` (Step 5 of the proof, paper:3765-3770).
* `stripLen`, `exists_path_le_stripLen`, `lintegral_stripLen_le`: the path of the strip through all
  vertices from the vertex `0` to one of the last `w` vertices (Proposition 9.16(i), Step 4) and
  the expected length bound (Proposition 9.16(iii), Steps 3 and 6).
* `integral_stripPoint_fst`, `integral_window_span`, `monotone_stripPoint_fst`,
  `pathLen_eq_listPathLen`: the mean `k/h` of the first coordinate of the vertex `k`, the mean
  `(w - 1)/h` of the span of the last `w` vertices, and the agreement of O'Keefe's `listPathLen`
  with `pathLen` of `Upper/Statements`, for the connections between the strips (WP-U4).
* `stripPath_expected_le`: **Proposition 9.16 without spurs in the renewal model**, the form for
  `expectedTourLength_div_sqrt_le_of_cert_noSpur` (`Upper/Coupling`, WP-U4): under its hypothesis
  on `V` and `g` there is a constant `C` such that for every `K ≥ w - 1` a measurable, integrable
  and nonnegative `len` bounds the length of a path through the vertices `0, ..., K` that starts at
  `0` and ends at one of the last `w` vertices, and `∫ len ≤ K g + C`.

Differences from the paper: the number of points of the strip is the fixed `K + 1` of the renewal
model, so the fourth-moment step of the paper's Step 6 is not needed (O'Keefe's coupling replaces
it); the sign conditions `V ≥ 0` and `g ≥ 0` are not needed, because the chain bound uses
`max V - min V` (`Rule.wordMean_runCost_le`).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant

namespace WP_U3

noncomputable section

open BHHBounds (Pt euclidDist)

/-! ## The renewal model of a strip -/

/-- The law of the renewal model of a strip with `K` gaps (Lemma 9.2, `ub:lem:strip`):
independent gaps with the exponential law of rate `h` and independent heights with the uniform
law on `[0, h)`. -/
def stripMeasure (G : StripGrid) (K : ℕ) : Measure ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) :=
  (Measure.pi fun _ : Fin K => G.gapLaw).prod (Measure.pi fun _ : Fin (K + 1) => G.heightLaw)

instance isProbabilityMeasure_stripMeasure (G : StripGrid) (K : ℕ) :
    IsProbabilityMeasure (stripMeasure G K) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  unfold stripMeasure
  infer_instance

/-- A finite family of reals as a sequence, continued by `0`. -/
def extR {n : ℕ} (f : Fin n → ℝ) (l : ℕ) : ℝ := if h : l < n then f ⟨l, h⟩ else 0

/-- The vertex `k` of the strip: first coordinate `g_0 + ... + g_{k-1}`, height `y_k` (the
paper's point `P_{k+1}` shifted so that the first point lies on the left side). -/
def stripPoint {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) (k : ℕ) : Pt :=
  (∑ l ∈ range k, extR p.1 l, extR p.2 k)

theorem stripPoint_zero {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :
    stripPoint p 0 = (0, p.2 0) := by
  simp [stripPoint, extR]

/-- With nonnegative gaps the first coordinates of the vertices increase. -/
theorem monotone_stripPoint_fst {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ))
    (hg : ∀ l, 0 ≤ p.1 l) : Monotone fun k => (stripPoint p k).1 := by
  intro k k' hkk'
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkk') fun l _ _ => ?_
  unfold extR
  split_ifs
  · exact hg _
  · exact le_rfl

theorem continuous_extR {Ω : Type*} [TopologicalSpace Ω] {n : ℕ} {f : Ω → Fin n → ℝ}
    (hf : Continuous f) (l : ℕ) : Continuous fun ω => extR (f ω) l := by
  unfold extR
  by_cases h : l < n
  · simp only [dite_eq_left h]
    exact (continuous_apply _).comp hf
  · simp only [dite_eq_right h]
    exact continuous_const

theorem continuous_stripPoint {K : ℕ} (k : ℕ) :
    Continuous fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => stripPoint p k :=
  (continuous_finsetSum _ fun l _ => continuous_extR continuous_fst l).prodMk
    (continuous_extR continuous_snd k)

theorem continuous_dist_stripPoint {K : ℕ} (u v : ℕ) :
    Continuous fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
      euclidDist (stripPoint p u) (stripPoint p v) := by
  have hu := continuous_stripPoint (K := K) u
  have hv := continuous_stripPoint (K := K) v
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  fun_prop

/-! ## Classes -/

open Classical in
/-- The index of the set of a finite family that contains `x`, and `0` if there is none. -/
def classOf {N : ℕ} (hN : 0 < N) (S : Fin N → Set ℝ) (x : ℝ) : Fin N :=
  if h : ∃ a, x ∈ S a then h.choose else ⟨0, hN⟩

theorem classOf_eq {N : ℕ} {hN : 0 < N} {S : Fin N → Set ℝ}
    (hS : Pairwise fun a b => Disjoint (S a) (S b)) {x : ℝ} {a : Fin N} (hx : x ∈ S a) :
    classOf hN S x = a := by
  classical
  have h : ∃ a, x ∈ S a := ⟨a, hx⟩
  unfold classOf
  rw [dite_eq_left h]
  by_contra hne
  exact Set.disjoint_left.mp (hS hne) h.choose_spec hx

theorem classOf_of_notMem {N : ℕ} {hN : 0 < N} {S : Fin N → Set ℝ} {x : ℝ}
    (hx : ∀ a, x ∉ S a) : classOf hN S x = ⟨0, hN⟩ := by
  classical
  unfold classOf
  rw [dite_eq_right (not_exists.mpr hx)]

theorem measurable_classOf {N : ℕ} (hN : 0 < N) {S : Fin N → Set ℝ}
    (hm : ∀ a, MeasurableSet (S a)) (hS : Pairwise fun a b => Disjoint (S a) (S b)) :
    Measurable (classOf hN S) := by
  refine measurable_to_countable' fun a => ?_
  have hfib : classOf hN S ⁻¹' {a} =
      S a ∪ ((⋃ a', S a')ᶜ ∩ {_x | (⟨0, hN⟩ : Fin N) = a}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    constructor
    · intro hx
      by_cases h : ∃ a', x ∈ S a'
      · obtain ⟨a', ha'⟩ := h
        rw [classOf_eq hS ha'] at hx
        exact Or.inl (hx ▸ ha')
      · rw [not_exists] at h
        rw [classOf_of_notMem h] at hx
        exact Or.inr ⟨h, hx⟩
    · rintro (hx | ⟨hx, h0⟩)
      · exact classOf_eq hS hx
      · rw [classOf_of_notMem hx, h0]
  rw [hfib]
  exact (hm a).union ((MeasurableSet.iUnion hm).compl.inter (MeasurableSet.const _))

theorem measurableSet_heightSet (G : StripGrid) (b : Fin G.Ny) : MeasurableSet (G.heightSet b) := by
  unfold StripGrid.heightSet
  exact measurableSet_Ico

/-- The classes of the gaps and the heights of a strip (`A_n` and `B_n` of paper:3130); a value
outside every class gets the class `0`, which happens with probability `0`. -/
def wordOf (G : StripGrid) {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :
    (Fin K → Fin G.Ng) × (Fin (K + 1) → Fin G.Ny) :=
  (fun l => classOf G.Ng_pos G.gapSet (p.1 l), fun k => classOf G.Ny_pos G.heightSet (p.2 k))

theorem measurable_wordOf (G : StripGrid) (K : ℕ) :
    Measurable (wordOf G (K := K)) := by
  have hg := measurable_classOf G.Ng_pos (WP_U1.measurableSet_gapSet G) (WP_U1.gapSet_disjoint G)
  have hh := measurable_classOf G.Ny_pos (measurableSet_heightSet G) (WP_U1.heightSet_disjoint G)
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.mpr fun l => hg.comp ((measurable_pi_apply l).comp measurable_fst)
  · exact measurable_pi_iff.mpr fun k => hh.comp ((measurable_pi_apply k).comp measurable_snd)

/-- The law of the strip given the class word `(gc, hc)`: the product of the class laws. -/
def binMeasure (G : StripGrid) {K : ℕ} (gc : Fin K → Fin G.Ng) (hc : Fin (K + 1) → Fin G.Ny) :
    Measure ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) :=
  (Measure.pi fun l => G.gapClassLaw (gc l)).prod (Measure.pi fun k => G.heightClassLaw (hc k))

/-- Under the law given the class word `(gc, hc)`, the classes of the strip are `(gc, hc)` almost
surely. -/
theorem ae_wordOf (G : StripGrid) {K : ℕ} (gc : Fin K → Fin G.Ng) (hc : Fin (K + 1) → Fin G.Ny) :
    ∀ᵐ p ∂(binMeasure G gc hc), wordOf G p = (gc, hc) := by
  have := WP_U1.isProbabilityMeasure_gapClassLaw G
  have := WP_U1.isProbabilityMeasure_heightClassLaw G
  have hE : ∀ᵐ x ∂(Measure.pi fun l => G.gapClassLaw (gc l)), ∀ l, x l ∈ G.gapSet (gc l) := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun l => G.gapClassLaw (gc l)) l).quasiMeasurePreserving.ae
      (ae_cond_mem (WP_U1.measurableSet_gapSet G (gc l)))
  have hY : ∀ᵐ y ∂(Measure.pi fun k => G.heightClassLaw (hc k)),
      ∀ k, y k ∈ G.heightSet (hc k) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun k => G.heightClassLaw (hc k)) k).quasiMeasurePreserving.ae
      (ae_cond_mem (measurableSet_heightSet G (hc k)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE,
    Measure.quasiMeasurePreserving_snd.ae hY] with p h1 h2
  refine Prod.ext (funext fun l => ?_) (funext fun k => ?_)
  · exact classOf_eq (WP_U1.gapSet_disjoint G) (h1 l)
  · exact classOf_eq (WP_U1.heightSet_disjoint G) (h2 k)

theorem gapLaw_gapSet_eq (G : StripGrid) (a : Fin G.Ng) :
    G.gapLaw (G.gapSet a) = ENNReal.ofReal (G.pGap a) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  rw [StripGrid.pGap, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem heightLaw_heightSet_eq (G : StripGrid) (b : Fin G.Ny) :
    G.heightLaw (G.heightSet b) = ENNReal.ofReal (G.pHeight b) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  rw [StripGrid.pHeight, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The law of the strip is the mixture over the class words of the laws given the classes, with
the weights `∏ p_{gc l} ∏ π_{hc k}` (paper:3131-3135, :3215-3219; O'Keefe's
`stripFullMeasure_eq_avg` for equal weights). -/
theorem lintegral_stripMeasure (G : StripGrid) (K : ℕ)
    (F : (Fin K → ℝ) × (Fin (K + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂(stripMeasure G K) = ∑ gc : Fin K → Fin G.Ng, ∑ hc : Fin (K + 1) → Fin G.Ny,
      ENNReal.ofReal ((∏ l, G.pGap (gc l)) * ∏ k, G.pHeight (hc k)) *
        ∫⁻ p, F p ∂(binMeasure G gc hc) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have := WP_U1.isProbabilityMeasure_gapClassLaw G
  have := WP_U1.isProbabilityMeasure_heightClassLaw G
  have hP : Measure.pi (fun _ : Fin K => G.gapLaw) = ∑ gc : Fin K → Fin G.Ng,
      (∏ l, G.gapLaw (G.gapSet (gc l))) • Measure.pi fun l => G.gapClassLaw (gc l) :=
    WP_U1.pi_eq_sum_smul_pi (n := fun _ => G.Ng) (fun _ => G.gapLaw)
      (fun _ a => G.gapLaw (G.gapSet a)) (fun _ a => G.gapClassLaw a)
      fun _ => WP_U1.gapLaw_eq_sum G
  have hH : Measure.pi (fun _ : Fin (K + 1) => G.heightLaw) = ∑ hc : Fin (K + 1) → Fin G.Ny,
      (∏ k, G.heightLaw (G.heightSet (hc k))) • Measure.pi fun k => G.heightClassLaw (hc k) :=
    WP_U1.pi_eq_sum_smul_pi (n := fun _ => G.Ny) (fun _ => G.heightLaw)
      (fun _ b => G.heightLaw (G.heightSet b)) (fun _ b => G.heightClassLaw b)
      fun _ => WP_U1.heightLaw_eq_sum G
  unfold stripMeasure binMeasure
  rw [hP, WP_U1.prod_sum_smul_left, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun gc _ => ?_
  rw [WP_U1.prod_sum_smul_right _ _ _ _ _ hH, lintegral_smul_measure, lintegral_finsetSum_measure,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hc _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ => pGap_nonneg G _),
    ENNReal.ofReal_prod_of_nonneg (fun l _ => pGap_nonneg G _),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => pHeight_nonneg G _)]
  simp_rw [gapLaw_gapSet_eq, heightLaw_heightSet_eq]

/-! ## Costs are nonnegative -/

/-- The costs of an edge bound are nonnegative: an edge has a positive expected length, because two
independent heights with class laws differ almost surely. -/
theorem IsEdgeBound.nonneg {G : StripGrid} {c : EdgeCost G} (hc : IsEdgeBound G c) (k : ℕ)
    (gs : Fin k → Fin G.Ng) (b b' : Fin G.Ny) : 0 ≤ c k gs b b' := by
  by_contra hneg
  rw [not_le] at hneg
  have := WP_U1.isProbabilityMeasure_gapClassLaw G
  have := WP_U1.isProbabilityMeasure_heightClassLaw G
  have h := hc k gs b b'
  rw [ENNReal.ofReal_of_nonpos hneg.le] at h
  have hle : ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ), ENNReal.ofReal |x.2.1 - x.2.2|
      ∂((Measure.pi fun l => G.gapClassLaw (gs l)).prod
        ((G.heightClassLaw b).prod (G.heightClassLaw b'))) = 0 := by
    refine le_antisymm (le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h)
      zero_le
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (∑ l, x.1 l)])
  have hmeas : Measurable fun y : ℝ × ℝ => ENNReal.ofReal |y.1 - y.2| :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).abs)
  rw [measurePreserving_snd.lintegral_comp hmeas, lintegral_eq_zero_iff hmeas] at hle
  have hdiag : ((G.heightClassLaw b).prod (G.heightClassLaw b')) {y | y.1 = y.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
    have hpre : Prod.mk y ⁻¹' {y : ℝ × ℝ | y.1 = y.2} = {y} := by
      ext z
      simp [eq_comm]
    change (G.heightClassLaw b') (Prod.mk y ⁻¹' {y : ℝ × ℝ | y.1 = y.2}) = 0
    rw [hpre, WP_U1.heightClassLaw_eq_cond, cond_apply (measurableSet_heightSet G b')]
    rw [measure_mono_null Set.inter_subset_right (Real.volume_singleton), mul_zero]
  have hne : ∀ᵐ y ∂((G.heightClassLaw b).prod (G.heightClassLaw b')), y.1 ≠ y.2 :=
    measure_eq_zero_iff_ae_notMem.mp hdiag
  obtain ⟨y, hy1, hy2⟩ := (hle.and hne).exists
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hy1
  exact hy2 hy1

/-! ## Edges -/

theorem ext_of_lt {n N : ℕ} (hN : 0 < N) (f : Fin n → Fin N) {l : ℕ} (hl : l < n) :
    ext hN f l = f ⟨l, hl⟩ := by
  unfold ext
  rw [dite_eq_left hl]

theorem extR_of_lt {n : ℕ} (f : Fin n → ℝ) {l : ℕ} (hl : l < n) : extR f l = f ⟨l, hl⟩ := by
  unfold extR
  rw [dite_eq_left hl]

/-- Two different coordinates of a product of probability measures have the product law. -/
theorem measurePreserving_pair {n : ℕ} (ν : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    {a b : Fin n} (hab : a ≠ b) :
    MeasurePreserving (fun y : Fin n → ℝ => (y a, y b)) (Measure.pi ν) ((ν a).prod (ν b)) := by
  let emb : Fin 2 ↪ Fin n := ⟨![a, b], by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy hab
    · exact absurd hxy.symm hab
    · rfl⟩
  have h1 := BHHBounds.Upper.measurePreserving_pi_emb ν emb
  have h2 := measurePreserving_piFinTwo (fun l : Fin 2 => ν (emb l))
  exact h2.comp h1

/-- The `x`-distance of the vertices `u` and `v = u + k` is the sum of the `k` gaps between them,
the gaps `v - 1, v - 2, ..., u`. -/
theorem sum_range_sub_extR {K : ℕ} (g : Fin K → ℝ) {u v k : ℕ} (hk : u + k = v) (hv : v ≤ K) :
    ∑ l ∈ range v, extR g l - ∑ l ∈ range u, extR g l =
      ∑ l : Fin k, g ⟨v - 1 - l.val, by omega⟩ := by
  subst hk
  rw [Finset.sum_range_add, add_sub_cancel_left, ← Finset.sum_range_reflect,
    ← Fin.sum_univ_eq_sum_range (fun l => extR g (u + (k - 1 - l)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [extR_of_lt g (by omega)]
  congr 1
  exact Fin.ext (show u + (k - 1 - l.val) = u + k - 1 - l.val by omega)

/-- **The edge bound of one edge** (Lemma 9.6 through `IsEdgeBound`): under the law of the strip
given the classes, the expected length of an edge `{i, j}` of present vertices at the arrival of
the vertex `t + 1` is at most the cost `edgeCostAt` of Definition 9.10. -/
theorem lintegral_edge_le (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost) {K : ℕ}
    (gc : Fin K → Fin Q.G.Ng) (hc : Fin (K + 1) → Fin Q.G.Ny) {t : ℕ} (ht : t < K)
    (hwt : Q.w ≤ t + 1) (e : Edge Q.w) :
    ∫⁻ p, ENNReal.ofReal (euclidDist (stripPoint p (t + 1 - e.1.1.val))
        (stripPoint p (t + 1 - e.1.2.val))) ∂(binMeasure Q.G gc hc) ≤
      ENNReal.ofReal (Q.edgeCostAt (timeConfig Q (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) t)
        (ext Q.G.Ng_pos gc t) (ext Q.G.Ny_pos hc (t + 1)) e) := by
  have := WP_U1.isProbabilityMeasure_gapClassLaw Q.G
  have := WP_U1.isProbabilityMeasure_heightClassLaw Q.G
  have hij : e.1.1.val < e.1.2.val := e.2
  have hj : e.1.2.val ≤ Q.w := Nat.lt_succ_iff.mp e.1.2.isLt
  have hvK : t + 1 - e.1.1.val < K + 1 := by omega
  have huK : t + 1 - e.1.2.val < K + 1 := by omega
  have hvu : (⟨t + 1 - e.1.1.val, hvK⟩ : Fin (K + 1)) ≠ ⟨t + 1 - e.1.2.val, huK⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  let emb : Fin (e.1.2.val - e.1.1.val) ↪ Fin K :=
    ⟨fun l => ⟨t - e.1.1.val - l.val, by omega⟩, by
      intro l l' h
      have h' := congrArg Fin.val h
      dsimp only at h'
      exact Fin.ext (by have := l.isLt; have := l'.isLt; omega)⟩
  have hemb : ∀ l, (emb l).val = t - e.1.1.val - l.val := fun l => rfl
  have hmpE := BHHBounds.Upper.measurePreserving_pi_emb (fun l => Q.G.gapClassLaw (gc l)) emb
  have hmpY := measurePreserving_pair (fun k => Q.G.heightClassLaw (hc k)) hvu
  have hmp := hmpE.prod hmpY
  let F : (Fin (e.1.2.val - e.1.1.val) → ℝ) × (ℝ × ℝ) → ℝ :=
    fun x => Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2)
  have hpt : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
      euclidDist (stripPoint p (t + 1 - e.1.1.val)) (stripPoint p (t + 1 - e.1.2.val)) =
        F (Prod.map (fun x : Fin K → ℝ => fun l => x (emb l))
          (fun y : Fin (K + 1) → ℝ => (y ⟨t + 1 - e.1.1.val, hvK⟩, y ⟨t + 1 - e.1.2.val, huK⟩))
          p) := by
    intro p
    have hA : (stripPoint p (t + 1 - e.1.1.val)).1 - (stripPoint p (t + 1 - e.1.2.val)).1 =
        ∑ l, p.1 (emb l) := by
      have h := sum_range_sub_extR p.1 (u := t + 1 - e.1.2.val) (v := t + 1 - e.1.1.val)
        (k := e.1.2.val - e.1.1.val) (by omega) (by omega)
      simp only [stripPoint]
      rw [h]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hidx : (⟨t + 1 - e.1.1.val - 1 - l.val, by omega⟩ : Fin K) = emb l := by
        apply Fin.ext
        rw [hemb]
        dsimp only
        omega
      rw [hidx]
    have hB : (stripPoint p (t + 1 - e.1.1.val)).2 - (stripPoint p (t + 1 - e.1.2.val)).2 =
        p.2 ⟨t + 1 - e.1.1.val, hvK⟩ - p.2 ⟨t + 1 - e.1.2.val, huK⟩ := by
      simp only [stripPoint]
      rw [extR_of_lt p.2 hvK, extR_of_lt p.2 huK]
    simp only [F, Prod.map, BHHBounds.euclidDist, BHHBounds.sqDist]
    rw [hA, hB]
  have hmeasF : Measurable fun x => ENNReal.ofReal (F x) := by
    simp only [F]
    fun_prop
  calc ∫⁻ p, ENNReal.ofReal (euclidDist (stripPoint p (t + 1 - e.1.1.val))
          (stripPoint p (t + 1 - e.1.2.val))) ∂(binMeasure Q.G gc hc)
      = ∫⁻ p, ENNReal.ofReal (F (Prod.map (fun x : Fin K → ℝ => fun l => x (emb l))
          (fun y : Fin (K + 1) → ℝ => (y ⟨t + 1 - e.1.1.val, hvK⟩, y ⟨t + 1 - e.1.2.val, huK⟩))
          p)) ∂(binMeasure Q.G gc hc) := by simp_rw [hpt]
    _ = ∫⁻ x, ENNReal.ofReal (F x) ∂((Measure.pi fun l => Q.G.gapClassLaw (gc (emb l))).prod
          ((Q.G.heightClassLaw (hc ⟨t + 1 - e.1.1.val, hvK⟩)).prod
            (Q.G.heightClassLaw (hc ⟨t + 1 - e.1.2.val, huK⟩)))) := hmp.lintegral_comp hmeasF
    _ ≤ ENNReal.ofReal (Q.cost (e.1.2.val - e.1.1.val) (fun l => gc (emb l))
          (hc ⟨t + 1 - e.1.1.val, hvK⟩) (hc ⟨t + 1 - e.1.2.val, huK⟩)) := hcost _ _ _ _
    _ = _ := by
        congr 1
        unfold SpurProblem.edgeCostAt
        congr 1
        · funext l
          rw [gammaOf_timeConfig]
          have hl : t - (⟨e.1.1.val + l.val, by omega⟩ : Fin Q.w).val < K := by
            dsimp only
            omega
          rw [ext_of_lt _ _ hl]
          congr 1
          apply Fin.ext
          rw [hemb]
          dsimp only
          omega
        · rw [etaOf_timeConfig, ext_of_lt _ _ hvK]
        · rw [etaOf_timeConfig, ext_of_lt _ _ huK]

/-- The cost bound of an edge of Definition 9.10 is nonnegative. -/
theorem edgeCostAt_nonneg {Q : SpurProblem} (hcost : IsEdgeBound Q.G Q.cost) (c : Q.Config)
    (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (e : Edge Q.w) : 0 ≤ Q.edgeCostAt c a b e :=
  IsEdgeBound.nonneg hcost _ _ _ _

/-- The cost bound of a choice is nonnegative. -/
theorem choiceCost_nonneg {Q : SpurProblem} (hcost : IsEdgeBound Q.G Q.cost) (c : Q.Config)
    (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) (ch : List (Edge Q.w)) : 0 ≤ Q.choiceCost c a b ch :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact edgeCostAt_nonneg hcost c a b e

/-- The cost bound `c̄` of a rule is nonnegative. -/
theorem Rule.cost_nonneg {Q : SpurProblem} (hcost : IsEdgeBound Q.G Q.cost) (σ : Rule Q)
    (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) : 0 ≤ σ.cost s a b :=
  choiceCost_nonneg hcost _ _ _ _

theorem Rule.runCost_nonneg {Q : SpurProblem} (hcost : IsEdgeBound Q.G Q.cost) (σ : Rule Q)
    (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M : ℕ) : 0 ≤ σ.runCost gs ys M :=
  Finset.sum_nonneg fun _ _ => σ.cost_nonneg hcost _ _ _

/-- The length of the edges of a choice at the arrival of the vertex `t + 1`: the edge `{i, j}` of
present vertices joins the vertices `t + 1 - i` and `t + 1 - j` (paper:3340, :3736). -/
def choiceLen {w : ℕ} (pt : ℕ → Pt) (t : ℕ) (ch : List (Edge w)) : ℝ :=
  (ch.map fun e => euclidDist (pt (t + 1 - e.1.1.val)) (pt (t + 1 - e.1.2.val))).sum

theorem choiceLen_nonneg {w : ℕ} (pt : ℕ → Pt) (t : ℕ) (ch : List (Edge w)) :
    0 ≤ choiceLen pt t ch :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact BHHBounds.euclidDist_nonneg _ _

theorem continuous_choiceLen {w K : ℕ} (t : ℕ) (ch : List (Edge w)) :
    Continuous fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => choiceLen (stripPoint p) t ch :=
  continuous_list_sum _ fun _ _ => continuous_dist_stripPoint _ _

/-- The edges of one choice: given the classes, their expected length is at most the cost bound of
the choice (Step 2 of the proof of Proposition 9.16, paper:3733-3739). -/
theorem lintegral_choiceLen_le (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost) {K : ℕ}
    (gc : Fin K → Fin Q.G.Ng) (hc : Fin (K + 1) → Fin Q.G.Ny) {t : ℕ} (ht : t < K)
    (hwt : Q.w ≤ t + 1) (ch : List (Edge Q.w)) :
    ∫⁻ p, ENNReal.ofReal (choiceLen (stripPoint p) t ch) ∂(binMeasure Q.G gc hc) ≤
      ENNReal.ofReal (Q.choiceCost (timeConfig Q (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) t)
        (ext Q.G.Ng_pos gc t) (ext Q.G.Ny_pos hc (t + 1)) ch) := by
  induction ch with
  | nil => simp [choiceLen, SpurProblem.choiceCost]
  | cons e ch ih =>
    have h1 : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ), choiceLen (stripPoint p) t (e :: ch) =
        euclidDist (stripPoint p (t + 1 - e.1.1.val)) (stripPoint p (t + 1 - e.1.2.val)) +
          choiceLen (stripPoint p) t ch := fun p => by
      simp [choiceLen]
    have h2 : Q.choiceCost (timeConfig Q (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) t)
        (ext Q.G.Ng_pos gc t) (ext Q.G.Ny_pos hc (t + 1)) (e :: ch) =
        Q.edgeCostAt (timeConfig Q (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) t)
          (ext Q.G.Ng_pos gc t) (ext Q.G.Ny_pos hc (t + 1)) e +
        Q.choiceCost (timeConfig Q (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) t)
          (ext Q.G.Ng_pos gc t) (ext Q.G.Ny_pos hc (t + 1)) ch := by
      simp [SpurProblem.choiceCost]
    simp_rw [h1, ENNReal.ofReal_add (BHHBounds.euclidDist_nonneg _ _) (choiceLen_nonneg _ _ _)]
    rw [lintegral_add_left ((continuous_dist_stripPoint _ _).measurable.ennreal_ofReal), h2,
      ENNReal.ofReal_add (edgeCostAt_nonneg hcost _ _ _ _) (choiceCost_nonneg hcost _ _ _ _)]
    exact add_le_add (lintegral_edge_le Q hcost gc hc ht hwt e) ih

/-! ## The walk of a rule and its expected length -/

namespace Rule

variable {Q : SpurProblem} (σ : Rule Q)

/-- The length of the edges that the rule adds in the first `M` arrivals, for the points `pt`:
the arrival `m` brings the vertex `w + m`, and its edge `{i, j}` of present vertices joins the
vertices `w + m - i` and `w + m - j`. -/
def walkLen (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M : ℕ) (pt : ℕ → Pt) : ℝ :=
  ∑ m ∈ range M, choiceLen pt (Q.w - 1 + m)
    (σ.choice (σ.state gs ys m) (gs (Q.w - 1 + m)) (ys (Q.w + m))).1

theorem walkLen_nonneg (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M : ℕ) (pt : ℕ → Pt) :
    0 ≤ σ.walkLen gs ys M pt :=
  Finset.sum_nonneg fun _ _ => choiceLen_nonneg _ _ _

theorem continuous_walkLen (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (M K : ℕ) :
    Continuous fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => σ.walkLen gs ys M (stripPoint p) :=
  continuous_finsetSum _ fun _ _ => continuous_choiceLen _ _

/-- **The expected length of the walk given the classes** (Steps 2 and 3 of the proof of
Proposition 9.16 without spurs): under the law of the strip given the classes `(gc, hc)`, the
expected length of the edges that the rule adds in the first `M` arrivals is at most the sum of
their cost bounds. -/
theorem lintegral_walkLen_le (hcost : IsEdgeBound Q.G Q.cost) {M : ℕ}
    (gc : Fin (Q.w - 1 + M) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + M + 1) → Fin Q.G.Ny) :
    ∫⁻ p, ENNReal.ofReal (σ.walkLen (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) M (stripPoint p))
        ∂(binMeasure Q.G gc hc) ≤
      ENNReal.ofReal (σ.runCost (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) M) := by
  have hw := Q.w_pos
  unfold walkLen runCost
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => choiceLen_nonneg _ _ _)]
  rw [lintegral_finsetSum _ fun m _ => (continuous_choiceLen _ _).measurable.ennreal_ofReal,
    ENNReal.ofReal_sum_of_nonneg fun m _ => σ.cost_nonneg hcost _ _ _]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Finset.mem_range] at hm
  have h1 : Q.w + m = Q.w - 1 + m + 1 := by omega
  rw [Rule.cost, σ.state_snd, h1]
  exact lintegral_choiceLen_le Q hcost gc hc (by omega) (by omega) _

end Rule

/-- O'Keefe's `listPathLen` and the path length `pathLen` of `Upper/Statements` agree. -/
theorem pathLen_eq_listPathLen : ∀ l : List Pt, pathLen l = BHHBounds.Upper.listPathLen l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [pathLen, BHHBounds.Upper.listPathLen, pathLen_eq_listPathLen (b :: rest)]

/-! ## The completion edges -/

/-- Almost surely the gaps are nonnegative and the heights lie in `[0, h)`. -/
theorem ae_stripMeasure (G : StripGrid) (K : ℕ) :
    ∀ᵐ p ∂(stripMeasure G K), (∀ l, 0 ≤ p.1 l) ∧ ∀ k, p.2 k ∈ Ico 0 G.h := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hg : ∀ᵐ x ∂G.gapLaw, x ∈ Ici (0 : ℝ) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ici).mpr (WP_U1.gapLaw_Ici_zero G))
  have hE : ∀ᵐ x ∂(Measure.pi fun _ : Fin K => G.gapLaw), ∀ l, 0 ≤ x l := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun _ : Fin K => G.gapLaw) l).quasiMeasurePreserving.ae hg
  have hY : ∀ᵐ y ∂(Measure.pi fun _ : Fin (K + 1) => G.heightLaw), ∀ k, y k ∈ Ico 0 G.h := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : Fin (K + 1) => G.heightLaw) k).quasiMeasurePreserving.ae
      (ae_cond_mem measurableSet_Ico)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE,
    Measure.quasiMeasurePreserving_snd.ae hY] with p h1 h2
  exact ⟨h1, h2⟩

theorem univ_finPair_nonempty (w : ℕ) (hw : 1 ≤ w) :
    (Finset.univ : Finset (Fin w × Fin w)).Nonempty :=
  ⟨(⟨0, hw⟩, ⟨0, hw⟩), Finset.mem_univ _⟩

/-- The largest distance between two of the last `w` vertices `K - a`, `a < w`, of a strip with
`K` gaps. -/
def windowDiam (w : ℕ) (hw : 1 ≤ w) {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : ℝ :=
  (Finset.univ : Finset (Fin w × Fin w)).sup' (univ_finPair_nonempty w hw) fun ab =>
    euclidDist (stripPoint p (K - ab.1.val)) (stripPoint p (K - ab.2.val))

theorem dist_le_windowDiam (w : ℕ) (hw : 1 ≤ w) {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ))
    (a b : Fin w) :
    euclidDist (stripPoint p (K - a.val)) (stripPoint p (K - b.val)) ≤ windowDiam w hw p :=
  Finset.le_sup' (fun ab : Fin w × Fin w =>
    euclidDist (stripPoint p (K - ab.1.val)) (stripPoint p (K - ab.2.val))) (Finset.mem_univ (a, b))

theorem windowDiam_nonneg (w : ℕ) (hw : 1 ≤ w) {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :
    0 ≤ windowDiam w hw p :=
  (BHHBounds.euclidDist_nonneg _ _).trans (dist_le_windowDiam w hw p ⟨0, hw⟩ ⟨0, hw⟩)

theorem measurable_windowDiam (w : ℕ) (hw : 1 ≤ w) (K : ℕ) :
    Measurable (windowDiam w hw (K := K)) := by
  have h : windowDiam w hw (K := K) = (Finset.univ : Finset (Fin w × Fin w)).sup'
      (univ_finPair_nonempty w hw) (fun ab (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) =>
        euclidDist (stripPoint p (K - ab.1.val)) (stripPoint p (K - ab.2.val))) := by
    funext p
    rw [Finset.sup'_apply]
    rfl
  rw [h]
  exact Finset.measurable_sup' _ fun ab _ => (continuous_dist_stripPoint _ _).measurable

/-- The `x`-span of the last `w` vertices is the sum of the last `w - 1` gaps. -/
theorem window_span_eq {K w : ℕ} (hw : 1 ≤ w) (hK : w ≤ K + 1)
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :
    (stripPoint p K).1 - (stripPoint p (K + 1 - w)).1 =
      ∑ l : Fin (w - 1), p.1 ⟨K - 1 - l.val, by have := l.isLt; omega⟩ :=
  sum_range_sub_extR p.1 (u := K + 1 - w) (v := K) (k := w - 1) (by omega) le_rfl

/-- The expected first coordinate of the vertex `k ≤ K` is `k/h` (the mean of a sum of `k` gaps).
A helper for the right-side connections of WP-U4's serpentine walk. -/
theorem integral_stripPoint_fst (G : StripGrid) {K k : ℕ} (hk : k ≤ K) :
    Integrable (fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => (stripPoint p k).1)
        (stripMeasure G K) ∧
      ∫ p, (stripPoint p k).1 ∂(stripMeasure G K) = k / G.h := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have heq : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
      (stripPoint p k).1 = ∑ l : Fin k, p.1 ⟨k - 1 - l.val, by have := l.isLt; omega⟩ := by
    intro p
    have h := sum_range_sub_extR p.1 (u := 0) (v := k) (k := k) (zero_add k) hk
    rw [Finset.range_zero, Finset.sum_empty, sub_zero] at h
    exact h
  simp_rw [heq]
  have hint : ∀ j : Fin K, Integrable (fun g : Fin K → ℝ => g j) (Measure.pi fun _ => G.gapLaw) :=
    fun j => integrable_eval (WP_U2.integrable_id_expMeasure G.h_pos)
  have hsum : Integrable (fun g : Fin K → ℝ =>
      ∑ l : Fin k, g ⟨k - 1 - l.val, by have := l.isLt; omega⟩)
      (Measure.pi fun _ => G.gapLaw) := integrable_finsetSum _ fun l _ => hint _
  refine ⟨hsum.comp_fst _, ?_⟩
  unfold stripMeasure
  rw [WP_U1.integral_fst_of_isProb _ _ _ hsum.aestronglyMeasurable,
    integral_finsetSum _ fun l _ => hint _]
  have hmean : ∀ j : Fin K, ∫ g : Fin K → ℝ, g j ∂(Measure.pi fun _ => G.gapLaw) = 1 / G.h :=
    fun j => by
      rw [integral_eval]
      exact WP_U2.integral_id_expMeasure G.h_pos
  simp_rw [hmean]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The expected `x`-span of the last `w` vertices is `(w - 1)/h` (the mean of `w - 1` gaps).
A helper for the right end of the strip path, which is one of the last `w` vertices. -/
theorem integral_window_span (G : StripGrid) {K w : ℕ} (hw : 1 ≤ w) (hK : w ≤ K + 1) :
    Integrable (fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
        (stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) (stripMeasure G K) ∧
      ∫ p, ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) ∂(stripMeasure G K) =
        ((w : ℝ) - 1) / G.h := by
  obtain ⟨h1, e1⟩ := integral_stripPoint_fst G (K := K) (k := K) le_rfl
  obtain ⟨h2, e2⟩ := integral_stripPoint_fst G (K := K) (k := K + 1 - w) (by omega)
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, e1, e2, Nat.cast_sub hK, Nat.cast_add, Nat.cast_one]
  ring

/-- Two of the last `w` vertices are at most `X_K - X_{K+1-w} + h` apart when the gaps are
nonnegative and the heights lie in `[0, h)` (paper:3766). -/
theorem windowDiam_le (G : StripGrid) {w : ℕ} (hw : 1 ≤ w) {K : ℕ} (hK : w ≤ K + 1)
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) (hg : ∀ l, 0 ≤ p.1 l)
    (hy : ∀ k, p.2 k ∈ Ico 0 G.h) :
    windowDiam w hw p ≤ (stripPoint p K).1 - (stripPoint p (K + 1 - w)).1 + G.h := by
  have hext : ∀ l, 0 ≤ extR p.1 l := fun l => by
    unfold extR
    split_ifs
    · exact hg _
    · exact le_rfl
  have hmono : Monotone fun k => (stripPoint p k).1 := fun k k' hkk' =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkk') fun l _ _ => hext l
  have hy' : ∀ k, (stripPoint p k).2 ∈ Icc 0 G.h := fun k => by
    change extR p.2 k ∈ Icc 0 G.h
    unfold extR
    split_ifs with h
    · exact Ico_subset_Icc_self (hy _)
    · exact ⟨le_rfl, G.h_pos.le⟩
  exact Finset.sup'_le _ _ fun ab _ => euclidDist_window_le hK hmono hy' ab.1 ab.2

/-- **The expected cost of the completion edges** (Step 5 of the proof of Proposition 9.16,
paper:3765-3770): at most `w - 1` completion edges, each at most `windowDiam` long, have expected
total length at most `(w - 1)(w/h + h)`. -/
theorem lintegral_completion_le (G : StripGrid) {w : ℕ} (hw : 1 ≤ w) {K : ℕ} (hK : w ≤ K + 1) :
    ∫⁻ p, ENNReal.ofReal (((w : ℝ) - 1) * windowDiam w hw p) ∂(stripMeasure G K) ≤
      ENNReal.ofReal (((w : ℝ) - 1) * (w / G.h + G.h)) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hw' : (0 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  let f : Fin (w - 1) → Fin K := fun l => ⟨K - 1 - l.val, by have := l.isLt; omega⟩
  have hf : Function.Injective f := by
    intro l l' h
    have h' := congrArg Fin.val h
    simp only [f] at h'
    exact Fin.ext (by have := l.isLt; have := l'.isLt; omega)
  let S : Finset (Fin K) := Finset.univ.image f
  have hS : S.card + 1 ≤ w := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (w - 1)))) (f := f)
    rw [Finset.card_univ, Fintype.card_fin] at this
    change (Finset.univ.image f).card + 1 ≤ w
    omega
  obtain ⟨hint, hle⟩ := integral_completionBound_le G hw hS
  have hsum : ∀ g : Fin K → ℝ, ∑ l ∈ S, g l = ∑ l : Fin (w - 1), g (f l) := fun g =>
    Finset.sum_image fun x _ y _ hxy => hf hxy
  have hmeas : Measurable fun g : Fin K → ℝ =>
      ENNReal.ofReal (((w : ℝ) - 1) * (∑ l ∈ S, g l + G.h)) := by
    fun_prop
  have hE : ∀ᵐ g ∂(Measure.pi fun _ : Fin K => G.gapLaw), ∀ l, 0 ≤ g l := by
    have hg : ∀ᵐ x ∂G.gapLaw, x ∈ Ici (0 : ℝ) :=
      ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ici).mpr (WP_U1.gapLaw_Ici_zero G))
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun _ : Fin K => G.gapLaw) l).quasiMeasurePreserving.ae hg
  calc ∫⁻ p, ENNReal.ofReal (((w : ℝ) - 1) * windowDiam w hw p) ∂(stripMeasure G K)
      ≤ ∫⁻ p, ENNReal.ofReal (((w : ℝ) - 1) * (∑ l ∈ S, p.1 l + G.h)) ∂(stripMeasure G K) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_stripMeasure G K] with p hp
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hw')
        rw [hsum]
        have h1 := windowDiam_le G hw hK p hp.1 hp.2
        rw [window_span_eq hw hK p] at h1
        exact h1
    _ = ∫⁻ g, ENNReal.ofReal (((w : ℝ) - 1) * (∑ l ∈ S, g l + G.h))
          ∂(Measure.pi fun _ : Fin K => G.gapLaw) := by
        unfold stripMeasure
        exact measurePreserving_fst.lintegral_comp hmeas
    _ = ENNReal.ofReal (∫ g, ((w : ℝ) - 1) * (∑ l ∈ S, g l + G.h)
          ∂(Measure.pi fun _ : Fin K => G.gapLaw)) := by
        refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
        filter_upwards [hE] with g hg
        exact mul_nonneg hw' (add_nonneg (Finset.sum_nonneg fun l _ => hg l) G.h_pos.le)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

/-! ## One strip without spurs (Proposition 9.16 for `k_e = 0`) -/

variable (Q : SpurProblem) in
/-- The length bound of the strip path: the edges that the rule adds on the classes of the strip,
and `w - 1` times the largest distance of two window vertices at the end, which bounds the
completion edges (paper:3763-3770). -/
def stripLen (σ : Rule Q) (M : ℕ)
    (p : (Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ)) : ℝ :=
  σ.walkLen (ext Q.G.Ng_pos (wordOf Q.G p).1) (ext Q.G.Ny_pos (wordOf Q.G p).2) M (stripPoint p) +
    ((Q.w : ℝ) - 1) * windowDiam Q.w Q.w_pos p

theorem stripLen_nonneg {Q : SpurProblem} (σ : Rule Q) (M : ℕ)
    (p : (Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ)) : 0 ≤ stripLen Q σ M p := by
  have : (1 : ℝ) ≤ Q.w := by exact_mod_cast Q.w_pos
  exact add_nonneg (σ.walkLen_nonneg _ _ _ _)
    (mul_nonneg (by linarith) (windowDiam_nonneg _ _ _))

theorem measurable_walkPart {Q : SpurProblem} (σ : Rule Q) (M : ℕ) :
    Measurable fun p : (Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ) =>
      σ.walkLen (ext Q.G.Ng_pos (wordOf Q.G p).1) (ext Q.G.Ny_pos (wordOf Q.G p).2) M
        (stripPoint p) := by
  let F := fun x : ((Fin (Q.w - 1 + M) → Fin Q.G.Ng) × (Fin (Q.w - 1 + M + 1) → Fin Q.G.Ny)) ×
      ((Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ)) =>
    σ.walkLen (ext Q.G.Ng_pos x.1.1) (ext Q.G.Ny_pos x.1.2) M (stripPoint x.2)
  let G := fun p : (Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ) => (wordOf Q.G p, p)
  have hF : Measurable F := by
    refine measurable_from_prod_countable_right fun x => ?_
    exact (σ.continuous_walkLen (ext Q.G.Ng_pos x.1) (ext Q.G.Ny_pos x.2) M
      (Q.w - 1 + M)).measurable
  have hG : Measurable G := (measurable_wordOf Q.G _).prodMk measurable_id
  have heq : (fun p : (Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ) =>
      σ.walkLen (ext Q.G.Ng_pos (wordOf Q.G p).1) (ext Q.G.Ny_pos (wordOf Q.G p).2) M
        (stripPoint p)) = F ∘ G := by
    funext p
    simp only [Function.comp_apply, F, G]
  rw [heq]
  exact hF.comp hG

theorem measurable_stripLen {Q : SpurProblem} (σ : Rule Q) (M : ℕ) :
    Measurable (stripLen Q σ M) :=
  (measurable_walkPart σ M).add (measurable_const.mul (measurable_windowDiam Q.w Q.w_pos _))

/-- **The strip path** (Proposition 9.16(i) without spurs and Step 4 of its proof): for every
`p`, the run of the rule on the classes of `p`, completed by at most `w - 1` edges between window
vertices, is a path through the vertices `0, ..., w - 1 + M` that starts at the vertex `0`, ends at
one of the last `w` vertices and is at most `stripLen Q σ M p` long. -/
theorem exists_path_le_stripLen {Q : SpurProblem} (σ : Rule Q) (M : ℕ)
    (p : (Fin (Q.w - 1 + M) → ℝ) × (Fin (Q.w - 1 + M + 1) → ℝ)) :
    ∃ (P : List ℕ) (hne : P ≠ []), P.Perm (List.range (Q.w + M)) ∧ P.head hne = 0 ∧
      M ≤ P.getLast hne ∧
      BHHBounds.Upper.listPathLen (P.map (stripPoint p)) ≤ stripLen Q σ M p := by
  have hw := Q.w_pos
  obtain ⟨P, hne, hperm, hhead, hlast, hlen⟩ := FrontierAutomaton.Sound.exists_path euclidDist
    BHHBounds.euclidDist_symm (stripPoint p) Q.sound Q.w_pos
    (fun m => (σ.state (ext Q.G.Ng_pos (wordOf Q.G p).1) (ext Q.G.Ny_pos (wordOf Q.G p).2) m).1)
    (fun m => (σ.choice (σ.state (ext Q.G.Ng_pos (wordOf Q.G p).1)
      (ext Q.G.Ny_pos (wordOf Q.G p).2) m) (ext Q.G.Ng_pos (wordOf Q.G p).1 (Q.w - 1 + m))
      (ext Q.G.Ny_pos (wordOf Q.G p).2 (Q.w + m))).1) rfl M
    (fun m _ => σ.choice_mem _ _ _) (windowDiam_nonneg _ Q.w_pos p)
    (fun a b => dist_le_windowDiam _ Q.w_pos p a b)
  refine ⟨P, hne, hperm, hhead, hlast, ?_⟩
  rw [BHHBounds.Upper.listPathLen_map_eq_pathLen]
  refine hlen.trans (le_of_eq ?_)
  unfold stripLen Rule.walkLen choiceLen
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show Q.w - 1 + m + 1 = Q.w + m by omega]

/-- The expected length bound of the strip path: at most `M g + 2 ∑ |V| + (w - 1)(w/h + h)`
when the rule satisfies (9.1) (Proposition 9.16(iii) without spurs, in the renewal model). -/
theorem lintegral_stripLen_le {Q : SpurProblem} (hcost : IsEdgeBound Q.G Q.cost) (σ : Rule Q)
    {V : Q.State → ℝ} {g : ℝ} (hσ : σ.Certifies V g) (M : ℕ) :
    ∫⁻ p, ENNReal.ofReal (stripLen Q σ M p) ∂(stripMeasure Q.G (Q.w - 1 + M)) ≤
      ENNReal.ofReal (M * g + 2 * ∑ s, |V s| + ((Q.w : ℝ) - 1) * (Q.w / Q.G.h + Q.G.h)) := by
  have hw := Q.w_pos
  have hw' : (0 : ℝ) ≤ (Q.w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Q.w := by exact_mod_cast hw
    linarith
  have hwt : ∀ (gc : Fin (Q.w - 1 + M) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + M + 1) → Fin Q.G.Ny),
      0 ≤ (∏ l, Q.G.pGap (gc l)) * ∏ k, Q.G.pHeight (hc k) := fun gc hc =>
    mul_nonneg (Finset.prod_nonneg fun l _ => pGap_nonneg _ _)
      (Finset.prod_nonneg fun k _ => pHeight_nonneg _ _)
  have hmean0 : 0 ≤ wordMean Q.G (Q.w - 1 + M) (fun gs ys => σ.runCost gs ys M) := by
    rw [← wordMean_const Q.G (Q.w - 1 + M) 0]
    exact wordMean_mono _ _ fun gs ys => σ.runCost_nonneg hcost gs ys M
  have hwalk : ∫⁻ p, ENNReal.ofReal (σ.walkLen (ext Q.G.Ng_pos (wordOf Q.G p).1)
        (ext Q.G.Ny_pos (wordOf Q.G p).2) M (stripPoint p)) ∂(stripMeasure Q.G (Q.w - 1 + M)) ≤
      ENNReal.ofReal (wordMean Q.G (Q.w - 1 + M) (fun gs ys => σ.runCost gs ys M)) := by
    rw [lintegral_stripMeasure]
    unfold wordMean
    rw [ENNReal.ofReal_sum_of_nonneg fun gc _ => Finset.sum_nonneg fun hc _ =>
      mul_nonneg (hwt gc hc) (σ.runCost_nonneg hcost _ _ _)]
    refine Finset.sum_le_sum fun gc _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun hc _ =>
      mul_nonneg (hwt gc hc) (σ.runCost_nonneg hcost _ _ _)]
    refine Finset.sum_le_sum fun hc _ => ?_
    rw [ENNReal.ofReal_mul (hwt gc hc)]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ p, ENNReal.ofReal (σ.walkLen (ext Q.G.Ng_pos (wordOf Q.G p).1)
          (ext Q.G.Ny_pos (wordOf Q.G p).2) M (stripPoint p)) ∂(binMeasure Q.G gc hc)
        = ∫⁻ p, ENNReal.ofReal (σ.walkLen (ext Q.G.Ng_pos gc) (ext Q.G.Ny_pos hc) M
          (stripPoint p)) ∂(binMeasure Q.G gc hc) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_wordOf Q.G gc hc] with p hp
          rw [hp]
      _ ≤ _ := σ.lintegral_walkLen_le hcost gc hc
  have hcompl := lintegral_completion_le Q.G Q.w_pos (K := Q.w - 1 + M) (by omega)
  calc ∫⁻ p, ENNReal.ofReal (stripLen Q σ M p) ∂(stripMeasure Q.G (Q.w - 1 + M))
      = ∫⁻ p, ENNReal.ofReal (σ.walkLen (ext Q.G.Ng_pos (wordOf Q.G p).1)
            (ext Q.G.Ny_pos (wordOf Q.G p).2) M (stripPoint p)) ∂(stripMeasure Q.G (Q.w - 1 + M)) +
          ∫⁻ p, ENNReal.ofReal (((Q.w : ℝ) - 1) * windowDiam Q.w Q.w_pos p)
            ∂(stripMeasure Q.G (Q.w - 1 + M)) := by
        unfold stripLen
        simp_rw [ENNReal.ofReal_add (σ.walkLen_nonneg _ _ _ _)
          (mul_nonneg hw' (windowDiam_nonneg _ _ _))]
        exact lintegral_add_left (measurable_walkPart σ M).ennreal_ofReal _
    _ ≤ ENNReal.ofReal (wordMean Q.G (Q.w - 1 + M) (fun gs ys => σ.runCost gs ys M)) +
          ENNReal.ofReal (((Q.w : ℝ) - 1) * (Q.w / Q.G.h + Q.G.h)) := add_le_add hwalk hcompl
    _ = ENNReal.ofReal (wordMean Q.G (Q.w - 1 + M) (fun gs ys => σ.runCost gs ys M) +
          ((Q.w : ℝ) - 1) * (Q.w / Q.G.h + Q.G.h)) :=
        (ENNReal.ofReal_add hmean0 (mul_nonneg hw' (by have := Q.G.h_pos; positivity))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [σ.wordMean_runCost_le hσ M])

/-- **Proposition 9.16 without spurs, in the renewal model** (`ub:prop:spurstrip` for `k_e = 0`,
paper:3629-3640; the counterpart of O'Keefe's `strip_expected_path_le`). Under the hypothesis of
`expectedTourLength_div_sqrt_le_of_cert_noSpur` (the minimised certificate (9.1)) there is a
constant `C` such that for every strip with `K ≥ w - 1` gaps a measurable nonnegative function
`len` of the gaps and heights bounds, for every value `p`, the length of a path through all
vertices `0, ..., K` of the strip that starts at the vertex `0` and ends at one of the last `w`
vertices (part (i)), and `len` has the expectation at most `K g + C` under the law of the strip
(part (iii): `g` per vertex; the constant is
`C = 2 ∑ |V| + (w - 1)(w/h + h) - (w - 1) g`). The rule is the rule of the minimising choices
(`bestRule`). -/
theorem stripPath_expected_le (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost)
    (V : Q.State → ℝ) (g : ℝ)
    (hcert : ∀ s, ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny,
      Q.G.pGap a * Q.G.pHeight b * Q.bestValue V s.1 s.2 a b ≤ V s + g) :
    ∃ C : ℝ, ∀ K : ℕ, Q.w - 1 ≤ K →
      ∃ len : (Fin K → ℝ) × (Fin (K + 1) → ℝ) → ℝ, Measurable len ∧ (∀ p, 0 ≤ len p) ∧
        (∀ p, ∃ (P : List ℕ) (hne : P ≠ []), P.Perm (List.range (K + 1)) ∧ P.head hne = 0 ∧
          K + 1 - Q.w ≤ P.getLast hne ∧
          BHHBounds.Upper.listPathLen (P.map (stripPoint p)) ≤ len p) ∧
        Integrable len (stripMeasure Q.G K) ∧
        ∫ p, len p ∂(stripMeasure Q.G K) ≤ K * g + C := by
  refine ⟨2 * ∑ s, |V s| + ((Q.w : ℝ) - 1) * (Q.w / Q.G.h + Q.G.h) - ((Q.w : ℝ) - 1) * g,
    fun K hK => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, K = Q.w - 1 + M := ⟨K - (Q.w - 1), by omega⟩
  have hw := Q.w_pos
  have hσ : (bestRule Q V).Certifies V g := bestRule_certifies hcert
  have hL := lintegral_stripLen_le hcost (bestRule Q V) hσ M
  have hmean0 : 0 ≤ wordMean Q.G (Q.w - 1 + M) (fun gs ys => (bestRule Q V).runCost gs ys M) := by
    rw [← wordMean_const Q.G (Q.w - 1 + M) 0]
    exact wordMean_mono _ _ fun gs ys => (bestRule Q V).runCost_nonneg hcost gs ys M
  have hw' : (0 : ℝ) ≤ (Q.w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Q.w := by exact_mod_cast hw
    linarith
  have hB0 : 0 ≤ M * g + 2 * ∑ s, |V s| + ((Q.w : ℝ) - 1) * (Q.w / Q.G.h + Q.G.h) := by
    have := (bestRule Q V).wordMean_runCost_le hσ M
    have : 0 ≤ ((Q.w : ℝ) - 1) * (Q.w / Q.G.h + Q.G.h) :=
      mul_nonneg hw' (by have := Q.G.h_pos; positivity)
    linarith
  have hmeas := measurable_stripLen (bestRule Q V) M
  have hnn := stripLen_nonneg (bestRule Q V) M
  refine ⟨stripLen Q (bestRule Q V) M, hmeas, hnn, fun p => ?_, ?_, ?_⟩
  · obtain ⟨P, hne, hperm, hhead, hlast, hlen⟩ := exists_path_le_stripLen (bestRule Q V) M p
    refine ⟨P, hne, ?_, hhead, by omega, hlen⟩
    rwa [show Q.w - 1 + M + 1 = Q.w + M by omega]
  · exact ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans ?_
    rw [ENNReal.toReal_ofReal hB0]
    have hK : ((Q.w - 1 + M : ℕ) : ℝ) = ((Q.w : ℝ) - 1) + M := by
      rw [Nat.cast_add, Nat.cast_sub hw, Nat.cast_one]
    rw [hK]
    nlinarith

end

end WP_U3

end TSPConstant
