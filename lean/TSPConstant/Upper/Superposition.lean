/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

The renewal identity of one strip (`lintegral_arrEvent` with its steps `lintegral_pi_withDensity`,
`lintegral_gapEvent`, `lintegral_orderedSimplex_heights`) is adapted from D. O'Keefe, BHHBounds
version 2.0.0 (repository https://github.com/devinokeefe/travelling-salesman-constant-bounds,
commit a05881d), file BHHBounds/Upper/PoissonRenewal.lean (`single_strip_renewal_lintegral`,
`map_unifHMeasure_stripY`, `stripArrivalEvent`, `stripArrPts`, `stripUnitPt`). Copyright (c) 2026
Devin O'Keefe. Released under the MIT license; the license text is in the file LICENSE-OKeefe at
the root of this Lean project. Changes: the strip law is `WP_U3.stripMeasure G K` (gaps of rate
`h`, heights uniform on `[0, h)`, vertex `0` on the left side) in place of `stripFullMeasure m`
(gaps of rate `1` divided by `11/5`, heights on `(0, 11/5]`, three virtual points); the arrival
event asks positivity of the first `k + 1` gaps only, so that it is a function of the projected
coordinates; the proof is split into the projection step, the gap step and the height step; the
product density of the gaps is proved for any density (`lintegral_pi_withDensity`, O'Keefe's local
`hgen`); the push-forward of the height law uses `Real.map_volume_mul_left` and
`map_add_right_eq_self` in place of a change of variables in a density integral; the pairing of the
coordinates uses Mathlib's `measurePreserving_arrowProdEquivProdArrow` in place of O'Keefe's local
induction `hmp_pair_gen`; names are new.

The identities of several strips (`measurePreserving_pi_sum`, `lintegral_multiStrip`,
`multiStrip_hist_sum`) are copied from O'Keefe's file BHHBounds/Upper/PoissonSuperposition.lean
(`measurePreserving_pi_sum`, `multi_strip_renewal_gen`, `multi_strip_hist_sum`, Section 3), same
copyright and license. Changes: `stripFullMeasure m`, `stripArrivalEvent M m k hk`,
`stripArrPts M m k s` and the rate `M (11/5)²` are replaced by `WP_U3.stripMeasure G K`,
`arrEvent G M K k`, `arrPts G M s k` and `M h²`, the bound `k s < 4 + m` by `k s < K`;
`single_strip_renewal_lintegral` is replaced by `lintegral_arrEvent`; `measurable_pi_lambda _` is
replaced by `Measurable.of_eval` (deprecated alias); the projections `h.1` of a membership in a
product set are written `(Set.mem_prod.mp h).1` (Mathlib v4.36.0 has `Set` as a structure);
`haveI` is replaced by `have`; the names of the two theorems, two docstrings and the line breaks
are new.
-/
import TSPConstant.Upper.Strip
import TSPConstant.OKeefe.Upper.PoissonSuperposition

/-!
# The strips of the unit square and the renewal model

Owned by WP-U4 (BLUEPRINT.md Section 4.3, row `Upper/{Superposition,Coupling}`): the passage from
the renewal model of one strip (`WP_U3.stripMeasure`, Lemma 9.2 `ub:lem:strip` in O'Keefe's form)
to uniform points of the unit square, generalised from O'Keefe's fixed strip height `11/5` and
layout `4 + m` (`PoissonRenewal` Section 4, `PoissonSuperposition` Section 3) to any `StripGrid`.
The file has no frozen declaration; all declarations are in the namespace `TSPConstant.WP_U4`.

The unit square is cut into `M` strips of height `1/M`. The strip `s` is the image of the strip
`[0, M h] × [0, h)` of the renewal model under `(x, y) ↦ (x/(M h), (s + y/h)/M)` (`unitPt`), so a
strip of the renewal model with unit point density carries `M h²` points of the square on average.

* `gapLaw_Ioi`, `lintegral_pi_withDensity`, `map_heightLaw`: the tail of a gap, the density of
  independent gaps, and the law of a height carried to strip `s`.
* `arrEvent`, `arrPts`: exactly the vertices `1, ..., k` of the strip lie in `(0, M h]`, and these
  `k` arrivals as points of the unit square.
* `lintegral_arrEvent`: **the renewal identity of one strip**: on `arrEvent`, a symmetric function
  of the arrivals has the integral `P(Poisson(M h²) = k) M^k ∫ F` over `k` independent points of
  Lebesgue measure on strip `s` (given the count, the arrivals are uniform on the strip, the
  property of the Poisson process that Lemma 9.2 uses).
* `lintegral_multiStrip`, `multiStrip_hist_sum`: the same for `M` independent strips, and the
  identity between `r` uniform points of the unit square with a given histogram of strips,
  weighted by `P(Poisson(M² h²) = r)`, and the arrivals of `M` independent strips (the
  superposition of the strips; O'Keefe's substitute for the Poisson process of Section 9.8).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant

namespace WP_U4

noncomputable section

open BHHBounds (Pt euclidDist)
open WP_U3 (stripMeasure stripPoint extR)

/-! ## The laws of a gap and of a height -/

theorem gapLaw_eq_withDensity (G : StripGrid) :
    G.gapLaw = volume.withDensity (exponentialPDF G.h) := rfl

theorem measurable_gapDensity (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-- The tail of a gap: `P(g > a) = e^{-h a}` for `a ≥ 0`. -/
theorem gapLaw_Ioi (G : StripGrid) {a : ℝ} (ha : 0 ≤ a) :
    G.gapLaw (Ioi a) = ENNReal.ofReal (Real.exp (-(G.h * a))) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have hac : G.gapLaw ≪ volume := withDensity_absolutelyContinuous _ _
  have h0 : G.gapLaw {a} = 0 := hac Real.volume_singleton
  have hIci : G.gapLaw (Ici a) = G.gapLaw (Ioi a) := by
    rw [← Ioi_union_left, measure_union (Set.disjoint_left.mpr fun x hx hx' => by
      rw [Set.mem_singleton_iff] at hx'
      rw [hx', Set.mem_Ioi] at hx
      exact lt_irrefl a hx) (measurableSet_singleton a), h0, add_zero]
  rw [← hIci, ← (WP_U1.moments_Ici G ha).1, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `∫⁻ f d(ν^k) = ∫⁻ (∏ ρ(e_i)) f(e) de` for `ν = volume.withDensity ρ` (the step `hgen` of
O'Keefe's `single_strip_renewal_lintegral`, for any density). -/
theorem lintegral_pi_withDensity {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    [SigmaFinite (volume.withDensity ρ)] :
    ∀ (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ e, f e ∂(Measure.pi fun _ : Fin k => volume.withDensity ρ) =
        ∫⁻ e, (∏ i, ρ (e i)) * f e := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have heq : (Measure.pi fun _ : Fin 0 => volume.withDensity ρ) =
        (volume : Measure (Fin 0 → ℝ)) := by
      refine Measure.pi_eq fun s _ => ?_
      have hvol : (volume : Measure (Fin 0 → ℝ)) =
          Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [hvol, Measure.pi_pi]
      simp
    rw [heq]
  | succ n ih =>
    intro f hf
    have hmp1 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => volume.withDensity ρ) 0
    have hmp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    set sp := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hsp
    have hfs : Measurable (fun z : ℝ × (Fin n → ℝ) => f (sp.symm z)) :=
      hf.comp sp.symm.measurable
    have hprodm : Measurable (fun e : Fin (n + 1) → ℝ => (∏ i, ρ (e i)) * f e) :=
      (Finset.measurable_prod _ fun i _ => hρ.comp (measurable_pi_apply i)).mul hf
    have hprods : Measurable (fun z : ℝ × (Fin n → ℝ) =>
        (∏ i, ρ (sp.symm z i)) * f (sp.symm z)) := hprodm.comp sp.symm.measurable
    rw [← hmp1.symm.lintegral_comp hf, lintegral_prod _ hfs.aemeasurable,
      ← hmp2.symm.lintegral_comp hprodm]
    change _ = ∫⁻ z, (∏ i, ρ (sp.symm z i)) * f (sp.symm z) ∂((volume : Measure ℝ).prod
      (volume : Measure (Fin n → ℝ)))
    rw [lintegral_prod _ hprods.aemeasurable]
    have hstep : ∀ x : ℝ, ∫⁻ y, f (sp.symm (x, y))
        ∂(Measure.pi fun _ : Fin n => volume.withDensity ρ) =
          ∫⁻ y, (∏ i, ρ (y i)) * f (sp.symm (x, y)) := fun x =>
      ih _ (hf.comp (sp.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    simp_rw [hstep]
    have hin : Measurable (fun x : ℝ => ∫⁻ y : Fin n → ℝ, (∏ i, ρ (y i)) * f (sp.symm (x, y))) :=
      Measurable.lintegral_prod_right' (f := fun z : ℝ × (Fin n → ℝ) =>
        (∏ i, ρ (z.2 i)) * f (sp.symm z))
        ((Finset.measurable_prod _ fun i _ =>
          hρ.comp ((measurable_pi_apply i).comp measurable_snd)).mul hfs)
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hin]
    refine lintegral_congr fun x => ?_
    have hm : Measurable (fun y : Fin n → ℝ => (∏ i, ρ (y i)) * f (sp.symm (x, y))) :=
      (Finset.measurable_prod _ fun i _ => hρ.comp (measurable_pi_apply i)).mul
        (hf.comp (sp.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    rw [Pi.mul_apply, ← lintegral_const_mul _ hm]
    refine lintegral_congr fun y => ?_
    have h0 : sp.symm (x, y) 0 = x := by simp [sp]
    have hs : ∀ i : Fin n, sp.symm (x, y) i.succ = y i := fun i => by simp [sp]
    rw [Fin.prod_univ_succ, h0]
    simp_rw [hs]
    ring

/-- The law of a height, carried to strip `s` of the unit square by `y ↦ (s + y/h)/M`, is `M`
times Lebesgue measure on `(s/M, (s+1)/M]`. -/
theorem map_heightLaw (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) :
    G.heightLaw.map (fun y : ℝ => ((s : ℝ) + y / G.h) / M) =
      (M : ℝ≥0∞) • volume.restrict (Ioc ((s : ℝ) / M) (((s : ℝ) + 1) / M)) := by
  have hh := G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 < 1 / (G.h * M) := by positivity
  have hf : (fun y : ℝ => ((s : ℝ) + y / G.h) / M) =
      (fun x => x + (s : ℝ) / M) ∘ (fun y => 1 / (G.h * M) * y) := by
    funext y
    simp only [Function.comp]
    field_simp
    ring
  have hmap : (volume : Measure ℝ).map (fun y : ℝ => ((s : ℝ) + y / G.h) / M) =
      ENNReal.ofReal (G.h * M) • volume := by
    rw [hf, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      Real.map_volume_mul_left hc0.ne', Measure.map_smul _ (measurable_add_const _).aemeasurable,
      map_add_right_eq_self, abs_of_pos (inv_pos.mpr hc0), one_div, inv_inv]
  have hemb : MeasurableEmbedding (fun y : ℝ => ((s : ℝ) + y / G.h) / M) := by
    rw [hf]
    exact (measurableEmbedding_addRight _).comp (measurableEmbedding_mulLeft₀ hc0.ne')
  have hpre : (fun y : ℝ => ((s : ℝ) + y / G.h) / M) ⁻¹' Ico ((s : ℝ) / M) (((s : ℝ) + 1) / M) =
      Ico 0 G.h := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ico]
    rw [div_le_div_iff_of_pos_right hMr, div_lt_div_iff_of_pos_right hMr]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have : 0 ≤ y / G.h := by linarith
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hh)
      · have : y / G.h < 1 := by linarith
        rwa [div_lt_one hh] at this
    · rintro ⟨h1, h2⟩
      refine ⟨by have := div_nonneg h1 hh.le; linarith, ?_⟩
      have : y / G.h < 1 := (div_lt_one hh).mpr h2
      linarith
  unfold StripGrid.heightLaw
  rw [ProbabilityTheory.cond, Real.volume_Ico, sub_zero,
    Measure.map_smul _ hemb.measurable.aemeasurable, ← hpre, ← hemb.restrict_map, hmap,
    Measure.restrict_smul, smul_smul, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hh, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), ← mul_assoc,
    inv_mul_cancel₀ hh.ne', one_mul, ENNReal.ofReal_natCast]

/-! ## One strip: the arrivals in a strip of the unit square -/

/-- The point of the unit square of the vertex `i` of strip `s` among `M` strips of height `1/M`:
the strip `[0, M h] × [0, h)` is scaled by `1/(M h)` and moved up by `s/M`. -/
def unitPt (G : StripGrid) (M : ℕ) (s : Fin M) {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ))
    (i : ℕ) : Pt :=
  ((stripPoint p i).1 / (M * G.h), ((s : ℝ) + (stripPoint p i).2 / G.h) / M)

/-- Exactly the vertices `1, ..., k` of the strip lie in `(0, M h]`: the first `k + 1` gaps are
positive and `X_k ≤ M h < X_{k+1}` (O'Keefe's `stripArrivalEvent`). -/
def arrEvent (G : StripGrid) (M K k : ℕ) : Set ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) :=
  {p | (∀ l : Fin K, l.val ≤ k → 0 < p.1 l) ∧ (stripPoint p k).1 ≤ M * G.h ∧
    M * G.h < (stripPoint p (k + 1)).1}

/-- The `k` arrivals of strip `s` as points of the unit square (O'Keefe's `stripArrPts`). -/
def arrPts (G : StripGrid) (M : ℕ) (s : Fin M) {K : ℕ} (k : ℕ)
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : Fin k → Pt :=
  fun i => unitPt G M s p (i.val + 1)

theorem continuous_unitPt (G : StripGrid) (M : ℕ) (s : Fin M) (K i : ℕ) :
    Continuous fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => unitPt G M s p i := by
  have h := WP_U3.continuous_stripPoint (K := K) i
  unfold unitPt
  fun_prop

theorem measurable_arrPts (G : StripGrid) (M : ℕ) (s : Fin M) (K k : ℕ) :
    Measurable (arrPts G M s (K := K) k) :=
  Measurable.of_eval fun i => (continuous_unitPt G M s K (i.val + 1)).measurable

theorem measurableSet_arrEvent (G : StripGrid) (M K k : ℕ) :
    MeasurableSet (arrEvent G M K k) := by
  have h1 : MeasurableSet {p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) |
      ∀ l : Fin K, l.val ≤ k → 0 < p.1 l} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => (MeasurableSet.const _).imp
      (measurableSet_lt measurable_const ((measurable_pi_apply l).comp measurable_fst))
  have hc := fun j => (WP_U3.continuous_stripPoint (K := K) j).fst.measurable
  unfold arrEvent
  simp_rw [Set.ofPred_and]
  exact h1.inter ((measurableSet_le (hc k) measurable_const).inter
    (measurableSet_lt measurable_const (hc (k + 1))))

/-- The first coordinate of the vertex `j ≤ K` as a sum over `Fin j`. -/
theorem stripPoint_fst_eq {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) {j : ℕ} (hj : j ≤ K) :
    (stripPoint p j).1 = ∑ i : Fin j, p.1 ⟨i.val, by omega⟩ := by
  change ∑ l ∈ range j, extR p.1 l = _
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => WP_U3.extR_of_lt _ _

theorem sum_range_succ_eq_sum_ite {k : ℕ} (f : ℕ → ℝ) (i : Fin k) :
    ∑ l ∈ range (i.val + 1), f l = ∑ j : Fin k, if j ≤ i then f j else 0 := by
  have h1 : ∀ j : Fin k, (if j ≤ i then f j else 0) = (fun l => if l ≤ i.val then f l else 0) j :=
    fun j => by simp only [Fin.le_iff_val_le_val]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range (fun l =>
    if l ≤ i.val then f l else 0) k, ← Finset.sum_filter]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  have := i.isLt
  omega

/-- The event of the first `k + 1` gaps of `k` arrivals in `(0, T]`. -/
def gapEvent (k : ℕ) (T : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {E | (∀ i, 0 < E i) ∧ ∑ i : Fin k, E i.castSucc ≤ T ∧ T < ∑ i, E i}

theorem measurableSet_gapEvent (k : ℕ) (T : ℝ) : MeasurableSet (gapEvent k T) := by
  unfold gapEvent
  simp_rw [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (by fun_prop)))

/-- The heights of the arrivals in the unit square. -/
def mapY (G : StripGrid) (M : ℕ) (s : Fin M) {k : ℕ} (Y : Fin k → ℝ) : Fin k → ℝ :=
  fun i => ((s : ℝ) + Y i / G.h) / M

theorem measurable_mapY (G : StripGrid) (M : ℕ) (s : Fin M) (k : ℕ) :
    Measurable (mapY G M s (k := k)) :=
  Measurable.of_eval fun i => by unfold mapY; fun_prop

/-- Step 1 of the renewal identity: the arrivals depend on the first `k + 1` gaps and the heights
`1, ..., k` only. -/
theorem lintegral_arrEvent_eq_proj (G : StripGrid) {M K k : ℕ} (hk : k < K) (s : Fin M)
    (F : (Fin k → Pt) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p in arrEvent G M K k, F (arrPts G M s k p) ∂(stripMeasure G K) =
      ∫⁻ q, (gapEvent k (M * G.h)).indicator (fun E => F (fun i =>
          (BHHBounds.Upper.partialSumsDiv k (M * G.h) (fun j => E j.castSucc) i,
            mapY G M s q.2 i))) q.1
        ∂((Measure.pi fun _ : Fin (k + 1) => G.gapLaw).prod
          (Measure.pi fun _ : Fin k => G.heightLaw)) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  let embE : Fin (k + 1) ↪ Fin K := ⟨fun i => ⟨i.val, by omega⟩, fun a b hab => by
    simpa [Fin.ext_iff] using hab⟩
  let embY : Fin k ↪ Fin (K + 1) := ⟨fun i => ⟨i.val + 1, by omega⟩, fun a b hab => by
    simpa [Fin.ext_iff] using hab⟩
  have hmp : MeasurePreserving (Prod.map (fun g : Fin K → ℝ => fun i => g (embE i))
      (fun y : Fin (K + 1) → ℝ => fun i => y (embY i))) (stripMeasure G K)
      ((Measure.pi fun _ : Fin (k + 1) => G.gapLaw).prod
        (Measure.pi fun _ : Fin k => G.heightLaw)) :=
    (BHHBounds.Upper.measurePreserving_pi_emb_gen (fun _ => G.gapLaw) embE).prod
      (BHHBounds.Upper.measurePreserving_pi_emb_gen (fun _ => G.heightLaw) embY)
  have hGm : Measurable (fun q : (Fin (k + 1) → ℝ) × (Fin k → ℝ) =>
      (gapEvent k (M * G.h)).indicator (fun E => F (fun i =>
          (BHHBounds.Upper.partialSumsDiv k (M * G.h) (fun j => E j.castSucc) i,
            mapY G M s q.2 i))) q.1) := by
    have hpair : Measurable (fun q : (Fin (k + 1) → ℝ) × (Fin k → ℝ) => F (fun i =>
        (BHHBounds.Upper.partialSumsDiv k (M * G.h) (fun j => q.1 j.castSucc) i,
          mapY G M s q.2 i))) := by
      refine hF.comp (Measurable.of_eval fun i => Measurable.prodMk ?_ ?_)
      · exact ((measurable_pi_apply i).comp (BHHBounds.Upper.measurable_partialSumsDiv k _)).comp
          (Measurable.of_eval fun j => (measurable_pi_apply j.castSucc).comp measurable_fst)
      · exact ((measurable_pi_apply i).comp (measurable_mapY G M s k)).comp measurable_snd
    have h2 := hpair.indicator ((measurableSet_gapEvent k (M * G.h)).prod MeasurableSet.univ)
    convert h2 using 1
    funext q
    by_cases hq : q.1 ∈ gapEvent k (M * G.h)
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ q.2))]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem fun h => hq (Set.mem_prod.mp h).1]
  rw [← lintegral_indicator (measurableSet_arrEvent G M K k), ← hmp.lintegral_comp hGm]
  refine lintegral_congr fun p => ?_
  have hX : ∀ j (hj : j ≤ k + 1), (stripPoint p j).1 = ∑ i : Fin j, p.1 ⟨i.val, by omega⟩ :=
    fun j hj => stripPoint_fst_eq p (by omega)
  have hmem : p ∈ arrEvent G M K k ↔ (fun i => p.1 (embE i)) ∈ gapEvent k (M * G.h) := by
    simp only [arrEvent, gapEvent, Set.mem_ofPred_eq, hX k (by omega), hX (k + 1) le_rfl]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i => h1 _ (Nat.lt_succ_iff.mp i.isLt), h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun l hl => h1 ⟨l.val, by omega⟩, h2, h3⟩
  simp only [Prod.map_fst, Prod.map_snd]
  by_cases hp : p ∈ arrEvent G M K k
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mp hp)]
    congr 1
    funext i
    have hlt : i.val + 1 < K + 1 := by omega
    unfold arrPts unitPt mapY BHHBounds.Upper.partialSumsDiv
    refine Prod.ext ?_ ?_
    · simp only
      congr 1
      rw [show (stripPoint p (i.val + 1)).1 = ∑ l ∈ range (i.val + 1), extR p.1 l from rfl,
        sum_range_succ_eq_sum_ite (extR p.1) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [WP_U3.extR_of_lt _ (by omega : j.val < K)]
        rfl
      · rfl
    · simp only
      rw [show (stripPoint p (i.val + 1)).2 = extR p.2 (i.val + 1) from rfl,
        WP_U3.extR_of_lt _ hlt]
      rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mpr hp)]

theorem splitLast_last {k : ℕ} (x : ℝ) (v : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm (x, v)
      (Fin.last k) = x := by
  simp

theorem splitLast_castSucc {k : ℕ} (x : ℝ) (v : Fin k → ℝ) (i : Fin k) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm (x, v)
      i.castSucc = v i := by
  have hcast : i.castSucc = (Fin.last k).succAbove i := (congrFun Fin.succAbove_last i).symm
  rw [hcast]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Step 2 of the renewal identity: for `k + 1` independent gaps of rate `h`, the event of exactly
`k` arrivals in `(0, T]` and the arrival times `X_i / T` give the factor `e^{-hT} (hT)^k` and the
ordered simplex (the order statistics of a Poisson process). -/
theorem lintegral_gapEvent (G : StripGrid) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (φ : (Fin k → ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ E, (gapEvent k T).indicator
        (fun E => φ (BHHBounds.Upper.partialSumsDiv k T (fun j => E j.castSucc))) E
        ∂(Measure.pi fun _ : Fin (k + 1) => G.gapLaw) =
      ENNReal.ofReal (Real.exp (-(G.h * T)) * (G.h * T) ^ k) *
        ∫⁻ t in BHHBounds.Upper.orderedSimplex k, φ t := by
  have hh := G.h_pos
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have hmpS := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => G.gapLaw) (Fin.last k)
  set splitE := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k) with hsp
  have hpsd := BHHBounds.Upper.measurable_partialSumsDiv k T
  have hΦ : Measurable (fun E : Fin (k + 1) → ℝ => (gapEvent k T).indicator
      (fun E => φ (BHHBounds.Upper.partialSumsDiv k T (fun j => E j.castSucc))) E) :=
    (hφ.comp (hpsd.comp (Measurable.of_eval fun j => measurable_pi_apply j.castSucc))).indicator
      (measurableSet_gapEvent k T)
  have hΦs : Measurable (fun z : ℝ × (Fin k → ℝ) => (gapEvent k T).indicator
      (fun E => φ (BHHBounds.Upper.partialSumsDiv k T (fun j => E j.castSucc))) (splitE.symm z)) :=
    hΦ.comp splitE.symm.measurable
  rw [← hmpS.symm.lintegral_comp hΦ, lintegral_prod_symm _ hΦs.aemeasurable]
  -- the last gap
  have hinner : ∀ e : Fin k → ℝ,
      ∫⁻ x, (gapEvent k T).indicator
        (fun E => φ (BHHBounds.Upper.partialSumsDiv k T (fun j => E j.castSucc)))
          (splitE.symm (x, e)) ∂G.gapLaw =
      (BHHBounds.Upper.gapSimplex k T).indicator (fun e =>
        ENNReal.ofReal (Real.exp (-(G.h * (T - ∑ i, e i)))) *
          φ (BHHBounds.Upper.partialSumsDiv k T e)) e := by
    intro e
    have hc : ∀ x : ℝ, (fun j => splitE.symm (x, e) j.castSucc) = e := fun x =>
      funext fun j => splitLast_castSucc x e j
    have hsum : ∀ x : ℝ, ∑ i, splitE.symm (x, e) i = ∑ i, e i + x := fun x => by
      rw [Fin.sum_univ_castSucc]
      simp only [splitE, splitLast_castSucc, splitLast_last]
    by_cases he : e ∈ BHHBounds.Upper.gapSimplex k T
    · rw [Set.indicator_of_mem he]
      have hS : 0 ≤ T - ∑ i, e i := sub_nonneg.mpr he.2
      have hcongr : ∀ x : ℝ, (gapEvent k T).indicator
          (fun E => φ (BHHBounds.Upper.partialSumsDiv k T (fun j => E j.castSucc)))
            (splitE.symm (x, e)) =
          (Ioi (T - ∑ i, e i)).indicator (fun _ => φ (BHHBounds.Upper.partialSumsDiv k T e)) x := by
        intro x
        have hiff : splitE.symm (x, e) ∈ gapEvent k T ↔ x ∈ Ioi (T - ∑ i, e i) := by
          simp only [gapEvent, Set.mem_ofPred_eq, Set.mem_Ioi, hsum, Fin.forall_fin_succ',
            splitE, splitLast_castSucc, splitLast_last]
          constructor
          · rintro ⟨_, _, h3⟩
            linarith
          · intro hx
            exact ⟨⟨he.1, by linarith⟩, he.2, by linarith⟩
        by_cases hx : x ∈ Ioi (T - ∑ i, e i)
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx, hc]
        · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
      simp_rw [hcongr]
      rw [lintegral_indicator_const measurableSet_Ioi, gapLaw_Ioi G hS, mul_comm]
    · rw [Set.indicator_of_notMem he]
      have hzero : ∀ x : ℝ, splitE.symm (x, e) ∉ gapEvent k T := by
        intro x hm
        apply he
        simp only [gapEvent, Set.mem_ofPred_eq, Fin.forall_fin_succ', splitE,
          splitLast_castSucc] at hm
        exact ⟨hm.1.1, hm.2.1⟩
      simp [Set.indicator_of_notMem (hzero _)]
  simp_rw [hinner]
  -- the density of the other gaps
  have hρ := measurable_gapDensity G.h
  have hmin : Measurable ((BHHBounds.Upper.gapSimplex k T).indicator (fun e =>
        ENNReal.ofReal (Real.exp (-(G.h * (T - ∑ i, e i)))) *
          φ (BHHBounds.Upper.partialSumsDiv k T e))) :=
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (by fun_prop))).mul (hφ.comp hpsd)).indicator
      (BHHBounds.Upper.measurableSet_gapSimplex k T)
  have : SigmaFinite (volume.withDensity (exponentialPDF G.h)) := by
    rw [← gapLaw_eq_withDensity]
    infer_instance
  rw [gapLaw_eq_withDensity, lintegral_pi_withDensity hρ k _ hmin]
  have hcancel : ∀ e : Fin k → ℝ, (∏ i, exponentialPDF G.h (e i)) *
      (BHHBounds.Upper.gapSimplex k T).indicator (fun e =>
        ENNReal.ofReal (Real.exp (-(G.h * (T - ∑ i, e i)))) *
          φ (BHHBounds.Upper.partialSumsDiv k T e)) e =
      ENNReal.ofReal (G.h ^ k * Real.exp (-(G.h * T))) *
        (BHHBounds.Upper.gapSimplex k T).indicator
          (fun e => φ (BHHBounds.Upper.partialSumsDiv k T e)) e := by
    intro e
    by_cases he : e ∈ BHHBounds.Upper.gapSimplex k T
    · rw [Set.indicator_of_mem he, Set.indicator_of_mem he, ← mul_assoc]
      congr 1
      have h1 : ∀ i, exponentialPDF G.h (e i) = ENNReal.ofReal (G.h * Real.exp (-(G.h * e i))) :=
        fun i => exponentialPDF_of_nonneg (he.1 i).le
      simp_rw [h1]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by positivity)]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, mul_assoc, ← Real.exp_add]
      congr 2
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he, mul_zero, mul_zero]
  simp_rw [hcancel]
  have hind : Measurable ((BHHBounds.Upper.gapSimplex k T).indicator
      (fun e => φ (BHHBounds.Upper.partialSumsDiv k T e))) :=
    (hφ.comp hpsd).indicator (BHHBounds.Upper.measurableSet_gapSimplex k T)
  rw [lintegral_const_mul _ hind,
    lintegral_indicator (BHHBounds.Upper.measurableSet_gapSimplex k T),
    BHHBounds.Upper.lintegral_gapSimplex_eq_orderedSimplex k hT φ hφ, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- Step 3 of the renewal identity: the heights carried to strip `s` of the unit square, and the
`k!` orderings of the arrival times. -/
theorem lintegral_orderedSimplex_heights (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M)
    (k : ℕ) (F : (Fin k → Pt) → ℝ≥0∞) (hF : Measurable F)
    (hFsym : ∀ σ : Equiv.Perm (Fin k), ∀ x, F (x ∘ σ) = F x) :
    ∫⁻ t in BHHBounds.Upper.orderedSimplex k,
        ∫⁻ Y, F (fun i => (t i, mapY G M s Y i)) ∂(Measure.pi fun _ : Fin k => G.heightLaw) =
      ENNReal.ofReal ((M : ℝ) ^ k / k.factorial) *
        ∫⁻ x, F x ∂(Measure.pi fun _ : Fin k => BHHBounds.Upper.stripBoxMeasure M s) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hFtY : Measurable (fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
      F (fun i => (q.1 i, mapY G M s q.2 i))) :=
    hF.comp (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      (((measurable_pi_apply i).comp (measurable_mapY G M s k)).comp measurable_snd))
  set H : (Fin k → ℝ) → ℝ≥0∞ := fun t => ∫⁻ Y, F (fun i => (t i, mapY G M s Y i))
    ∂(Measure.pi fun _ : Fin k => G.heightLaw) with hH
  have hHm : Measurable H := hFtY.lintegral_prod_right'
  have hHsym : ∀ σ : Equiv.Perm (Fin k), ∀ t, H (t ∘ σ) = H t := by
    intro σ t
    have hmpσ : MeasurePreserving (fun Y : Fin k → ℝ => fun i => Y (σ i))
        (Measure.pi fun _ : Fin k => G.heightLaw) (Measure.pi fun _ : Fin k => G.heightLaw) :=
      BHHBounds.Upper.measurePreserving_pi_equiv σ (fun _ => G.heightLaw)
    have hm : Measurable (fun Y : Fin k → ℝ => F (fun i => (t (σ i), mapY G M s Y i))) :=
      hFtY.comp (measurable_const.prodMk measurable_id)
    simp only [hH, Function.comp]
    rw [← hmpσ.lintegral_comp hm]
    refine lintegral_congr fun Y => ?_
    have heq : (fun i => (t (σ i), mapY G M s (fun j => Y (σ j)) i)) =
        (fun i => (t i, mapY G M s Y i)) ∘ σ := by
      funext i
      rfl
    rw [heq, hFsym σ]
  -- the heights
  set νs : Measure ℝ := volume.restrict (Ioc ((s : ℝ) / M) (((s : ℝ) + 1) / M)) with hνs
  have hνfin : IsFiniteMeasure νs := by
    constructor
    rw [hνs, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure ((M : ℝ≥0∞) • νs) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) (measure_lt_top _ _)
  have hfm : Measurable (fun y : ℝ => ((s : ℝ) + y / G.h) / M) := by fun_prop
  have hmapf : G.heightLaw.map (fun y : ℝ => ((s : ℝ) + y / G.h) / M) = (M : ℝ≥0∞) • νs :=
    map_heightLaw G hM s
  have : ∀ _ : Fin k, SigmaFinite (G.heightLaw.map (fun y : ℝ => ((s : ℝ) + y / G.h) / M)) :=
    fun _ => by rw [hmapf]; infer_instance
  have hpi_map : (Measure.pi fun _ : Fin k => G.heightLaw).map (mapY G M s (k := k)) =
      ((M : ℝ≥0∞) ^ k) • Measure.pi (fun _ : Fin k => νs) := by
    have h1 : (Measure.pi fun _ : Fin k => G.heightLaw).map (mapY G M s (k := k)) =
        Measure.pi (fun _ : Fin k => G.heightLaw.map (fun y : ℝ => ((s : ℝ) + y / G.h) / M)) :=
      Measure.pi_map_pi (f := fun _ => fun y : ℝ => ((s : ℝ) + y / G.h) / M)
        (fun _ => hfm.aemeasurable)
    rw [h1, hmapf]
    refine Measure.pi_eq fun A _ => ?_
    rw [smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hHeq : ∀ t, H t = ((M : ℝ≥0∞) ^ k) *
      ∫⁻ y, F (fun i => (t i, y i)) ∂(Measure.pi fun _ : Fin k => νs) := by
    intro t
    have hm : Measurable (fun y : Fin k → ℝ => F (fun i => (t i, y i))) :=
      hF.comp (Measurable.of_eval fun i => measurable_const.prodMk (measurable_pi_apply i))
    simp only [hH]
    rw [← lintegral_map hm (measurable_mapY G M s k), hpi_map, lintegral_smul_measure,
      smul_eq_mul]
  -- the orderings and the pairing of the coordinates
  have hfact : ((k.factorial : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsym := BHHBounds.Upper.lintegral_orderedSimplex_mul_factorial k H hHm hHsym
  have hord : ∫⁻ t in BHHBounds.Upper.orderedSimplex k, H t =
      ((k.factorial : ℝ≥0∞))⁻¹ * ∫⁻ t in Set.univ.pi (fun _ : Fin k => Ioc (0 : ℝ) 1), H t := by
    rw [← hsym, ← mul_assoc, ENNReal.inv_mul_cancel hfact (ENNReal.natCast_ne_top _), one_mul]
  change ∫⁻ t in BHHBounds.Upper.orderedSimplex k, H t = _
  rw [hord]
  simp_rw [hHeq]
  have hm2 : Measurable (fun t : Fin k → ℝ =>
      ∫⁻ y, F (fun i => (t i, y i)) ∂(Measure.pi fun _ : Fin k => νs)) :=
    Measurable.lintegral_prod_right' (f := fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
      F (fun i => (q.1 i, q.2 i)))
      (hF.comp (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  rw [lintegral_const_mul _ hm2]
  have hvol : (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ => volume := rfl
  rw [hvol, Measure.restrict_pi_pi]
  have hFp : Measurable (fun q : (Fin k → ℝ) × (Fin k → ℝ) => F (fun i => (q.1 i, q.2 i))) :=
    hF.comp (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  rw [← lintegral_prod _ hFp.aemeasurable]
  have hIoc : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmpP := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
    (fun _ => volume.restrict (Ioc (0 : ℝ) 1)) (fun _ => νs)).symm
  have hcomp : ∫⁻ q, F (fun i => (q.1 i, q.2 i))
      ∂((Measure.pi fun _ : Fin k => volume.restrict (Ioc (0 : ℝ) 1)).prod
        (Measure.pi fun _ : Fin k => νs)) =
      ∫⁻ x, F x ∂(Measure.pi fun _ : Fin k => BHHBounds.Upper.stripBoxMeasure M s) := by
    rw [show (Measure.pi fun _ : Fin k => BHHBounds.Upper.stripBoxMeasure M s) =
      Measure.pi fun _ : Fin k => (volume.restrict (Ioc (0 : ℝ) 1)).prod νs from rfl,
      ← hmpP.lintegral_comp hF]
    rfl
  rw [hcomp, ← mul_assoc, ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_pow (Nat.cast_nonneg M),
    ← ENNReal.ofReal_natCast (k.factorial),
    ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos k),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_mul_inv,
    mul_comm ((M : ℝ) ^ k)]

theorem measurable_projIntegrand (G : StripGrid) (M : ℕ) (s : Fin M) (k : ℕ)
    (F : (Fin k → Pt) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun q : (Fin (k + 1) → ℝ) × (Fin k → ℝ) =>
      (gapEvent k (M * G.h)).indicator (fun E => F (fun i =>
          (BHHBounds.Upper.partialSumsDiv k (M * G.h) (fun j => E j.castSucc) i,
            mapY G M s q.2 i))) q.1) := by
  have hpair : Measurable (fun q : (Fin (k + 1) → ℝ) × (Fin k → ℝ) => F (fun i =>
      (BHHBounds.Upper.partialSumsDiv k (M * G.h) (fun j => q.1 j.castSucc) i,
        mapY G M s q.2 i))) := by
    refine hF.comp (Measurable.of_eval fun i => Measurable.prodMk ?_ ?_)
    · exact ((measurable_pi_apply i).comp (BHHBounds.Upper.measurable_partialSumsDiv k _)).comp
        (Measurable.of_eval fun j => (measurable_pi_apply j.castSucc).comp measurable_fst)
    · exact ((measurable_pi_apply i).comp (measurable_mapY G M s k)).comp measurable_snd
  have h2 := hpair.indicator ((measurableSet_gapEvent k (M * G.h)).prod MeasurableSet.univ)
  convert h2 using 1
  funext q
  by_cases hq : q.1 ∈ gapEvent k (M * G.h)
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ q.2))]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem fun h => hq (Set.mem_prod.mp h).1]

/-- **The renewal identity of one strip** (O'Keefe's `single_strip_renewal_lintegral`, for the
strip model of `Upper/Strip` with gaps of rate `h` and heights in `[0, h)`): on the event of
exactly `k` arrivals in `(0, M h]`, a symmetric function of the `k` arrivals carried to strip `s`
of the unit square has the integral `P(Poisson(M h²) = k) M^k ∫ F` over `k` independent points of
Lebesgue measure on the strip. This replaces the Poisson process of Lemma 9.2 (`ub:lem:strip`):
given the count, the arrivals are uniform on the strip. -/
theorem lintegral_arrEvent (G : StripGrid) {M : ℕ} (hM : 0 < M) {K k : ℕ} (hk : k < K)
    (s : Fin M) (F : (Fin k → Pt) → ℝ≥0∞) (hF : Measurable F)
    (hFsym : ∀ σ : Equiv.Perm (Fin k), ∀ x, F (x ∘ σ) = F x) :
    ∫⁻ p in arrEvent G M K k, F (arrPts G M s k p) ∂(stripMeasure G K) =
      ENNReal.ofReal (BHHBounds.Upper.poissonProb (M * G.h ^ 2) k * (M : ℝ) ^ k) *
        ∫⁻ x, F x ∂(Measure.pi fun _ : Fin k => BHHBounds.Upper.stripBoxMeasure M s) := by
  have hh := G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hT : (0 : ℝ) < M * G.h := by positivity
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  rw [lintegral_arrEvent_eq_proj G hk s F hF,
    lintegral_prod_symm _ (measurable_projIntegrand G M s k F hF).aemeasurable]
  have hstep : ∀ Y : Fin k → ℝ, ∫⁻ E, (gapEvent k (M * G.h)).indicator (fun E => F (fun i =>
        (BHHBounds.Upper.partialSumsDiv k (M * G.h) (fun j => E j.castSucc) i,
          mapY G M s Y i))) E ∂(Measure.pi fun _ : Fin (k + 1) => G.gapLaw) =
      ENNReal.ofReal (Real.exp (-(G.h * (M * G.h))) * (G.h * (M * G.h)) ^ k) *
        ∫⁻ t in BHHBounds.Upper.orderedSimplex k, F (fun i => (t i, mapY G M s Y i)) := by
    intro Y
    have hφ : Measurable (fun t : Fin k → ℝ => F (fun i => (t i, mapY G M s Y i))) :=
      hF.comp (Measurable.of_eval fun i => (measurable_pi_apply i).prodMk measurable_const)
    exact lintegral_gapEvent G hT k (fun t => F (fun i => (t i, mapY G M s Y i))) hφ
  simp_rw [hstep]
  have hFtY : Measurable (fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
      F (fun i => (q.2 i, mapY G M s q.1 i))) :=
    hF.comp (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk
      (((measurable_pi_apply i).comp (measurable_mapY G M s k)).comp measurable_fst))
  have hmo : Measurable (fun Y : Fin k → ℝ =>
      ∫⁻ t in BHHBounds.Upper.orderedSimplex k, F (fun i => (t i, mapY G M s Y i))) :=
    hFtY.lintegral_prod_right'
  rw [lintegral_const_mul _ hmo, lintegral_lintegral_swap hFtY.aemeasurable,
    lintegral_orderedSimplex_heights G hM s k F hF hFsym, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold BHHBounds.Upper.poissonProb
  rw [show G.h * (M * G.h) = M * G.h ^ 2 by ring]
  ring

/-! ## All strips -/

/-- `Sum.elim` carries the product of `Measure.pi μ₁` and `Measure.pi μ₂` to
`Measure.pi (Sum.elim μ₁ μ₂)` (O'Keefe's `measurePreserving_pi_sum`). -/
lemma measurePreserving_pi_sum {α : Type*} [MeasurableSpace α] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (μ₁ : ι₁ → Measure α) (μ₂ : ι₂ → Measure α)
    [∀ i, IsFiniteMeasure (μ₁ i)] [∀ j, IsFiniteMeasure (μ₂ j)] :
    MeasurePreserving (fun p : (ι₁ → α) × (ι₂ → α) => Sum.elim p.1 p.2)
      ((Measure.pi μ₁).prod (Measure.pi μ₂))
      (Measure.pi (Sum.elim μ₁ μ₂)) := by
  have hmeas : Measurable (fun p : (ι₁ → α) × (ι₂ → α) => Sum.elim p.1 p.2) := by
    refine Measurable.of_eval fun x => ?_
    cases x with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have : ∀ x : ι₁ ⊕ ι₂, IsFiniteMeasure (Sum.elim μ₁ μ₂ x) := fun x => by
    cases x with
    | inl i => simpa using (inferInstance : IsFiniteMeasure (μ₁ i))
    | inr j => simpa using (inferInstance : IsFiniteMeasure (μ₂ j))
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hA)]
  have hpre : (fun p : (ι₁ → α) × (ι₂ → α) => Sum.elim p.1 p.2) ⁻¹' Set.pi Set.univ A =
      (Set.pi Set.univ fun i => A (Sum.inl i)) ×ˢ (Set.pi Set.univ fun j => A (Sum.inr j)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    exact ⟨fun h => ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩,
           fun ⟨h1, h2⟩ x => by cases x with | inl i => exact h1 i | inr j => exact h2 j⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  rfl

/-- The renewal identity of `n` independent strips with the indices `stripIdx` and the counts `k`
(O'Keefe's `multi_strip_renewal_gen`), by induction on `n` from `lintegral_arrEvent`: the
arrivals of all strips, numbered by `e`, have the joint law of `k s` independent points of
Lebesgue measure on each strip `stripIdx s`, with the weight `∏ P(Poisson(M h²) = k s) M^r`. -/
theorem lintegral_multiStrip (G : StripGrid) {M : ℕ} (hM : 0 < M) (K : ℕ) :
    ∀ (n : ℕ) (stripIdx : Fin n → Fin M) (k : Fin n → ℕ) (_hk : ∀ s, k s < K)
      (r : ℕ) (e : (Σ s : Fin n, Fin (k s)) ≃ Fin r)
      (F : (Fin r → ℝ × ℝ) → ℝ≥0∞), Measurable F →
      (∀ σ : Equiv.Perm (Fin r), ∀ x, F (x ∘ σ) = F x) →
      ∫⁻ ω in Set.pi Set.univ (fun s : Fin n => arrEvent G M K (k s)),
        F (fun i => arrPts G M (stripIdx (e.symm i).1) (k (e.symm i).1) (ω (e.symm i).1) (e.symm
            i).2)
          ∂(Measure.pi fun _ : Fin n => stripMeasure G K) =
      ENNReal.ofReal ((∏ s : Fin n,
          BHHBounds.Upper.poissonProb ((M : ℝ) * G.h ^ 2) (k s)) * (M : ℝ) ^ r) *
        ∫⁻ x : (Σ s : Fin n, Fin (k s)) → ℝ × ℝ, F (x ∘ e.symm)
          ∂(Measure.pi fun p : Σ s : Fin n,
              Fin (k s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx p.1))
  | 0, stripIdx, k, _, r, e, F, _, _ => by
    have hr0 : r = 0 := by
      have hcard := Fintype.card_congr e
      simpa using hcard.symm
    subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, mul_one, ENNReal.ofReal_one,
        one_mul]
    have hset : Set.pi Set.univ (fun s : Fin 0 => arrEvent G M K (k s)) = Set.univ := by
      ext ω; simp
    rw [hset, Measure.restrict_univ]
    have h1 : ∀ ω : Fin 0 → (Fin K → ℝ) × (Fin (K + 1) → ℝ),
        (fun i : Fin 0 => arrPts G M (stripIdx (e.symm i).1) (k (e.symm i).1) (ω (e.symm i).1)
            (e.symm i).2) =
          Fin.elim0 := fun _ => funext fun i => Fin.elim0 i
    have h2 : ∀ x : (Σ s : Fin 0, Fin (k s)) → ℝ × ℝ, (x ∘ e.symm) = Fin.elim0 :=
      fun _ => funext fun i => Fin.elim0 i
    simp_rw [h1, h2]
    rw [lintegral_const, lintegral_const]
    have hprob1 : (Measure.pi fun _ : Fin 0 => stripMeasure G K) Set.univ = 1 := measure_univ
    have hprob2 : (Measure.pi fun p : Σ s : Fin 0,
        Fin (k s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx p.1)) Set.univ = 1 := by
      rw [← Set.pi_univ, Measure.pi_pi]
      simp
    rw [hprob1, hprob2]
  | n' + 1, stripIdx, k, hk, r, e, F, hF, hFsym => by
    set μ : ℝ := (M : ℝ) * G.h ^ 2
    have hμ : 0 < μ := mul_pos (by exact_mod_cast hM) (pow_pos G.h_pos 2)
    let k0 : ℕ := k 0
    let k' : Fin n' → ℕ := fun s => k s.succ
    let stripIdx' : Fin n' → Fin M := fun s => stripIdx s.succ
    let r' : ℕ := ∑ s : Fin n', k' s
    have hr_eq : k0 + r' = r := by
      have hc := Fintype.card_congr e
      simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_succ] at hc
      exact hc
    let e' : (Σ s : Fin n', Fin (k' s)) ≃ Fin r' :=
      Fintype.equivFinOfCardEq (by simp [r'])
    -- Bijection `Fin k0 ⊕ (Σ s : Fin n', Fin (k' s)) ≃ Σ s : Fin (n' + 1), Fin (k s)`
    let sumEquiv : (Fin k0 ⊕ (Σ s : Fin n', Fin (k' s))) ≃ (Σ s : Fin (n' + 1), Fin (k s)) :=
      { toFun := Sum.elim (fun j => ⟨0, j⟩) (fun p => ⟨p.1.succ, p.2⟩)
        invFun := fun ⟨s, j⟩ =>
          Fin.cases (motive := fun s => Fin (k s) → Fin k0 ⊕ (Σ s : Fin n', Fin (k' s)))
            Sum.inl (fun s' j' => Sum.inr ⟨s', j'⟩) s j
        left_inv := fun x => by cases x <;> rfl
        right_inv := fun ⟨s, j⟩ => by revert j; refine Fin.cases (fun _ => rfl) (fun _ _ => rfl) s }
    -- Bijection `Fin k0 ⊕ Fin r' ≃ Fin r` via `sumEquiv` and `e`
    let splitR : (Fin k0 ⊕ Fin r') ≃ Fin r :=
      (Equiv.sumCongr (Equiv.refl (Fin k0)) e'.symm).trans (sumEquiv.trans e)
    -- Split `ω : Fin (n' + 1) → Ω_strip` into `(ω0, ω')` via `piFinSuccAbove 0`
    let sp := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n' + 1) => (Fin K → ℝ) × (Fin (K + 1) → ℝ)) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n' + 1) => stripMeasure G K) 0
    let A0 := arrEvent G M K (k 0)
    let A' := Set.pi Set.univ (fun s : Fin n' => arrEvent G M K (k' s))
    have hA0_meas : MeasurableSet A0 := measurableSet_arrEvent G M K (k 0)
    have hA'_meas : MeasurableSet A' := MeasurableSet.univ_pi fun s =>
      measurableSet_arrEvent G M K (k' s)
    have hA_full_meas : MeasurableSet (Set.pi Set.univ fun s : Fin (n' + 1) => arrEvent G M K (k
        s)) :=
      MeasurableSet.univ_pi fun s => measurableSet_arrEvent G M K (k s)
    let evalω (ω : Fin (n' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : Fin r → ℝ × ℝ :=
      fun i => arrPts G M (stripIdx (e.symm i).1) (k (e.symm i).1) (ω (e.symm i).1) (e.symm i).2
    have heval_meas : Measurable evalω := by
      refine Measurable.of_eval fun i => ?_
      exact ((measurable_pi_apply (e.symm i).2).comp (measurable_arrPts G M (stripIdx (e.symm i).1)
          K (k (e.symm i).1))).comp
        (measurable_pi_apply (e.symm i).1)
    -- Rewrite LHS by indicator and `sp`
    rw [← lintegral_indicator hA_full_meas]
    change (∫⁻ ω,
        (Set.pi Set.univ fun s : Fin (n' + 1) => arrEvent G M K (k s)).indicator (F ∘ evalω) ω
        ∂(Measure.pi fun _ : Fin (n' + 1) => stripMeasure G K)) = _
    rw [← hmp.symm.lintegral_comp ((hF.comp heval_meas).indicator hA_full_meas)]
    -- Rewrite the pulled-back integrand on `(ω0, ω')` using `splitR`
    let evalPair (x0 : Fin k0 → ℝ × ℝ) (x' : Fin r' → ℝ × ℝ) : Fin r → ℝ × ℝ :=
      (Sum.elim x0 x') ∘ splitR.symm
    let evalTail (ω' : Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : Fin r' → ℝ × ℝ :=
      fun i => arrPts G M (stripIdx' (e'.symm i).1) (k' (e'.symm i).1) (ω' (e'.symm i).1) (e'.symm
          i).2
    have hcongr_sp : ∀ p : ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) ×
        (Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ)),
        (Set.pi Set.univ fun s : Fin (n' + 1) => arrEvent G M K (k s)).indicator (F ∘ evalω)
            (sp.symm p) =
        (A0 ×ˢ A').indicator (fun p => F (evalPair (arrPts G M (stripIdx 0) k0 p.1) (evalTail p.2)))
            p := by
      intro ⟨ω0, ω'⟩
      have hmem : sp.symm (ω0,
          ω') ∈ Set.pi Set.univ (fun s : Fin (n' + 1) => arrEvent G M K (k s)) ↔
          (ω0, ω') ∈ A0 ×ˢ A' := by
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, A0, A', k',
            Fin.forall_fin_succ]
        simp [sp]
      by_cases hp : (ω0, ω') ∈ A0 ×ˢ A'
      · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem hp]
        dsimp only [Function.comp]; congr 1; funext i
        dsimp only [evalω, evalPair, evalTail, Function.comp]
        have hsplit : splitR.symm i = (Equiv.sumCongr (Equiv.refl (Fin k0)) e') (sumEquiv.symm
            (e.symm i)) := by
          simp [splitR]
        rw [hsplit]
        cases hq : e.symm i with
        | mk s j =>
          revert j hq
          refine Fin.cases (fun j _ => ?_) (fun s' j _ => ?_) s
          · simp [sumEquiv, sp, k0]
          · simp only [sumEquiv, k', stripIdx', Equiv.coe_fn_symm_mk, Fin.cases_succ,
              Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
            have h1 : sp.symm (ω0, ω') s'.succ = ω' s' := by simp [sp]
            rw [h1]
            have hp : e'.symm (e' ⟨s', j⟩) = ⟨s', j⟩ := e'.symm_apply_apply ⟨s', j⟩
            generalize e'.symm (e' ⟨s', j⟩) = p at hp ⊢
            subst hp; rfl
      · rw [Set.indicator_of_notMem (mt hmem.mp hp), Set.indicator_of_notMem hp]
    have hmeas_rhs_sp : Measurable ((A0 ×ˢ A').indicator
        (fun p : ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) × (Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) =>
          F (evalPair (arrPts G M (stripIdx 0) k0 p.1) (evalTail p.2)))) := by
      refine Measurable.indicator ?_ (hA0_meas.prod hA'_meas)
      refine hF.comp (Measurable.of_eval fun i => ?_)
      dsimp only [evalPair, Function.comp]
      cases hsi : splitR.symm i with
      | inl j =>
        simp only [Sum.elim_inl]
        exact ((measurable_pi_apply j).comp (measurable_arrPts G M (stripIdx 0) K k0)).comp
            measurable_fst
      | inr j =>
        simp only [Sum.elim_inr, evalTail]
        exact ((measurable_pi_apply (e'.symm j).2).comp
          (measurable_arrPts G M (stripIdx' (e'.symm j).1) K (k' (e'.symm j).1))).comp
          ((measurable_pi_apply (e'.symm j).1).comp measurable_snd)
    have hcongr_fn : (fun p => (Set.pi Set.univ fun s : Fin (n' + 1) => arrEvent G M K (k
        s)).indicator
        (F ∘ evalω) (sp.symm p)) =
        (A0 ×ˢ A').indicator (fun p => F (evalPair (arrPts G M (stripIdx 0) k0 p.1) (evalTail
            p.2))) :=
      funext hcongr_sp
    rw [hcongr_fn, MeasureTheory.lintegral_prod_symm _ hmeas_rhs_sp.aemeasurable]
    -- Inner integral over `ω0` using `single_strip_renewal_lintegral`.
    have hinner0 : ∀ ω' : Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ),
        ∫⁻ ω0,
            (A0 ×ˢ A').indicator (fun p => F (evalPair (arrPts G M (stripIdx 0) k0 p.1) (evalTail
                p.2))) (ω0, ω')
          ∂(stripMeasure G K) =
        ENNReal.ofReal (BHHBounds.Upper.poissonProb μ k0 * (M : ℝ) ^ k0) *
          A'.indicator (fun ω' =>
            ∫⁻ x0 : Fin k0 → ℝ × ℝ, F (evalPair x0 (evalTail ω'))
              ∂(Measure.pi fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))) ω' :=
                  by
      intro ω'
      by_cases hω' : ω' ∈ A'
      · rw [Set.indicator_of_mem hω']
        have hcongr0 : (fun ω0 => (A0 ×ˢ A').indicator
            (fun p => F (evalPair (arrPts G M (stripIdx 0) k0 p.1) (evalTail p.2))) (ω0, ω')) =
            A0.indicator (fun ω0 => F (evalPair (arrPts G M (stripIdx 0) k0 ω0) (evalTail ω'))) :=
                by
          funext ω0
          by_cases h0 : ω0 ∈ A0
          · have hp : (ω0, ω') ∈ A0 ×ˢ A' := ⟨h0, hω'⟩
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem h0]
          · rw [Set.indicator_of_notMem (fun h => h0 (Set.mem_prod.mp h).1),
              Set.indicator_of_notMem h0]
        rw [hcongr0, lintegral_indicator hA0_meas]
        have hF0_meas : Measurable (fun x0 : Fin k0 → ℝ × ℝ => F (evalPair x0 (evalTail ω'))) := by
          refine hF.comp (Measurable.of_eval fun i => ?_)
          dsimp only [evalPair]
          cases hsi : splitR.symm i with
          | inl j => simp only [hsi, Function.comp, Sum.elim_inl]; exact measurable_pi_apply j
          | inr j => simp only [hsi, Function.comp, Sum.elim_inr]; exact measurable_const
        have hF0_sym : ∀ σ : Equiv.Perm (Fin k0), ∀ x0,
            F (evalPair (x0 ∘ σ) (evalTail ω')) = F (evalPair x0 (evalTail ω')) := by
          intro σ x0
          let σ_full : Equiv.Perm (Fin r) :=
            (splitR.symm.trans (Equiv.sumCongr σ (Equiv.refl (Fin r')))).trans splitR
          have heq : evalPair (x0 ∘ σ) (evalTail ω') = (evalPair x0 (evalTail ω')) ∘ σ_full := by
            funext i
            dsimp only [evalPair, σ_full, Function.comp, Equiv.trans_apply, Equiv.symm_apply_apply]
            cases hsi : splitR.symm i <;> simp
          rw [heq, hFsym σ_full]
        exact lintegral_arrEvent G hM (hk 0) (stripIdx 0) _ hF0_meas hF0_sym
      · rw [Set.indicator_of_notMem hω', mul_zero]
        have h0 : ∀ ω0, (ω0, ω') ∉ A0 ×ˢ A' := fun _ h => hω' h.2
        simp [Set.indicator_of_notMem (h0 _)]
    simp_rw [hinner0]
    have hmeas_x0ω' : Measurable (fun p : (Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) × (Fin k0 → ℝ ×
        ℝ) =>
        A'.indicator (fun ω' => F (evalPair p.2 (evalTail ω'))) p.1) := by
      have hm1 : Measurable (fun p : (Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) × (Fin k0 → ℝ ×
          ℝ) =>
          F (evalPair p.2 (evalTail p.1))) := by
        refine hF.comp (Measurable.of_eval fun i => ?_)
        dsimp only [evalPair, Function.comp]
        cases hsi : splitR.symm i with
        | inl j =>
          simp only [Sum.elim_inl]
          exact (measurable_pi_apply j).comp measurable_snd
        | inr j =>
          simp only [Sum.elim_inr, evalTail]
          exact ((measurable_pi_apply (e'.symm j).2).comp
            (measurable_arrPts G M (stripIdx' (e'.symm j).1) K (k' (e'.symm j).1))).comp
            ((measurable_pi_apply (e'.symm j).1).comp measurable_fst)
      have hm2 := hm1.indicator (hA'_meas.prod MeasurableSet.univ)
      convert hm2 using 1
      funext ⟨ω', x0⟩
      by_cases h : ω' ∈ A'
      · have hp : (ω', x0) ∈ A' ×ˢ (Set.univ : Set (Fin k0 → ℝ × ℝ)) := ⟨h, Set.mem_univ _⟩
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hc => h (Set.mem_prod.mp hc).1)]
    have hmeas_outer : Measurable (A'.indicator fun ω' =>
        ∫⁻ x0 : Fin k0 → ℝ × ℝ, F (evalPair x0 (evalTail ω'))
          ∂(Measure.pi fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))) := by
      refine Measurable.indicator ?_ hA'_meas
      have hm1 : Measurable (fun p : (Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) × (Fin k0 → ℝ ×
          ℝ) =>
          F (evalPair p.2 (evalTail p.1))) := by
        refine hF.comp (Measurable.of_eval fun i => ?_)
        dsimp only [evalPair, Function.comp]
        cases hsi : splitR.symm i with
        | inl j =>
          simp only [Sum.elim_inl]
          exact (measurable_pi_apply j).comp measurable_snd
        | inr j =>
          simp only [Sum.elim_inr, evalTail]
          exact ((measurable_pi_apply (e'.symm j).2).comp
            (measurable_arrPts G M (stripIdx' (e'.symm j).1) K (k' (e'.symm j).1))).comp
            ((measurable_pi_apply (e'.symm j).1).comp measurable_fst)
      exact Measurable.lintegral_prod_right' hm1
    rw [lintegral_const_mul _ hmeas_outer]
    -- Move `A'.indicator` inside `∫⁻ x0` and swap `ω'` and `x0`.
    have hmove : ∀ ω' : Fin n' → (Fin K → ℝ) × (Fin (K + 1) → ℝ),
        A'.indicator (fun ω' => ∫⁻ x0 : Fin k0 → ℝ × ℝ, F (evalPair x0 (evalTail ω'))
          ∂(Measure.pi fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))) ω' =
        ∫⁻ x0 : Fin k0 → ℝ × ℝ, A'.indicator (fun ω' => F (evalPair x0 (evalTail ω'))) ω'
          ∂(Measure.pi fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0)) := by
      intro ω'
      by_cases h : ω' ∈ A'
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    simp_rw [hmove]
    rw [MeasureTheory.lintegral_lintegral_swap hmeas_x0ω'.aemeasurable]
    -- For each fixed `x0`, apply the induction hypothesis on `n'` strips.
    have hih_x0 : ∀ x0 : Fin k0 → ℝ × ℝ,
        ∫⁻ ω', A'.indicator (fun ω' => F (evalPair x0 (evalTail ω'))) ω'
          ∂(Measure.pi fun _ : Fin n' => stripMeasure G K) =
        ENNReal.ofReal ((∏ s : Fin n', BHHBounds.Upper.poissonProb μ (k' s)) * (M : ℝ) ^ r') *
          ∫⁻ x' : (Σ s : Fin n', Fin (k' s)) → ℝ × ℝ, F (evalPair x0 (x' ∘ e'.symm))
            ∂(Measure.pi fun p : Σ s : Fin n',
                Fin (k' s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx' p.1)) := by
      intro x0
      rw [lintegral_indicator hA'_meas]
      have hFx0_meas : Measurable (fun y : Fin r' → ℝ × ℝ => F (evalPair x0 y)) := by
        refine hF.comp (Measurable.of_eval fun i => ?_)
        dsimp only [evalPair]
        cases hsi : splitR.symm i with
        | inl j => simp only [hsi, Function.comp, Sum.elim_inl]; exact measurable_const
        | inr j => simp only [hsi, Function.comp, Sum.elim_inr]; exact measurable_pi_apply j
      have hFx0_sym : ∀ σ : Equiv.Perm (Fin r'), ∀ y,
          F (evalPair x0 (y ∘ σ)) = F (evalPair x0 y) := by
        intro σ y
        let σ_full : Equiv.Perm (Fin r) :=
          (splitR.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k0)) σ)).trans splitR
        have heq : evalPair x0 (y ∘ σ) = (evalPair x0 y) ∘ σ_full := by
          funext i
          dsimp only [evalPair, σ_full, Function.comp, Equiv.trans_apply, Equiv.symm_apply_apply]
          cases hsi : splitR.symm i <;> simp
        rw [heq, hFsym σ_full]
      exact lintegral_multiStrip G hM K n' stripIdx' k' (fun s => hk s.succ) r' e'
        (fun y => F (evalPair x0 y)) hFx0_meas hFx0_sym
    simp_rw [hih_x0]
    have hF_pair_meas : Measurable (fun p : (Fin k0 → ℝ × ℝ) × ((Σ s : Fin n',
        Fin (k' s)) → ℝ × ℝ) =>
        F (evalPair p.1 (p.2 ∘ e'.symm))) := by
      refine hF.comp (Measurable.of_eval fun i => ?_)
      dsimp only [evalPair, Function.comp]
      cases hsi : splitR.symm i with
      | inl j =>
        simp only [Sum.elim_inl]
        exact (measurable_pi_apply j).comp measurable_fst
      | inr j =>
        simp only [Sum.elim_inr]
        exact (measurable_pi_apply (e'.symm j)).comp measurable_snd
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hF_pair_meas)]
    rw [← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg (BHHBounds.Upper.poissonProb_nonneg (le_of_lt hμ) k0)
            (pow_nonneg (Nat.cast_nonneg M) k0))]
    have hconst : (BHHBounds.Upper.poissonProb μ k0 * (M : ℝ) ^ k0) *
        ((∏ s : Fin n', BHHBounds.Upper.poissonProb μ (k' s)) * (M : ℝ) ^ r') =
        (∏ s : Fin (n' + 1), BHHBounds.Upper.poissonProb μ (k s)) * (M : ℝ) ^ r := by
      rw [Fin.prod_univ_succ]
      have hpow : (M : ℝ) ^ k0 * (M : ℝ) ^ r' = (M : ℝ) ^ r := by rw [← pow_add, hr_eq]
      dsimp only [k0, k'] at hpow ⊢
      rw [← hpow]
      ring
    rw [hconst]
    congr 1
    -- Combine `(BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))^k0 × (Measure.pi
    -- BHHBounds.Upper.stripBoxMeasure')` via `measurePreserving_pi_sum` and `sumEquiv`.
    rw [← MeasureTheory.lintegral_prod _ hF_pair_meas.aemeasurable]
    have : ∀ x : Fin k0 ⊕ (Σ s : Fin n', Fin (k' s)),
        IsFiniteMeasure (Sum.elim (fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))
          (fun p : Σ s : Fin n',
              Fin (k' s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx' p.1)) x) := fun x => by
      cases x with
      | inl _ => simpa using (inferInstance : IsFiniteMeasure (BHHBounds.Upper.stripBoxMeasure M
          (stripIdx 0)))
      | inr p => simpa using (inferInstance : IsFiniteMeasure (BHHBounds.Upper.stripBoxMeasure M
          (stripIdx' p.1)))
    have hmp_sum := measurePreserving_pi_sum
      (fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))
      (fun p : Σ s : Fin n', Fin (k' s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx' p.1))
    have hmp_eqv := BHHBounds.Upper.measurePreserving_pi_equiv sumEquiv.symm
      (Sum.elim (fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))
        (fun p : Σ s : Fin n', Fin (k' s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx' p.1)))
    have hmeas_sig : (Measure.pi fun q : Σ s : Fin (n' + 1), Fin (k s) =>
          Sum.elim (fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0))
            (fun p : Σ s : Fin n',
                Fin (k' s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx' p.1)) (sumEquiv.symm q))
                    =
        (Measure.pi fun q : Σ s : Fin (n' + 1),
            Fin (k s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx q.1)) := by
      congr 1; funext ⟨s, j⟩
      revert j; refine Fin.cases (fun _ => rfl) (fun _ _ => rfl) s
    have hmp_comb : MeasurePreserving
        (fun p : (Fin k0 → ℝ × ℝ) × ((Σ s : Fin n', Fin (k' s)) → ℝ × ℝ) =>
          fun q : Σ s : Fin (n' + 1), Fin (k s) => Sum.elim p.1 p.2 (sumEquiv.symm q))
        ((Measure.pi fun _ : Fin k0 => BHHBounds.Upper.stripBoxMeasure M (stripIdx 0)).prod
          (Measure.pi fun p : Σ s : Fin n',
              Fin (k' s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx' p.1)))
        (Measure.pi fun q : Σ s : Fin (n' + 1),
            Fin (k s) => BHHBounds.Upper.stripBoxMeasure M (stripIdx q.1)) := by
      rw [← hmeas_sig]
      exact hmp_eqv.comp hmp_sum
    have hF_sig_meas : Measurable (fun x : (Σ s : Fin (n' + 1),
        Fin (k s)) → ℝ × ℝ => F (x ∘ e.symm)) :=
      hF.comp (Measurable.of_eval fun i => measurable_pi_apply (e.symm i))
    rw [← hmp_comb.lintegral_comp hF_sig_meas]
    apply lintegral_congr
    rintro ⟨x0, x'⟩
    congr 1; funext i
    dsimp only [evalPair, Function.comp]
    have hsplit : splitR.symm i = (Equiv.sumCongr (Equiv.refl (Fin k0)) e') (sumEquiv.symm (e.symm
        i)) := by
      simp [splitR]
    rw [hsplit]
    cases sumEquiv.symm (e.symm i) with
    | inl j => rfl
    | inr p => simp

/-- For any `M > 0`, `m`, `r`, and histogram
`k : Fin M → ℕ` with `∑ s, k s = r` and `∀ s, k s < K`, the Poisson-weighted sum of `∫⁻ F`
over all assignments `a : Fin r → Fin M` with `BHHBounds.Upper.hist a = k` equals the `M`-strip
    renewal integral
over `multiArrivalEvent`. -/
theorem multiStrip_hist_sum (G : StripGrid) {M : ℕ} (hM : 0 < M) (K r : ℕ)
    (k : Fin M → ℕ) (hk : ∀ s : Fin M, k s < K) (hr : ∑ s : Fin M, k s = r)
    (e : (Σ s : Fin M, Fin (k s)) ≃ Fin r)
    (F : (Fin r → ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hFsym : ∀ σ : Equiv.Perm (Fin r), ∀ x, F (x ∘ σ) = F x) :
    ENNReal.ofReal (BHHBounds.Upper.poissonProb ((M : ℝ) * ((M : ℝ) * G.h ^ 2)) r) *
      ∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => BHHBounds.Upper.hist a = k),
        ∫⁻ x : Fin r → ℝ × ℝ,
            F x ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure M (a i)) =
    ∫⁻ ω in Set.pi Set.univ (fun s : Fin M => arrEvent G M K (k s)),
      F (fun i => arrPts G M (e.symm i).1 (k (e.symm i).1) (ω (e.symm i).1) (e.symm i).2)
        ∂(Measure.pi fun _ : Fin M => stripMeasure G K) := by
  set μ : ℝ := (M : ℝ) * G.h ^ 2
  have hμ : 0 < μ := mul_pos (by exact_mod_cast hM) (pow_pos G.h_pos 2)
  -- Every `a` with `BHHBounds.Upper.hist a = k` yields the same integral.
  have ha_eq : ∀ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => BHHBounds.Upper.hist a = k),
      ∫⁻ x : Fin r → ℝ × ℝ,
          F x ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure M (a i)) =
        ∫⁻ y : (Σ s : Fin M, Fin (k s)) → ℝ × ℝ, F (y ∘ e.symm)
          ∂(Measure.pi fun p : Σ s : Fin M,
              Fin (k s) => BHHBounds.Upper.stripBoxMeasure M p.1) := by
    intro a ha
    have hha : BHHBounds.Upper.hist a = k := (Finset.mem_filter.mp ha).2
    -- Construct a bijection `e_a : (Σ s : Fin M, Fin (k s)) ≃ Fin r` with `a (e_a ⟨s, j⟩) = s`
    have hfib : ∀ s : Fin M, Fintype.card {i : Fin r // a i = s} = k s := fun s => by
      have hs := congrFun hha s
      dsimp only [BHHBounds.Upper.hist] at hs
      rw [← hs, Fintype.card_subtype]
    let e_fib (s : Fin M) : Fin (k s) ≃ {i : Fin r // a i = s} :=
      (Fintype.equivFinOfCardEq (hfib s)).symm
    let e_a : (Σ s : Fin M, Fin (k s)) ≃ Fin r :=
      (Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv a)
    have hea_prop : ∀ p : Σ s : Fin M, Fin (k s), a (e_a p) = p.1 := fun ⟨s, j⟩ => (e_fib s j).2
    have hmp := BHHBounds.Upper.measurePreserving_pi_equiv e_a (fun i : Fin r =>
        BHHBounds.Upper.stripBoxMeasure M (a i))
    have hmeas_eq : (Measure.pi fun p : Σ s : Fin M,
        Fin (k s) => BHHBounds.Upper.stripBoxMeasure M (a (e_a p))) =
        (Measure.pi fun p : Σ s : Fin M, Fin (k s) => BHHBounds.Upper.stripBoxMeasure M p.1) := by
      congr 1; funext p; rw [hea_prop p]
    rw [hmeas_eq] at hmp
    have hF_ea : Measurable (fun y : (Σ s : Fin M, Fin (k s)) → ℝ × ℝ => F (y ∘ e_a.symm)) :=
      hF.comp (Measurable.of_eval fun i => measurable_pi_apply (e_a.symm i))
    have hstep : ∫⁻ x : Fin r → ℝ × ℝ,
        F x ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure M (a i)) =
        ∫⁻ y : (Σ s : Fin M, Fin (k s)) → ℝ × ℝ, F (y ∘ e_a.symm)
          ∂(Measure.pi fun p : Σ s : Fin M,
              Fin (k s) => BHHBounds.Upper.stripBoxMeasure M p.1) := by
      rw [← hmp.lintegral_comp hF_ea]
      apply lintegral_congr; intro x
      congr 1; funext i; simp [Function.comp]
    rw [hstep]
    apply lintegral_congr; intro y
    let σ : Equiv.Perm (Fin r) := e.symm.trans e_a
    have hcomp : y ∘ e_a.symm = (y ∘ e.symm) ∘ σ.symm := by
      funext i; simp [σ, Function.comp]
    rw [hcomp, hFsym σ.symm]
  rw [Finset.sum_congr rfl ha_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hgen := lintegral_multiStrip G hM K M id k hk r e F hF hFsym
  dsimp only [id_eq] at hgen
  rw [hgen]
  congr 1
  -- Show `BHHBounds.Upper.poissonProb (M * μ) r * card = (∏ s,
  -- BHHBounds.Upper.poissonProb μ (k s)) * M^r`.
  rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (BHHBounds.Upper.poissonProb_nonneg (by positivity) r)]
  congr 1
  have hmult : ((Finset.univ.filter fun a : Fin r → Fin M => BHHBounds.Upper.hist a = k).card : ℝ) *
      ∏ s : Fin M, ((k s).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast BHHBounds.Upper.card_hist_mul_fact M r k hr
  have hprod_fact_ne : (∏ s : Fin M, ((k s).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k s))
  have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hcard_val : ((Finset.univ.filter fun a : Fin r → Fin M => BHHBounds.Upper.hist a = k).card :
      ℝ) =
      (r.factorial : ℝ) / ∏ s : Fin M, ((k s).factorial : ℝ) := by
    rw [eq_div_iff hprod_fact_ne]; exact hmult
  rw [hcard_val]
  unfold BHHBounds.Upper.poissonProb
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum, hr, mul_pow]
  dsimp only [μ]
  have hMexp : ((M : ℝ) * -((M : ℝ) * G.h ^ 2)) = -((M : ℝ) * ((M : ℝ) * G.h ^ 2)) := by ring
  rw [hMexp]
  field_simp

end

end WP_U4

end TSPConstant
