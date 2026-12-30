/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Basic

/-!
# Measurability of the terms of `cellVal` (stage S1, REVIEW_S0 finding 1, item (a))

Every integral in `cellVal` (`Limit/Gap2.lean`) is a Bochner integral, which is `0` for a function
that is not almost everywhere strongly measurable. This file proves that all integrands are
measurable, jointly in all their parameters:

* `atomLaw_apply_eq_tsum`: the atom law of a set of count vectors is the sum of the products of
  the Poisson masses of its points;
* `measurable_atomProb_param`: `x ↦ atomProb (S x) (O x) (E x)` is measurable when the sets
  `{(x, q) | q ∈ S x j}`, `{(x, q) | q ∈ O x}` and `{x | E x N}` are measurable; the atom areas are
  measurable in `x` by `measurable_measure_prodMk_left`;
* `measurable_pE23`, `measurable_pE123` (in `(p₁, p₂, p₃)`), `measurable_pBad23` (in
  `((p₁, p₂, p₃), x)`), `measurable_farTerm` (in `(p₁, p₂, p₃)`, the Bochner integral of a
  jointly measurable function is measurable in the parameter);
* `measurable_p1Avg_param`, `measurable_rho`, `measurable_cellIntegrand` and the measurability of
  the three parts `mainPart`, `bonusPart`, `farPart` of the integrand.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## The atom law as a sum over count vectors -/

open ProbabilityTheory in
/-- The Poisson mass of a set is measurable in the mean (`ℝ≥0∞` form). -/
theorem measurable_poisson_ennreal (s : Set ℕ) :
    Measurable fun A : ℝ => poissonMeasure A.toNNReal s := by
  have he : (fun A : ℝ => poissonMeasure A.toNNReal s) =
      fun A => ENNReal.ofReal ((poissonMeasure A.toNNReal s).toReal) :=
    funext fun A => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [he]
  exact ENNReal.measurable_ofReal.comp (measurable_poisson_toReal s)

open ProbabilityTheory in
/-- The atom law of a single count vector: the product of the Poisson masses. -/
theorem atomLaw_singleton {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (k : AtomIdx m → ℕ) :
    atomLaw S O {k} = ∏ I, poissonMeasure (area (vennAtom S O I.1)).toNNReal {k I} := by
  unfold atomLaw
  rw [← Set.univ_pi_singleton k, Measure.pi_pi]

open ProbabilityTheory in
/-- The atom law of a set of count vectors as a sum over its points. -/
theorem atomLaw_apply_eq_tsum {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt)
    (s : Set (AtomIdx m → ℕ)) :
    atomLaw S O s = ∑' k, s.indicator
      (fun k => ∏ I, poissonMeasure (area (vennAtom S O I.1)).toNNReal {k I}) k := by
  rw [← Measure.tsum_indicator_apply_singleton _ s (MeasurableSet.of_discrete)]
  congr 1
  funext k
  by_cases hk : k ∈ s
  · rw [indicator_of_mem hk, indicator_of_mem hk, atomLaw_singleton]
  · rw [indicator_of_notMem hk, indicator_of_notMem hk]

/-! ## Measurability of `atomProb` in parameters -/

/-- The set of `(x, q)` with `q` in the Venn atom `I` of `S x` outside `O x` is measurable. -/
theorem measurableSet_vennAtom_param {X : Type*} [MeasurableSpace X] {m : ℕ}
    (S : X → Fin m → Set Pt) (O : X → Set Pt)
    (hS : ∀ j, MeasurableSet {z : X × Pt | z.2 ∈ S z.1 j})
    (hO : MeasurableSet {z : X × Pt | z.2 ∈ O z.1}) (I : Finset (Fin m)) :
    MeasurableSet {z : X × Pt | z.2 ∈ vennAtom (S z.1) (O z.1) I} := by
  have he : {z : X × Pt | z.2 ∈ vennAtom (S z.1) (O z.1) I} =
      {z : X × Pt | z.2 ∈ O z.1}ᶜ ∩ ⋂ j, {z : X × Pt | z.2 ∈ S z.1 j ↔ j ∈ I} := by
    ext z
    simp [vennAtom]
  rw [he]
  refine hO.compl.inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j ∈ I
  · simp only [hj, iff_true]
    exact hS j
  · simp only [hj, iff_false]
    exact (hS j).compl

/-- The atom areas are measurable in the parameter. -/
theorem measurable_area_vennAtom_param {X : Type*} [MeasurableSpace X] {m : ℕ}
    (S : X → Fin m → Set Pt) (O : X → Set Pt)
    (hS : ∀ j, MeasurableSet {z : X × Pt | z.2 ∈ S z.1 j})
    (hO : MeasurableSet {z : X × Pt | z.2 ∈ O z.1}) (I : Finset (Fin m)) :
    Measurable fun x => area (vennAtom (S x) (O x) I) :=
  (measurable_measure_prodMk_left (measurableSet_vennAtom_param S O hS hO I)).ennreal_toReal

/-- **`atomProb` is measurable in parameters**: the sets of the discs, the set `O` and the event
may all depend measurably on `x`. -/
theorem measurable_atomProb_param {X : Type*} [MeasurableSpace X] {m : ℕ}
    (S : X → Fin m → Set Pt) (O : X → Set Pt) (E : X → (Fin m → ℕ) → Prop)
    (hS : ∀ j, MeasurableSet {z : X × Pt | z.2 ∈ S z.1 j})
    (hO : MeasurableSet {z : X × Pt | z.2 ∈ O z.1}) (hE : ∀ N, MeasurableSet {x | E x N}) :
    Measurable fun x => atomProb (S x) (O x) (E x) := by
  unfold atomProb
  refine Measurable.ennreal_toReal ?_
  simp_rw [atomLaw_apply_eq_tsum]
  refine Measurable.tsum fun k => ?_
  have he : (fun x => {k' : AtomIdx m → ℕ | E x (setCount k')}.indicator
      (fun k' => ∏ I, ProbabilityTheory.poissonMeasure
        (area (vennAtom (S x) (O x) I.1)).toNNReal {k' I}) k) =
      {x | E x (setCount k)}.indicator (fun x => ∏ I, ProbabilityTheory.poissonMeasure
        (area (vennAtom (S x) (O x) I.1)).toNNReal {k I}) := by
    funext x
    by_cases hx : E x (setCount k)
    · rw [indicator_of_mem (show k ∈ {k' | E x (setCount k')} from hx),
        indicator_of_mem (show x ∈ {x | E x (setCount k)} from hx)]
    · rw [indicator_of_notMem (show k ∉ {k' | E x (setCount k')} from hx),
        indicator_of_notMem (show x ∉ {x | E x (setCount k)} from hx)]
  rw [he]
  refine Measurable.indicator ?_ (hE _)
  exact Finset.measurable_prod _ fun I _ =>
    (measurable_poisson_ennreal {k I}).comp (measurable_area_vennAtom_param S O hS hO I.1)

/-! ## Discs and counts with parameters -/

/-- A disc condition with continuous centre, point and radius is a measurable set. -/
theorem measurableSet_dist_le {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f g : Y → Pt} {r : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : MeasurableSet {y | euclidDist (f y) (g y) ≤ r y} :=
  measurableSet_le (continuous_euclidDist.comp (hf.prodMk hg)).measurable hr.measurable

/-- `known` of a list of points that depend on the parameter. -/
theorem measurable_known_list {X : Type*} [MeasurableSpace X] (L : List (X → Pt))
    (S : X → Set Pt) (h : ∀ f ∈ L, MeasurableSet {x | f x ∈ S x}) :
    Measurable fun x => known (L.map fun f => f x) (S x) := by
  classical
  induction L with
  | nil => simp only [List.map_nil, known_nil]; exact measurable_const
  | cons a L ih =>
    have he : (fun x => known ((a :: L).map fun f => f x) (S x)) =
        fun x => known [a x] (S x) + known (L.map fun f => f x) (S x) :=
      funext fun x => by rw [List.map_cons, known_cons]
    rw [he]
    refine Measurable.add ?_ (ih fun f hf => h f (List.mem_cons_of_mem a hf))
    simp only [known_singleton]
    exact Measurable.ite (h a List.mem_cons_self) measurable_const measurable_const

/-- `{x | k ≤ N + g x}` and `{x | N + g x ≤ k}` for a measurable count `g`. -/
theorem measurableSet_le_add {X : Type*} [MeasurableSpace X] {g : X → ℕ} (hg : Measurable g)
    (k N : ℕ) : MeasurableSet {x | k ≤ N + g x} :=
  hg (MeasurableSet.of_discrete (s := {n : ℕ | k ≤ N + n}))

theorem measurableSet_add_le {X : Type*} [MeasurableSpace X] {g : X → ℕ} (hg : Measurable g)
    (k N : ℕ) : MeasurableSet {x | N + g x ≤ k} :=
  hg (MeasurableSet.of_discrete (s := {n : ℕ | N + n ≤ k}))

/-! ## The three probabilities of `cellVal` -/

/-- The parameter `(p₁, p₂, p₃)`. -/
abbrev P3 := Pt × Pt × Pt

theorem continuous_wR_param {Y : Type*} [TopologicalSpace Y] (κ c t : ℝ) {f g : Y → Pt}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => wR κ c t (nrm (f y)) (nrm (g y)) := by
  unfold wR
  exact (((continuous_nrm.comp hf).sub continuous_const).sub continuous_const).div_const _ |>.sub
    (continuous_nrm.comp hg)

/-- Membership of a point in a disc `cdisk (f y) (wR … (nrm (f y)) (nrm (g y)))`. -/
theorem measurableSet_mem_wdisk {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (κ c t : ℝ) {q f g : Y → Pt} (hq : Continuous q)
    (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {y | q y ∈ cdisk (f y) (wR κ c t (nrm (f y)) (nrm (g y)))} :=
  measurableSet_dist_le hq hf (continuous_wR_param κ c t hf hg)

/-- Membership of a point in `O = cdisk o (nrm (g y))`. -/
theorem measurableSet_mem_Odisk {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {q g : Y → Pt} (hq : Continuous q) (hg : Continuous g) :
    MeasurableSet {y | q y ∈ cdisk (0, 0) (nrm (g y))} :=
  measurableSet_dist_le hq continuous_const (continuous_nrm.comp hg)

/-- **`P(E₂E₃ | F)` is measurable in `(p₁, p₂, p₃)`.** -/
theorem measurable_pE23 (κ c t : ℝ) :
    Measurable fun P : P3 => pE23 κ c t P.1 P.2.1 P.2.2 := by
  have h2 : Continuous fun P : P3 => P.2.1 := continuous_fst.comp continuous_snd
  have h3 : Continuous fun P : P3 => P.2.2 := continuous_snd.comp continuous_snd
  have h1 : Continuous fun P : P3 => P.1 := continuous_fst
  have hk2 := measurable_known_list (X := P3) [fun _ => (0, 0), fun P => P.1, fun P => P.2.2]
    (fun P => cdisk P.2.1 (wR κ c t (nrm P.2.1) (nrm P.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h2 h3
      · exact measurableSet_mem_wdisk κ c t h1 h2 h3
      · exact measurableSet_mem_wdisk κ c t h3 h2 h3)
  have hk3 := measurable_known_list (X := P3) [fun _ => (0, 0), fun P => P.1, fun P => P.2.1]
    (fun P => cdisk P.2.2 (wR κ c t (nrm P.2.2) (nrm P.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h3 h3
      · exact measurableSet_mem_wdisk κ c t h1 h3 h3
      · exact measurableSet_mem_wdisk κ c t h2 h3 h3)
  refine measurable_atomProb_param (X := P3)
    (fun P => ![cdisk P.2.1 (wR κ c t (nrm P.2.1) (nrm P.2.2)),
      cdisk P.2.2 (wR κ c t (nrm P.2.2) (nrm P.2.2))])
    (fun P => cdisk (0, 0) (nrm P.2.2))
    (fun P N => 3 ≤ N 0 + known [(0, 0), P.1, P.2.2] (cdisk P.2.1 (wR κ c t (nrm P.2.1) (nrm P.2.2)))
      ∧ 3 ≤ N 1 + known [(0, 0), P.1, P.2.1] (cdisk P.2.2 (wR κ c t (nrm P.2.2) (nrm P.2.2))))
    ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h2.comp continuous_fst)
        (h3.comp continuous_fst)
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h3.comp continuous_fst)
        (h3.comp continuous_fst)
  · exact measurableSet_mem_Odisk continuous_snd (h3.comp continuous_fst)
  · intro N
    exact (measurableSet_le_add hk2 3 (N 0)).inter (measurableSet_le_add hk3 3 (N 1))

/-- **`P(E₁E₂E₃ | F)` is measurable in `(p₁, p₂, p₃)`.** -/
theorem measurable_pE123 (κ c t : ℝ) :
    Measurable fun P : P3 => pE123 κ c t P.1 P.2.1 P.2.2 := by
  have h2 : Continuous fun P : P3 => P.2.1 := continuous_fst.comp continuous_snd
  have h3 : Continuous fun P : P3 => P.2.2 := continuous_snd.comp continuous_snd
  have h1 : Continuous fun P : P3 => P.1 := continuous_fst
  have hk1 := measurable_known_list (X := P3) [fun _ => (0, 0), fun P => P.2.1, fun P => P.2.2]
    (fun P => cdisk P.1 (wR κ c t (nrm P.1) (nrm P.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h1 h3
      · exact measurableSet_mem_wdisk κ c t h2 h1 h3
      · exact measurableSet_mem_wdisk κ c t h3 h1 h3)
  have hk2 := measurable_known_list (X := P3) [fun _ => (0, 0), fun P => P.1, fun P => P.2.2]
    (fun P => cdisk P.2.1 (wR κ c t (nrm P.2.1) (nrm P.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h2 h3
      · exact measurableSet_mem_wdisk κ c t h1 h2 h3
      · exact measurableSet_mem_wdisk κ c t h3 h2 h3)
  have hk3 := measurable_known_list (X := P3) [fun _ => (0, 0), fun P => P.1, fun P => P.2.1]
    (fun P => cdisk P.2.2 (wR κ c t (nrm P.2.2) (nrm P.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h3 h3
      · exact measurableSet_mem_wdisk κ c t h1 h3 h3
      · exact measurableSet_mem_wdisk κ c t h2 h3 h3)
  refine measurable_atomProb_param (X := P3)
    (fun P => ![cdisk P.1 (wR κ c t (nrm P.1) (nrm P.2.2)),
      cdisk P.2.1 (wR κ c t (nrm P.2.1) (nrm P.2.2)),
      cdisk P.2.2 (wR κ c t (nrm P.2.2) (nrm P.2.2))])
    (fun P => cdisk (0, 0) (nrm P.2.2))
    (fun P N => 3 ≤ N 0 + known [(0, 0), P.2.1, P.2.2] (cdisk P.1 (wR κ c t (nrm P.1) (nrm P.2.2)))
      ∧ 3 ≤ N 1 + known [(0, 0), P.1, P.2.2] (cdisk P.2.1 (wR κ c t (nrm P.2.1) (nrm P.2.2)))
      ∧ 3 ≤ N 2 + known [(0, 0), P.1, P.2.1] (cdisk P.2.2 (wR κ c t (nrm P.2.2) (nrm P.2.2))))
    ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h1.comp continuous_fst)
        (h3.comp continuous_fst)
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h2.comp continuous_fst)
        (h3.comp continuous_fst)
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h3.comp continuous_fst)
        (h3.comp continuous_fst)
  · exact measurableSet_mem_Odisk continuous_snd (h3.comp continuous_fst)
  · intro N
    exact (measurableSet_le_add hk1 3 (N 0)).inter
      ((measurableSet_le_add hk2 3 (N 1)).inter (measurableSet_le_add hk3 3 (N 2)))

/-- The parameter `((p₁, p₂, p₃), x)` of the far term. -/
abbrev P4 := P3 × Pt

/-- **`P(x bad, E₂, E₃ | F, x)` is measurable in `((p₁, p₂, p₃), x)`.** -/
theorem measurable_pBad23 (κ c t : ℝ) :
    Measurable fun Q : P4 => pBad23 κ c t Q.1.1 Q.1.2.1 Q.1.2.2 Q.2 := by
  have h1 : Continuous fun Q : P4 => Q.1.1 := continuous_fst.comp continuous_fst
  have h2 : Continuous fun Q : P4 => Q.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have h3 : Continuous fun Q : P4 => Q.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hx : Continuous fun Q : P4 => Q.2 := continuous_snd
  have hkX := measurable_known_list (X := P4)
    [fun _ => (0, 0), fun Q => Q.1.1, fun Q => Q.1.2.1, fun Q => Q.1.2.2]
    (fun Q => cdisk Q.2 (wR κ c t (nrm Q.2) (nrm Q.1.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const hx h3
      · exact measurableSet_mem_wdisk κ c t h1 hx h3
      · exact measurableSet_mem_wdisk κ c t h2 hx h3
      · exact measurableSet_mem_wdisk κ c t h3 hx h3)
  have hk2 := measurable_known_list (X := P4)
    [fun _ => (0, 0), fun Q => Q.1.1, fun Q => Q.1.2.2, fun Q => Q.2]
    (fun Q => cdisk Q.1.2.1 (wR κ c t (nrm Q.1.2.1) (nrm Q.1.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h2 h3
      · exact measurableSet_mem_wdisk κ c t h1 h2 h3
      · exact measurableSet_mem_wdisk κ c t h3 h2 h3
      · exact measurableSet_mem_wdisk κ c t hx h2 h3)
  have hk3 := measurable_known_list (X := P4)
    [fun _ => (0, 0), fun Q => Q.1.1, fun Q => Q.1.2.1, fun Q => Q.2]
    (fun Q => cdisk Q.1.2.2 (wR κ c t (nrm Q.1.2.2) (nrm Q.1.2.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const h3 h3
      · exact measurableSet_mem_wdisk κ c t h1 h3 h3
      · exact measurableSet_mem_wdisk κ c t h2 h3 h3
      · exact measurableSet_mem_wdisk κ c t hx h3 h3)
  refine measurable_atomProb_param (X := P4)
    (fun Q => ![cdisk Q.2 (wR κ c t (nrm Q.2) (nrm Q.1.2.2)),
      cdisk Q.1.2.1 (wR κ c t (nrm Q.1.2.1) (nrm Q.1.2.2)),
      cdisk Q.1.2.2 (wR κ c t (nrm Q.1.2.2) (nrm Q.1.2.2))])
    (fun Q => cdisk (0, 0) (nrm Q.1.2.2))
    (fun Q N => N 0 + known [(0, 0), Q.1.1, Q.1.2.1, Q.1.2.2]
        (cdisk Q.2 (wR κ c t (nrm Q.2) (nrm Q.1.2.2))) ≤ 2
      ∧ 3 ≤ N 1 + known [(0, 0), Q.1.1, Q.1.2.2, Q.2]
        (cdisk Q.1.2.1 (wR κ c t (nrm Q.1.2.1) (nrm Q.1.2.2)))
      ∧ 3 ≤ N 2 + known [(0, 0), Q.1.1, Q.1.2.1, Q.2]
        (cdisk Q.1.2.2 (wR κ c t (nrm Q.1.2.2) (nrm Q.1.2.2))))
    ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact measurableSet_mem_wdisk κ c t continuous_snd (hx.comp continuous_fst)
        (h3.comp continuous_fst)
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h2.comp continuous_fst)
        (h3.comp continuous_fst)
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h3.comp continuous_fst)
        (h3.comp continuous_fst)
  · exact measurableSet_mem_Odisk continuous_snd (h3.comp continuous_fst)
  · intro N
    exact (measurableSet_add_le hkX 2 (N 0)).inter
      ((measurableSet_le_add hk2 3 (N 1)).inter (measurableSet_le_add hk3 3 (N 2)))

/-- **The far term is measurable in `(p₁, p₂, p₃)`** (the Bochner integral of a jointly measurable
function is measurable in the parameter, whether or not it is integrable). -/
theorem measurable_farTerm (κ c t : ℝ) :
    Measurable fun P : P3 => farTerm κ c t P.1 P.2.1 P.2.2 := by
  have hset : MeasurableSet {Q : P4 | nrm Q.1.2.2 < nrm Q.2} :=
    measurableSet_lt (continuous_nrm.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).measurable
      (continuous_nrm.comp continuous_snd).measurable
  have hF : StronglyMeasurable fun Q : P4 =>
      {Q : P4 | nrm Q.1.2.2 < nrm Q.2}.indicator
        (fun Q => pBad23 κ c t Q.1.1 Q.1.2.1 Q.1.2.2 Q.2) Q :=
    ((measurable_pBad23 κ c t).indicator hset).stronglyMeasurable
  have he : (fun P : P3 => farTerm κ c t P.1 P.2.1 P.2.2) = fun P => ∫ x,
      {Q : P4 | nrm Q.1.2.2 < nrm Q.2}.indicator
        (fun Q => pBad23 κ c t Q.1.1 Q.1.2.1 Q.1.2.2 Q.2) (P, x) := by
    funext P
    unfold farTerm
    rw [← integral_indicator (measurableSet_lt measurable_const continuous_nrm.measurable)]
    rfl
  rw [he]
  exact hF.integral_prod_right'.measurable

/-! ## The `p₁` average, the density and the integrand of `cellVal` -/

/-- The mean over `p₁` uniform on the open disc of radius `r y` of a jointly measurable function
is measurable in `y`. -/
theorem measurable_p1Avg_param {Y : Type*} [MeasurableSpace Y] {r : Y → ℝ} (hr : Measurable r)
    {h : Y → Pt → ℝ} (hh : Measurable fun z : Y × Pt => h z.1 z.2) :
    Measurable fun y => p1Avg (r y) (h y) := by
  have hset : MeasurableSet {z : Y × Pt | nrm z.2 < r z.1} :=
    measurableSet_lt (continuous_nrm.measurable.comp measurable_snd) (hr.comp measurable_fst)
  have hF : StronglyMeasurable fun z : Y × Pt =>
      {z : Y × Pt | nrm z.2 < r z.1}.indicator (fun z => h z.1 z.2) z :=
    (hh.indicator hset).stronglyMeasurable
  have he : (fun y => p1Avg (r y) (h y)) = fun y => (Real.pi * r y ^ 2)⁻¹ *
      ∫ p1, {z : Y × Pt | nrm z.2 < r z.1}.indicator (fun z => h z.1 z.2) (y, p1) := by
    funext y
    unfold p1Avg
    rw [← integral_indicator (measurableSet_lt continuous_nrm.measurable measurable_const)]
    rfl
  rw [he]
  exact ((measurable_const.mul (hr.pow_const 2)).inv).mul hF.integral_prod_right'.measurable

theorem continuous_pt2 : Continuous fun q : ℝ × ℝ × ℝ => pt2 q.1 q.2.1 q.2.2 := by
  unfold pt2
  fun_prop

theorem continuous_pt3 : Continuous fun q : ℝ × ℝ × ℝ => pt3 q.1 := by
  unfold pt3
  fun_prop

theorem measurableSet_rhoSupp :
    MeasurableSet {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < Real.pi} := by
  have h0 : Measurable fun q : ℝ × ℝ × ℝ => q.1 := measurable_fst
  have h1 : Measurable fun q : ℝ × ℝ × ℝ => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : ℝ × ℝ × ℝ => q.2.2 := measurable_snd.comp measurable_snd
  have hc0 : Measurable fun _ : ℝ × ℝ × ℝ => (0 : ℝ) := measurable_const
  have hcπ : Measurable fun _ : ℝ × ℝ × ℝ => Real.pi := measurable_const
  exact (measurableSet_lt hc0 h1).inter ((measurableSet_lt h1 h0).inter
    ((measurableSet_lt hc0 h2).inter (measurableSet_lt h2 hcπ)))

theorem measurable_rho : Measurable fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 := by
  unfold rho
  refine Measurable.ite measurableSet_rhoSupp ?_ measurable_const
  fun_prop

/-- The map `(q, p₁) ↦ (p₁, p₂(q), p₃(q))`. -/
theorem measurable_toP3 :
    Measurable fun z : (ℝ × ℝ × ℝ) × Pt => ((z.2, pt2 z.1.1 z.1.2.1 z.1.2.2, pt3 z.1.1) : P3) :=
  (continuous_snd.prodMk ((continuous_pt2.comp continuous_fst).prodMk
    (continuous_pt3.comp continuous_fst))).measurable

/-- A function `H (p₁, p₂, p₃)` measurable in the parameter gives a measurable `p₁` average in
the cell coordinates. -/
theorem measurable_p1Avg_cell {H : P3 → ℝ} (hH : Measurable H) :
    Measurable fun q : ℝ × ℝ × ℝ =>
      p1Avg (q.1 - q.2.1) fun p1 => H (p1, pt2 q.1 q.2.1 q.2.2, pt3 q.1) :=
  measurable_p1Avg_param (measurable_fst.sub (measurable_fst.comp measurable_snd))
    (hH.comp measurable_toP3)

/-- The main part `ρ · Ē[P(E₂E₃|F)]` of the integrand of `cellVal`. -/
def mainPart (κ c t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  rho q.1 q.2.1 q.2.2 * p1Avg (q.1 - q.2.1) fun p1 => pE23 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)

/-- The bonus part `ρ · Ē[P(E₁E₂E₃|F)]`. -/
def bonusPart (κ c t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  rho q.1 q.2.1 q.2.2 * p1Avg (q.1 - q.2.1) fun p1 =>
    pE123 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)

/-- The far part `ρ · Ē[E[N_far 1{E₂E₃} | F]]`. -/
def farPart (κ c t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  rho q.1 q.2.1 q.2.2 * p1Avg (q.1 - q.2.1) fun p1 =>
    farTerm κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)

theorem measurable_mainPart (κ c t : ℝ) : Measurable (mainPart κ c t) :=
  measurable_rho.mul (measurable_p1Avg_cell (measurable_pE23 κ c t))

theorem measurable_bonusPart (κ c t : ℝ) : Measurable (bonusPart κ c t) :=
  measurable_rho.mul (measurable_p1Avg_cell (measurable_pE123 κ c t))

theorem measurable_farPart (κ c t : ℝ) : Measurable (farPart κ c t) :=
  measurable_rho.mul (measurable_p1Avg_cell (measurable_farTerm κ c t))

/-- **The integrand of `cellVal` is measurable.** -/
theorem measurable_cellIntegrand (κ c t : ℝ) : Measurable (cellIntegrand κ c t) := by
  have hH : Measurable fun P : P3 => pE23 κ c t P.1 P.2.1 P.2.2 + pE123 κ c t P.1 P.2.1 P.2.2 -
      farTerm κ c t P.1 P.2.1 P.2.2 :=
    ((measurable_pE23 κ c t).add (measurable_pE123 κ c t)).sub (measurable_farTerm κ c t)
  exact measurable_rho.mul (measurable_p1Avg_cell hH)

end Gap2

end

end TSPConstantL2
