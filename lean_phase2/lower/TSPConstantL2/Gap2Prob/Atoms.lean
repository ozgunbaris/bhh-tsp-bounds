/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Integrable

/-!
# G5: the atom model (Lemma 3.5(a), (d) of the proof note; DESIGN Lemma 5; DESIGN_OVERLAP O0)

`atomLaw S O` (`Limit/Gap2.lean`) makes the counts of the Venn atoms of the sets `S j` outside `O`
independent Poisson variables with the atom areas as means; `setCount k j = #(S j \ O)` is the sum
of the counts of the atoms inside `S j`. This file proves the two marginal identities that the
closed forms of Lemma 3.5 need.

* Merging independent Poisson counts (`pi_poisson_map_sum`, `…_sum_two`, `…_sum_three`): under
  `Measure.pi fun i => Po(a i)`, a sum over a finite set of coordinates is Poisson with the summed
  mean, and sums over two or three disjoint sets are independent.
* Atom areas (`sum_toNNReal_area_vennAtom`, `iUnion_vennAtom_filter`): the atoms are pairwise
  disjoint, and the atoms selected by a condition on their index set cover exactly the points
  outside `O` whose membership pattern satisfies the condition.
* **G5(a)** `atomProb_setCount`: an event of one set count `N j` has the probability of the same
  event for a Poisson variable of mean `|S j \ O|`. So `{x bad}` and `E₁` have the closed forms
  `Q(k, A_x)` and `P(Poisson(A₁) ≥ 3 - k₁)` (`atomProb_le_two`, `atomProb_ge_three`).
* **G5(b)** `atomProb_drop_first`: an event of the counts `N 1`, `N 2` of the family `(Y, B₂, B₃)`
  has the probability of the same event of `N 0`, `N 1` in the family `(B₂, B₃)`: adding the set
  `Y` (the far disc `X` or the disc `B₁`) does not change the joint law of `#(B₂ \ O)`, `#(B₃ \ O)`.
  Both equal the probability of the event for `(Y_a + Y_λ, Y_b + Y_λ)` with independent Poisson
  `Y_a, Y_b, Y_λ` of means `|B₂ \ (B₃ ∪ O)|`, `|B₃ \ (B₂ ∪ O)|`, `|B₂ ∩ B₃ \ O|` (the variables of
  `J(m₂, m₃; a₂, a₃, U)` in Section 3.2 of the note).

The four statements `MargX`, `MargB23x`, `MargB1`, `MargB23p` of `Gap2/HarrisBounds.lean` follow
for discs (`Gap2Prob/Marg.lean`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Merging independent Poisson counts -/

theorem poissonMeasure_zero_eq_dirac : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [poissonMeasure_singleton, Measure.dirac_apply' _ (MeasurableSet.singleton n)]
  rcases n with _ | n
  · simp
  · have h : (0 : ℕ) ∉ ({n + 1} : Set ℕ) := by simp
    rw [indicator_of_notMem h]
    simp

section Merge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ≥0)

/-- The coordinates of the product of Poisson laws are independent. -/
theorem iIndepFun_coord :
    iIndepFun (fun i (k : ι → ℕ) => k i) (Measure.pi fun i => poissonMeasure (a i)) :=
  iIndepFun_pi (X := fun _ (n : ℕ) => n) fun _ => measurable_id.aemeasurable

/-- **A sum of independent Poisson counts is Poisson** with the summed mean. -/
theorem pi_poisson_map_sum (s : Finset ι) :
    (Measure.pi fun i => poissonMeasure (a i)).map (fun k : ι → ℕ => ∑ i ∈ s, k i) =
      poissonMeasure (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul, poissonMeasure_zero_eq_dirac]
  | insert i s hi ih =>
    have hind := (iIndepFun_coord a).indepFun_finsetSum_of_notMem
      (fun j => measurable_pi_apply j) hi
    have hfun : (fun k : ι → ℕ => ∑ j ∈ insert i s, k j) =
        (∑ j ∈ s, fun k : ι → ℕ => k j) + fun k => k i := by
      funext k
      rw [Finset.sum_insert hi, Pi.add_apply, Finset.sum_apply, add_comm]
    have hs : (∑ j ∈ s, fun k : ι → ℕ => k j) = fun k => ∑ j ∈ s, k j := by
      funext k
      rw [Finset.sum_apply]
    rw [hfun, hind.map_add_eq_map_conv_map (Measurable.of_discrete) (measurable_pi_apply i), hs, ih,
      (measurePreserving_eval _ i).map_eq, poissonMeasure_conv_poissonMeasure,
      Finset.sum_insert hi, add_comm]

/-- Sums over two disjoint sets of coordinates are independent. -/
theorem indepFun_sum_sum {s t : Finset ι} (hst : Disjoint s t) :
    IndepFun (fun k : ι → ℕ => ∑ i ∈ s, k i) (fun k : ι → ℕ => ∑ i ∈ t, k i)
      (Measure.pi fun i => poissonMeasure (a i)) := by
  have h := (iIndepFun_coord a).indepFun_finset s t hst fun i => measurable_pi_apply i
  have h2 := h.comp (φ := fun v : s → ℕ => ∑ i : s, v i) (ψ := fun v : t → ℕ => ∑ i : t, v i)
    Measurable.of_discrete Measurable.of_discrete
  have e1 : ((fun v : s → ℕ => ∑ i : s, v i) ∘ fun (k : ι → ℕ) (i : s) => k i) =
      fun k => ∑ i ∈ s, k i := by
    funext k
    simp only [Function.comp_apply]
    exact Finset.sum_coe_sort s fun i => k i
  have e2 : ((fun v : t → ℕ => ∑ i : t, v i) ∘ fun (k : ι → ℕ) (i : t) => k i) =
      fun k => ∑ i ∈ t, k i := by
    funext k
    simp only [Function.comp_apply]
    exact Finset.sum_coe_sort t fun i => k i
  rw [e1, e2] at h2
  exact h2

/-- **Sums over two disjoint sets of coordinates** have the product of two Poisson laws. -/
theorem pi_poisson_map_sum_two {s t : Finset ι} (hst : Disjoint s t) :
    (Measure.pi fun i => poissonMeasure (a i)).map
        (fun k : ι → ℕ => (∑ i ∈ s, k i, ∑ i ∈ t, k i)) =
      (poissonMeasure (∑ i ∈ s, a i)).prod (poissonMeasure (∑ i ∈ t, a i)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp (indepFun_sum_sum a hst), pi_poisson_map_sum,
    pi_poisson_map_sum]

/-- **Sums over three pairwise disjoint sets of coordinates** have the product of three Poisson
laws. -/
theorem pi_poisson_map_sum_three {s t u : Finset ι} (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) :
    (Measure.pi fun i => poissonMeasure (a i)).map
        (fun k : ι → ℕ => (∑ i ∈ s, k i, ∑ i ∈ t, k i, ∑ i ∈ u, k i)) =
      (poissonMeasure (∑ i ∈ s, a i)).prod
        ((poissonMeasure (∑ i ∈ t, a i)).prod (poissonMeasure (∑ i ∈ u, a i))) := by
  have hdis : Disjoint s (t ∪ u) := Finset.disjoint_union_right.mpr ⟨hst, hsu⟩
  have h := (iIndepFun_coord a).indepFun_finset s (t ∪ u) hdis fun i => measurable_pi_apply i
  have h2 := h.comp (φ := fun v : s → ℕ => ∑ i : s, v i)
    (ψ := fun v : (t ∪ u : Finset ι) → ℕ =>
      (∑ i : (t ∪ u : Finset ι), if (i : ι) ∈ t then v i else 0,
        ∑ i : (t ∪ u : Finset ι), if (i : ι) ∈ u then v i else 0))
    Measurable.of_discrete Measurable.of_discrete
  have e1 : ((fun v : s → ℕ => ∑ i : s, v i) ∘ fun (k : ι → ℕ) (i : s) => k i) =
      fun k => ∑ i ∈ s, k i := by
    funext k
    simp only [Function.comp_apply]
    exact Finset.sum_coe_sort s fun i => k i
  have hsub : ∀ (w : Finset ι), w ⊆ t ∪ u → ∀ k : ι → ℕ,
      (∑ i : (t ∪ u : Finset ι), if (i : ι) ∈ w then k i else 0) = ∑ i ∈ w, k i := by
    intro w hw k
    rw [Finset.sum_coe_sort (t ∪ u) fun i => if i ∈ w then k i else 0, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hw]
  have e2 : ((fun v : (t ∪ u : Finset ι) → ℕ =>
      (∑ i : (t ∪ u : Finset ι), if (i : ι) ∈ t then v i else 0,
        ∑ i : (t ∪ u : Finset ι), if (i : ι) ∈ u then v i else 0)) ∘
        fun (k : ι → ℕ) (i : (t ∪ u : Finset ι)) => k i) =
      fun k => (∑ i ∈ t, k i, ∑ i ∈ u, k i) := by
    funext k
    simp only [Function.comp_apply]
    rw [hsub t Finset.subset_union_left k, hsub u Finset.subset_union_right k]
  rw [e1, e2] at h2
  rw [(indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mp h2, pi_poisson_map_sum,
    pi_poisson_map_sum_two a htu]

end Merge

/-! ## Areas of unions of atoms -/

open Classical in
theorem mem_vennAtom_iff {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (I : Finset (Fin m)) (q : Pt) :
    q ∈ vennAtom S O I ↔ q ∉ O ∧ I = Finset.univ.filter fun j => q ∈ S j := by
  simp only [vennAtom, mem_ofPred_eq]
  constructor
  · rintro ⟨hO, h⟩
    refine ⟨hO, Finset.ext fun j => ?_⟩
    simp [h j]
  · rintro ⟨hO, h⟩
    refine ⟨hO, fun j => ?_⟩
    rw [h]
    simp

theorem measurableSet_vennAtom {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (I : Finset (Fin m)) :
    MeasurableSet (vennAtom S O I) := by
  have he : vennAtom S O I = Oᶜ ∩ ⋂ j, {q | q ∈ S j ↔ j ∈ I} := by
    ext q
    simp [vennAtom]
  rw [he]
  refine hO.compl.inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j ∈ I
  · simp only [hj, iff_true]; exact hS j
  · simp only [hj, iff_false]; exact (hS j).compl

theorem vennAtom_subset {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) {I : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ I) : vennAtom S O I ⊆ S j := fun _ hq => (hq.2 j).mpr hj

theorem volume_vennAtom_ne_top {m : ℕ} {S : Fin m → Set Pt} (O : Set Pt)
    (hfin : ∀ j, volume (S j) ≠ ∞) (I : AtomIdx m) : volume (vennAtom S O I.1) ≠ ∞ := by
  obtain ⟨j, hj⟩ := I.2
  exact ne_top_of_le_ne_top (hfin j) (measure_mono (vennAtom_subset S O hj))

theorem pairwiseDisjoint_vennAtom {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (s : Finset (AtomIdx m)) :
    (s : Set (AtomIdx m)).PairwiseDisjoint fun I => vennAtom S O I.1 := by
  intro I _ I' _ hII'
  refine Set.disjoint_left.mpr fun q hq hq' => hII' ?_
  rw [mem_vennAtom_iff] at hq hq'
  exact Subtype.ext (hq.2.trans hq'.2.symm)

open Classical in
/-- **The atoms selected by a condition on their index set** cover exactly the points outside `O`
whose membership pattern satisfies it. -/
theorem iUnion_vennAtom_filter {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt)
    (P : Finset (Fin m) → Prop) [DecidablePred P] (hP : ∀ I, P I → I.Nonempty) :
    (⋃ I ∈ Finset.univ.filter (fun I : AtomIdx m => P I.1), vennAtom S O I.1) =
      {q | q ∉ O ∧ P (Finset.univ.filter fun j => q ∈ S j)} := by
  ext q
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
    exists_prop]
  constructor
  · rintro ⟨I, hPI, hq⟩
    rw [mem_vennAtom_iff] at hq
    exact ⟨hq.1, hq.2 ▸ hPI⟩
  · rintro ⟨hO, hPq⟩
    refine ⟨⟨_, hP _ hPq⟩, hPq, ?_⟩
    rw [mem_vennAtom_iff]
    exact ⟨hO, rfl⟩

/-- **The means of a union of atoms add up**: the sum of the Poisson means of the atoms in `s` is
the area of their union. -/
theorem sum_toNNReal_area_vennAtom {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (hfin : ∀ j, volume (S j) ≠ ∞)
    (s : Finset (AtomIdx m)) {T : Set Pt} (hT : (⋃ I ∈ s, vennAtom S O I.1) = T) :
    ∑ I ∈ s, (area (vennAtom S O I.1)).toNNReal = (area T).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun I _ => area_nonneg _]
  congr 1
  rw [← hT, area, measure_biUnion_finset (pairwiseDisjoint_vennAtom S O s)
    fun I _ => measurableSet_vennAtom hS hO I.1,
    ENNReal.toReal_sum fun I _ => volume_vennAtom_ne_top O hfin I]
  rfl

/-! ## G5(a): one set count -/

theorem setCount_eq_sum {m : ℕ} (k : AtomIdx m → ℕ) (j : Fin m) :
    setCount k j = ∑ I ∈ Finset.univ.filter (fun I : AtomIdx m => j ∈ I.1), k I := rfl

/-- **G5(a).** An event of the count `#(S j \ O)` has the probability of the same event for a
Poisson variable of mean `|S j \ O|`. -/
theorem atomProb_setCount {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (hfin : ∀ j, volume (S j) ≠ ∞)
    (j : Fin m) (P : ℕ → Prop) :
    atomProb S O (fun N => P (N j)) =
      (poissonMeasure (area (S j \ O)).toNNReal {n | P n}).toReal := by
  unfold atomProb
  have hset : {k : AtomIdx m → ℕ | P (setCount k j)} =
      (fun k : AtomIdx m → ℕ => ∑ I ∈ Finset.univ.filter (fun I : AtomIdx m => j ∈ I.1), k I) ⁻¹'
        {n | P n} := rfl
  rw [hset, ← Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)]
  unfold atomLaw
  rw [pi_poisson_map_sum]
  congr 3
  refine sum_toNNReal_area_vennAtom hS hO hfin _ ?_
  rw [iUnion_vennAtom_filter S O (fun I => j ∈ I) fun I hI => ⟨j, hI⟩]
  ext q
  simp [and_comm]

/-! ## G5(b): adding a set does not change the law of the other counts -/

/-- The three disjoint parts of the counts of `S a`, `S b`: in `S a` only, in `S b` only, in both. -/
def partA {m : ℕ} (a b : Fin m) : Finset (AtomIdx m) :=
  Finset.univ.filter fun I => a ∈ I.1 ∧ b ∉ I.1

def partL {m : ℕ} (a b : Fin m) : Finset (AtomIdx m) :=
  Finset.univ.filter fun I => a ∈ I.1 ∧ b ∈ I.1

theorem setCount_eq_parts {m : ℕ} (k : AtomIdx m → ℕ) (a b : Fin m) :
    setCount k a = ∑ I ∈ partA a b, k I + ∑ I ∈ partL a b, k I := by
  rw [setCount_eq_sum, partA, partL, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases ha : a ∈ I.1 <;> by_cases hb : b ∈ I.1 <;> simp [ha, hb]

theorem disjoint_partA_partA {m : ℕ} (a b : Fin m) : Disjoint (partA a b) (partA b a) := by
  rw [partA, partA, Finset.disjoint_filter]
  intro I _ h h'
  exact h.2 h'.1

theorem disjoint_partA_partL {m : ℕ} (a b : Fin m) : Disjoint (partA a b) (partL a b) := by
  rw [partA, partL, Finset.disjoint_filter]
  intro I _ h h'
  exact h.2 h'.2

theorem disjoint_partA_partL' {m : ℕ} (a b : Fin m) : Disjoint (partA b a) (partL a b) := by
  rw [partA, partL, Finset.disjoint_filter]
  intro I _ h h'
  exact h.2 h'.1

/-- The probability of an event of two set counts, in terms of the three independent parts. -/
theorem atomProb_two_counts {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (hfin : ∀ j, volume (S j) ≠ ∞)
    (a b : Fin m) (Q : ℕ → ℕ → Prop) :
    atomProb S O (fun N => Q (N a) (N b)) =
      ((poissonMeasure (area {q | q ∉ O ∧ q ∈ S a ∧ q ∉ S b}).toNNReal).prod
        ((poissonMeasure (area {q | q ∉ O ∧ q ∈ S b ∧ q ∉ S a}).toNNReal).prod
          (poissonMeasure (area {q | q ∉ O ∧ q ∈ S a ∧ q ∈ S b}).toNNReal))
        {y | Q (y.1 + y.2.2) (y.2.1 + y.2.2)}).toReal := by
  unfold atomProb
  have hset : {k : AtomIdx m → ℕ | Q (setCount k a) (setCount k b)} =
      (fun k : AtomIdx m → ℕ => (∑ I ∈ partA a b, k I, ∑ I ∈ partA b a, k I,
        ∑ I ∈ partL a b, k I)) ⁻¹' {y | Q (y.1 + y.2.2) (y.2.1 + y.2.2)} := by
    ext k
    simp only [mem_ofPred_eq, mem_preimage]
    rw [setCount_eq_parts k a b, setCount_eq_parts k b a]
    have hL : partL b a = partL a b := by
      unfold partL
      congr 1
      funext I
      exact propext and_comm
    rw [hL]
  rw [hset, ← Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)]
  unfold atomLaw
  rw [pi_poisson_map_sum_three _ (disjoint_partA_partA a b) (disjoint_partA_partL a b)
    (disjoint_partA_partL' a b)]
  have hA : ∀ a' b' : Fin m, ∑ I ∈ partA a' b', (area (vennAtom S O I.1)).toNNReal =
      (area {q | q ∉ O ∧ q ∈ S a' ∧ q ∉ S b'}).toNNReal := by
    intro a' b'
    refine sum_toNNReal_area_vennAtom hS hO hfin _ ?_
    rw [partA, iUnion_vennAtom_filter S O (fun I => a' ∈ I ∧ b' ∉ I) fun I hI => ⟨a', hI.1⟩]
    ext q
    simp
  have hL : ∑ I ∈ partL a b, (area (vennAtom S O I.1)).toNNReal =
      (area {q | q ∉ O ∧ q ∈ S a ∧ q ∈ S b}).toNNReal := by
    refine sum_toNNReal_area_vennAtom hS hO hfin _ ?_
    rw [partL, iUnion_vennAtom_filter S O (fun I => a ∈ I ∧ b ∈ I) fun I hI => ⟨a, hI.1⟩]
    ext q
    simp
  rw [hA a b, hA b a, hL]

/-- **G5(b).** An event of the counts of `S 1`, `S 2` in the family `(S 0, S 1, S 2)` has the
probability of the same event of the counts of the family `(S 1, S 2)`. -/
theorem atomProb_drop_first {S : Fin 3 → Set Pt} {O : Set Pt} (hS : ∀ j, MeasurableSet (S j))
    (hO : MeasurableSet O) (hfin : ∀ j, volume (S j) ≠ ∞) (Q : ℕ → ℕ → Prop) :
    atomProb S O (fun N => Q (N 1) (N 2)) = atomProb ![S 1, S 2] O (fun N => Q (N 0) (N 1)) := by
  have hS' : ∀ j, MeasurableSet (![S 1, S 2] j) := by
    intro j; fin_cases j
    · exact hS 1
    · exact hS 2
  have hfin' : ∀ j, volume (![S 1, S 2] j) ≠ ∞ := by
    intro j; fin_cases j
    · exact hfin 1
    · exact hfin 2
  rw [atomProb_two_counts hS hO hfin 1 2 Q, atomProb_two_counts hS' hO hfin' 0 1 Q]
  rfl

/-! ## Closed forms for the far point and for `E₁` -/

/-- `{x bad}`: `P(#(S j \ O) + n ≤ 2) = Q(n, |S j \ O|)`. -/
theorem atomProb_le_two {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (hfin : ∀ j, volume (S j) ≠ ∞)
    (j : Fin m) (n : ℕ) :
    atomProb S O (fun N => N j + n ≤ 2) = Qf n (area (S j \ O)) :=
  atomProb_setCount hS hO hfin j fun n' => n' + n ≤ 2

/-- `E₁`: `P(#(S j \ O) + n ≥ 3) = P(Poisson(|S j \ O|) + n ≥ 3)`. -/
theorem atomProb_ge_three {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (hfin : ∀ j, volume (S j) ≠ ∞)
    (j : Fin m) (n : ℕ) :
    atomProb S O (fun N => 3 ≤ N j + n) = Sf n (area (S j \ O)) :=
  atomProb_setCount hS hO hfin j fun n' => 3 ≤ n' + n

end Gap2

end

end TSPConstantL2
