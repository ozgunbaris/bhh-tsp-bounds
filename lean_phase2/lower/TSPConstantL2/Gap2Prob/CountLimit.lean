/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.AtomLimit

/-!
# Poisson limits of arbitrary events of the counts of the free points (G4)

For pairwise disjoint bounded measurable plane sets `P I` (`I` in a finite type), the probability
that the counts of the free points of a sample of `k + m + 1` points in the sets `P I` form a vector
of an arbitrary set `A` tends to the probability of `A` under independent Poisson counts with the
areas as means (`tendsto_torPi_cntSet`). The lower bound comes from the truncated events
(phase-1 `tendsto_torPi_torLift_free`), the upper bound from the lower bound of the complement.

`tendsto_torPi_voidEv`: the void form used by G4. For the void set `O` and the atoms of sets `S j`
outside `O`, the probability that no free point lies in `O` and the set counts `#(S j \ O)` satisfy
`E` tends to `e^{-|O|} atomLaw S O {k | E (setCount k)}`, with no truncation, so events with lower
bounds on counts (`E₂`, `E₃`) are allowed.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The event that the counts of the free points in the sets `P I` form a vector of `A`. -/
def cntSet {ι : Type*} (k : ℕ) (P : ι → Set Pt) (A : Set (ι → ℕ)) (m : ℕ) : Set (Fin m → Tor) :=
  {z | (fun I => countIn z (torLift (k + m + 1) ⁻¹' P I)) ∈ A}

theorem measurableSet_cntSet {ι : Type*} [Fintype ι] (k : ℕ) {P : ι → Set Pt}
    (hP : ∀ I, MeasurableSet (P I)) (A : Set (ι → ℕ)) (m : ℕ) :
    MeasurableSet (cntSet k P A m) := by
  have hmeas : Measurable fun z : Fin m → Tor =>
      fun I => countIn z (torLift (k + m + 1) ⁻¹' P I) :=
    measurable_pi_iff.mpr fun I => measurable_countIn (measurable_torLift _ (hP I))
  change MeasurableSet ((fun z : Fin m → Tor =>
    fun I => countIn z (torLift (k + m + 1) ⁻¹' P I)) ⁻¹' A)
  exact hmeas MeasurableSet.of_discrete

/-- The independent Poisson law of the counts with the areas as means. -/
abbrev areaLaw {ι : Type*} [Fintype ι] (P : ι → Set Pt) : Measure (ι → ℕ) :=
  Measure.pi fun I => poissonMeasure (area (P I)).toNNReal

/-- **Lower bound for every event** through the truncated events. -/
theorem le_liminf_torPi_cntSet {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) {P : ι → Set Pt}
    (hP : ∀ I, MeasurableSet (P I)) (hb : ∀ I, Bornology.IsBounded (P I))
    (hdisj : Pairwise (Function.onFun Disjoint P)) (A : Set (ι → ℕ)) :
    areaLaw P A ≤ liminf (fun m => torPi m (cntSet k P A m)) atTop := by
  classical
  refine le_liminf_of_trunc (a := fun N m => torPi m (cntSet k P (A ∩ {c | ∀ I, c I ≤ N}) m))
    (L := fun N => areaLaw P (A ∩ {c | ∀ I, c I ≤ N})) ?_ ?_ ?_
  · intro N
    exact Eventually.of_forall fun m => measure_mono fun z hz => hz.1
  · intro N
    have hE : ∀ c ∈ A ∩ {c : ι → ℕ | ∀ I, c I ≤ N}, ∀ I, c I < N + 1 :=
      fun c hc I => Nat.lt_succ_of_le (hc.2 I)
    have h := tendsto_torPi_torLift_free k (N + 1) P hP hb hdisj
      (A ∩ {c : ι → ℕ | ∀ I, c I ≤ N}) hE
    rw [areaLaw, pi_poisson_eq_sum_of_lt _ (N + 1) hE]
    simp only [Real.coe_toNNReal _ (area_nonneg _)]
    exact h
  · have hmono : Monotone fun N => A ∩ {c : ι → ℕ | ∀ I, c I ≤ N} :=
      fun N N' h c hc => ⟨hc.1, fun I => (hc.2 I).trans h⟩
    have hU : (⋃ N, A ∩ {c : ι → ℕ | ∀ I, c I ≤ N}) = A := by
      ext c
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨N, h, -⟩
        exact h
      · intro h
        exact ⟨∑ I, c I, h, fun I => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ I)⟩
    have h := tendsto_measure_iUnion_atTop (μ := areaLaw P) hmono
    rw [hU] at h
    exact h

/-- **Poisson limit of an arbitrary event of the counts.** -/
theorem tendsto_torPi_cntSet {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) {P : ι → Set Pt}
    (hP : ∀ I, MeasurableSet (P I)) (hb : ∀ I, Bornology.IsBounded (P I))
    (hdisj : Pairwise (Function.onFun Disjoint P)) (A : Set (ι → ℕ)) :
    Tendsto (fun m => torPi m (cntSet k P A m)) atTop (𝓝 (areaLaw P A)) := by
  refine tendsto_of_le_liminf_of_limsup_le (le_liminf_torPi_cntSet k hP hb hdisj A) ?_
  have hc : ∀ m, torPi m (cntSet k P A m) = 1 - torPi m (cntSet k P Aᶜ m) := by
    intro m
    have he : cntSet k P Aᶜ m = (cntSet k P A m)ᶜ := rfl
    rw [he, prob_compl_eq_one_sub (measurableSet_cntSet k hP A m),
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [show (fun m => torPi m (cntSet k P A m)) = fun m => 1 - torPi m (cntSet k P Aᶜ m) from
    funext hc, ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top]
  calc 1 - liminf (fun m => torPi m (cntSet k P Aᶜ m)) atTop ≤ 1 - areaLaw P Aᶜ :=
        tsub_le_tsub_left (le_liminf_torPi_cntSet k hP hb hdisj Aᶜ) 1
    _ = areaLaw P A := by
        rw [prob_compl_eq_one_sub MeasurableSet.of_discrete,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-! ## The void form -/

theorem isBounded_voidAtoms {q : ℕ} {S : Fin q → Set Pt} {O : Set Pt}
    (hSb : ∀ j, Bornology.IsBounded (S j)) (hOb : Bornology.IsBounded O) (I : Unit ⊕ AtomIdx q) :
    Bornology.IsBounded (voidAtoms S O I) := by
  rcases I with u | I
  · exact hOb
  · obtain ⟨j, hj⟩ := I.2
    exact (hSb j).subset (vennAtom_subset S O hj)

theorem pairwise_disjoint_voidAtoms {q : ℕ} (S : Fin q → Set Pt) (O : Set Pt) :
    Pairwise (Function.onFun Disjoint (voidAtoms S O)) := by
  rintro (u | I) (u' | I') h
  · exact absurd (by cases u; cases u'; rfl) h
  · exact Set.disjoint_right.mpr fun x hx hxO => hx.1 hxO
  · exact Set.disjoint_left.mpr fun x hx hxO => hx.1 hxO
  · exact pairwiseDisjoint_vennAtom S O Finset.univ (Finset.mem_coe.mpr (Finset.mem_univ I))
      (Finset.mem_coe.mpr (Finset.mem_univ I')) fun hh => h (congrArg Sum.inr hh)

theorem voidSet_mono {ι : Type*} {A B : Set (ι → ℕ)} (h : A ⊆ B) : voidSet A ⊆ voidSet B :=
  fun _ hc => ⟨hc.1, h hc.2⟩

theorem iUnion_voidSet {ι : Type*} (A : ℕ → Set (ι → ℕ)) :
    (⋃ N, voidSet (A N)) = voidSet (⋃ N, A N) := by
  ext c
  simp only [mem_iUnion, voidSet, mem_ofPred_eq]
  constructor
  · rintro ⟨N, h0, h⟩
    exact ⟨h0, N, h⟩
  · rintro ⟨h0, N, h⟩
    exact ⟨N, h0, h⟩

theorem iUnion_truncSet {q : ℕ} (E : (Fin q → ℕ) → Prop) :
    (⋃ N, truncSet E N) = {k | E (setCount k)} := by
  ext k
  simp only [mem_iUnion, truncSet, mem_ofPred_eq]
  constructor
  · rintro ⟨N, -, h⟩
    exact h
  · intro h
    exact ⟨∑ I, k I, fun I => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ I), h⟩

/-- **The void law**: the Poisson law of the counts of `O` and of the atoms gives the event
"no point in `O`, set counts in `E`" the probability `e^{-|O|} atomLaw S O {k | E (setCount k)}`. -/
theorem areaLaw_voidSet {q : ℕ} {S : Fin q → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hSb : ∀ j, Bornology.IsBounded (S j))
    (hO : MeasurableSet O) (hOb : Bornology.IsBounded O) (E : (Fin q → ℕ) → Prop) :
    areaLaw (voidAtoms S O) (voidSet {k | E (setCount k)}) =
      ENNReal.ofReal (Real.exp (-area O)) * atomLaw S O {k | E (setCount k)} := by
  have hN : ∀ N, areaLaw (voidAtoms S O) (voidSet (truncSet E N)) =
      ENNReal.ofReal (Real.exp (-area O)) * atomLaw S O (truncSet E N) := by
    intro N
    exact tendsto_nhds_unique (tendsto_torPi_cntSet 0 (measurableSet_voidAtoms hS hO)
      (isBounded_voidAtoms hSb hOb) (pairwise_disjoint_voidAtoms S O) _)
      (tendsto_torPi_cntEv 0 N hS hSb hO hOb E)
  have hmono : Monotone fun N => voidSet (truncSet E N) :=
    fun N N' h => voidSet_mono fun k hk => ⟨fun I => (hk.1 I).trans h, hk.2⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := areaLaw (voidAtoms S O)) hmono
  rw [iUnion_voidSet, iUnion_truncSet] at h1
  have h2 := ENNReal.Tendsto.const_mul (tendsto_atomLaw_truncSet S O E)
    (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp (-area O))))
  refine tendsto_nhds_unique h1 ?_
  refine h2.congr fun N => ?_
  exact (hN N).symm

/-- **Poisson limit of a void event without truncation**: the probability that no free point lies
in `O` and the counts of the sets `S j \ O` satisfy `E` tends to
`e^{-|O|} atomLaw S O {k | E (setCount k)}`. -/
theorem tendsto_torPi_voidEv {q : ℕ} (k : ℕ) {S : Fin q → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hSb : ∀ j, Bornology.IsBounded (S j))
    (hO : MeasurableSet O) (hOb : Bornology.IsBounded O) (E : (Fin q → ℕ) → Prop) :
    Tendsto (fun m => torPi m (cntSet k (voidAtoms S O) (voidSet {k' | E (setCount k')}) m))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-area O)) * atomLaw S O {k' | E (setCount k')})) := by
  rw [← areaLaw_voidSet hS hSb hO hOb E]
  exact tendsto_torPi_cntSet k (measurableSet_voidAtoms hS hO) (isBounded_voidAtoms hSb hOb)
    (pairwise_disjoint_voidAtoms S O) _

/-- A vector of the void event: no free point in `O`, and the set counts satisfy `E`. -/
theorem mem_cntSet_voidSet {q k m : ℕ} {S : Fin q → Set Pt} {O : Set Pt}
    {E : (Fin q → ℕ) → Prop} {z : Fin m → Tor} (h0 : countIn z (torLift (k + m + 1) ⁻¹' O) = 0)
    (hE : E (fun j => countIn z (torLift (k + m + 1) ⁻¹' (S j \ O)))) :
    z ∈ cntSet k (voidAtoms S O) (voidSet {k' | E (setCount k')}) m := by
  refine ⟨h0, ?_⟩
  have h : (fun j => countIn z (torLift (k + m + 1) ⁻¹' (S j \ O))) =
      setCount (fun I => countIn z (torLift (k + m + 1) ⁻¹' vennAtom S O I.1)) :=
    funext fun j => countIn_sdiff_eq_setCount _ z S O j
  rw [h] at hE
  exact hE

end Gap2

end

end TSPConstantL2
