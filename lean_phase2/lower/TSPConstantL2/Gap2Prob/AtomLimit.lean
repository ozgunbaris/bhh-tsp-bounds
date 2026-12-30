/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Tuples
import TSPConstantL2.Gap2Prob.Atoms
import TSPConstant.Prob.Poisson.GapDeg.Degree

/-!
# Poisson limits of the free points in the Venn atoms outside `O` (G3, G4)

For plane sets `S j` and a set `O`, the free points of a sample of `k + m + 1` points
(`Prob/Marked.lean`) are counted in `O` (index `Sum.inl ()`) and in the Venn atoms of the `S j`
outside `O` (`vennAtom`, index `Sum.inr I`). `cntEv k S O E N m` is the event that no free point
lies in `O`, every atom holds at most `N` free points, and the counts `#(S j \ O)` satisfy `E`.

* `cntEv_spec`: on `cntEv`, no free point lies in `O` and the counts of the sets `S j \ O` satisfy
  `E` (`countIn_sdiff_eq_setCount`: the count in `S j \ O` is the sum of the atom counts).
* `tendsto_torPi_cntEv`: the probability of `cntEv` tends to `e^{-|O|}` times the `atomLaw`
  probability of the truncated event `truncSet E N` (phase-1 `tendsto_torPi_torLift_free` with the
  index type `Unit ⊕ AtomIdx q`, and `sum_void_eq`, `pi_poisson_eq_sum_of_lt` for the value).
* `tendsto_atomLaw_truncSet`: the truncated probabilities tend to `atomLaw S O {k | E (setCount k)}`
  as `N → ∞` (continuity from below).
* `le_liminf_of_trunc`: a lower bound of a lower limit through truncated sequences.

This is the step "given the nearest points, the other points form a Poisson process outside `O`"
of Lemma 3.3 of the proof note (DESIGN Lemma 3) for the lower limit of G3.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Independent Poisson counts on a finite index type -/

/-- The law of independent Poisson counts of a set of count vectors with entries below `N`, as a
finite sum (phase-1 `poiVec_eq_sum_of_lt` for an arbitrary finite index type). -/
theorem pi_poisson_eq_sum_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ≥0) (N : ℕ)
    {E : Set (ι → ℕ)} (hE : ∀ c ∈ E, ∀ I, c I < N) [DecidablePred (· ∈ E)] :
    Measure.pi (fun I => poissonMeasure (a I)) E = ENNReal.ofReal (∑ c : ι → Fin N,
      if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (a I) (c I) else 0) := by
  classical
  have hinj : Function.Injective fun (c : ι → Fin N) (I : ι) => (c I : ℕ) := by
    intro c c' h
    funext I
    exact Fin.ext (congrFun h I)
  have hset : E = ↑((Finset.univ.filter fun c : ι → Fin N =>
      (fun I => (c I : ℕ)) ∈ E).image fun c I => (c I : ℕ)) := by
    ext c
    rw [Finset.coe_image, Finset.coe_filter]
    constructor
    · intro hc
      exact ⟨fun I => ⟨c I, hE c hc I⟩, ⟨Finset.mem_univ _, hc⟩, rfl⟩
    · rintro ⟨c', ⟨-, hc'⟩, rfl⟩
      exact hc'
  have hnn : ∀ c : ι → Fin N, 0 ≤ (if (fun I => (c I : ℕ)) ∈ E then
      ∏ I, pw (a I) (c I) else 0) := by
    intro c
    split_ifs
    · exact Finset.prod_nonneg fun I _ => pw_nonneg (NNReal.coe_nonneg (a I)) _
    · exact le_rfl
  rw [congrArg (Measure.pi fun I => poissonMeasure (a I)) hset, ← sum_measure_singleton,
    Finset.sum_image fun x _ y _ hxy => hinj hxy, Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg fun c _ => hnn c]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun I _ =>
      pw_nonneg (NNReal.coe_nonneg (a I)) _]
    exact Finset.prod_congr rfl fun I _ => poissonMeasure_singleton_eq (a I) (c I)
  · rw [ENNReal.ofReal_zero]

/-! ## The void set and the atoms -/

/-- The count vectors with no point in the void set (index `Sum.inl ()`) and the other counts in
`A`. -/
def voidSet {ι : Type*} (A : Set (ι → ℕ)) : Set (Unit ⊕ ι → ℕ) :=
  {c | c (Sum.inl ()) = 0 ∧ (fun I => c (Sum.inr I)) ∈ A}

/-- **The finite Poisson sum with a void set**: the void weight `pw β 0 = e^{-β}` times the sum
over the other counts. -/
theorem sum_void_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (β : ℝ) (α : ι → ℝ) (A : Set (ι → ℕ))
    [DecidablePred (· ∈ voidSet A)] [DecidablePred (· ∈ A)] :
    (∑ c : Unit ⊕ ι → Fin (M + 1), if (fun I => (c I : ℕ)) ∈ voidSet A then
        ∏ I, pw (Sum.elim (fun _ => β) α I) (c I) else 0) =
      pw β 0 * ∑ m : ι → Fin (M + 1),
        if (fun I => (m I : ℕ)) ∈ A then ∏ I, pw (α I) (m I) else 0 := by
  have hsplit : ∀ F : (Unit ⊕ ι → Fin (M + 1)) → ℝ, ∑ c, F c =
      ∑ a : Fin (M + 1), ∑ m : ι → Fin (M + 1), F (Sum.elim (fun _ => a) m) := by
    intro F
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Unit ι (Fin (M + 1))).symm
      (fun p => F ((Equiv.sumArrowEquivProdArrow _ _ _).symm p)) F (fun p => rfl),
      Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.funUnique Unit (Fin (M + 1))) _ _ fun x => ?_
    have hx : x = fun _ => (Equiv.funUnique Unit (Fin (M + 1))) x := by
      funext u
      rfl
    rw [hx]
    rfl
  have hpt : ∀ (a : Fin (M + 1)) (m : ι → Fin (M + 1)),
      (if (fun I : Unit ⊕ ι => ((Sum.elim (fun _ => a) m I : Fin (M + 1)) : ℕ)) ∈ voidSet A then
        ∏ I : Unit ⊕ ι, pw (Sum.elim (fun _ => β) α I)
          ((Sum.elim (fun _ => a) m I : Fin (M + 1)) : ℕ) else 0) =
      if (a : ℕ) = 0 ∧ (fun I => (m I : ℕ)) ∈ A then pw β a * ∏ I, pw (α I) (m I) else 0 := by
    intro a m
    refine if_congr ?_ ?_ rfl
    · simp only [voidSet, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    · rw [Fintype.prod_sum_type]
      simp
  rw [hsplit]
  simp only [hpt]
  rw [Finset.sum_eq_single (0 : Fin (M + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_ite, mul_zero]
    exact if_congr (by simp) rfl rfl
  · intro a _ ha
    refine Finset.sum_eq_zero fun m _ => if_neg ?_
    rintro ⟨h0, -⟩
    exact ha (Fin.ext (by simpa using h0))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sets of the count vector: the void set `O` and the Venn atoms of the `S j` outside `O`. -/
def voidAtoms {q : ℕ} (S : Fin q → Set Pt) (O : Set Pt) : Unit ⊕ AtomIdx q → Set Pt :=
  Sum.elim (fun _ => O) fun I => vennAtom S O I.1

/-- The atom count vectors with entries at most `N` whose set counts satisfy `E`. -/
def truncSet {q : ℕ} (E : (Fin q → ℕ) → Prop) (N : ℕ) : Set (AtomIdx q → ℕ) :=
  {k | (∀ I, k I ≤ N) ∧ E (setCount k)}

/-- **The truncated count event** of the `m` free points of a sample of `k + m + 1` points: no free
point in `O`, at most `N` free points in each atom, and the set counts satisfy `E`. -/
def cntEv {q : ℕ} (k : ℕ) (S : Fin q → Set Pt) (O : Set Pt) (E : (Fin q → ℕ) → Prop)
    (N m : ℕ) : Set (Fin m → Tor) :=
  {z | (fun I => countIn z (torLift (k + m + 1) ⁻¹' voidAtoms S O I)) ∈ voidSet (truncSet E N)}

theorem lt_of_mem_truncSet {q : ℕ} {E : (Fin q → ℕ) → Prop} {N : ℕ} {c : AtomIdx q → ℕ}
    (hc : c ∈ truncSet E N) (I : AtomIdx q) : c I < N + 1 :=
  Nat.lt_succ_of_le (hc.1 I)

theorem measurableSet_voidAtoms {q : ℕ} {S : Fin q → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (I : Unit ⊕ AtomIdx q) :
    MeasurableSet (voidAtoms S O I) := by
  rcases I with u | I
  · exact hO
  · exact measurableSet_vennAtom hS hO I.1

theorem measurableSet_cntEv {q : ℕ} (k N m : ℕ) {S : Fin q → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hO : MeasurableSet O) (E : (Fin q → ℕ) → Prop) :
    MeasurableSet (cntEv k S O E N m) := by
  have hmeas : Measurable fun z : Fin m → Tor =>
      fun I => countIn z (torLift (k + m + 1) ⁻¹' voidAtoms S O I) :=
    measurable_pi_iff.mpr fun I =>
      measurable_countIn (measurable_torLift _ (measurableSet_voidAtoms hS hO I))
  change MeasurableSet ((fun z : Fin m → Tor =>
    fun I => countIn z (torLift (k + m + 1) ⁻¹' voidAtoms S O I)) ⁻¹' voidSet (truncSet E N))
  exact hmeas MeasurableSet.of_discrete

/-! ## Counts of the sets through the atoms -/

open Classical in
/-- A point outside `O` in `S j` lies in exactly one atom whose index set contains `j`. -/
theorem sum_ite_vennAtom {q : ℕ} (S : Fin q → Set Pt) (O : Set Pt) (j : Fin q) (x : Pt) :
    (∑ I ∈ Finset.univ.filter (fun I : AtomIdx q => j ∈ I.1),
        if x ∈ vennAtom S O I.1 then 1 else 0) = (if x ∈ S j \ O then 1 else 0 : ℕ) := by
  by_cases hx : x ∈ S j \ O
  · rw [if_pos hx]
    have hne : (Finset.univ.filter fun j' => x ∈ S j').Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
    have hmem : (⟨Finset.univ.filter fun j' => x ∈ S j', hne⟩ : AtomIdx q) ∈
        Finset.univ.filter (fun I : AtomIdx q => j ∈ I.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · rw [if_pos ((mem_vennAtom_iff S O _ x).mpr ⟨hx.2, rfl⟩)]
    · intro I _ hI
      rw [if_neg]
      intro hxI
      exact hI (Subtype.ext ((mem_vennAtom_iff S O _ x).mp hxI).2)
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun I hI => if_neg fun hxI => hx ⟨?_, hxI.1⟩
    exact vennAtom_subset S O (Finset.mem_filter.mp hI).2 hxI

/-- **The count of `S j \ O` is the sum of the atom counts** (the free points counted through their
representatives `torLift n`). -/
theorem countIn_sdiff_eq_setCount {q m : ℕ} (n : ℕ) (z : Fin m → Tor) (S : Fin q → Set Pt)
    (O : Set Pt) (j : Fin q) :
    countIn z (torLift n ⁻¹' (S j \ O)) =
      setCount (fun I => countIn z (torLift n ⁻¹' vennAtom S O I.1)) j := by
  classical
  unfold setCount countIn
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  convert (sum_ite_vennAtom S O j (torLift n (z l))).symm <;> exact Iff.rfl

/-- On the truncated count event no free point lies in `O`, and the counts of the sets `S j \ O`
satisfy `E`. -/
theorem cntEv_spec {q k N m : ℕ} {S : Fin q → Set Pt} {O : Set Pt} {E : (Fin q → ℕ) → Prop}
    {z : Fin m → Tor} (hz : z ∈ cntEv k S O E N m) :
    countIn z (torLift (k + m + 1) ⁻¹' O) = 0 ∧
      E (fun j => countIn z (torLift (k + m + 1) ⁻¹' (S j \ O))) := by
  obtain ⟨h0, -, hE⟩ := hz
  refine ⟨h0, ?_⟩
  have h : (fun j => countIn z (torLift (k + m + 1) ⁻¹' (S j \ O))) =
      setCount (fun I => countIn z (torLift (k + m + 1) ⁻¹' vennAtom S O I.1)) :=
    funext fun j => countIn_sdiff_eq_setCount _ z S O j
  rw [h]
  exact hE

/-! ## The limits -/

/-- **Poisson limit of the truncated count event**: its probability tends to `e^{-|O|}` times the
probability of `truncSet E N` under the law of independent Poisson atom counts. -/
theorem tendsto_torPi_cntEv {q : ℕ} (k N : ℕ) {S : Fin q → Set Pt} {O : Set Pt}
    (hS : ∀ j, MeasurableSet (S j)) (hSb : ∀ j, Bornology.IsBounded (S j))
    (hO : MeasurableSet O) (hOb : Bornology.IsBounded O) (E : (Fin q → ℕ) → Prop) :
    Tendsto (fun m : ℕ => torPi m (cntEv k S O E N m)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area O)) * atomLaw S O (truncSet E N))) := by
  classical
  have hPb : ∀ I, Bornology.IsBounded (voidAtoms S O I) := by
    rintro (u | I)
    · exact hOb
    · obtain ⟨j, hj⟩ := I.2
      exact (hSb j).subset (vennAtom_subset S O hj)
  have hdisj : Pairwise (Function.onFun Disjoint (voidAtoms S O)) := by
    rintro (u | I) (u' | I') h
    · exact absurd (by cases u; cases u'; rfl) h
    · exact Set.disjoint_right.mpr fun x hx hxO => hx.1 hxO
    · exact Set.disjoint_left.mpr fun x hx hxO => hx.1 hxO
    · exact pairwiseDisjoint_vennAtom S O Finset.univ (Finset.mem_coe.mpr (Finset.mem_univ I))
        (Finset.mem_coe.mpr (Finset.mem_univ I')) fun hh => h (congrArg Sum.inr hh)
  have hE : ∀ c ∈ voidSet (truncSet E N), ∀ I, c I < N + 1 := by
    rintro c ⟨h0, h1, -⟩ (u | I)
    · cases u
      rw [h0]
      omega
    · exact Nat.lt_succ_of_le (h1 I)
  have h := tendsto_torPi_torLift_free k (N + 1) (voidAtoms S O)
    (measurableSet_voidAtoms hS hO) hPb hdisj (voidSet (truncSet E N)) hE
  have harea : ∀ I, area (voidAtoms S O I) =
      Sum.elim (fun _ => area O) (fun I => area (vennAtom S O I.1)) I := by
    rintro (u | I) <;> rfl
  simp only [harea] at h
  rw [sum_void_eq] at h
  have hval : ENNReal.ofReal (Real.exp (-area O)) * atomLaw S O (truncSet E N) =
      ENNReal.ofReal (pw (area O) 0 * ∑ m : AtomIdx q → Fin (N + 1),
        if (fun I => (m I : ℕ)) ∈ truncSet E N then
          ∏ I, pw (area (vennAtom S O I.1)) (m I) else 0) := by
    rw [pw_zero, ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold atomLaw
    rw [pi_poisson_eq_sum_of_lt _ (N + 1) fun c hc I => lt_of_mem_truncSet hc I]
    simp only [Real.coe_toNNReal _ (area_nonneg _)]
  rw [hval]
  exact h

/-- The truncated probabilities tend to the probability of the event (continuity from below). -/
theorem tendsto_atomLaw_truncSet {q : ℕ} (S : Fin q → Set Pt) (O : Set Pt)
    (E : (Fin q → ℕ) → Prop) :
    Tendsto (fun N => atomLaw S O (truncSet E N)) atTop
      (𝓝 (atomLaw S O {k | E (setCount k)})) := by
  have hmono : Monotone (truncSet E) := fun N N' h k hk => ⟨fun I => (hk.1 I).trans h, hk.2⟩
  have hU : (⋃ N, truncSet E N) = {k | E (setCount k)} := by
    ext k
    simp only [mem_iUnion, truncSet, mem_ofPred_eq]
    constructor
    · rintro ⟨N, -, h⟩
      exact h
    · intro h
      exact ⟨∑ I, k I, fun I => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ I), h⟩
  rw [← hU]
  exact tendsto_measure_iUnion_atTop hmono

/-- **A lower bound of a lower limit through truncated sequences**: if for every `N` the sequence
`a N` lies eventually below `F` and tends to `L N`, and `L N` tends to `ℓ`, then
`ℓ ≤ liminf F`. -/
theorem le_liminf_of_trunc {F : ℕ → ℝ≥0∞} {a : ℕ → ℕ → ℝ≥0∞} {L : ℕ → ℝ≥0∞} {ℓ : ℝ≥0∞}
    (hle : ∀ N, ∀ᶠ m in atTop, a N m ≤ F m) (ha : ∀ N, Tendsto (a N) atTop (𝓝 (L N)))
    (hL : Tendsto L atTop (𝓝 ℓ)) : ℓ ≤ liminf F atTop :=
  le_of_tendsto' hL fun N => (ha N).liminf_eq.symm.le.trans (liminf_le_liminf (hle N))

end Gap2

end

end TSPConstantL2
