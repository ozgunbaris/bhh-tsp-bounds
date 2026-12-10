/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Counts
import TSPConstant.Prob.Poisson.Basic.Weights

/-!
# Poisson probabilities

Owned by WP-P5a (BLUEPRINT.md Section 4.1, row `Prob/Poisson/Basic`); the module has no frozen
declaration. The real facts about the Poisson weights `pw` and the cumulative function `poiCdf`
(closed forms, bounds in `[0, 1]`, the Poisson convolution, monotonicity in the means, the
trinomial sum `poiTri` of (5.1) with its monotonicity) are in the torus-free helper module
`Prob/Poisson/Basic/Weights`. This module adds the product Poisson law `poiVec` of independent
counts (`Prob/Counts`, WP-P4), the measure on which WP-P5b and WP-P5c state Lemmas 8.7, 8.8,
8.13, 8.14, 8.23 and 8.29 and the inclusion-exclusion formula `eq:pformula` of Proposition 8.30
(`prop:Mformula`), and limits of the multinomial laws of the torus sample:

* `poiVec_pi`, `poiVec_pi_toReal` (a product event has the product of the Poisson
  probabilities; free coordinates take `univ`), `poiVec_coord` (one count is Poisson),
  `poiVec_singleton_eq`, `poiVec_finset`, and `poiVec_eq_sum_of_lt` (a set of bounded count
  vectors as a finite sum of products of weights over `Fin q → Fin N`, the form of the sums of
  Lemma 8.23 `lem:Gform` in `Gu` and of `MDisks.Psi`), `sum_pi_fin_succ` and `sum_pi_fin_zero` to
  expand such sums for small `q`, `poiVec_compl`;
* the void probabilities `poiVec_void`, `poiVec_coord_eq_zero`, `poiVec_zero` (`e^{-∑ a}`) and the
  limit `tendsto_torPi_void_vec` for several disjoint regions;
* superposition `poiVec_add` (`poiVec (a + b)` is the convolution of `poiVec a` and `poiVec b`)
  and monotonicity in the means: the probability of a lower set of count vectors (upper count
  limits, as in the trinomial event and Lemma 8.29) does not increase when the means grow
  (`poiVec_anti_of_isLowerSet`), that of an upper set does not decrease
  (`poiVec_mono_of_isUpperSet`);
* the trinomial law of Proposition 5.1 (`prop:Jformula`, paper:621-626): `poiVec_trinom` and
  `poiVec_trinom_int` give `P(N₁ + N₁₂ ≤ n₁, N₁₂ + N₂ ≤ n₂) = poiTri n₁ n₂ A₁ A₁₂ A₂`, and
  `tendsto_torPi_trinom`, `tendsto_torPi_GJ` state it as the limit of the multinomial laws of the
  `n - k` unmarked points (`tendsto_torPi_countVec`, WP-P4), the latter with the areas of the two
  disks and their lens, so that the limit is `G(s, t; ρ)`; the `_free` forms follow the indexing of
  `Prob/Marked`.

The finite-n multinomial laws and the one-set limits (void probability, at most `j` points) are
in `Prob/Counts`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open ProbabilityTheory

/-! ### The product Poisson law `poiVec` -/

/-- Every set of count vectors is measurable (the space is countable). -/
theorem measurableSet_countVecs {q : ℕ} (E : Set (Fin q → ℕ)) : MeasurableSet E :=
  E.to_countable.measurableSet

/-- `poiVec a` has mass `1`. -/
theorem poiVec_univ {q : ℕ} (a : Fin q → ℝ≥0) : poiVec a univ = 1 := by
  have := isProbabilityMeasure_poiVec a
  exact measure_univ

/-- Every probability of `poiVec a` is at most `1`. -/
theorem poiVec_le_one {q : ℕ} (a : Fin q → ℝ≥0) (E : Set (Fin q → ℕ)) : poiVec a E ≤ 1 := by
  have := isProbabilityMeasure_poiVec a
  exact prob_le_one

/-- Every probability of `poiVec a` is finite. -/
theorem poiVec_ne_top {q : ℕ} (a : Fin q → ℝ≥0) (E : Set (Fin q → ℕ)) : poiVec a E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (poiVec_le_one a E)

/-- The complement of an event of the counts. -/
theorem poiVec_compl {q : ℕ} (a : Fin q → ℝ≥0) (E : Set (Fin q → ℕ)) :
    poiVec a Eᶜ = 1 - poiVec a E := by
  have := isProbabilityMeasure_poiVec a
  exact prob_compl_eq_one_sub (measurableSet_countVecs E)

/-- **Independence of the counts**: the probability of a product event is the product of the
Poisson probabilities. Free coordinates take `S I = univ`. -/
theorem poiVec_pi {q : ℕ} (a : Fin q → ℝ≥0) (S : Fin q → Set ℕ) :
    poiVec a (Set.univ.pi S) = ∏ I, poissonMeasure (a I) (S I) := by
  unfold poiVec
  exact Measure.pi_pi _ S

/-- The real form of `poiVec_pi`. -/
theorem poiVec_pi_toReal {q : ℕ} (a : Fin q → ℝ≥0) (S : Fin q → Set ℕ) :
    (poiVec a (Set.univ.pi S)).toReal = ∏ I, (poissonMeasure (a I) (S I)).toReal := by
  rw [poiVec_pi, ENNReal.toReal_prod]

/-- The law of one count is `Poi(a I)`. -/
theorem poiVec_coord {q : ℕ} (a : Fin q → ℝ≥0) (I : Fin q) (S : Set ℕ) :
    poiVec a {c | c I ∈ S} = poissonMeasure (a I) S := by
  have hmp : MeasurePreserving (Function.eval I) (poiVec a) (poissonMeasure (a I)) := by
    unfold poiVec
    exact measurePreserving_eval _ I
  exact hmp.measure_preimage S.to_countable.measurableSet.nullMeasurableSet

/-- The weight of one count vector: `∏ I, pw (a I) (c I)`. -/
theorem poiVec_singleton_eq {q : ℕ} (a : Fin q → ℝ≥0) (c : Fin q → ℕ) :
    poiVec a {c} = ENNReal.ofReal (∏ I, pw (a I) (c I)) := by
  rw [poiVec_singleton,
    ENNReal.ofReal_prod_of_nonneg fun I _ => pw_nonneg (NNReal.coe_nonneg (a I)) _]
  rfl

/-- The probability of a finite set of count vectors. -/
theorem poiVec_finset {q : ℕ} (a : Fin q → ℝ≥0) (S : Finset (Fin q → ℕ)) :
    poiVec a ↑S = ENNReal.ofReal (∑ c ∈ S, ∏ I, pw (a I) (c I)) := by
  rw [← sum_measure_singleton, ENNReal.ofReal_sum_of_nonneg fun c _ =>
    Finset.prod_nonneg fun I _ => pw_nonneg (NNReal.coe_nonneg (a I)) _]
  exact Finset.sum_congr rfl fun c _ => poiVec_singleton_eq a c

/-- The probability of a set of count vectors whose entries are below `N`, as a finite sum over
`Fin q → Fin N` (the form of the sums of Lemma 8.23 `lem:Gform` in `Gu` and of `MDisks.Psi`,
which run over `Fin 3`-valued counts). -/
theorem poiVec_eq_sum_of_lt {q : ℕ} (a : Fin q → ℝ≥0) (N : ℕ) {E : Set (Fin q → ℕ)}
    (hE : ∀ c ∈ E, ∀ I, c I < N) [DecidablePred (· ∈ E)] :
    poiVec a E = ENNReal.ofReal (∑ c : Fin q → Fin N,
      if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (a I) (c I) else 0) := by
  have hinj : Function.Injective fun (c : Fin q → Fin N) (I : Fin q) => (c I : ℕ) := by
    intro c c' h
    funext I
    exact Fin.ext (congrFun h I)
  have hset : E = ↑((Finset.univ.filter fun c : Fin q → Fin N =>
      (fun I => (c I : ℕ)) ∈ E).image fun c I => (c I : ℕ)) := by
    ext c
    rw [Finset.coe_image, Finset.coe_filter]
    constructor
    · intro hc
      exact ⟨fun I => ⟨c I, hE c hc I⟩, ⟨Finset.mem_univ _, hc⟩, rfl⟩
    · rintro ⟨c', ⟨-, hc'⟩, rfl⟩
      exact hc'
  rw [congrArg (poiVec a) hset, poiVec_finset, Finset.sum_image fun x _ y _ hxy => hinj hxy,
    Finset.sum_filter]

/-- The real form of `poiVec_eq_sum_of_lt`. -/
theorem poiVec_toReal_eq_sum_of_lt {q : ℕ} (a : Fin q → ℝ≥0) (N : ℕ) {E : Set (Fin q → ℕ)}
    (hE : ∀ c ∈ E, ∀ I, c I < N) [DecidablePred (· ∈ E)] :
    (poiVec a E).toReal = ∑ c : Fin q → Fin N,
      if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (a I) (c I) else 0 := by
  rw [poiVec_eq_sum_of_lt a N hE, ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun I _ => pw_nonneg (NNReal.coe_nonneg (a I)) _
  · exact le_rfl

/-- A sum over the vectors `Fin (n + 1) → α` as a sum over the first entry and the rest, with the
vector written `![x, …]`; with `sum_pi_fin_zero` it expands the finite sums of
`poiVec_eq_sum_of_lt` for small `q` and `N`. -/
theorem sum_pi_fin_succ {n : ℕ} {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → α) → M) :
    ∑ c, f c = ∑ x : α, ∑ c : Fin n → α, f (Matrix.vecCons x c) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun p => rfl).symm

/-- The sum over the single vector `Fin 0 → α`. -/
theorem sum_pi_fin_zero {α : Type*} {M : Type*} [AddCommMonoid M] (f : (Fin 0 → α) → M) :
    ∑ c, f c = f ![] := by
  rw [Fintype.sum_unique]
  congr 1

/-- The void probability of several coordinates: no point in the regions `I ∈ s` has
probability `e^{-∑_{I ∈ s} a I}`. -/
theorem poiVec_void {q : ℕ} (a : Fin q → ℝ≥0) (s : Finset (Fin q)) :
    poiVec a {c | ∀ I ∈ s, c I = 0} = ENNReal.ofReal (Real.exp (-∑ I ∈ s, (a I : ℝ))) := by
  classical
  have hset : {c : Fin q → ℕ | ∀ I ∈ s, c I = 0} =
      Set.univ.pi fun I => if I ∈ s then ({0} : Set ℕ) else univ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun I => ?_
    split_ifs with h <;> simp [h]
  rw [hset, poiVec_pi, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun I _ => (Real.exp_pos _).le,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ s)]
  have h1 : ∏ I ∈ Finset.univ.filter (· ∈ s),
      poissonMeasure (a I) (if I ∈ s then ({0} : Set ℕ) else univ) =
        ∏ I ∈ s, ENNReal.ofReal (Real.exp (-(a I : ℝ))) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun I hI => ?_
    simp only [hI, ite_true, poissonMeasure_zero]
  have h2 : ∏ I ∈ Finset.univ.filter (fun I => I ∉ s),
      poissonMeasure (a I) (if I ∈ s then ({0} : Set ℕ) else univ) = 1 := by
    refine Finset.prod_eq_one fun I hI => ?_
    rw [Finset.mem_filter] at hI
    simp only [hI.2, ite_false, measure_univ]
  rw [h1, h2, mul_one]

/-- The void probability of one coordinate: `P(c I = 0) = e^{-a I}`. -/
theorem poiVec_coord_eq_zero {q : ℕ} (a : Fin q → ℝ≥0) (I : Fin q) :
    poiVec a {c | c I = 0} = ENNReal.ofReal (Real.exp (-(a I : ℝ))) := by
  have h := poiVec_coord a I {0}
  simp only [Set.mem_singleton_iff] at h
  rw [h, poissonMeasure_zero]

/-- No point in any region: `P(c = 0) = e^{-∑ a}`. -/
theorem poiVec_zero {q : ℕ} (a : Fin q → ℝ≥0) :
    poiVec a {0} = ENNReal.ofReal (Real.exp (-∑ I, (a I : ℝ))) := by
  rw [← poiVec_void a Finset.univ]
  congr 1
  ext c
  simp [funext_iff]

/-! ### Superposition and monotonicity in the means -/

/-- **Superposition**: `poiVec (a + b)` is the law of the sum of two independent count vectors
with laws `poiVec a` and `poiVec b` (the convolution `poiVec a ∗ poiVec b`). -/
theorem poiVec_add {q : ℕ} (a b : Fin q → ℝ≥0) :
    poiVec (a + b) = (poiVec a).conv (poiVec b) := by
  have e := measurePreserving_arrowProdEquivProdArrow ℕ ℕ (Fin q)
    (fun I => poissonMeasure (a I)) (fun I => poissonMeasure (b I))
  have hcomp : (fun p : (Fin q → ℕ) × (Fin q → ℕ) => p.1 + p.2) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℕ ℕ (Fin q)) =
        fun (x : Fin q → ℕ × ℕ) (I : Fin q) => (x I).1 + (x I).2 := by
    funext x
    rfl
  unfold poiVec
  rw [Measure.conv, ← e.map_eq, Measure.map_map (by fun_prop) e.measurable, hcomp,
    Measure.pi_map_pi (f := fun (_ : Fin q) (p : ℕ × ℕ) => p.1 + p.2) (fun _ => by fun_prop)]
  congr 1
  funext I
  rw [Pi.add_apply, ← poissonMeasure_conv_poissonMeasure]
  rfl

/-- **Monotonicity in the means** for events with upper count limits: if `E` is a lower set of
count vectors (with `c ∈ E` every smaller vector is in `E`), its probability does not increase
when the means grow. -/
theorem poiVec_anti_of_isLowerSet {q : ℕ} {a a' : Fin q → ℝ≥0} (h : a ≤ a')
    {E : Set (Fin q → ℕ)} (hE : IsLowerSet E) : poiVec a' E ≤ poiVec a E := by
  obtain ⟨b, rfl⟩ : ∃ b, a' = a + b := ⟨a' - a, (add_tsub_cancel_of_le h).symm⟩
  have := isProbabilityMeasure_poiVec a
  have := isProbabilityMeasure_poiVec b
  rw [poiVec_add, Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_countVecs E)]
  calc (poiVec a).prod (poiVec b) ((fun p : (Fin q → ℕ) × (Fin q → ℕ) => p.1 + p.2) ⁻¹' E)
      ≤ (poiVec a).prod (poiVec b) (E ×ˢ univ) :=
        measure_mono fun p hp => ⟨hE le_self_add hp, trivial⟩
    _ = poiVec a E := by rw [Measure.prod_prod, measure_univ, mul_one]

/-- For events with lower count limits (upper sets), the probability does not decrease when the
means grow. -/
theorem poiVec_mono_of_isUpperSet {q : ℕ} {a a' : Fin q → ℝ≥0} (h : a ≤ a')
    {E : Set (Fin q → ℕ)} (hE : IsUpperSet E) : poiVec a E ≤ poiVec a' E := by
  have h1 := poiVec_anti_of_isLowerSet h hE.compl
  rw [poiVec_compl, poiVec_compl] at h1
  exact (ENNReal.sub_le_sub_iff_left (poiVec_le_one a E) ENNReal.one_ne_top).mp h1

/-! ### The trinomial law of Proposition 5.1 -/

/-- **The trinomial law** (Proposition 5.1 `prop:Jformula`, paper:621-626): for independent
Poisson counts `N₁ = c 0`, `N₁₂ = c 1`, `N₂ = c 2` with means `a 0`, `a 1`, `a 2`,
`P(N₁ + N₁₂ ≤ n₁, N₁₂ + N₂ ≤ n₂)` is the trinomial sum (5.1), for integer limits with `n₁ ≤ 2`
or `n₂ ≤ 2` (then `N₁₂ ≤ 2`). -/
theorem poiVec_trinom_int (a : Fin 3 → ℝ≥0) {n1 n2 : ℤ} (hn : n1 ≤ 2 ∨ n2 ≤ 2) :
    poiVec a {c | ((c 0 + c 1 : ℕ) : ℤ) ≤ n1 ∧ ((c 1 + c 2 : ℕ) : ℤ) ≤ n2} =
      ENNReal.ofReal (poiTri n1 n2 (a 0) (a 1) (a 2)) := by
  classical
  have hset : {c : Fin 3 → ℕ | ((c 0 + c 1 : ℕ) : ℤ) ≤ n1 ∧ ((c 1 + c 2 : ℕ) : ℤ) ≤ n2} =
      ⋃ m ∈ Finset.range 3, Set.univ.pi
        ![{j : ℕ | (j : ℤ) ≤ n1 - m}, ({m} : Set ℕ), {j : ℕ | (j : ℤ) ≤ n2 - m}] := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies,
      Finset.mem_range, exists_prop, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Set.mem_singleton_iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.forall_iff, and_true, Nat.cast_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c 1, by omega, by omega, rfl, by omega⟩
    · rintro ⟨m, -, h0, rfl, h2⟩
      omega
  have ha0 := NNReal.coe_nonneg (a 0)
  have ha1 := NNReal.coe_nonneg (a 1)
  have ha2 := NNReal.coe_nonneg (a 2)
  rw [hset, measure_biUnion_finset]
  · rw [poiTri, ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (mul_nonneg
      (pw_nonneg ha1 m) (poiCdf_nonneg ha0 _)) (poiCdf_nonneg ha2 _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [poiVec_pi, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [poissonMeasure_le, poissonMeasure_singleton_eq, poissonMeasure_le,
      ENNReal.ofReal_mul (mul_nonneg (pw_nonneg ha1 m) (poiCdf_nonneg ha0 _)),
      ENNReal.ofReal_mul (pw_nonneg ha1 m)]
    ring
  · intro m _ m' _ hmm'
    refine Set.disjoint_left.mpr fun c hc hc' => hmm' ?_
    have h : c 1 ∈ ({m} : Set ℕ) := hc 1 (Set.mem_univ _)
    have h' : c 1 ∈ ({m'} : Set ℕ) := hc' 1 (Set.mem_univ _)
    rw [Set.mem_singleton_iff] at h h'
    rw [← h, ← h']
  · exact fun m _ => measurableSet_countVecs _

/-- The trinomial law with natural limits. -/
theorem poiVec_trinom (a : Fin 3 → ℝ≥0) {n1 n2 : ℕ} (hn : n1 ≤ 2 ∨ n2 ≤ 2) :
    poiVec a {c | c 0 + c 1 ≤ n1 ∧ c 1 + c 2 ≤ n2} =
      ENNReal.ofReal (poiTri n1 n2 (a 0) (a 1) (a 2)) := by
  rw [← poiVec_trinom_int a (n1 := n1) (n2 := n2) (by omega)]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, Nat.cast_le]

/-- The real form of the trinomial law. -/
theorem poiVec_trinom_toReal (a : Fin 3 → ℝ≥0) {n1 n2 : ℕ} (hn : n1 ≤ 2 ∨ n2 ≤ 2) :
    (poiVec a {c | c 0 + c 1 ≤ n1 ∧ c 1 + c 2 ≤ n2}).toReal = poiTri n1 n2 (a 0) (a 1) (a 2) := by
  rw [poiVec_trinom a hn, ENNReal.toReal_ofReal (poiTri_nonneg (NNReal.coe_nonneg _)
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) _ _)]

/-- `G(s, t; ρ)` with the limits `2 - [ρ ≤ s]`, `2 - [ρ ≤ t]` written as natural numbers, the form
of the count events `{d₃(o) > s}`, `{d₃(u) > t}`. -/
theorem GJ_eq_poiTri_nat (s t ρ : ℝ) :
    GJ s t ρ = poiTri ((if ρ ≤ s then 1 else 2 : ℕ) : ℤ) ((if ρ ≤ t then 1 else 2 : ℕ) : ℤ)
      (Real.pi * s ^ 2 - lens s t ρ) (lens s t ρ) (Real.pi * t ^ 2 - lens s t ρ) := by
  rw [GJ_eq_poiTri]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat]

/-! ### The trinomial law as the limit of the multinomial laws -/

/-- **The trinomial law as a limit** (Proposition 5.1 `prop:Jformula`): if three regions of the
torus are eventually measurable and pairwise disjoint with areas `a I / n`, the probability that at
most `n₁` of the `n - k` unmarked points lie in the first two regions and at most `n₂` in the last
two tends to the trinomial sum (5.1), for `n₁ ≤ 2` or `n₂ ≤ 2`. -/
theorem tendsto_torPi_trinom (k : ℕ) (a : Fin 3 → ℝ≥0) (A : ℕ → Fin 3 → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    {n1 n2 : ℕ} (hn : n1 ≤ 2 ∨ n2 ≤ 2) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | countIn z (A n 0) + countIn z (A n 1) ≤ n1 ∧
        countIn z (A n 1) + countIn z (A n 2) ≤ n2}) atTop
      (𝓝 (ENNReal.ofReal (poiTri n1 n2 (a 0) (a 1) (a 2)))) := by
  rw [← poiVec_trinom a hn]
  exact tendsto_torPi_countVec k a A hA hdisj harea {c | c 0 + c 1 ≤ n1 ∧ c 1 + c 2 ≤ n2}

/-- `tendsto_torPi_trinom` for the `m` free points of a sample of `k + m + 1` points, the indexing
of the marked-point tools of `Prob/Marked`. -/
theorem tendsto_torPi_trinom_free (k : ℕ) (a : Fin 3 → ℝ≥0) (A : ℕ → Fin 3 → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    {n1 n2 : ℕ} (hn : n1 ≤ 2 ∨ n2 ≤ 2) :
    Tendsto (fun m : ℕ => torPi m
      {z | countIn z (A (k + m + 1) 0) + countIn z (A (k + m + 1) 1) ≤ n1 ∧
        countIn z (A (k + m + 1) 1) + countIn z (A (k + m + 1) 2) ≤ n2}) atTop
      (𝓝 (ENNReal.ofReal (poiTri n1 n2 (a 0) (a 1) (a 2)))) := by
  rw [← poiVec_trinom a hn]
  exact tendsto_torPi_countVec_free k a A hA hdisj harea {c | c 0 + c 1 ≤ n1 ∧ c 1 + c 2 ≤ n2}

/-- The means of the three regions of Proposition 5.1 as a vector of `ℝ≥0`. -/
theorem WP_P5a.coe_areasJ {s t ρ : ℝ} (h1 : lens s t ρ ≤ Real.pi * s ^ 2) (h12 : 0 ≤ lens s t ρ)
    (h2 : lens s t ρ ≤ Real.pi * t ^ 2) (I : Fin 3) :
    ((![(Real.pi * s ^ 2 - lens s t ρ).toNNReal, (lens s t ρ).toNNReal,
      (Real.pi * t ^ 2 - lens s t ρ).toNNReal] I : ℝ≥0) : ℝ) =
      ![Real.pi * s ^ 2 - lens s t ρ, lens s t ρ, Real.pi * t ^ 2 - lens s t ρ] I := by
  fin_cases I
  · exact Real.coe_toNNReal _ (sub_nonneg.mpr h1)
  · exact Real.coe_toNNReal _ h12
  · exact Real.coe_toNNReal _ (sub_nonneg.mpr h2)

/-- **Proposition 5.1 as a limit, in the form of `G(s, t; ρ)`**: if the three regions (the first
disk without the lens, the lens, the second disk without the lens) are eventually measurable and
pairwise disjoint with areas `(πs² - Λ)/n`, `Λ/n`, `(πt² - Λ)/n`, where `Λ = lens s t ρ`, then
the probability that at most `2 - [ρ ≤ s]` of the `n - k` unmarked points lie in the first disk and
at most `2 - [ρ ≤ t]` in the second tends to `G(s, t; ρ)` of (5.1). -/
theorem tendsto_torPi_GJ (k : ℕ) {s t ρ : ℝ} (A : ℕ → Fin 3 → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (h1 : lens s t ρ ≤ Real.pi * s ^ 2) (h12 : 0 ≤ lens s t ρ) (h2 : lens s t ρ ≤ Real.pi * t ^ 2)
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = ENNReal.ofReal
      (![Real.pi * s ^ 2 - lens s t ρ, lens s t ρ, Real.pi * t ^ 2 - lens s t ρ] I)) :
    Tendsto (fun n : ℕ => torPi (n - k)
      {z | countIn z (A n 0) + countIn z (A n 1) ≤ (if ρ ≤ s then 1 else 2) ∧
        countIn z (A n 1) + countIn z (A n 2) ≤ (if ρ ≤ t then 1 else 2)}) atTop
      (𝓝 (ENNReal.ofReal (GJ s t ρ))) := by
  set a : Fin 3 → ℝ≥0 := ![(Real.pi * s ^ 2 - lens s t ρ).toNNReal, (lens s t ρ).toNNReal,
    (Real.pi * t ^ 2 - lens s t ρ).toNNReal] with ha
  have harea' : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I := by
    filter_upwards [harea] with n hn I
    rw [hn I]
    fin_cases I <;> rfl
  have hn : (if ρ ≤ s then 1 else 2 : ℕ) ≤ 2 ∨ (if ρ ≤ t then 1 else 2 : ℕ) ≤ 2 := by
    left
    split_ifs <;> norm_num
  have h := tendsto_torPi_trinom k a A hA hdisj harea' hn
  have e : poiTri ((if ρ ≤ s then 1 else 2 : ℕ) : ℤ) ((if ρ ≤ t then 1 else 2 : ℕ) : ℤ)
      (a 0) (a 1) (a 2) = GJ s t ρ := by
    rw [GJ_eq_poiTri_nat, WP_P5a.coe_areasJ h1 h12 h2 0, WP_P5a.coe_areasJ h1 h12 h2 1,
      WP_P5a.coe_areasJ h1 h12 h2 2]
    rfl
  rwa [e] at h

/-- `tendsto_torPi_GJ` for the `m` free points of a sample of `k + m + 1` points. -/
theorem tendsto_torPi_GJ_free (k : ℕ) {s t ρ : ℝ} (A : ℕ → Fin 3 → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (h1 : lens s t ρ ≤ Real.pi * s ^ 2) (h12 : 0 ≤ lens s t ρ) (h2 : lens s t ρ ≤ Real.pi * t ^ 2)
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = ENNReal.ofReal
      (![Real.pi * s ^ 2 - lens s t ρ, lens s t ρ, Real.pi * t ^ 2 - lens s t ρ] I)) :
    Tendsto (fun m : ℕ => torPi m
      {z | countIn z (A (k + m + 1) 0) + countIn z (A (k + m + 1) 1) ≤ (if ρ ≤ s then 1 else 2) ∧
        countIn z (A (k + m + 1) 1) + countIn z (A (k + m + 1) 2) ≤ (if ρ ≤ t then 1 else 2)})
      atTop (𝓝 (ENNReal.ofReal (GJ s t ρ))) :=
  WP_P4.tendsto_free (fun n j => torPi j
      {z | countIn z (A n 0) + countIn z (A n 1) ≤ (if ρ ≤ s then 1 else 2) ∧
        countIn z (A n 1) + countIn z (A n 2) ≤ (if ρ ≤ t then 1 else 2)})
    (tendsto_torPi_GJ (k + 1) A hA hdisj h1 h12 h2 harea)

/-! ### Void probabilities of several regions -/

/-- **The void probability of several regions as a limit**: if the regions are eventually
measurable and pairwise disjoint with areas `a I / n`, the probability that none of the `n - k`
unmarked points lies in any of them tends to `e^{-∑ a}`. -/
theorem tendsto_torPi_void_vec {q : ℕ} (k : ℕ) (a : Fin q → ℝ≥0) (A : ℕ → Fin q → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | ∀ I, ∀ i, z i ∉ A n I}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-∑ I, (a I : ℝ))))) := by
  rw [← poiVec_zero a]
  refine (tendsto_torPi_countVec k a A hA hdisj harea {0}).congr fun n => ?_
  congr 1
  ext z
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff, Pi.zero_apply, countVec,
    countIn_eq_zero_iff]

/-- `tendsto_torPi_void_vec` for the `m` free points of a sample of `k + m + 1` points. -/
theorem tendsto_torPi_void_vec_free {q : ℕ} (k : ℕ) (a : Fin q → ℝ≥0)
    (A : ℕ → Fin q → Set Tor) (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I) :
    Tendsto (fun m : ℕ => torPi m {z | ∀ I, ∀ i, z i ∉ A (k + m + 1) I}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-∑ I, (a I : ℝ))))) :=
  WP_P4.tendsto_free (fun n j => torPi j {z | ∀ I, ∀ i, z i ∉ A n I})
    (tendsto_torPi_void_vec (k + 1) a A hA hdisj harea)

end

end TSPConstant
