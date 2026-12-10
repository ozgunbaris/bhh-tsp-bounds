/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Basic

/-!
# The laws of the open triples on the product Poisson law

Helper module of `Prob/Poisson/Open` (package WP-P5b, BLUEPRINT.md Section 4.1). The Poisson
probabilities of the count events of Sections 8.3 and 8.4 of the paper, on the product Poisson
law `poiVec` of independent counts in disjoint regions (`Prob/Counts`, `Prob/Poisson/Basic`):

* `poiVec_law`: Lemma 8.7 (`lem:law`, paper:1352-1364), no point in one region and exactly one
  in another, `Λ e^{-U}`;
* `poiVec_strip`: Lemma 8.8 (`lem:strip`, paper:1366-1384), four regions,
  `e^{-U}[Λ(1 - e^{-Δ}) + Λ^ring]`;
* `poiVec_law3_high`, `poiVec_law3_low`: Lemma 8.13(e),(f) (`lem:law3`, paper:1561-1614), the
  bins of the third distance of the open vertex, `e^{-U} Υ(L, R)` and `e^{-U} Υ'(L, R)` with
  `Υ = ups`, `Υ' = ups3` of `Limit/Triangle`;
* `poiVec_pieces3`: the event `F₀` of the proof of Lemma 8.14 (`lem:pieces3`,
  paper:1619-1649), five regions, `e^{-U}(1 - e^{-Δ}) Υ(L, R)`.

The second part gives the monotonicity of these values in the areas (`law_value_le`,
`strip_value_le`, `law3High_value_le`, `law3Low_value_le`, `pieces3_value_le`), the step of the
proofs of Propositions 8.9 and 8.15 that inserts lower bounds of the free areas and upper bounds
of the union areas (paper:1439, :1762-1768). The finite-n forms with the Poisson limit are in
`Prob/Poisson/Open`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open ProbabilityTheory

/-- `1 - e^{-x} ≥ 0` for `x ≥ 0`. -/
theorem WP_P5b.one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  linarith

/-- **Lemma 8.7** (`lem:law`) on the product Poisson law: no point in the first region (mean
`a 0`) and exactly one in the second (mean `a 1`). -/
theorem poiVec_law (a : Fin 2 → ℝ≥0) :
    poiVec a {c | c 0 = 0 ∧ c 1 = 1} =
      ENNReal.ofReal ((a 1 : ℝ) * Real.exp (-((a 0 : ℝ) + a 1))) := by
  have hset : {c : Fin 2 → ℕ | c 0 = 0 ∧ c 1 = 1} = Set.univ.pi ![({0} : Set ℕ), {1}] := by
    ext c
    simp [Fin.forall_fin_two]
  rw [hset, poiVec_pi, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [poissonMeasure_zero, poissonMeasure_singleton_eq, pw_one,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, neg_add, Real.exp_add]
  congr 1
  ring

/-- **Lemma 8.8** (`lem:strip`) on the product Poisson law: regions `V`, `R ∩ C`, `R \ C`,
`C \ (V ∪ R)` with means `a 0` to `a 3`; no point in `V`, at least one in `R`, exactly one in
`C \ V`. -/
theorem poiVec_strip (a : Fin 4 → ℝ≥0) :
    poiVec a {c | c 0 = 0 ∧ 1 ≤ c 1 + c 2 ∧ c 1 + c 3 = 1} =
      ENNReal.ofReal (Real.exp (-((a 0 : ℝ) + a 1 + a 3)) *
        (a 3 * (1 - Real.exp (-(a 2 : ℝ))) + a 1)) := by
  have hset : {c : Fin 4 → ℕ | c 0 = 0 ∧ 1 ≤ c 1 + c 2 ∧ c 1 + c 3 = 1} =
      Set.univ.pi ![({0} : Set ℕ), {1}, univ, {0}] ∪
        Set.univ.pi ![({0} : Set ℕ), {0}, Ici 1, {1}] := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies,
      Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Set.mem_singleton_iff, Set.mem_Ici, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl, true_and]
    constructor <;> intro h <;> omega
  have hdisj : Disjoint (Set.univ.pi ![({0} : Set ℕ), {1}, univ, {0}])
      (Set.univ.pi ![({0} : Set ℕ), {0}, Ici 1, {1}]) := by
    refine Set.disjoint_left.mpr fun c hc hc' => ?_
    have h1 : c 1 ∈ ({1} : Set ℕ) := hc 1 (Set.mem_univ _)
    have h1' : c 1 ∈ ({0} : Set ℕ) := hc' 1 (Set.mem_univ _)
    rw [Set.mem_singleton_iff] at h1 h1'
    omega
  rw [hset, measure_union hdisj (measurableSet_countVecs _), poiVec_pi, poiVec_pi,
    Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, measure_univ, mul_one]
  rw [poissonMeasure_zero, poissonMeasure_singleton_eq, poissonMeasure_zero, poissonMeasure_zero,
    poissonMeasure_Ici_one, poissonMeasure_singleton_eq, pw_one, pw_one]
  have e2 := WP_P5b.one_sub_exp_neg_nonneg (NNReal.coe_nonneg (a 2))
  have ha3 := NNReal.coe_nonneg (a 3)
  have ha1 := NNReal.coe_nonneg (a 1)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [neg_add, neg_add, Real.exp_add, Real.exp_add]
  ring

/-- **Lemma 8.13(e)** (`lem:law3`) on the product Poisson law: regions `V`, `W_ρ`, `W_ρ' \ W_ρ`
with means `a 0`, `a 1`, `a 2`; no point in `V`, two points in `W_ρ'`, at most one of them in
`W_ρ`. The value is `e^{-U} Υ(Λ(ρ), Λ(ρ') - Λ(ρ))`. -/
theorem poiVec_law3_high (a : Fin 3 → ℝ≥0) :
    poiVec a {c | c 0 = 0 ∧ c 1 + c 2 = 2 ∧ c 1 ≤ 1} =
      ENNReal.ofReal (Real.exp (-((a 0 : ℝ) + a 1 + a 2)) * ups (a 1) (a 2)) := by
  have hset : {c : Fin 3 → ℕ | c 0 = 0 ∧ c 1 + c 2 = 2 ∧ c 1 ≤ 1} =
      ↑({![0, 0, 2], ![0, 1, 1]} : Finset (Fin 3 → ℕ)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, funext_iff, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    omega
  rw [hset, poiVec_finset, Finset.sum_pair (by decide), Fin.prod_univ_three, Fin.prod_univ_three]
  have h := sum_range_two_pw_mul_pw (a 1 : ℝ) (a 2 : ℝ)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pw_zero] at h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pw_zero]
  rw [show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl] at h
  congr 1
  rw [mul_assoc, mul_assoc, ← mul_add, h, neg_add, neg_add, neg_add, Real.exp_add, Real.exp_add,
    Real.exp_add]
  ring

/-- **Lemma 8.13(f)** (`lem:law3`) on the product Poisson law: no point in `V`, at most two
points in `W_ρ` and three in `W_ρ'`. The value is `e^{-U} Υ'(Λ(ρ), Λ(ρ') - Λ(ρ))`. -/
theorem poiVec_law3_low (a : Fin 3 → ℝ≥0) :
    poiVec a {c | c 0 = 0 ∧ c 1 ≤ 2 ∧ c 1 + c 2 = 3} =
      ENNReal.ofReal (Real.exp (-((a 0 : ℝ) + a 1 + a 2)) * ups3 (a 1) (a 2)) := by
  have hset : {c : Fin 3 → ℕ | c 0 = 0 ∧ c 1 ≤ 2 ∧ c 1 + c 2 = 3} =
      ↑({![0, 0, 3], ![0, 1, 2], ![0, 2, 1]} : Finset (Fin 3 → ℕ)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, funext_iff, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    omega
  rw [hset, poiVec_finset, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
  have h := sum_range_three_pw_mul_pw (a 1 : ℝ) (a 2 : ℝ)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pw_zero] at h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pw_zero]
  rw [show (3 : ℕ) - 0 = 3 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
    show (3 : ℕ) - 2 = 1 from rfl] at h
  congr 1
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add, ← add_assoc, h, neg_add, neg_add,
    neg_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- **Lemma 8.14** (`lem:pieces3`) on the product Poisson law: regions `V_s`, `A₁` (ring outside
`B(v_k, ρ')`), `A₂` (ring inside it), `W_ρ`, `W_ρ' \ W_ρ` with means `a 0` to `a 4`; no point in
`V_s` and `A₂`, at least one in `A₁`, two points in `W_ρ'`, at most one of them in `W_ρ` (the
event `F₀` of the proof). The value is `e^{-U}(1 - e^{-Δ}) Υ(|W_ρ|, |W_ρ'| - |W_ρ|)`. -/
theorem poiVec_pieces3 (a : Fin 5 → ℝ≥0) :
    poiVec a {c | c 0 = 0 ∧ 1 ≤ c 1 ∧ c 2 = 0 ∧ c 3 + c 4 = 2 ∧ c 3 ≤ 1} =
      ENNReal.ofReal (Real.exp (-((a 0 : ℝ) + a 2 + a 3 + a 4)) *
        (1 - Real.exp (-(a 1 : ℝ))) * ups (a 3) (a 4)) := by
  have hset : {c : Fin 5 → ℕ | c 0 = 0 ∧ 1 ≤ c 1 ∧ c 2 = 0 ∧ c 3 + c 4 = 2 ∧ c 3 ≤ 1} =
      Set.univ.pi ![({0} : Set ℕ), Ici 1, {0}, {0}, {2}] ∪
        Set.univ.pi ![({0} : Set ℕ), Ici 1, {0}, {1}, {1}] := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_pi, Set.mem_univ, true_implies,
      Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Set.mem_singleton_iff, Set.mem_Ici, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 4)) = (3 : Fin 5) from rfl,
      show (Fin.succ (Fin.succ (2 : Fin 3))) = (4 : Fin 5) from rfl]
    constructor <;> intro h <;> omega
  have hdisj : Disjoint (Set.univ.pi ![({0} : Set ℕ), Ici 1, {0}, {0}, {2}])
      (Set.univ.pi ![({0} : Set ℕ), Ici 1, {0}, {1}, {1}]) := by
    refine Set.disjoint_left.mpr fun c hc hc' => ?_
    have h1 : c 3 ∈ ({0} : Set ℕ) := hc 3 (Set.mem_univ _)
    have h1' : c 3 ∈ ({1} : Set ℕ) := hc' 3 (Set.mem_univ _)
    rw [Set.mem_singleton_iff] at h1 h1'
    omega
  rw [← ENNReal.ofReal_toReal (poiVec_ne_top a _)]
  congr 1
  rw [hset, measure_union hdisj (measurableSet_countVecs _),
    ENNReal.toReal_add (poiVec_ne_top a _) (poiVec_ne_top a _), poiVec_pi_toReal,
    poiVec_pi_toReal, Fin.prod_univ_five, Fin.prod_univ_five]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  rw [show (Ici 1 : Set ℕ) = Ici (0 + 1) from rfl, poissonMeasure_Ici_succ_toReal]
  simp only [poissonMeasure_singleton_toReal, Nat.cast_zero, poiCdf_zero, pw_zero, pw_one, pw_two]
  unfold ups
  rw [neg_add, neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-! ### Monotonicity of the values in the areas -/

/-- The value `Λ e^{-U}` of Lemma 8.7 decreases when `Λ` is replaced by a lower bound and `U` by
an upper bound (proof of Proposition 8.9, paper:1439). -/
theorem law_value_le {L Λ U U' : ℝ} (hL : 0 ≤ L) (hLΛ : L ≤ Λ) (hU : U ≤ U') :
    L * Real.exp (-U') ≤ Λ * Real.exp (-U) :=
  mul_le_mul hLΛ (Real.exp_le_exp.mpr (neg_le_neg hU)) (Real.exp_pos _).le (hL.trans hLΛ)

/-- The value `e^{-U}[Λ(1 - e^{-Δ}) + Λ^ring]` of Lemma 8.8 decreases in `U` and increases in
`Λ`, `Δ` and `Λ^ring` (proof of Proposition 8.9, paper:1439). -/
theorem strip_value_le {U U' L Λ D Δ Lr Λr : ℝ} (hU : U ≤ U') (hL : 0 ≤ L) (hLΛ : L ≤ Λ)
    (hD : 0 ≤ D) (hDΔ : D ≤ Δ) (hLr : 0 ≤ Lr) (hLrΛr : Lr ≤ Λr) :
    Real.exp (-U') * (L * (1 - Real.exp (-D)) + Lr) ≤
      Real.exp (-U) * (Λ * (1 - Real.exp (-Δ)) + Λr) := by
  have hD' := WP_P5b.one_sub_exp_neg_nonneg hD
  have hDΔ' : 1 - Real.exp (-D) ≤ 1 - Real.exp (-Δ) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hDΔ)]
  refine mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hU)) ?_ (by positivity) (Real.exp_pos _).le
  exact add_le_add (mul_le_mul hLΛ hDΔ' hD' (hL.trans hLΛ)) hLrΛr

/-- The value `e^{-U} Υ(L, R)` of Lemma 8.13(e) decreases in `U` and increases in `L` and `R`
(proof of Proposition 8.15, paper:1762-1768). -/
theorem law3High_value_le {U U' L Λ R P : ℝ} (hU : U ≤ U') (hL : 0 ≤ L) (hLΛ : L ≤ Λ)
    (hR : 0 ≤ R) (hRP : R ≤ P) :
    Real.exp (-U') * ups L R ≤ Real.exp (-U) * ups Λ P :=
  mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hU)) (ups_le_ups hL hR hLΛ hRP) (ups_nonneg hL hR)
    (Real.exp_pos _).le

/-- The value `e^{-U} Υ'(L, R)` of Lemma 8.13(f) decreases in `U` and increases in `L` and `R`
(proof of Proposition 8.15, paper:1762-1768). -/
theorem law3Low_value_le {U U' L Λ R P : ℝ} (hU : U ≤ U') (hL : 0 ≤ L) (hLΛ : L ≤ Λ)
    (hR : 0 ≤ R) (hRP : R ≤ P) :
    Real.exp (-U') * ups3 L R ≤ Real.exp (-U) * ups3 Λ P :=
  mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hU)) (ups3_le_ups3 hL hR hLΛ hRP)
    (ups3_nonneg hL hR) (Real.exp_pos _).le

/-- The value `e^{-U}(1 - e^{-Δ}) Υ(L, R)` of Lemma 8.14 decreases in `U` and increases in `Δ`,
`L` and `R` (proof of Proposition 8.15, paper:1762-1768). -/
theorem pieces3_value_le {U U' D Δ L Λ R P : ℝ} (hU : U ≤ U') (hD : 0 ≤ D) (hDΔ : D ≤ Δ)
    (hL : 0 ≤ L) (hLΛ : L ≤ Λ) (hR : 0 ≤ R) (hRP : R ≤ P) :
    Real.exp (-U') * (1 - Real.exp (-D)) * ups L R ≤
      Real.exp (-U) * (1 - Real.exp (-Δ)) * ups Λ P := by
  have hD' := WP_P5b.one_sub_exp_neg_nonneg hD
  have hDΔ' : 1 - Real.exp (-D) ≤ 1 - Real.exp (-Δ) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hDΔ)]
  refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hU)) hDΔ' hD'
    (Real.exp_pos _).le) (ups_le_ups hL hR hLΛ hRP) (ups_nonneg hL hR) ?_
  exact mul_nonneg (Real.exp_pos _).le (hD'.trans hDΔ')

end

end TSPConstant
