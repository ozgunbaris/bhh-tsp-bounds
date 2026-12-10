/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Pieces.Window
import TSPConstant.OKeefe.Upper.PoissonSuperposition

/-!
# Split of independent points over the cells of a partition

Owned by WP-U6a, helper of `Upper/Spur/Pieces` (item 1 of the route of Theorem 9.11 in
`lean_work/wp/WP-U6a.md`; the multinomial step of Lemma 9.12 `ub:lem:pieces`): the pieces of
the spurs are disjoint windows of a neighbour strip, and the vertices of the neighbour in these
windows are split by the cell each vertex falls into.

* `pi_eq_sum_pi_restrict`: the law of `k` i.i.d. points is the sum over the assignments of the
  points to the cells of the products of the restrictions of the law to the cells.
* `lintegral_pi_eq_sum_restrict`: the same for Lebesgue integrals.
* `pi_restrict_eq_smul_pi_cond`: each product of restrictions is the product of the cell masses
  times the product of the conditional laws of the cells.
* `lintegral_pi_restrict_cell`: a function of the points of one cell integrates against `j`
  independent points with the conditional law of that cell.
* `measurePreserving_sigmaCurry`, `lintegral_pi_restrict_cells`: the same for the points of all
  cells at once, grouped by cells (independent families with the conditional laws).
* `cond_prod_univ`, `prod_univ_apply`, `cond_unit_Ioc`: masses and conditional laws of the
  vertical cells `A × ℝ` and of the subintervals of `(0, 1]`.
* `prod_weight_eq_of_hist`, `poissonProb_mul_sum_hist`: Poisson splitting of the counts, the
  cell counts of a Poisson number of points are independent Poisson variables.
* `ae_pi_restrict_mem`, `lintegral_pi_eq_sum_hist`, `tsum_poissonProb_lintegral_split`: Lemma
  9.12 for a fixed number of points and for a Poisson number of points (independent Poisson
  counts per cell and, given the counts, independent points with the conditional laws).
* `winPairs`, `lintegral_iStrip_split`: Lemma 9.12 for the window `(0, T]` of an infinite
  strip, with the pairs (rescaled position, height) of its vertices.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6a

/-- The multinomial split of Lemma 9.12 `ub:lem:pieces` in measure form: for a finite partition
`U` of the space into measurable sets, the law of `k` independent points with law `ν` is the
sum, over the assignments `a` of the points to the cells, of the products of the restrictions
`ν|U (a i)`. -/
theorem pi_eq_sum_pi_restrict {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) [SigmaFinite ν] (U : ι → Set α) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ) (k : ℕ) :
    Measure.pi (fun _ : Fin k => ν) =
      ∑ a : Fin k → ι, Measure.pi fun i => ν.restrict (U (a i)) := by
  classical
  have hν : ∀ s : Set α, ν s = ∑ c, ν.restrict (U c) s := by
    intro s
    have h := Measure.restrict_iUnion (μ := ν) hdisj hU
    rw [hcov, Measure.restrict_univ, Measure.sum_fintype] at h
    conv_lhs => rw [h]
    simp
  refine Measure.pi_eq fun s _ => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.pi_pi]
  simp_rw [hν]
  rw [Finset.prod_univ_sum]
  simp

/-- Lebesgue integral form of `pi_eq_sum_pi_restrict`. -/
theorem lintegral_pi_eq_sum_restrict {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) [SigmaFinite ν] (U : ι → Set α) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ) (k : ℕ)
    (f : (Fin k → α) → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin k => ν) =
      ∑ a : Fin k → ι, ∫⁻ x, f x ∂(Measure.pi fun i => ν.restrict (U (a i))) := by
  rw [pi_eq_sum_pi_restrict ν U hU hdisj hcov k, lintegral_finsetSum_measure]

/-- The weights of the multinomial split: for a finite measure `ν` whose cells have positive
mass, the product of the restrictions `ν|U (a i)` is `∏ i, ν (U (a i))` times the product of
the conditional laws `ν[|U (a i)]` (Lemma 9.12 `ub:lem:pieces`: given their cells, the points
are independent with the conditional laws of their cells). -/
theorem pi_restrict_eq_smul_pi_cond {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (U : ι → Set α) (h0 : ∀ c, ν (U c) ≠ 0) {k : ℕ} (a : Fin k → ι) :
    Measure.pi (fun i => ν.restrict (U (a i))) =
      (∏ i, ν (U (a i))) • Measure.pi fun i => ν[|U (a i)] := by
  have hr : ∀ c, ν.restrict (U c) = ν (U c) • ν[|U c] := by
    intro c
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel (h0 c) (measure_ne_top ν _),
      one_smul]
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hr (a i), smul_apply, smul_eq_mul]

/-- The points of one cell (Lemma 9.12 `ub:lem:pieces`): for an assignment `a` of `k`
independent points with law `ν` to the cells and a function of the points assigned to the
cell `c` (indexed by `Fin j` through `e`), the integral against the product of the restrictions
is the product of the cell masses times the integral against `j` independent points with the
conditional law of the cell `c`. -/
theorem lintegral_pi_restrict_cell {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (U : ι → Set α) (h0 : ∀ c, ν (U c) ≠ 0) {k : ℕ} (a : Fin k → ι)
    (c : ι) {j : ℕ} (e : {i // a i = c} ≃ Fin j) (F : (Fin j → α) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ x, F (fun l => x (e.symm l).1) ∂(Measure.pi fun i => ν.restrict (U (a i))) =
      (∏ i, ν (U (a i))) * ∫⁻ y, F y ∂(Measure.pi fun _ : Fin j => ν[|U c]) := by
  have hP : ∀ i, IsProbabilityMeasure (ν[|U (a i)]) := fun i => cond_isProbabilityMeasure (h0 _)
  rw [pi_restrict_eq_smul_pi_cond ν U h0 a, lintegral_smul_measure, smul_eq_mul]
  congr 1
  let emb : Fin j ↪ Fin k := ⟨fun l => (e.symm l).1, fun l l' h => e.symm.injective
    (Subtype.ext h)⟩
  have hmp := BHHBounds.Upper.measurePreserving_pi_emb_gen (fun i => ν[|U (a i)]) emb
  have hlaw : (Measure.pi fun l : Fin j => ν[|U (a (emb l))]) =
      Measure.pi fun _ : Fin j => ν[|U c] := by
    congr 1
    funext l
    rw [show a (emb l) = c from (e.symm l).2]
  rw [hlaw] at hmp
  exact hmp.lintegral_comp hF

/-- Currying the coordinates of a product measure indexed by a sigma type gives the product of
the products over the fibres. -/
theorem measurePreserving_sigmaCurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ c, Fintype (κ c)] {α : Type*} [MeasurableSpace α] (μ : (Σ c, κ c) → Measure α)
    [∀ σ, SigmaFinite (μ σ)] (ν' : (c : ι) → κ c → Measure α)
    (hν' : ∀ c l, μ ⟨c, l⟩ = ν' c l) :
    MeasurePreserving (fun x : (Σ c, κ c) → α => fun c l => x ⟨c, l⟩) (Measure.pi μ)
      (Measure.pi fun c => Measure.pi fun l => ν' c l) := by
  classical
  have hν'' : (fun c => Measure.pi fun l => ν' c l) = fun c => Measure.pi fun l => μ ⟨c, l⟩ :=
    funext fun c => by simp only [hν']
  rw [hν'']
  have hunc : Measurable (fun y : (c : ι) → κ c → α => fun σ : Σ c, κ c => y σ.1 σ.2) :=
    Measurable.of_eval fun σ => (measurable_pi_apply σ.2).comp (measurable_pi_apply σ.1)
  have hcur : Measurable (fun x : (Σ c, κ c) → α => fun c l => x ⟨c, l⟩) :=
    Measurable.of_eval fun c => Measurable.of_eval fun l => measurable_pi_apply _
  have heq : Measure.pi μ = (Measure.pi fun c => Measure.pi fun l => μ ⟨c, l⟩).map
      (fun y : (c : ι) → κ c → α => fun σ : Σ c, κ c => y σ.1 σ.2) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hunc (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : (c : ι) → κ c → α => fun σ : Σ c, κ c => y σ.1 σ.2) ⁻¹'
        Set.pi Set.univ s = Set.pi Set.univ fun c => Set.pi Set.univ fun l => s ⟨c, l⟩ := by
      ext y
      simp [Sigma.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_sigma]
  refine ⟨hcur, ?_⟩
  rw [heq, Measure.map_map hcur hunc]
  exact Measure.map_id

/-- The points of all cells at once (Lemma 9.12 `ub:lem:pieces`): for an assignment `a` of `r`
independent points with law `ν` to the cells, indexed in the cell `c` by `Fin (j c)` through
`e c`, a function of the points grouped by cells integrates against the product of the
restrictions as the product of the cell masses times its integral against independent families
of `j c` independent points with the conditional law of the cell `c`. -/
theorem lintegral_pi_restrict_cells {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) [IsFiniteMeasure ν] (U : ι → Set α) (h0 : ∀ c, ν (U c) ≠ 0) {r : ℕ}
    (a : Fin r → ι) (j : ι → ℕ) (e : ∀ c, {i // a i = c} ≃ Fin (j c))
    (F : ((c : ι) → Fin (j c) → α) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (fun c l => x ((e c).symm l).1) ∂(Measure.pi fun i => ν.restrict (U (a i))) =
      (∏ i, ν (U (a i))) *
        ∫⁻ y, F y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) := by
  have hP : ∀ c, IsProbabilityMeasure (ν[|U c]) := fun c => cond_isProbabilityMeasure (h0 c)
  rw [pi_restrict_eq_smul_pi_cond ν U h0 a, lintegral_smul_measure, smul_eq_mul]
  congr 1
  obtain ⟨E, hE⟩ : ∃ E : (Σ c, Fin (j c)) ≃ Fin r, ∀ c l, E ⟨c, l⟩ = ((e c).symm l).1 :=
    ⟨(Equiv.sigmaCongrRight fun c => (e c).symm).trans (Equiv.sigmaFiberEquiv a),
      fun _ _ => rfl⟩
  have hE' : ∀ c l, a (E ⟨c, l⟩) = c := fun c l => by
    rw [hE]
    exact ((e c).symm l).2
  have hmp1 : MeasurePreserving (fun x : Fin r → α => fun σ => x (E σ))
      (Measure.pi fun i => ν[|U (a i)])
      (Measure.pi fun σ : Σ c, Fin (j c) => ν[|U (a (E σ))]) :=
    BHHBounds.Upper.measurePreserving_pi_equiv E _
  have hmp2 : MeasurePreserving (fun x : (Σ c, Fin (j c)) → α => fun c l => x ⟨c, l⟩)
      (Measure.pi fun σ : Σ c, Fin (j c) => ν[|U (a (E σ))])
      (Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) :=
    measurePreserving_sigmaCurry (fun σ : Σ c, Fin (j c) => ν[|U (a (E σ))])
      (fun c _ => ν[|U c]) fun c l => by simp only [hE']
  have h := (hmp2.comp hmp1).lintegral_comp hF
  refine Eq.trans ?_ h
  refine lintegral_congr fun x => ?_
  simp only [Function.comp_apply, hE]

/-- The conditional law of a vertical cell `A × β` under a product with a probability measure
in the second factor is the conditional law of `A` times that measure (Lemma 9.12: given that a
vertex of the neighbour strip lies in a piece window, its position is uniform on the window and
its height keeps the law `heightLaw`). -/
theorem cond_prod_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α)
    (μ₂ : Measure β) [SFinite μ₁] [IsProbabilityMeasure μ₂] (A : Set α) :
    (μ₁.prod μ₂)[|A ×ˢ Set.univ] = μ₁[|A].prod μ₂ := by
  have h1 : (μ₁.prod μ₂).restrict (A ×ˢ Set.univ) = (μ₁.restrict A).prod μ₂ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h2 : (μ₁.prod μ₂) (A ×ˢ Set.univ) = μ₁ A := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, h1, h2, Measure.prod_smul_left]

/-- The mass of a vertical cell `A × β` is the mass of `A`. -/
theorem prod_univ_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α)
    (μ₂ : Measure β) [SFinite μ₁] [IsProbabilityMeasure μ₂] (A : Set α) :
    (μ₁.prod μ₂) (A ×ˢ Set.univ) = μ₁ A := by
  rw [Measure.prod_prod, measure_univ, mul_one]

/-- The uniform law on `(0, 1]` conditioned on a subinterval `(a, b]` with `0 ≤ a < b ≤ 1` is
`(b - a)⁻¹` times Lebesgue measure on `(a, b]`. -/
theorem cond_unit_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ((volume : Measure ℝ).restrict (Ioc 0 1))[|Ioc a b] =
      (ENNReal.ofReal (b - a))⁻¹ • (volume : Measure ℝ).restrict (Ioc a b) := by
  have hsub : Ioc a b ⊆ Ioc 0 1 := Set.Ioc_subset_Ioc ha hb
  rw [ProbabilityTheory.cond, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioc]

section Counts

open BHHBounds.Upper (poissonProb hist card_hist_mul_fact)

/-- The product of the cell weights along an assignment depends only on its histogram. -/
theorem prod_weight_eq_of_hist {M r : ℕ} (p : Fin M → ℝ) (a : Fin r → Fin M) :
    ∏ i, p (a i) = ∏ c, p c ^ hist a c := by
  rw [← Finset.prod_fiberwise' Finset.univ a p]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Finset.prod_const]
  rfl

/-- Poisson splitting over `M` cells (the counting part of Lemma 9.12 `ub:lem:pieces`): if
`N` is Poisson with mean `lam` and each of the `N` points falls independently into the cell `c`
with probability `p c`, the cell counts are independent Poisson variables with means
`lam * p c`. -/
theorem poissonProb_mul_sum_hist {M : ℕ} (lam : ℝ) (p : Fin M → ℝ) (hp : ∑ c, p c = 1)
    (j : Fin M → ℕ) :
    poissonProb lam (∑ c, j c) *
        ∑ a ∈ Finset.univ.filter (fun a : Fin (∑ c, j c) → Fin M => hist a = j),
          ∏ i, p (a i) =
      ∏ c, poissonProb (lam * p c) (j c) := by
  set r := ∑ c, j c with hr
  have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => hist a = j),
      ∏ i, p (a i) =
      ((Finset.univ.filter (fun a : Fin r → Fin M => hist a = j)).card : ℝ) *
        ∏ c, p c ^ j c := by
    rw [Finset.cast_card, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [prod_weight_eq_of_hist, (Finset.mem_filter.mp ha).2, one_mul]
  have hcard := card_hist_mul_fact M r j hr.symm
  have hfact : (∏ c, ((j c).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ => by positivity
  have hcardR : ((Finset.univ.filter (fun a : Fin r → Fin M => hist a = j)).card : ℝ) =
      (r.factorial : ℝ) / ∏ c, ((j c).factorial : ℝ) := by
    rw [eq_div_iff hfact]
    exact_mod_cast hcard
  rw [hsum, hcardR]
  unfold poissonProb
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hexp : ∑ c, -(lam * p c) = -lam := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hp, mul_one]
  have hpow : ∏ c, (lam * p c) ^ j c = lam ^ r * ∏ c, p c ^ j c := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hexp, hpow]
  have hr0 : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end Counts

section Assembly

open BHHBounds.Upper (hist)

/-- Under the product of the restrictions `ν|U (a i)`, almost every point `i` lies in its cell
`U (a i)`. -/
theorem ae_pi_restrict_mem {α ι : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    (U : ι → Set α) (hU : ∀ c, MeasurableSet (U c)) {r : ℕ} (a : Fin r → ι) :
    ∀ᵐ x ∂(Measure.pi fun i => ν.restrict (U (a i))), ∀ i, x i ∈ U (a i) := by
  refine ae_all_iff.mpr fun i => ?_
  have h1 : ν.restrict (U (a i)) (U (a i))ᶜ = 0 := by
    rw [Measure.restrict_apply (hU _).compl]
    simp
  rw [ae_iff]
  exact Measure.pi_eval_preimage_null (fun i => ν.restrict (U (a i))) h1

/-- Lemma 9.12 `ub:lem:pieces` for a fixed number `r` of points: if a function of `r`
independent points with law `ν` equals, on the cells of each assignment `a`, a function of the
points grouped by cells, its integral is the sum over the assignments of the cell masses times
the integral against independent families with the conditional laws of the cells. -/
theorem lintegral_pi_eq_sum_hist {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {M : ℕ} (U : Fin M → Set α) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ)
    (h0 : ∀ c, ν (U c) ≠ 0) (r : ℕ) (f : (Fin r → α) → ℝ≥0∞)
    (F : (j : Fin M → ℕ) → ((c : Fin M) → Fin (j c) → α) → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (e : ∀ (a : Fin r → Fin M) (c : Fin M), {i // a i = c} ≃ Fin (hist a c))
    (hf : ∀ a x, (∀ i, x i ∈ U (a i)) → f x = F (hist a) (fun c l => x ((e a c).symm l).1)) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin r => ν) =
      ∑ a : Fin r → Fin M, (∏ i, ν (U (a i))) *
        ∫⁻ y, F (hist a) y
          ∂(Measure.pi fun c => Measure.pi fun _ : Fin (hist a c) => ν[|U c]) := by
  rw [lintegral_pi_eq_sum_restrict ν U hU hdisj hcov r f]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lintegral_pi_restrict_cells ν U h0 a (hist a) (e a) (F (hist a)) (hF _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pi_restrict_mem ν U hU a] with x hx using hf a x hx

/-- Lemma 9.12 `ub:lem:pieces` (Poisson splitting of independent points): for a Poisson number
of independent points with law `ν` and a function that, on the cells of each assignment, is a
function of the points grouped by cells, the mean equals the mean over independent Poisson
counts with means `lam * ν (U c)` and, given the counts, independent points with the
conditional laws of the cells. -/
theorem tsum_poissonProb_lintegral_split {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {M : ℕ} (U : Fin M → Set α) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ)
    (h0 : ∀ c, ν (U c) ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) (f : (r : ℕ) → (Fin r → α) → ℝ≥0∞)
    (F : (j : Fin M → ℕ) → ((c : Fin M) → Fin (j c) → α) → ℝ≥0∞) (hF : ∀ j, Measurable (F j))
    (e : ∀ (r : ℕ) (a : Fin r → Fin M) (c : Fin M), {i // a i = c} ≃ Fin (hist a c))
    (hf : ∀ r a x, (∀ i, x i ∈ U (a i)) →
      f r x = F (hist a) (fun c l => x ((e r a c).symm l).1)) :
    ∑' r, ENNReal.ofReal (BHHBounds.Upper.poissonProb lam r) *
        ∫⁻ x, f r x ∂(Measure.pi fun _ : Fin r => ν) =
      ∑' j : Fin M → ℕ,
        ENNReal.ofReal (∏ c, BHHBounds.Upper.poissonProb (lam * (ν (U c)).toReal) (j c)) *
          ∫⁻ y, F j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) := by
  classical
  set p : Fin M → ℝ := fun c => (ν (U c)).toReal with hpdef
  have hpnn : ∀ c, 0 ≤ p c := fun c => ENNReal.toReal_nonneg
  have hνp : ∀ c, ν (U c) = ENNReal.ofReal (p c) :=
    fun c => (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hp1 : ∑ c, p c = 1 := by
    have h := measure_biUnion_finset (μ := ν) (s := Finset.univ) (f := U)
      (fun c _ d _ hcd => hdisj hcd) (fun c _ => hU c)
    simp only [Finset.mem_univ, Set.iUnion_true, hcov, measure_univ] at h
    rw [hpdef]
    dsimp only
    rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top ν _), ← h, ENNReal.toReal_one]
  set I : (j : Fin M → ℕ) → ℝ≥0∞ := fun j =>
    ∫⁻ y, F j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) with hIdef
  set P : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (BHHBounds.Upper.poissonProb lam r) with hPdef
  set T : ℕ → (Fin M → ℕ) → ℝ≥0∞ := fun r j =>
    P r * ((∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin M => hist a = j),
      ∏ i, ν (U (a i))) * I j) with hTdef
  have hrow : ∀ r, P r * ∫⁻ x, f r x ∂(Measure.pi fun _ : Fin r => ν) =
      ∑ j ∈ Finset.Nat.antidiagonalTuple M r, T r j := by
    intro r
    rw [lintegral_pi_eq_sum_hist ν U hU hdisj hcov h0 r (f r) F hF (e r) (hf r)]
    simp only [hTdef]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := hist) (t := Finset.Nat.antidiagonalTuple M r)
      (fun a _ => Finset.Nat.mem_antidiagonalTuple.mpr (BHHBounds.Upper.sum_hist a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : hist a = j := (Finset.mem_filter.mp ha).2
    simp only [hIdef]
    rw [ha']
  have hfib : ∀ r, ∑ j ∈ Finset.Nat.antidiagonalTuple M r, T r j =
      ∑' j : (fun j : Fin M → ℕ => ∑ s, j s) ⁻¹' {r}, T (∑ s, (j : Fin M → ℕ) s) j := by
    intro r
    have hset : (fun j : Fin M → ℕ => ∑ s, j s) ⁻¹' {r} =
        ((Finset.Nat.antidiagonalTuple M r : Finset (Fin M → ℕ)) : Set (Fin M → ℕ)) := by
      ext j
      simp [Finset.Nat.mem_antidiagonalTuple]
    have h1 : ∀ j : (fun j : Fin M → ℕ => ∑ s, j s) ⁻¹' {r},
        T (∑ s, (j : Fin M → ℕ) s) j = T r j := fun j => by
      have hj : ∑ s, (j : Fin M → ℕ) s = r := j.2
      rw [hj]
    rw [tsum_congr h1, _root_.tsum_subtype, hset, ← sum_eq_tsum_indicator]
  have hcell : ∀ j : Fin M → ℕ, T (∑ s, j s) j =
      ENNReal.ofReal (∏ c, BHHBounds.Upper.poissonProb (lam * p c) (j c)) * I j := by
    intro j
    simp only [hTdef, hPdef]
    rw [← mul_assoc]
    congr 1
    have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin (∑ s, j s) → Fin M => hist a = j),
        ∏ i, ν (U (a i)) =
        ENNReal.ofReal (∑ a ∈ Finset.univ.filter
          (fun a : Fin (∑ s, j s) → Fin M => hist a = j), ∏ i, p (a i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.prod_nonneg fun i _ => hpnn _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hpnn _]
      exact Finset.prod_congr rfl fun i _ => hνp _
    rw [hsum, ← ENNReal.ofReal_mul (BHHBounds.Upper.poissonProb_nonneg hlam _),
      poissonProb_mul_sum_hist lam p hp1 j]
  refine (tsum_congr fun r => (hrow r).trans (hfib r)).trans ?_
  rw [tsum_fiberwise (fun j : Fin M → ℕ => T (∑ s, j s) j) (fun j => ∑ s, j s)]
  exact tsum_congr hcell

/-- The pairs (rescaled position, height) of the vertices `1, ..., k` of the infinite strip
in the window `(0, T]`. -/
noncomputable def winPairs (T : ℝ) (k : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : Fin k → ℝ × ℝ :=
  fun i => ((iPoint ω (i.val + 1)).1 / T, (iPoint ω (i.val + 1)).2)

/-- Lemma 9.12 `ub:lem:pieces` for the window `(0, T]` of an infinite strip: if a function of
the strip is, on the event of `k` vertices in the window, a symmetric function of their pairs
(rescaled position, height), and that function is, on the cells of each assignment, a function
of the pairs grouped by cells, then its mean is the mean over independent Poisson cell counts
with means `h T ν (U c)` and, given the counts, independent pairs with the conditional laws of
the cells (`ν = Unif(0, 1] ⊗ heightLaw`). -/
theorem lintegral_iStrip_split (G : StripGrid) {T : ℝ} (hT : 0 < T) {M : ℕ}
    (U : Fin M → Set (ℝ × ℝ)) (hU : ∀ c, MeasurableSet (U c))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hcov : ⋃ c, U c = Set.univ)
    (h0 : ∀ c, ((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw (U c) ≠ 0)
    (Φ : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞) (f : (r : ℕ) → (Fin r → ℝ × ℝ) → ℝ≥0∞)
    (hfm : ∀ r, Measurable (f r)) (hfs : ∀ r, ∀ σ : Equiv.Perm (Fin r), ∀ x, f r (x ∘ σ) = f r x)
    (hΦ : ∀ k, ∀ ω ∈ iWinEvent T k, Φ ω = f k (winPairs T k ω))
    (F : (j : Fin M → ℕ) → ((c : Fin M) → Fin (j c) → ℝ × ℝ) → ℝ≥0∞)
    (hF : ∀ j, Measurable (F j))
    (e : ∀ (r : ℕ) (a : Fin r → Fin M) (c : Fin M), {i // a i = c} ≃ Fin (hist a c))
    (hf : ∀ r a x, (∀ i, x i ∈ U (a i)) →
      f r x = F (hist a) (fun c l => x ((e r a c).symm l).1)) :
    ∫⁻ ω, Φ ω ∂(iStrip G) =
      ∑' j : Fin M → ℕ,
        ENNReal.ofReal (∏ c, BHHBounds.Upper.poissonProb
          (G.h * T * (((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw (U c)).toReal)
          (j c)) *
          ∫⁻ y, F j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) =>
            (((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw)[|U c]) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hP : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hlam : 0 ≤ G.h * T := by
    have := G.h_pos
    positivity
  rw [lintegral_iStrip_eq_tsum_win G hT Φ]
  have hk : ∀ k, ∫⁻ ω in iWinEvent T k, Φ ω ∂(iStrip G) =
      ENNReal.ofReal (BHHBounds.Upper.poissonProb (G.h * T) k) *
        ∫⁻ x, f k x ∂(Measure.pi fun _ : Fin k =>
          ((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw) := by
    intro k
    rw [setLIntegral_congr_fun (measurableSet_iWinEvent T k) (hΦ k)]
    exact lintegral_iWinEvent_pi G hT k (f k) (hfm k) (hfs k)
  rw [tsum_congr hk]
  exact tsum_poissonProb_lintegral_split _ U hU hdisj hcov h0 hlam f F hF e hf

end Assembly

end TSPConstant.WP_U6a
