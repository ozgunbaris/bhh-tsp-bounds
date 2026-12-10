/-
Copied from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d),
file BHHBounds/Upper/PoissonRenewal.lean. Copyright (c) 2026 Devin O'Keefe. Released under the MIT
license; the license text is in the file LICENSE-OKeefe at the root of this Lean project. Changes:
Sections 1 to 3 (source lines 15-787) and the declarations `stripBoxMeasure`,
`isFiniteMeasure_stripBoxMeasure`, `stripBoxMeasure_univ` of Section 4 (source lines 816-838, under
a new heading) are copied; the import of `BHHBounds.Upper.StripDPBound` is replaced by its copied
Section 2 `TSPConstant.OKeefe.Upper.StripDPGeneric` (comment marked port); the module docstring is
new; in `measurableSet_orderedSimplex` the set is split by `Set.ofPred_and` first, and in
`lintegral_orderedSimplex_mul_factorial` `Filter.EventuallyEq.symm` is replaced by
`Filter.EventuallyEqSet.symm` (comments marked port); `linter.flexible` is off in one proof (comment
marked port); `measurable_pi_lambda _`, a deprecated alias of `Measurable.of_eval` whose function
argument is implicit in Mathlib v4.36.0, is replaced by `Measurable.of_eval` (comments marked port);
the deprecated lemma names `if_pos`, `if_neg`, `dif_pos`, `dif_neg`, `Set.mem_setOf_eq` and
`Measure.smul_apply` were replaced throughout by their new names `ite_eq_left`, `ite_eq_right`,
`dite_eq_left`, `dite_eq_right`, `Set.mem_ofPred_eq` and `smul_apply`, which have the same
statements; the lints `linter.style.longLine`, `linter.style.multiGoal` and `linter.style.haveILetI`
of the Mathlib standard set are off.
-/
-- port: `BHHBounds.Upper.StripDPBound` is replaced by its copied Section 2
import TSPConstant.OKeefe.Upper.StripDPGeneric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

-- port: lints of the Mathlib standard set that are off for this copied file
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.haveILetI false

/-!
# Tour lengths, Poisson probabilities and simplices

Sections 1 to 3 of O'Keefe's `Upper/PoissonRenewal.lean` and the three declarations of its
Section 4 that do not depend on the strip layout:

* Section 1: `tourLength_mono_castLE` (the tour through the first `n` of `r` points is not longer),
  `measurePreserving_pi_emb_gen` and `measurePreserving_pi_equiv` (projection and re-indexing of
  `Measure.pi`), `ae_mem_unitSquarePi`, `tourLength_integrable`, `expectedTourLength_mono`;
* Section 2: `poissonProb lam k = exp (-lam) * lam ^ k / k!`, its sum and first two moments, the
  Chebyshev bound `poisson_chebyshev` and the Chernoff bound `poisson_chernoff_upper`;
* Section 3: the ordered simplex and the gap simplex, the change of variables
  `lintegral_gapSimplex_eq_orderedSimplex`, `volume_not_injective_eq_zero` and the `k!` symmetry
  `lintegral_orderedSimplex_mul_factorial`;
* from Section 4: `stripBoxMeasure M s`, Lebesgue measure on the strip
  `(0, 1] × (s / M, (s + 1) / M]`, with `isFiniteMeasure_stripBoxMeasure` and
  `stripBoxMeasure_univ`.

O'Keefe uses these declarations in his single-strip renewal identity and in his coupling of the
strips with `n` uniform points, which take the place of the strip law of the paper (Lemma 9.2,
`ub:lem:strip`) and of its passage from the strips to `β` (Section 9.8, (U4)); BLUEPRINT.md
Section 4.3 (package WP-U4) generalises them.

The other declarations of Section 4, which lead to `single_strip_renewal_lintegral`, are not
copied. All of them except one use the strip height `11 / 5` and the layout `4 + m` of
`StripDPBound.lean`; the exception, `exp1Measure_Ioi` (source line 981, the tail
`exp1Measure (Ioi a) = ENNReal.ofReal (Real.exp (-a))` for `0 ≤ a`), depends only on
`exp1Measure` of Section 1 of `StripDPBound.lean`, which is not copied either.
-/

namespace BHHBounds.Upper

open MeasureTheory Set Finset BigOperators
open scoped ENNReal NNReal

/-! ## Section 1: `tourLength` Measurability, Symmetry, Integrability & Monotonicity -/

lemma tourLength_mono_castLE {n r : ℕ} (h : n ≤ r) (x : Fin r → ℝ × ℝ) :
    tourLength (fun i : Fin n => x (Fin.castLE h i)) ≤ tourLength x := by
  refine le_ciInf fun σ => ?_
  let L : List (ℝ × ℝ) := (List.finRange r).map (x ∘ σ)
  have hlen : L.length = r := by simp [L]
  let f : Fin n → Fin L.length := fun i => Fin.cast hlen.symm (σ⁻¹ (Fin.castLE h i))
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : σ⁻¹ (Fin.castLE h i) = σ⁻¹ (Fin.castLE h j) := by
      have := congrArg Fin.val hij
      exact Fin.ext (by simpa [f] using this)
    have h2 := σ⁻¹.injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hval : ∀ i : Fin n, L[f i] = x (Fin.castLE h i) := by
    intro i
    simp [L, f]
  calc tourLength (fun i : Fin n => x (Fin.castLE h i))
      ≤ cycleLen L := tourLength_le_cycleLen_of_inj _ L f hf hval
    _ = ∑ i : Fin r, euclidDist (x (σ i)) (x (σ (finRotate r i))) := cycleLen_finRange r (x ∘ σ)

/-- General coordinate-projection measure-preserving lemma for `Measure.pi`. -/
lemma measurePreserving_pi_emb_gen {α : Type*} [MeasurableSpace α] {k n : ℕ}
    (μ : Fin n → Measure α) [∀ j, IsProbabilityMeasure (μ j)] (emb : Fin k ↪ Fin n) :
    MeasurePreserving (fun x : Fin n → α => fun i : Fin k => x (emb i))
      (Measure.pi μ) (Measure.pi fun i : Fin k => μ (emb i)) := by
  have hmeas : Measurable (fun x : Fin n → α => fun i : Fin k => x (emb i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (emb i)  -- port: was `measurable_pi_lambda _`
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set α := fun j =>
    if h : ∃ i : Fin k, emb i = j then s h.choose else Set.univ
  have hpre : (fun x : Fin n → α => fun i : Fin k => x (emb i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx j
      dsimp only [t]
      split_ifs with h
      · have h1 := hx h.choose; rwa [h.choose_spec] at h1
      · trivial
    · intro hx i
      have hj := hx (emb i)
      have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
      dsimp only [t] at hj
      rw [dite_eq_left hex] at hj
      have heq : hex.choose = i := emb.injective hex.choose_spec
      rwa [heq] at hj
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ j : Fin n, μ j (t j) = ∏ j ∈ Finset.univ.image emb, μ j (t j) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hnot : ¬∃ i : Fin k, emb i = j := fun ⟨i, hi⟩ =>
      hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    dsimp only [t]; rw [dite_eq_right hnot]; exact measure_univ
  rw [hprod, Finset.prod_image (fun i _ j _ hij => emb.injective hij)]
  apply Finset.prod_congr rfl
  intro i _
  have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
  dsimp only [t]; rw [dite_eq_left hex]
  have heq : hex.choose = i := emb.injective hex.choose_spec
  rw [heq]

/-- General coordinate-reindexing measure-preserving lemma for `Measure.pi`. -/
lemma measurePreserving_pi_equiv {α : Type*} [MeasurableSpace α] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) (μ : ι₂ → Measure α)
    [∀ j, SigmaFinite (μ j)] :
    MeasurePreserving (fun x : ι₂ → α => fun i : ι₁ => x (e i))
      (Measure.pi μ) (Measure.pi fun i : ι₁ => μ (e i)) := by
  have hmeas : Measurable (fun x : ι₂ → α => fun i : ι₁ => x (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)  -- port: was `measurable_pi_lambda _`
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : ι₂ → α => fun i : ι₁ => x (e i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun j => s (e.symm j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx j; simpa using hx (e.symm j)
    · intro hx i; simpa using hx (e i)
  rw [hpre, Measure.pi_pi]
  exact (Fintype.prod_equiv e (fun i => μ (e i) (s i)) (fun j => μ j (s (e.symm j)))
    (fun i => by simp)).symm

lemma ae_mem_unitSquarePi (n : ℕ) :
    ∀ᵐ x ∂(unitSquarePi n), ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have h : ∀ i : Fin n, ∀ᵐ x ∂(unitSquarePi n), x i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro i
    have hmp : MeasurePreserving (fun x : Fin n → ℝ × ℝ => x i) (unitSquarePi n) unitSquareMeasure :=
      measurePreserving_eval (fun _ : Fin n => unitSquareMeasure) i
    exact hmp.quasiMeasurePreserving.ae ae_mem_unitSquareMeasure
  exact ae_all_iff.mpr h

lemma tourLength_integrable (n : ℕ) : Integrable (tourLength (n := n)) (unitSquarePi n) := by
  refine Integrable.mono' (integrable_const (4 * Real.sqrt (n : ℝ) + 4))
    (continuous_tourLength n).aestronglyMeasurable ?_
  filter_upwards [ae_mem_unitSquarePi n] with x hx
  rw [Real.norm_of_nonneg (tourLength_nonneg x)]
  exact tourLength_unitSquare_le x hx

lemma expectedTourLength_mono {n r : ℕ} (h : n ≤ r) :
    expectedTourLength n ≤ expectedTourLength r := by
  unfold expectedTourLength
  let emb : Fin n ↪ Fin r := ⟨Fin.castLE h, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hmp : MeasurePreserving (fun x : Fin r → ℝ × ℝ => fun i : Fin n => x (emb i))
      (unitSquarePi r) (unitSquarePi n) :=
    measurePreserving_pi_emb_gen (fun _ : Fin r => unitSquareMeasure) emb
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (continuous_tourLength n).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => tourLength_nonneg _)
    (tourLength_integrable r) (ae_of_all _ fun x => tourLength_mono_castLE h x)

/-! ## Section 2: Elementary Poisson Probabilities, Chebyshev & Chernoff Tails -/

noncomputable def poissonProb (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

lemma poissonProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poissonProb lam k := by
  unfold poissonProb; positivity

lemma hasSum_poissonProb (lam : ℝ) : HasSum (poissonProb lam) 1 := by
  have hexp : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp lam
  have h := hexp.mul_left (Real.exp (-lam))
  have h1 : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at h
  exact h.congr_fun fun k => by unfold poissonProb; ring

lemma summable_poissonProb (lam : ℝ) : Summable (poissonProb lam) :=
  (hasSum_poissonProb lam).summable

lemma sum_poissonProb_le_one {lam : ℝ} (hlam : 0 ≤ lam) (s : Finset ℕ) :
    ∑ k ∈ s, poissonProb lam k ≤ 1 := by
  rw [← (hasSum_poissonProb lam).tsum_eq]
  exact (summable_poissonProb lam).sum_le_tsum s (fun k _ => poissonProb_nonneg hlam k)

lemma hasSum_mul_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * poissonProb lam k) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonProb lam (k + 1)) =
      fun k : ℕ => lam * poissonProb lam k := by
    funext k
    unfold poissonProb
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp
  rw [h]
  simpa using (hasSum_poissonProb lam).mul_left lam

lemma hasSum_mul_pred_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * poissonProb lam k) (lam ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul,
    Nat.cast_one, sub_self, mul_zero, zero_add, sub_zero]
  have h : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * poissonProb lam (k + 2)) =
      fun k : ℕ => lam ^ 2 * poissonProb lam k := by
    funext k
    unfold poissonProb
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub]
    field_simp
  rw [h]
  simpa using (hasSum_poissonProb lam).mul_left (lam ^ 2)

lemma hasSum_sq_sub_poissonProb (lam : ℝ) :
    HasSum (fun k : ℕ => ((k : ℝ) - lam) ^ 2 * poissonProb lam k) lam := by
  have h1 := hasSum_mul_pred_poissonProb lam
  have h2 := (hasSum_mul_poissonProb lam).mul_left (1 - 2 * lam)
  have h3 := (hasSum_poissonProb lam).mul_left (lam ^ 2)
  have hcomb := (h1.add h2).add h3
  have hval : lam ^ 2 + (1 - 2 * lam) * lam + lam ^ 2 * 1 = lam := by ring
  rw [hval] at hcomb
  convert hcomb using 1
  funext k; ring

/-- Chebyshev bound for the Poisson distribution outside `[n, R]`. -/
lemma poisson_chebyshev {lam d : ℝ} (hlam : 0 ≤ lam) (hd : 0 < d) {n R : ℕ}
    (hn : (n : ℝ) ≤ lam - d) (hR : lam + d ≤ (R : ℝ)) :
    1 - ∑ k ∈ Finset.Icc n R, poissonProb lam k ≤ lam / d ^ 2 := by
  have hsq := hasSum_sq_sub_poissonProb lam
  have hle : ∀ k : ℕ, (if k ∈ Finset.Icc n R then (0 : ℝ) else d ^ 2 * poissonProb lam k) ≤
      ((k : ℝ) - lam) ^ 2 * poissonProb lam k := by
    intro k
    split_ifs with hk
    · exact mul_nonneg (sq_nonneg _) (poissonProb_nonneg hlam k)
    · refine mul_le_mul_of_nonneg_right ?_ (poissonProb_nonneg hlam k)
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with hlt | hgt
      · have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hlt
        nlinarith
      · have hkR : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hgt
        nlinarith
  have hind_sum : HasSum (fun k : ℕ => if k ∈ Finset.Icc n R then (0 : ℝ) else poissonProb lam k)
      (1 - ∑ k ∈ Finset.Icc n R, poissonProb lam k) := by
    have hfin : HasSum (fun k : ℕ => if k ∈ Finset.Icc n R then poissonProb lam k else 0)
        (∑ k ∈ Finset.Icc n R, poissonProb lam k) := by
      have h0 : HasSum (fun k : ℕ => if k ∈ Finset.Icc n R then poissonProb lam k else 0)
          (∑ k ∈ Finset.Icc n R, (if k ∈ Finset.Icc n R then poissonProb lam k else 0)) :=
        hasSum_sum_of_ne_finset_zero (fun k hk => ite_eq_right hk)
      have hsum_eq : ∑ k ∈ Finset.Icc n R, (if k ∈ Finset.Icc n R then poissonProb lam k else 0) =
          ∑ k ∈ Finset.Icc n R, poissonProb lam k :=
        Finset.sum_congr rfl fun k hk => ite_eq_left hk
      rwa [hsum_eq] at h0
    have hdiff := (hasSum_poissonProb lam).sub hfin
    exact hdiff.congr_fun fun k => by split_ifs <;> ring
  have hmul := hind_sum.mul_left (d ^ 2)
  have hbound : d ^ 2 * (1 - ∑ k ∈ Finset.Icc n R, poissonProb lam k) ≤ lam := by
    have hmul' : HasSum (fun k : ℕ => if k ∈ Finset.Icc n R then (0 : ℝ) else d ^ 2 * poissonProb lam k)
        (d ^ 2 * (1 - ∑ k ∈ Finset.Icc n R, poissonProb lam k)) :=
      hmul.congr_fun fun k => by split_ifs <;> ring
    exact hasSum_le hle hmul' hsq
  rw [le_div_iff₀ (sq_pos_of_pos hd)]
  linarith

/-- Elementary inequality `e^t ≤ 1 + t + t^2` for `0 ≤ t ≤ 1/2`. -/
lemma exp_le_one_add_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have he_lt4 : Real.exp 1 < 4 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Nat.factorial_one, abs_one, one_pow, Nat.factorial_two,
      Nat.cast_ofNat, zero_add] at hb
    rw [abs_le] at hb
    linarith [hb.2]
  have hexp_le2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 2 := by
    intro x hx
    have hsq : Real.exp x ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]
      calc Real.exp ((2 : ℕ) * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by push_cast; linarith [hx.2])
        _ ≤ 4 := le_of_lt he_lt4
    nlinarith [Real.exp_pos x]
  let g : ℝ → ℝ := fun x => 1 + 2 * x - Real.exp x
  have hg_mono : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (by unfold g; fun_prop) (by unfold g; fun_prop) ?_
    intro x hx
    have hderiv : HasDerivAt g (2 - Real.exp x) x := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + 2 * x) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (1 : ℝ)
      exact h1.sub (Real.hasDerivAt_exp x)
    rw [hderiv.deriv]
    have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hx
    linarith [hexp_le2 x hx']
  let f : ℝ → ℝ := fun x => 1 + x + x ^ 2 - Real.exp x
  have hf_mono : MonotoneOn f (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (by unfold f; fun_prop) (by unfold f; fun_prop) ?_
    intro x hx
    have hderiv : HasDerivAt f (1 + 2 * x - Real.exp x) x := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x + x ^ 2) (1 + 2 * x) x := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
        exact hlin.add hp
      exact h1.sub (Real.hasDerivAt_exp x)
    rw [hderiv.deriv]
    have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hx
    have h0 : g 0 ≤ g x := hg_mono ⟨le_rfl, by norm_num⟩ hx' hx'.1
    simpa [g] using h0
  have h0 : f 0 ≤ f t := hf_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
    sub_self] at h0
  linarith

/-- Chernoff upper tail for `Pois(μ)` on `[N₀, R]`. -/
lemma poisson_chernoff_upper {μ δ : ℝ} (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {N₀ R : ℕ} (hN : (1 + δ) * μ ≤ (N₀ : ℝ)) :
    ∑ k ∈ Finset.Icc N₀ R, poissonProb μ k ≤ Real.exp (-μ * δ ^ 2 / 4) := by
  let t : ℝ := δ / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by dsimp only [t]; linarith
  have hstep1 : Real.exp (t * (N₀ : ℝ)) * ∑ k ∈ Finset.Icc N₀ R, poissonProb μ k ≤
      Real.exp (μ * (Real.exp t - 1)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.Icc N₀ R,
        Real.exp (t * (N₀ : ℝ)) * poissonProb μ k ≤
          Real.exp (μ * (Real.exp t - 1)) * poissonProb (μ * Real.exp t) k := by
      intro k hk
      have hkN : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hexp_le : Real.exp (t * (N₀ : ℝ)) ≤ Real.exp (t * (k : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkN ht0)
      have hpow : Real.exp (t * (k : ℝ)) = Real.exp t ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hrhs : Real.exp (μ * (Real.exp t - 1)) * poissonProb (μ * Real.exp t) k =
          Real.exp t ^ k * poissonProb μ k := by
        unfold poissonProb
        rw [mul_pow]
        have hcomb : Real.exp (μ * (Real.exp t - 1)) * Real.exp (-(μ * Real.exp t)) = Real.exp (-μ) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (μ * (Real.exp t - 1)) * (Real.exp (-(μ * Real.exp t)) * (μ ^ k * Real.exp t ^ k) / (k.factorial : ℝ))
            = (Real.exp (μ * (Real.exp t - 1)) * Real.exp (-(μ * Real.exp t))) * (μ ^ k * Real.exp t ^ k) / (k.factorial : ℝ) := by ring
          _ = Real.exp (-μ) * (μ ^ k * Real.exp t ^ k) / (k.factorial : ℝ) := by rw [hcomb]
          _ = Real.exp t ^ k * (Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)) := by ring
      rw [hrhs, ← hpow]
      exact mul_le_mul_of_nonneg_right hexp_le (poissonProb_nonneg (le_of_lt hμ) k)
    calc ∑ k ∈ Finset.Icc N₀ R, Real.exp (t * (N₀ : ℝ)) * poissonProb μ k
        ≤ ∑ k ∈ Finset.Icc N₀ R, Real.exp (μ * (Real.exp t - 1)) * poissonProb (μ * Real.exp t) k :=
          Finset.sum_le_sum hterm
      _ = Real.exp (μ * (Real.exp t - 1)) * ∑ k ∈ Finset.Icc N₀ R, poissonProb (μ * Real.exp t) k := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (μ * (Real.exp t - 1)) * 1 :=
          mul_le_mul_of_nonneg_left (sum_poissonProb_le_one (by positivity) _) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (μ * (Real.exp t - 1)) := mul_one _
  have hdiv : ∑ k ∈ Finset.Icc N₀ R, poissonProb μ k ≤ Real.exp (μ * (Real.exp t - 1) - t * (N₀ : ℝ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    linarith
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hexp_t : Real.exp t - 1 ≤ t + t ^ 2 := by linarith [exp_le_one_add_add_sq ht0 ht1]
  have h1 : μ * (Real.exp t - 1) ≤ μ * (t + t ^ 2) := mul_le_mul_of_nonneg_left hexp_t (le_of_lt hμ)
  have h2 : t * ((1 + δ) * μ) ≤ t * (N₀ : ℝ) := mul_le_mul_of_nonneg_left hN ht0
  dsimp only [t] at h1 h2 ⊢
  nlinarith

/-! ## Section 3: 1D Renewal Order Statistics & `k!`-Simplex Symmetry -/

/-- Ordered simplex `0 < t 0 < t 1 < ... < t (k-1) ≤ 1`. -/
def orderedSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 < t i ∧ t i ≤ 1) ∧ StrictMono t}

/-- Gap simplex `e i > 0` and `∑ e i ≤ μ`. -/
def gapSimplex (k : ℕ) (μ : ℝ) : Set (Fin k → ℝ) :=
  {e | (∀ i, 0 < e i) ∧ ∑ i, e i ≤ μ}

/-- Partial sums divided by `μ`. -/
noncomputable def partialSumsDiv (k : ℕ) (μ : ℝ) (e : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (∑ j : Fin k, if j ≤ i then e j else 0) / μ

lemma measurableSet_orderedSimplex (k : ℕ) : MeasurableSet (orderedSimplex k) := by
  have heq : orderedSimplex k =
      (⋂ i : Fin k, {t : Fin k → ℝ | 0 < t i ∧ t i ≤ 1}) ∩
      (⋂ p : {p : Fin k × Fin k // p.1 < p.2}, {t : Fin k → ℝ | t p.1.1 < t p.1.2}) := by
    ext t; simp [orderedSimplex, StrictMono]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · -- port: in Mathlib v4.36.0 `{t | A t ∧ B t}` does not unify with `{t | A t} ∩ {t | B t}`, so
    -- the set is split by `Set.ofPred_and` first
    simp_rw [Set.ofPred_and]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  · exact MeasurableSet.iInter fun p =>
      measurableSet_lt (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)

lemma measurableSet_gapSimplex (k : ℕ) (μ : ℝ) : MeasurableSet (gapSimplex k μ) := by
  have heq : gapSimplex k μ =
      (⋂ i : Fin k, {e : Fin k → ℝ | 0 < e i}) ∩ {e : Fin k → ℝ | ∑ i : Fin k, e i ≤ μ} := by
    ext e; simp [gapSimplex]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)) ?_
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const

-- port: Mathlib's `linter.flexible` flags a non-terminal `simp` in this proof; it is off here
set_option linter.flexible false in
lemma measurable_partialSumsDiv (k : ℕ) (μ : ℝ) : Measurable (partialSumsDiv k μ) := by
  refine Measurable.of_eval fun i => ?_  -- port: was `measurable_pi_lambda _`
  refine Measurable.div_const ?_ μ
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases h : j ≤ i
  · simp [h]; exact measurable_pi_apply j
  · simp [h]

/-- 1D scaling of Lebesgue `lintegral` on `ℝ` by `a > 0`. -/
lemma lintegral_comp_mul_left_pos {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : ℝ, f (a * x) = ENNReal.ofReal a⁻¹ * ∫⁻ y : ℝ, f y := by
  have hmap : (volume : Measure ℝ).map (fun x : ℝ => a * x) = ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs, smul_apply, smul_eq_mul]
    rw [Real.volume_preimage_mul_left (ne_of_gt ha) s, abs_of_pos (inv_pos.mpr ha)]
  rw [← lintegral_map hf (measurable_const_mul a), hmap, lintegral_smul_measure, smul_eq_mul]

/-- 1D change of variables `u = (S + e) / μ` on `Ioc 0 (μ - S)`. -/
lemma lintegral_Ioc_shift_div {μ S : ℝ} (hμ : 0 < μ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e in Ioc (0 : ℝ) (μ - S), g ((S + e) / μ) =
      ENNReal.ofReal μ * ∫⁻ u in Ioc (S / μ) 1, g u := by
  have h1 : ∀ u : ℝ, (S + (μ * u - S)) / μ = u := fun u => by field_simp; ring
  have hmap : ∫⁻ u in Ioc (S / μ) 1, g u =
      ∫⁻ x, (Ioc (S / μ) 1).indicator g x := (lintegral_indicator measurableSet_Ioc g).symm
  have hmap2 : ∫⁻ e in Ioc (0 : ℝ) (μ - S), g ((S + e) / μ) =
      ∫⁻ e, (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) e :=
    (lintegral_indicator measurableSet_Ioc _).symm
  rw [hmap, hmap2]
  have hf_meas : Measurable (fun y : ℝ =>
      (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) (y - S)) :=
    ((hg.comp (by fun_prop)).indicator measurableSet_Ioc).comp (measurable_id.sub_const S)
  have hadd := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun e : ℝ =>
    (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) e) (-S)
  have hcomb : ∫⁻ e, (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) e =
      ENNReal.ofReal μ * ∫⁻ u, (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) (μ * u - S) := by
    rw [← hadd]
    have hsub : (fun y : ℝ => (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) (y + -S)) =
        fun y => (Ioc (0 : ℝ) (μ - S)).indicator (fun e => g ((S + e) / μ)) (y - S) := by
      funext y; simp [sub_eq_add_neg]
    rw [hsub]
    have hmul := lintegral_comp_mul_left_pos hμ _ hf_meas
    rw [hmul, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hμ),
      mul_inv_cancel₀ (ne_of_gt hμ), ENNReal.ofReal_one, one_mul]
  rw [hcomb]
  congr 1
  apply lintegral_congr
  intro u
  have hiff : μ * u - S ∈ Ioc (0 : ℝ) (μ - S) ↔ u ∈ Ioc (S / μ) 1 := by
    simp only [Set.mem_Ioc, div_lt_iff₀ hμ]
    constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> nlinarith
  by_cases hu : u ∈ Ioc (S / μ) 1
  · rw [Set.indicator_of_mem (hiff.mpr hu), Set.indicator_of_mem hu, h1 u]
  · rw [Set.indicator_of_notMem (mt hiff.mp hu), Set.indicator_of_notMem hu]

private lemma splitLast_last {k : ℕ} (x : ℝ) (v : Fin k → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm (x, v) (Fin.last k) = x := by
  simp

private lemma splitLast_castSucc {k : ℕ} (x : ℝ) (v : Fin k → ℝ) (i : Fin k) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm (x, v) i.castSucc = v i := by
  have hcast : i.castSucc = (Fin.last k).succAbove i := (congrFun Fin.succAbove_last i).symm
  rw [hcast]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Inductive Jacobian formula for partial sums of positive gaps:
`∫⁻_{e > 0, ∑ e ≤ μ} f(partialSumsDiv e) = μ^k * ∫⁻_{0 < t_0 < ... < t_{k-1} ≤ 1} f(t)`. -/
lemma lintegral_gapSimplex_eq_orderedSimplex :
    ∀ (k : ℕ) {μ : ℝ} (_ : 0 < μ) (f : (Fin k → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ e in gapSimplex k μ, f (partialSumsDiv k μ e) =
        ENNReal.ofReal (μ ^ k) * ∫⁻ t in orderedSimplex k, f t
  | 0, μ, hμ, f, _ => by
    have hgap : gapSimplex 0 μ = Set.univ := by
      ext e; simp [gapSimplex, le_of_lt hμ]
    have hord : orderedSimplex 0 = Set.univ := by
      ext t; simp [orderedSimplex, StrictMono]
    rw [hgap, hord, pow_zero, ENNReal.ofReal_one, one_mul]
    simp only [Measure.restrict_univ]
    have huniq : ∀ e : Fin 0 → ℝ, partialSumsDiv 0 μ e = e := fun e => by funext i; exact Fin.elim0 i
    simp_rw [huniq]
  | k + 1, μ, hμ, f, hf => by
    -- Split off the last coordinate `Fin.last k` via `volume_preserving_piFinSuccAbove`
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    let splitEquiv : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k)
    -- Rewrite LHS as integral over `(e_last, e') : ℝ × (Fin k → ℝ)`
    have hlhs : ∫⁻ e in gapSimplex (k + 1) μ, f (partialSumsDiv (k + 1) μ e) =
        ∫⁻ e' : Fin k → ℝ, ∫⁻ e_last : ℝ,
          (gapSimplex (k + 1) μ).indicator (fun e => f (partialSumsDiv (k + 1) μ e))
            (splitEquiv.symm (e_last, e')) := by
      rw [← lintegral_indicator (measurableSet_gapSimplex (k + 1) μ)]
      have hmeas_ind : Measurable ((gapSimplex (k + 1) μ).indicator
          (fun e => f (partialSumsDiv (k + 1) μ e))) :=
        (hf.comp (measurable_partialSumsDiv (k + 1) μ)).indicator (measurableSet_gapSimplex (k + 1) μ)
      rw [← hmp.symm.lintegral_comp hmeas_ind]
      rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod_symm]
      exact (hmeas_ind.comp splitEquiv.symm.measurable).aemeasurable
    -- Rewrite RHS similarly
    have hrhs : ∫⁻ t in orderedSimplex (k + 1), f t =
        ∫⁻ t' : Fin k → ℝ, ∫⁻ t_last : ℝ,
          (orderedSimplex (k + 1)).indicator f (splitEquiv.symm (t_last, t')) := by
      rw [← lintegral_indicator (measurableSet_orderedSimplex (k + 1))]
      have hmeas_ind : Measurable ((orderedSimplex (k + 1)).indicator f) :=
        hf.indicator (measurableSet_orderedSimplex (k + 1))
      rw [← hmp.symm.lintegral_comp hmeas_ind]
      rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod_symm]
      exact (hmeas_ind.comp splitEquiv.symm.measurable).aemeasurable
    rw [hlhs, hrhs]
    -- How `partialSumsDiv (k + 1)` acts on `splitEquiv.symm (e_last, e')`
    have hps_snoc : ∀ (e_last : ℝ) (e' : Fin k → ℝ),
        partialSumsDiv (k + 1) μ (splitEquiv.symm (e_last, e')) =
          splitEquiv.symm (((∑ i : Fin k, e' i) + e_last) / μ, partialSumsDiv k μ e') := by
      intro e_last e'
      funext i
      dsimp only [splitEquiv]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [splitLast_last]
        simp only [partialSumsDiv, Fin.le_last, ↓reduceIte, Fin.sum_univ_castSucc,
          splitLast_castSucc, splitLast_last]
      · rw [splitLast_castSucc]
        simp only [partialSumsDiv, Fin.sum_univ_castSucc, splitLast_castSucc]
        have hnot : ¬(Fin.last k ≤ j.castSucc) := not_le.mpr j.castSucc_lt_last
        simp only [hnot, ↓reduceIte, add_zero, Fin.castSucc_le_castSucc_iff]
    -- Simplify the inner integral over `e_last` for each `e' : Fin k → ℝ`
    have hinner : ∀ e' : Fin k → ℝ,
        ∫⁻ e_last : ℝ,
          (gapSimplex (k + 1) μ).indicator (fun e => f (partialSumsDiv (k + 1) μ e))
            (splitEquiv.symm (e_last, e')) =
        ENNReal.ofReal μ *
          (gapSimplex k μ).indicator (fun e' =>
            ∫⁻ t_last : ℝ,
              (orderedSimplex (k + 1)).indicator f
                (splitEquiv.symm (t_last, partialSumsDiv k μ e'))) e' := by
      intro e'
      by_cases he' : e' ∈ gapSimplex k μ
      · rw [Set.indicator_of_mem he']
        have hmem_iff : ∀ e_last : ℝ,
            splitEquiv.symm (e_last, e') ∈ gapSimplex (k + 1) μ ↔
              e_last ∈ Ioc (0 : ℝ) (μ - ∑ i : Fin k, e' i) := by
          intro e_last
          dsimp only [splitEquiv]
          simp only [gapSimplex, Set.mem_ofPred_eq, Set.mem_Ioc, Fin.forall_fin_succ',
            Fin.sum_univ_castSucc, splitLast_castSucc, splitLast_last]
          constructor
          · rintro ⟨⟨_, hpos⟩, hsum⟩; exact ⟨hpos, by linarith⟩
          · rintro ⟨hpos, hle⟩; exact ⟨⟨he'.1, hpos⟩, by linarith⟩
        have hcongr1 : ∀ e_last : ℝ,
            (gapSimplex (k + 1) μ).indicator (fun e => f (partialSumsDiv (k + 1) μ e))
              (splitEquiv.symm (e_last, e')) =
            (Ioc (0 : ℝ) (μ - ∑ i : Fin k, e' i)).indicator
              (fun e_last => f (splitEquiv.symm (((∑ i : Fin k, e' i) + e_last) / μ, partialSumsDiv k μ e'))) e_last := by
          intro e_last
          by_cases h : e_last ∈ Ioc (0 : ℝ) (μ - ∑ i : Fin k, e' i)
          · rw [Set.indicator_of_mem ((hmem_iff e_last).mpr h), Set.indicator_of_mem h, hps_snoc]
          · rw [Set.indicator_of_notMem (mt (hmem_iff e_last).mp h), Set.indicator_of_notMem h]
        simp_rw [hcongr1]
        rw [lintegral_indicator measurableSet_Ioc,
            lintegral_Ioc_shift_div hμ (fun u => f (splitEquiv.symm (u, partialSumsDiv k μ e')))
              (hf.comp (splitEquiv.symm.measurable.comp (measurable_id.prodMk measurable_const)))]
        congr 1
        rw [← lintegral_indicator measurableSet_Ioc]
        apply lintegral_congr
        intro t_last
        have hord_e' : partialSumsDiv k μ e' ∈ orderedSimplex k := by
          refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
          · unfold partialSumsDiv
            refine div_pos ?_ hμ
            have hle : e' i ≤ ∑ j : Fin k, if j ≤ i then e' j else 0 := by
              have h1 := Finset.single_le_sum (f := fun j : Fin k => if j ≤ i then e' j else 0)
                (fun j _ => by split_ifs <;> linarith [he'.1 j]) (Finset.mem_univ i)
              simpa using h1
            linarith [he'.1 i]
          · unfold partialSumsDiv
            rw [div_le_one hμ]
            calc ∑ j : Fin k, (if j ≤ i then e' j else 0)
                ≤ ∑ j : Fin k, e' j := Finset.sum_le_sum fun j _ => by split_ifs <;> linarith [he'.1 j]
              _ ≤ μ := he'.2
          · unfold partialSumsDiv
            refine div_lt_div_of_pos_right ?_ hμ
            refine Finset.sum_lt_sum (fun m _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
            · split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (le_trans h1 (le_of_lt hij)) h2
              · exact le_of_lt (he'.1 m)
              · exact le_rfl
            · have hnot : ¬(j ≤ i) := not_le.mpr hij
              simp [hnot, he'.1 j]
        have hord_iff : splitEquiv.symm (t_last, partialSumsDiv k μ e') ∈ orderedSimplex (k + 1) ↔
            t_last ∈ Ioc ((∑ i : Fin k, e' i) / μ) 1 := by
          simp only [orderedSimplex, Set.mem_ofPred_eq, Set.mem_Ioc]
          constructor
          · rintro ⟨hbnd, hsm⟩
            have hle1 : t_last ≤ 1 := by
              have h := (hbnd (Fin.last k)).2
              rwa [splitLast_last] at h
            cases k with
            | zero =>
              have hpos : 0 < t_last := by
                have h := (hbnd (Fin.last 0)).1
                rwa [splitLast_last] at h
              simpa using ⟨hpos, hle1⟩
            | succ k' =>
              have hlt := hsm (Fin.castSucc_lt_last (Fin.last k'))
              rw [splitLast_castSucc, splitLast_last] at hlt
              have hsum_eq : partialSumsDiv (k' + 1) μ e' (Fin.last k') = (∑ i : Fin (k' + 1), e' i) / μ := by
                simp [partialSumsDiv, Fin.le_last]
              rw [hsum_eq] at hlt
              exact ⟨hlt, hle1⟩
          · rintro ⟨hgt, hle1⟩
            have hpos_sum : 0 ≤ (∑ i : Fin k, e' i) / μ :=
              div_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (he'.1 i)) (le_of_lt hμ)
            refine ⟨fun i => Fin.lastCases (by rw [splitLast_last]; exact ⟨lt_of_le_of_lt hpos_sum hgt, hle1⟩)
              (fun j => by rw [splitLast_castSucc]; exact hord_e'.1 j) i, ?_⟩
            intro a b
            refine Fin.lastCases (fun hab => absurd hab (not_lt.mpr (Fin.le_last b))) (fun a' => ?_) a
            refine Fin.lastCases (fun _ => ?_) (fun b' hab => ?_) b
            · rw [splitLast_castSucc, splitLast_last]
              refine lt_of_le_of_lt ?_ hgt
              unfold partialSumsDiv
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hμ)
              exact Finset.sum_le_sum fun j _ => by split_ifs <;> linarith [he'.1 j]
            · rw [splitLast_castSucc, splitLast_castSucc]
              exact hord_e'.2 (Fin.castSucc_lt_castSucc_iff.mp hab)
        by_cases ht : t_last ∈ Ioc ((∑ i : Fin k, e' i) / μ) 1
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hord_iff.mpr ht)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hord_iff.mp ht)]
      · rw [Set.indicator_of_notMem he', mul_zero]
        have hzero : ∀ e_last : ℝ, splitEquiv.symm (e_last, e') ∉ gapSimplex (k + 1) μ := by
          intro e_last hmem
          apply he'
          dsimp only [splitEquiv] at hmem
          refine ⟨fun i => by have := hmem.1 i.castSucc; rwa [splitLast_castSucc] at this, ?_⟩
          have hsum := hmem.2
          rw [Fin.sum_univ_castSucc] at hsum
          simp_rw [splitLast_castSucc, splitLast_last] at hsum
          have hlast_pos : 0 < e_last := by
            have := hmem.1 (Fin.last k)
            rwa [splitLast_last] at this
          linarith
        simp [Set.indicator_of_notMem (hzero _)]
    simp_rw [hinner]
    rw [lintegral_const_mul _]
    · let g : (Fin k → ℝ) → ℝ≥0∞ := fun t' =>
        ∫⁻ t_last : ℝ, (orderedSimplex (k + 1)).indicator f (splitEquiv.symm (t_last, t'))
      have hg_meas : Measurable g := by
        refine Measurable.lintegral_prod_left ?_
        exact ((hf.indicator (measurableSet_orderedSimplex (k + 1))).comp splitEquiv.symm.measurable)
      rw [lintegral_indicator (measurableSet_gapSimplex k μ)]
      have hih := lintegral_gapSimplex_eq_orderedSimplex k hμ g hg_meas
      rw [hih, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hμ), ← pow_succ']
      congr 1
      rw [← lintegral_indicator (measurableSet_orderedSimplex k)]
      apply lintegral_congr
      intro t'
      by_cases ht' : t' ∈ orderedSimplex k
      · rw [Set.indicator_of_mem ht']
      · rw [Set.indicator_of_notMem ht']
        symm
        have hzero : ∀ t_last : ℝ, splitEquiv.symm (t_last, t') ∉ orderedSimplex (k + 1) := by
          intro t_last hmem
          apply ht'
          exact ⟨fun i => by have := hmem.1 i.castSucc; rwa [splitLast_castSucc] at this,
            fun i j hij => by
              have h := hmem.2 (show i.castSucc < j.castSucc by exact_mod_cast hij)
              rwa [splitLast_castSucc, splitLast_castSucc] at h⟩
        simp [Set.indicator_of_notMem (hzero _)]
    · refine Measurable.indicator ?_ (measurableSet_gapSimplex k μ)
      have hg_meas : Measurable (fun t' : Fin k → ℝ =>
          ∫⁻ t_last : ℝ, (orderedSimplex (k + 1)).indicator f (splitEquiv.symm (t_last, t'))) :=
        Measurable.lintegral_prod_left
          ((hf.indicator (measurableSet_orderedSimplex (k + 1))).comp splitEquiv.symm.measurable)
      exact hg_meas.comp (measurable_partialSumsDiv k μ)

/-- The set of points in `Fin k → ℝ` with two equal coordinates has Lebesgue measure `0`. -/
lemma volume_not_injective_eq_zero : ∀ (k : ℕ),
    volume {t : Fin k → ℝ | ¬Function.Injective t} = 0
  | 0 => by
    have hempty : {t : Fin 0 → ℝ | ¬Function.Injective t} = ∅ := by
      ext t; simp [Function.Injective]
    rw [hempty, measure_empty]
  | k' + 1 => by
    have hsub : {t : Fin (k' + 1) → ℝ | ¬Function.Injective t} ⊆
        ⋃ p : {p : Fin (k' + 1) × Fin (k' + 1) // p.1 ≠ p.2},
          {t : Fin (k' + 1) → ℝ | t p.1.1 = t p.1.2} := by
      intro t ht
      simp only [Function.Injective, not_forall] at ht
      obtain ⟨i, j, hij, hne⟩ := ht
      exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, hij⟩
    refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hne⟩ => ?_)
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) i
    have hmeas_eq : MeasurableSet {t : Fin (k' + 1) → ℝ | t i = t j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    rw [← lintegral_indicator_one hmeas_eq]
    change ∫⁻ a : Fin (k' + 1) → ℝ, {t | t i = t j}.indicator (fun _ => (1 : ℝ≥0∞)) a = 0
    rw [← hmp.symm.lintegral_comp (measurable_const.indicator hmeas_eq)]
    have hm_ind : Measurable (fun a : ℝ × (Fin k' → ℝ) =>
        {t : Fin (k' + 1) → ℝ | t i = t j}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm a)) :=
      (measurable_const.indicator hmeas_eq).comp e.symm.measurable
    rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod_symm
      (f := fun a : ℝ × (Fin k' → ℝ) => {t | t i = t j}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm a))
      hm_ind.aemeasurable]
    obtain ⟨j', hj'⟩ : ∃ j' : Fin k', i.succAbove j' = j := Fin.exists_succAbove_eq hne.symm
    have hinner : ∀ y : Fin k' → ℝ,
        ∫⁻ x : ℝ, {t : Fin (k' + 1) → ℝ | t i = t j}.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm (x, y)) = 0 := by
      intro y
      have hset : (fun x : ℝ => {t : Fin (k' + 1) → ℝ | t i = t j}.indicator
            (fun _ => (1 : ℝ≥0∞)) (e.symm (x, y))) = ({y j'} : Set ℝ).indicator 1 := by
        funext x
        have hmem : e.symm (x, y) ∈ {t : Fin (k' + 1) → ℝ | t i = t j} ↔ x = y j' := by
          simp only [Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, ← hj',
            Fin.insertNth_apply_succAbove]
        by_cases hx : x = y j'
        · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem (Set.mem_singleton_iff.mpr hx)]; rfl
        · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hx)]
      rw [hset, lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton]
    simp [hinner]

/-- `k!`-simplex permutation symmetry for Lebesgue `lintegral` on `(0, 1]^k`. -/
lemma lintegral_orderedSimplex_mul_factorial (k : ℕ) (f : (Fin k → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (hsym : ∀ σ : Equiv.Perm (Fin k), ∀ t, f (t ∘ σ) = f t) :
    (k.factorial : ℝ≥0∞) * ∫⁻ t in orderedSimplex k, f t =
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin k => Ioc (0 : ℝ) 1), f t := by
  let S (σ : Equiv.Perm (Fin k)) : Set (Fin k → ℝ) :=
    {t | (∀ i, 0 < t i ∧ t i ≤ 1) ∧ StrictMono (t ∘ σ)}
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ => by
    have hpre : S σ = (fun t : Fin k → ℝ => t ∘ σ) ⁻¹' orderedSimplex k := by
      ext t
      simp only [S, orderedSimplex, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun i => h1 (σ i), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun i => by simpa using h1 (σ⁻¹ i), h2⟩
    rw [hpre]
    exact (Measurable.of_eval fun i => measurable_pi_apply (σ i)) (measurableSet_orderedSimplex k)  -- port: was `measurable_pi_lambda _`
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    apply hne
    have hbij : ∀ i : Fin k, σ₁ i = σ₂ i := by
      -- Two strictly monotone functions with the same finite range are equal
      have heq_fn : t ∘ σ₁ = t ∘ σ₂ := by
        have hrange : Set.range (t ∘ σ₁) = Set.range (t ∘ σ₂) := by
          ext y; simp only [Set.mem_range, Function.comp]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨σ₂⁻¹ (σ₁ i), by simp⟩
          · rintro ⟨i, rfl⟩; exact ⟨σ₁⁻¹ (σ₂ i), by simp⟩
        -- Standard order-isomorphism uniqueness on `Fin k`
        let e1 : Fin k ≃o Set.range (t ∘ σ₁) :=
          StrictMono.orderIsoOfSurjective (fun i => ⟨(t ∘ σ₁) i, ⟨i, rfl⟩⟩)
            (fun a b hab => ht1.2 hab) (fun ⟨y, i, hi⟩ => ⟨i, Subtype.ext hi⟩)
        let e2 : Fin k ≃o Set.range (t ∘ σ₁) :=
          StrictMono.orderIsoOfSurjective (fun i => ⟨(t ∘ σ₂) i, hrange.symm ▸ ⟨i, rfl⟩⟩)
            (fun a b hab => ht2.2 hab) (fun ⟨y, hy⟩ => by
              rw [hrange] at hy; obtain ⟨i, hi⟩ := hy; exact ⟨i, Subtype.ext hi⟩)
        have hcomp : e1.trans e2.symm = OrderIso.refl (Fin k) := Subsingleton.elim _ _
        funext i
        have hi := congrArg (fun e : Fin k ≃o Fin k => e2 (e i)) hcomp
        simpa [e1, e2] using hi
      have hinj : Function.Injective t := by
        intro a b hab
        have h1 := ht1.2.injective (show (t ∘ σ₁) (σ₁⁻¹ a) = (t ∘ σ₁) (σ₁⁻¹ b) by simpa using hab)
        simpa using congrArg σ₁ h1
      intro i
      exact hinj (congrFun heq_fn i)
    exact Equiv.ext hbij
  have hS_int : ∀ σ : Equiv.Perm (Fin k), ∫⁻ t in S σ, f t = ∫⁻ t in orderedSimplex k, f t := by
    intro σ
    have hmp : MeasurePreserving (fun t : Fin k → ℝ => t ∘ σ) volume volume := by
      have : (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ : Fin k => (volume : Measure ℝ) := rfl
      rw [this]
      exact measurePreserving_pi_equiv σ (fun _ : Fin k => (volume : Measure ℝ))
    have hpre : S σ = (fun t : Fin k → ℝ => t ∘ σ) ⁻¹' orderedSimplex k := by
      ext t
      simp only [S, orderedSimplex, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun i => h1 (σ i), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun i => by simpa using h1 (σ⁻¹ i), h2⟩
    rw [hpre, ← lintegral_indicator (measurableSet_orderedSimplex k),
        ← lintegral_indicator (hpre ▸ hS_meas σ)]
    have hfun : ((fun t : Fin k → ℝ => t ∘ σ) ⁻¹' orderedSimplex k).indicator f =
        fun t => (orderedSimplex k).indicator f (t ∘ σ) := by
      funext t
      by_cases ht : t ∘ σ ∈ orderedSimplex k
      · have ht' : t ∈ (fun t : Fin k → ℝ => t ∘ σ) ⁻¹' orderedSimplex k := ht
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, hsym σ t]
      · rw [Set.indicator_of_notMem (show t ∉ (fun t : Fin k → ℝ => t ∘ σ) ⁻¹' orderedSimplex k from ht),
            Set.indicator_of_notMem ht]
    rw [hfun]
    exact hmp.lintegral_comp (hf.indicator (measurableSet_orderedSimplex k))
  -- Show `⋃ σ, S σ` agrees a.e. with `(0, 1]^k`
  let box : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k => Ioc (0 : ℝ) 1)
  have hunion_sub : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), S σ) ⊆ box := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_univ] at ht
    obtain ⟨σ, _, hσ⟩ := ht
    intro i _; exact hσ.1 i
  have hdiff_null : volume (box \ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), S σ) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (volume_not_injective_eq_zero k)
    intro hinj
    apply ht.2
    refine Set.mem_iUnion₂.mpr ⟨Tuple.sort t, Finset.mem_univ _, ?_⟩
    exact ⟨fun i => ht.1 i (Set.mem_univ i), (Tuple.monotone_sort t).strictMono_of_injective (hinj.comp (Tuple.sort t).injective)⟩
  have hae : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), S σ) =ᵐ[volume] box :=
    -- port: `=ᵐ` of sets is `Filter.EventuallyEqSet` in Mathlib v4.36.0
    Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨hdiff_null,
      measure_mono_null (Set.sdiff_eq_empty.mpr hunion_sub).subset (by simp)⟩)
  rw [← setLIntegral_congr hae, lintegral_biUnion_finset (fun σ₁ _ σ₂ _ hne => hS_disj hne) (fun σ _ => hS_meas σ)]
  simp_rw [hS_int]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ## From Section 4: Lebesgue measure on a strip -/

/-- Lebesgue measure restricted to strip `s`: `(0, 1] × (s/M, (s+1)/M]`. -/
noncomputable def stripBoxMeasure (M : ℕ) (s : Fin M) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ))))

instance isFiniteMeasure_stripBoxMeasure (M : ℕ) (s : Fin M) :
    IsFiniteMeasure (stripBoxMeasure M s) := by
  unfold stripBoxMeasure
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
    constructor; simp [Real.volume_Ioc]
  haveI : IsFiniteMeasure (volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ)))) := by
    constructor; simp [Real.volume_Ioc]
  infer_instance

lemma stripBoxMeasure_univ {M : ℕ} (hM : 0 < M) (s : Fin M) :
    stripBoxMeasure M s Set.univ = ((M : ℝ≥0∞)⁻¹) := by
  unfold stripBoxMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
  have hsub : ((s.val : ℝ) + 1) / (M : ℝ) - (s.val : ℝ) / (M : ℝ) = ((M : ℝ))⁻¹ := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  rw [hsub, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hM), ENNReal.ofReal_natCast]

end BHHBounds.Upper
