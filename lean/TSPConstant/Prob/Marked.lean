/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Torus

/-!
# Marked points and the limits of expected sums over tuples

Frozen definitions and statements (BLUEPRINT.md Section 5.2, AP:241-285, FX:183-196), owned by
WP-P3. A sample of `k + m + 1` points consists of the origin, `k` marked points at rescaled plane
positions and `m` free points. For a functional of ordered tuples that is equivariant under
relabelling and invariant under common translations:

* `le_liminf_tuples`: the lower limit of its expected sum per point is at least the integral of any
  pointwise lower bound of the lower limits of the conditional expectations (Fatou's lemma);
* `tendsto_tuples_of_dominated`: with an integrable bound, the limit (dominated convergence);
* `limsup_tuples_le_of_dominated`: the upper limit from a dominated majorant `B_m`, for the gap
  term (BLUEPRINT.md Section 1.4, item 3).

The tools have no paper label: they replace the Poisson-process steps of the paper in which the
expectation of a sum over points is computed at marked points (Proposition 5.1, Lemma 6.3,
Proposition 8.24, Proposition 8.32 and (8.29)). Each tool is a finite-n form of the Mecke formula
(`eq:mecke`, paper:497-503) with `k + 1` points, combined with translation invariance; Lean's `k`
is the paper's `k - 1`.

Proof (`arch_probability.md` Sections 3.4 and 4.2). For `n = k + m + 1` points:

1. symmetry: every ordered tuple is the image of the standard tuple `stdTuple k m` under a
   permutation of the points, and `torPi n` is invariant under permutations, so the expected sum
   over the `n (n-1) ⋯ (n-k)` tuples is that number times the expectation at the standard tuple
   (`WP_P3.lintegral_sum_tuples`);
2. translation: the first point of the standard tuple is moved to the origin
   (`lintegral_fix_first`);
3. the other `k` marked points are the images under `iota n` of plane points of `cubeQ n`, whose
   rescaled Lebesgue measure `iota n` sends to the torus measure (`measurePreserving_iota`), and
   the remaining `m` points are free (`WP_P3.lintegral_stdTuple`);
4. so the mean per point is `n (n-1) ⋯ (n-k) / n^(k+1)` times the plane integral of the
   conditional expectation over `(cubeQ n)^k` (`WP_P3.mean_eq`); the factor tends to `1`
   (`WP_P3.tendsto_ratio`) and every plane point lies in `cubeQ n` for large `n`;
5. Fatou's lemma, dominated convergence, and dominated convergence for the majorant `B_m`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt)

/-- A sample of `k + m + 1` points: the origin, `k` marked points at the rescaled plane points `v`,
and `m` unmarked points `z`. -/
def marked {k m : ℕ} (n : ℕ) (v : Fin k → Pt) (z : Fin m → Tor) : Fin (k + m + 1) → Tor :=
  Fin.cons (0 : Tor) (Fin.append (fun i => iota n (v i)) z)

/-- Ordered tuples of `k + 1` different indices. -/
abbrev Tuple (k n : ℕ) := Fin (k + 1) ↪ Fin n

/-- The marked indices `0, …, k` of `marked`. -/
def stdTuple (k m : ℕ) : Tuple k (k + m + 1) :=
  ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩

/-! ### Helpers of this package -/

namespace WP_P3

/-! #### Evaluation of marked samples (for the users of the three tools) -/

theorem stdTuple_zero (k m : ℕ) : stdTuple k m 0 = 0 := rfl

theorem stdTuple_succ (k m : ℕ) (j : Fin k) :
    stdTuple k m j.succ = (Fin.castAdd m j).succ := rfl

/-- The first point of `marked` is the origin. -/
theorem marked_zero (n : ℕ) {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) :
    marked n v z 0 = 0 := by
  simp only [marked, Fin.cons_zero]

/-- The marked point `j + 1` of `marked` is the torus image of `v j`. -/
theorem marked_castAdd_succ (n : ℕ) {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) (j : Fin k) :
    marked n v z (Fin.castAdd m j).succ = iota n (v j) := by
  simp only [marked, Fin.cons_succ, Fin.append_left]

/-- The free point `k + 1 + i` of `marked` is `z i`. -/
theorem marked_natAdd_succ (n : ℕ) {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) (i : Fin m) :
    marked n v z (Fin.natAdd k i).succ = z i := by
  simp only [marked, Fin.cons_succ, Fin.append_right]

theorem marked_stdTuple_zero (n : ℕ) {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) :
    marked n v z (stdTuple k m 0) = 0 :=
  marked_zero n v z

theorem marked_stdTuple_succ (n : ℕ) {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) (j : Fin k) :
    marked n v z (stdTuple k m j.succ) = iota n (v j) :=
  marked_castAdd_succ n v z j

/-- With no marked point besides the origin (`k = 0`), the plane integral of the tools is the
value of the integrand. -/
theorem lintegral_fin_zero (φ : (Fin 0 → Pt) → ℝ≥0∞) : ∫⁻ v, φ v = φ default := by
  rw [volume_pi, Measure.pi_of_empty (x := default), lintegral_dirac]

/-! #### Measurability of the sample maps -/

/-- Putting the origin in front of a sample is measurable. -/
theorem measurable_cons_zero (j : ℕ) :
    Measurable (fun u : Fin j → Tor => (Fin.cons (0 : Tor) u : Fin (j + 1) → Tor)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact measurable_const
  | succ i =>
    simp only [Fin.cons_succ]
    exact measurable_pi_apply i

/-- `marked` is measurable in the marked plane points and the free torus points jointly. -/
theorem measurable_marked (n : ℕ) {k m : ℕ} :
    Measurable (fun p : (Fin k → Pt) × (Fin m → Tor) => marked n p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [marked, Fin.cons_zero]
    exact measurable_const
  | succ j =>
    simp only [marked, Fin.cons_succ]
    induction j using Fin.addCases with
    | left a =>
      simp only [Fin.append_left]
      exact (measurable_iota n).comp ((measurable_pi_apply a).comp measurable_fst)
    | right b =>
      simp only [Fin.append_right]
      exact (measurable_pi_apply b).comp measurable_snd

/-! #### Splitting a sample into marked and free points -/

/-- `Fin.append` as the composition of Mathlib's measurable equivalences for sums of index
types. -/
theorem append_eq_piCongrLeft {k m : ℕ} (w : Fin k → Tor) (z : Fin m → Tor) :
    Fin.append w z = MeasurableEquiv.piCongrLeft (fun _ : Fin (k + m) => Tor) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => Tor)).symm (w, z)) := by
  funext i
  induction i using Fin.addCases with
  | left a =>
    rw [Fin.append_left, ← finSumFinEquiv_apply_left, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  | right b =>
    rw [Fin.append_right, ← finSumFinEquiv_apply_right, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

/-- The `k + m` points of a sample are `k` independent uniform points followed by `m`
independent uniform points. -/
theorem measurePreserving_append (k m : ℕ) :
    MeasurePreserving (fun p : (Fin k → Tor) × (Fin m → Tor) => Fin.append p.1 p.2)
      ((torPi k).prod (torPi m)) (torPi (k + m)) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin k ⊕ Fin m => (volume : Measure Tor))
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin (k + m) => (volume : Measure Tor))
    finSumFinEquiv
  have h := h2.comp h1
  rw [torPi_eq, torPi_eq, torPi_eq]
  convert h using 1
  funext p
  exact append_eq_piCongrLeft p.1 p.2

/-! #### Rescaled plane coordinates of the marked points -/

/-- The measure `(1/n) · Lebesgue` on `cubeQ n`, which `iota n` sends to the torus measure. -/
abbrev cubeMeasure (n : ℕ) : Measure Pt := (n : ℝ≥0∞)⁻¹ • volume.restrict (cubeQ n)

/-- `cubeMeasure n` has total mass `1`, because `iota n` sends it to the torus measure. -/
theorem isProbabilityMeasure_cubeMeasure {n : ℕ} (hn : n ≠ 0) :
    IsProbabilityMeasure (cubeMeasure n) := by
  constructor
  have h := (measurePreserving_iota hn).measure_preimage
    (s := (univ : Set Tor)) MeasurableSet.univ.nullMeasurableSet
  have h1 : (volume : Measure Tor) univ = 1 := measure_univ
  rw [preimage_univ, h1] at h
  exact h

/-- `k` marked points: `iota n` in every coordinate sends the product of `cubeMeasure n` to
`torPi k`. -/
theorem measurePreserving_iotaPi {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    MeasurePreserving (fun v : Fin k → Pt => fun j => iota n (v j))
      (Measure.pi fun _ : Fin k => cubeMeasure n) (torPi k) := by
  rw [torPi_eq]
  exact measurePreserving_pi _ _ fun _ => measurePreserving_iota hn

/-- A product of `card ι` copies of `c • ν` is `c ^ card ι` times the product of copies of `ν`. -/
theorem pi_smul_const {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] (c : ℝ≥0∞) [SigmaFinite (c • ν)] :
    Measure.pi (fun _ : ι => c • ν) = c ^ Fintype.card ι • Measure.pi (fun _ : ι => ν) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

theorem measurableSet_cubeQ (n : ℕ) : MeasurableSet (cubeQ n) :=
  measurableSet_Ioc.prod measurableSet_Ioc

/-- The product of `k` copies of `cubeMeasure n` is `n^(-k)` times Lebesgue measure on
`(cubeQ n)^k`. -/
theorem pi_cubeMeasure {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    Measure.pi (fun _ : Fin k => cubeMeasure n) =
      ((n : ℝ≥0∞)⁻¹) ^ k • volume.restrict (univ.pi fun _ : Fin k => cubeQ n) := by
  have := isProbabilityMeasure_cubeMeasure hn
  rw [pi_smul_const, Fintype.card_fin, volume_pi, Measure.restrict_pi_pi]

/-! #### The reduction to the standard tuple -/

/-- The conditional expectation at the marked points: the integral over the free points. -/
def condInt (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞) (m : ℕ)
    (v : Fin k → Pt) : ℝ≥0∞ :=
  ∫⁻ z, F (k + m + 1) (marked (k + m + 1) v z) (stdTuple k m) ∂torPi m

/-- The conditional expectation is measurable in the marked points (Tonelli). -/
theorem measurable_condInt (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t) (m : ℕ) :
    Measurable (condInt k F m) :=
  ((hmeas (k + m + 1) (stdTuple k m)).comp (measurable_marked (k + m + 1))).lintegral_prod_right'

/-- The cube `(cubeQ n)^k` of the marked points. -/
def cubePi (k n : ℕ) : Set (Fin k → Pt) := univ.pi fun _ : Fin k => cubeQ n

theorem measurableSet_cubePi (k n : ℕ) : MeasurableSet (cubePi k n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_cubeQ n

/-- **The expectation at the standard tuple** as an integral over the plane positions of the
marked points: the first point at the origin, the next `k` points in `cubeQ n` and `m` free
points. -/
theorem lintegral_stdTuple (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (htrans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple k n),
      F n (fun i => x i + a) t = F n x t)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t) (m : ℕ) :
    ∫⁻ x, F (k + m + 1) x (stdTuple k m) ∂torPi (k + m + 1) =
      ((k + m + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ k * ∫⁻ v in cubePi k (k + m + 1), condInt k F m v := by
  have hn : k + m + 1 ≠ 0 := by omega
  rw [lintegral_fix_first (k + m) (fun x => F (k + m + 1) x (stdTuple k m))
    (hmeas _ _) (fun x a => htrans _ x a _)]
  have hg : Measurable fun u : Fin (k + m) → Tor =>
      F (k + m + 1) (Fin.cons 0 u) (stdTuple k m) :=
    (hmeas _ _).comp (measurable_cons_zero (k + m))
  have happ := measurePreserving_append k m
  rw [← happ.lintegral_comp hg, lintegral_prod (fun a : (Fin k → Tor) × (Fin m → Tor) =>
    F (k + m + 1) (Fin.cons 0 (Fin.append a.1 a.2)) (stdTuple k m))
    (hg.comp happ.measurable).aemeasurable]
  have hw : Measurable fun w : Fin k → Tor =>
      ∫⁻ z, F (k + m + 1) (Fin.cons 0 (Fin.append w z)) (stdTuple k m) ∂torPi m :=
    (hg.comp happ.measurable).lintegral_prod_right'
  rw [← (measurePreserving_iotaPi hn k).lintegral_comp hw, pi_cubeMeasure hn k,
    lintegral_smul_measure, smul_eq_mul]
  rfl

/-- **Symmetry**: for an equivariant functional, all ordered tuples have the same expectation, so
the expected sum over the `n (n-1) ⋯ (n-k)` tuples is that number times the expectation at any
one tuple. -/
theorem lintegral_sum_tuples (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hperm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple k n),
      F n (x ∘ σ) t = F n x (t.trans σ.toEmbedding))
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t) (n : ℕ) (t₀ : Tuple k n) :
    ∫⁻ x, ∑ t : Tuple k n, F n x t ∂torPi n =
      (n.descFactorial (k + 1) : ℝ≥0∞) * ∫⁻ x, F n x t₀ ∂torPi n := by
  rw [lintegral_finsetSum _ fun t _ => hmeas n t]
  have h : ∀ t : Tuple k n, ∫⁻ x, F n x t ∂torPi n = ∫⁻ x, F n x t₀ ∂torPi n := by
    intro t
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair t₀ t t₀.injective t.injective
    have ht : t = t₀.trans σ.toEmbedding := by
      ext a
      simp [hσ]
    rw [ht, ← (measurePreserving_torPi_perm n σ).lintegral_comp (hmeas n t₀)]
    exact lintegral_congr fun x => (hperm n x σ t₀).symm
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]

/-! #### The factor `n (n-1) ⋯ (n-k) / n^(k+1)` -/

/-- The factor `n (n-1) ⋯ (n-k) / n^(k+1)` for `n = k + m + 1`. -/
def ratio (k m : ℕ) : ℝ≥0∞ :=
  ((k + m + 1).descFactorial (k + 1) : ℝ≥0∞) / ((k + m + 1 : ℕ) : ℝ≥0∞) ^ (k + 1)

theorem ratio_le_one (k m : ℕ) : ratio k m ≤ 1 := by
  unfold ratio
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast Nat.descFactorial_le_pow (k + m + 1) (k + 1)

theorem ratio_eq_ofReal (k m : ℕ) :
    ratio k m = ENNReal.ofReal (((k + m + 1).descFactorial (k + 1) : ℝ) /
      ((k + m + 1 : ℕ) : ℝ) ^ (k + 1)) := by
  have hpos : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) ^ (k + 1) := by positivity
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  rfl

/-- The real factor lies between `((m+1)/(k+m+1))^(k+1)` and `1`, so it tends to `1`. -/
theorem tendsto_ratio_real (k : ℕ) :
    Tendsto (fun m : ℕ => ((k + m + 1).descFactorial (k + 1) : ℝ) /
      ((k + m + 1 : ℕ) : ℝ) ^ (k + 1)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ) / ((k + m + 1 : ℕ) : ℝ)) ^ (k + 1))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + k)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (k : ℝ)
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).pow (k + 1)
    rw [one_pow] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply]
    congr 2
    push_cast
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_)
    (fun m => ?_)
  · have hnat : (m + 1) ^ (k + 1) ≤ (k + m + 1).descFactorial (k + 1) := by
      have := Nat.pow_sub_le_descFactorial (k + m + 1) (k + 1)
      rwa [show k + m + 1 + 1 - (k + 1) = m + 1 by omega] at this
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hnat
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.descFactorial_le_pow (k + m + 1) (k + 1)

theorem tendsto_ratio (k : ℕ) : Tendsto (ratio k) atTop (𝓝 1) := by
  have h := ENNReal.tendsto_ofReal (tendsto_ratio_real k)
  rw [ENNReal.ofReal_one] at h
  exact h.congr fun m => (ratio_eq_ofReal k m).symm

/-! #### The mean per point as an integral over the marked points -/

/-- **The mean per point for `n = k + m + 1`**: the factor `ratio k m` times the plane integral
of the conditional expectation over `(cubeQ n)^k`. -/
theorem mean_eq (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hperm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple k n),
      F n (x ∘ σ) t = F n x (t.trans σ.toEmbedding))
    (htrans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple k n),
      F n (fun i => x i + a) t = F n x t)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t) (m : ℕ) :
    (∫⁻ x, ∑ t : Tuple k (k + m + 1), F (k + m + 1) x t ∂torPi (k + m + 1)) /
        ((k + m + 1 : ℕ) : ℝ≥0∞) =
      ratio k m * ∫⁻ v, (cubePi k (k + m + 1)).indicator (condInt k F m) v := by
  rw [lintegral_sum_tuples k F hperm hmeas _ (stdTuple k m),
    lintegral_stdTuple k F htrans hmeas m,
    lintegral_indicator (measurableSet_cubePi k (k + m + 1))]
  unfold ratio
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow]
  generalize ((k + m + 1 : ℕ) : ℝ≥0∞)⁻¹ = x
  ring

/-- Every plane point lies in `cubeQ n` for all large `n`. -/
theorem eventually_mem_cubeQ (p : Pt) : ∀ᶠ n : ℕ in atTop, p ∈ cubeQ n := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop (2 * (|p.1| + |p.2|))] with n hn
  have h1 := le_abs_self p.1
  have h2 := neg_abs_le p.1
  have h3 := le_abs_self p.2
  have h4 := neg_abs_le p.2
  have h5 := abs_nonneg p.1
  have h6 := abs_nonneg p.2
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Every `k`-tuple of plane points lies in `(cubeQ (k + m + 1))^k` for all large `m`. -/
theorem eventually_mem_cubePi (k : ℕ) (v : Fin k → Pt) :
    ∀ᶠ m : ℕ in atTop, v ∈ cubePi k (k + m + 1) := by
  have hk : Tendsto (fun m : ℕ => k + m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have h : ∀ j, ∀ᶠ m : ℕ in atTop, v j ∈ cubeQ (k + m + 1) :=
    fun j => hk.eventually (eventually_mem_cubeQ (v j))
  filter_upwards [eventually_all.mpr h] with m hm
  exact mem_univ_pi.mpr hm

theorem eventually_indicator_eq (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (v : Fin k → Pt) :
    ∀ᶠ m : ℕ in atTop,
      (cubePi k (k + m + 1)).indicator (condInt k F m) v = condInt k F m v := by
  filter_upwards [eventually_mem_cubePi k v] with m hm
  exact indicator_of_mem hm _

/-- The sequence of means per point, shifted to `n = m + (k + 1)`. -/
theorem mean_shift (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hperm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple k n),
      F n (x ∘ σ) t = F n x (t.trans σ.toEmbedding))
    (htrans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple k n),
      F n (fun i => x i + a) t = F n x t)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t) :
    (fun m : ℕ =>
        (fun n : ℕ => (∫⁻ x, ∑ t : Tuple k n, F n x t ∂torPi n) / n) (m + (k + 1))) =
      fun m => ratio k m * ∫⁻ v, (cubePi k (k + m + 1)).indicator (condInt k F m) v := by
  funext m
  rw [show m + (k + 1) = k + m + 1 by omega]
  exact mean_eq k F hperm htrans hmeas m

end WP_P3

/-! ### The three limit tools -/

/-- **Reduction to `k + 1` marked points and Fatou's lemma.** For a functional of ordered tuples
that is equivariant under relabelling and invariant under common translations, the lower limit of
its expected sum per point is at least the integral over the plane positions of the marked points
of any pointwise lower bound of the lower limits of the conditional expectations. It replaces the
Mecke formula with translation invariance and Fatou's lemma of Theorem 4.1, Step 4
(paper:550-563). -/
theorem le_liminf_tuples (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hperm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple k n),
      F n (x ∘ σ) t = F n x (t.trans σ.toEmbedding))
    (htrans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple k n),
      F n (fun i => x i + a) t = F n x t)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t)
    (φ : (Fin k → Pt) → ℝ≥0∞)
    (hφ : ∀ v, φ v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, F (k + m + 1) (marked (k + m + 1) v z) (stdTuple k m) ∂torPi m) atTop) :
    ∫⁻ v, φ v ≤ liminf (fun n : ℕ => (∫⁻ x, ∑ t : Tuple k n, F n x t ∂torPi n) / n) atTop := by
  rw [← liminf_nat_add _ (k + 1), WP_P3.mean_shift k F hperm htrans hmeas]
  calc ∫⁻ v, φ v
      ≤ ∫⁻ v, liminf (fun m : ℕ =>
          (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v) atTop := by
        refine lintegral_mono fun v => (hφ v).trans (le_of_eq ?_)
        exact (liminf_congr (WP_P3.eventually_indicator_eq k F v)).symm
    _ ≤ liminf (fun m : ℕ =>
          ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v) atTop :=
        lintegral_liminf_le fun m => (WP_P3.measurable_condInt k F hmeas m).indicator
          (WP_P3.measurableSet_cubePi k (k + m + 1))
    _ = liminf (WP_P3.ratio k) atTop * liminf (fun m : ℕ =>
          ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v) atTop := by
        rw [(WP_P3.tendsto_ratio k).liminf_eq, one_mul]
    _ ≤ liminf (fun m : ℕ => WP_P3.ratio k m *
          ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v) atTop :=
        ENNReal.le_liminf_mul

/-- **Dominated version**, for the pair term: a bound on `(-√n/2, √n/2]^k` that is integrable over
the plane and pointwise limits give the limit of the expected sum per point. It replaces the Mecke
formula with `k = 2` and translation invariance of Theorem 4.1, Step 3 (paper:543-548), whose
limit is the pair term `J` of Proposition 5.1 (`prop:Jformula`). -/
theorem tendsto_tuples_of_dominated (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hperm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple k n),
      F n (x ∘ σ) t = F n x (t.trans σ.toEmbedding))
    (htrans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple k n),
      F n (fun i => x i + a) t = F n x t)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t)
    (φ H : (Fin k → Pt) → ℝ≥0∞) (hH : ∫⁻ v, H v ≠ ∞)
    (hdom : ∀ᶠ m : ℕ in atTop, ∀ v : Fin k → Pt, (∀ j, v j ∈ cubeQ (k + m + 1)) →
      ∫⁻ z, F (k + m + 1) (marked (k + m + 1) v z) (stdTuple k m) ∂torPi m ≤ H v)
    (hlim : ∀ v, Tendsto (fun m : ℕ =>
      ∫⁻ z, F (k + m + 1) (marked (k + m + 1) v z) (stdTuple k m) ∂torPi m) atTop (𝓝 (φ v))) :
    Tendsto (fun n : ℕ => (∫⁻ x, ∑ t : Tuple k n, F n x t ∂torPi n) / n) atTop
      (𝓝 (∫⁻ v, φ v)) := by
  rw [← tendsto_add_atTop_iff_nat (k + 1), WP_P3.mean_shift k F hperm htrans hmeas]
  have hI : Tendsto (fun m : ℕ =>
      ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v)
      atTop (𝓝 (∫⁻ v, φ v)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence H
      (Eventually.of_forall fun m => (WP_P3.measurable_condInt k F hmeas m).indicator
        (WP_P3.measurableSet_cubePi k (k + m + 1)))
      ?_ hH (ae_of_all _ fun v => ?_)
    · filter_upwards [hdom] with m hm
      exact ae_of_all _ fun v => indicator_apply_le' (fun hv => hm v (mem_univ_pi.mp hv))
        fun _ => zero_le
    · exact (hlim v).congr' ((WP_P3.eventually_indicator_eq k F v).mono fun m hm => hm.symm)
  have h := ENNReal.Tendsto.mul (WP_P3.tendsto_ratio k) (Or.inl one_ne_zero) hI
    (Or.inr ENNReal.one_ne_top)
  rwa [one_mul] at h

/-- **Upper limit with a dominated majorant** (FX:183): the upper limit for the gap term, whose
bound `B_m` comes from moving the marked point along its ray (`arch_probability.md:403-410`). It
replaces the step `E^o[N_ξ; C] = ∫ 2πρ p(ρ) dρ` (Mecke formula with `k = 1` and rotation
invariance) of the proof of Proposition 8.24 (paper:2089). -/
theorem limsup_tuples_le_of_dominated (k : ℕ) (F : ∀ n : ℕ, (Fin n → Tor) → Tuple k n → ℝ≥0∞)
    (hperm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple k n),
      F n (x ∘ σ) t = F n x (t.trans σ.toEmbedding))
    (htrans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple k n),
      F n (fun i => x i + a) t = F n x t)
    (hmeas : ∀ n (t : Tuple k n), Measurable fun x => F n x t)
    (ψ H : (Fin k → Pt) → ℝ≥0∞) (hH : ∫⁻ v, H v ≠ ∞) (B : ℕ → (Fin k → Pt) → ℝ≥0∞)
    (hB : ∀ m, Measurable (B m))
    (hle : ∀ᶠ m : ℕ in atTop, ∀ v : Fin k → Pt, (∀ j, v j ∈ cubeQ (k + m + 1)) →
      ∫⁻ z, F (k + m + 1) (marked (k + m + 1) v z) (stdTuple k m) ∂torPi m ≤ B m v)
    (hdom : ∀ᶠ m : ℕ in atTop, ∀ v, B m v ≤ H v)
    (hlim : ∀ v, Tendsto (fun m : ℕ => B m v) atTop (𝓝 (ψ v))) :
    limsup (fun n : ℕ => (∫⁻ x, ∑ t : Tuple k n, F n x t ∂torPi n) / n) atTop ≤ ∫⁻ v, ψ v := by
  rw [← limsup_nat_add _ (k + 1), WP_P3.mean_shift k F hperm htrans hmeas]
  have hBlim : Tendsto (fun m : ℕ => ∫⁻ v, B m v) atTop (𝓝 (∫⁻ v, ψ v)) :=
    tendsto_lintegral_filter_of_dominated_convergence H (Eventually.of_forall hB)
      (hdom.mono fun m hm => ae_of_all _ hm) hH (ae_of_all _ hlim)
  rw [← hBlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hle] with m hm
  calc WP_P3.ratio k m *
        ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v
      ≤ 1 * ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v :=
        mul_le_mul_left (WP_P3.ratio_le_one k m) _
    _ = ∫⁻ v, (WP_P3.cubePi k (k + m + 1)).indicator (WP_P3.condInt k F m) v := one_mul _
    _ ≤ ∫⁻ v, B m v := lintegral_mono fun v =>
        indicator_apply_le' (fun hv => hm v (mem_univ_pi.mp hv)) fun _ => zero_le

end

end TSPConstant
