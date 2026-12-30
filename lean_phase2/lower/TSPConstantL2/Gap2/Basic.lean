/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Defs
import TSPConstant.Prob.Plane.Polar

/-!
# Basic facts for G6 to G10

Counts of known points (`known`, `bit`), continuity and measurability of the discs and regions in
their parameters, the Poisson probabilities `Qf`, `dQf`, `Sf` (bounds, monotonicity in the count
and in the mean, measurability), the atom law (`atomProb` is a probability, monotone in the event),
the two-set probability `Jg` (monotone, Möbius coefficients nonnegative), and the Möbius identity
`J(n₂ + e₂, n₃ + e₃) = ∑_{ab ≤ e} mob J n₂ n₃ a b` (`eq_sum_mob`).

Monotonicity of a Poisson probability in the mean uses `poissonMeasure_conv_poissonMeasure` of
Mathlib: `Po(b) = Po(a) ∗ Po(b - a)` for `a ≤ b`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Known counts -/

open Classical in
theorem known_singleton (a : Pt) (A : Set Pt) : known [a] A = if a ∈ A then 1 else 0 := by
  unfold known
  by_cases h : a ∈ A <;> simp [h]

theorem known_nil (A : Set Pt) : known [] A = 0 := by
  simp [known]

theorem known_cons (a : Pt) (L : List Pt) (A : Set Pt) :
    known (a :: L) A = known [a] A + known L A := by
  classical
  unfold known
  by_cases h : a ∈ A <;> simp [List.filter_cons, h] <;> omega

theorem known_mono {L : List Pt} {A B : Set Pt} (h : A ⊆ B) : known L A ≤ known L B := by
  classical
  induction L with
  | nil => simp [known_nil]
  | cons a L ih =>
    rw [known_cons, known_cons a L B, known_singleton, known_singleton]
    by_cases ha : a ∈ A
    · simp [ha, h ha]; omega
    · by_cases hb : a ∈ B <;> simp [ha, hb] <;> omega

theorem known_eq_zero_of_empty (L : List Pt) : known L ∅ = 0 := by
  induction L with
  | nil => exact known_nil _
  | cons a L ih => rw [known_cons, ih, known_singleton]; simp

open Classical in
theorem bit_eq (B : Set Pt) (p : Pt) : bit B p = if p ∈ B then 1 else 0 := known_singleton p B

theorem bit_le_one (B : Set Pt) (p : Pt) : bit B p ≤ 1 := by
  classical
  rw [bit_eq]; split_ifs <;> omega

theorem bit_of_mem {B : Set Pt} {p : Pt} (h : p ∈ B) : bit B p = 1 := by
  classical
  rw [bit_eq, if_pos h]

theorem bit_mono {A B : Set Pt} (h : A ⊆ B) (p : Pt) : bit A p ≤ bit B p := known_mono h

theorem bit_cast (B : Set Pt) (p : Pt) : (bit B p : ℝ) = B.indicator 1 p := by
  classical
  rw [bit_eq]
  by_cases h : p ∈ B <;> simp [h]

/-! ## Continuity and measurability in the parameters -/

theorem continuous_euclidDist : Continuous fun z : Pt × Pt => euclidDist z.1 z.2 := by
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  fun_prop

theorem continuous_nrm : Continuous nrm :=
  continuous_euclidDist.comp (continuous_id.prodMk continuous_const)

theorem continuous_wR (κ c t r3 : ℝ) : Continuous fun x : Pt => wR κ c t (nrm x) r3 := by
  unfold wR
  exact ((continuous_nrm.sub continuous_const).sub continuous_const).div_const _ |>.sub
    continuous_const

theorem measurableSet_cdisk' (p : Pt) (r : ℝ) : MeasurableSet (cdisk p r) :=
  measurableSet_le (continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

theorem measurableSet_gdisk (κ c t r3 : ℝ) (p : Pt) : MeasurableSet (gdisk κ c t r3 p) :=
  measurableSet_cdisk' _ _

theorem volume_gdisk_ne_top (κ c t r3 : ℝ) (p : Pt) : volume (gdisk κ c t r3 p) ≠ ∞ :=
  volume_cdisk_ne_top _ _

/-- `{x | q ∈ gdisk κ c t r₃ x}` is measurable (the centre varies). -/
theorem measurableSet_mem_gdisk (κ c t r3 : ℝ) (q : Pt) :
    MeasurableSet {x : Pt | q ∈ gdisk κ c t r3 x} :=
  measurableSet_le (continuous_euclidDist.comp (continuous_const.prodMk continuous_id)).measurable
    (continuous_wR κ c t r3).measurable

/-- `{(p, x) | p ∈ gdisk κ c t r₃ x}` is measurable in the pair. -/
theorem measurableSet_mem_gdisk_pair (κ c t r3 : ℝ) :
    MeasurableSet {z : Pt × Pt | z.1 ∈ gdisk κ c t r3 z.2} :=
  measurableSet_le continuous_euclidDist.measurable
    ((continuous_wR κ c t r3).comp continuous_snd).measurable

theorem measurableSet_regR (κ : ℝ) (p : Pt) : MeasurableSet (regR κ p) :=
  measurableSet_le (continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
    (((continuous_nrm.sub continuous_const).div_const _)).measurable

theorem measurableSet_farSet (p3 : Pt) : MeasurableSet (farSet p3) :=
  measurableSet_lt measurable_const continuous_nrm.measurable

theorem measurableSet_D1d (p2 : Pt) : MeasurableSet (D1d p2) :=
  measurableSet_lt continuous_nrm.measurable measurable_const

theorem measurableSet_Od (p3 : Pt) : MeasurableSet (Od p3) := measurableSet_cdisk' _ _

theorem D1d_subset (p2 : Pt) : D1d p2 ⊆ cdisk (0, 0) (nrm p2) :=
  fun q (hq : nrm q < nrm p2) => show euclidDist q (0, 0) ≤ nrm p2 from le_of_lt hq

theorem volume_D1d_ne_top (p2 : Pt) : volume (D1d p2) ≠ ∞ :=
  ne_top_of_le_ne_top (volume_cdisk_ne_top _ _) (measure_mono (D1d_subset p2))

theorem measurable_known_param {X : Type*} [MeasurableSpace X] (L : List Pt) (S : X → Set Pt)
    (h : ∀ q ∈ L, MeasurableSet {x | q ∈ S x}) : Measurable fun x => known L (S x) := by
  classical
  induction L with
  | nil => simp only [known_nil]; exact measurable_const
  | cons a L ih =>
    have he : (fun x => known (a :: L) (S x)) = fun x => known [a] (S x) + known L (S x) :=
      funext fun x => known_cons a L (S x)
    rw [he]
    refine Measurable.add ?_ (ih fun q hq => h q (List.mem_cons_of_mem a hq))
    simp only [known_singleton]
    exact Measurable.ite (h a List.mem_cons_self) measurable_const measurable_const

theorem measurable_bit {B : Set Pt} (hB : MeasurableSet B) : Measurable (bit B) := by
  have := measurable_known_param (X := Pt) [] (fun _ => B) (by simp)
  classical
  have he : bit B = fun p => if p ∈ B then 1 else 0 := funext (bit_eq B)
  rw [he]
  exact Measurable.ite hB measurable_const measurable_const

/-- The area of the section of a measurable set of `Pt × Pt` is measurable in the parameter. -/
theorem measurable_area_section {s : Set (Pt × Pt)} (hs : MeasurableSet s) :
    Measurable fun x : Pt => area (Prod.mk x ⁻¹' s) :=
  (measurable_measure_prodMk_left hs).ennreal_toReal

/-- `A_x = |X \ O|` is measurable in `x`. -/
theorem measurable_Ax (κ c t : ℝ) (p3 : Pt) : Measurable (Ax κ c t p3) := by
  have hs : MeasurableSet {z : Pt × Pt | z.2 ∈ gdisk κ c t (nrm p3) z.1 ∧ z.2 ∉ Od p3} :=
    (measurableSet_le (continuous_euclidDist.comp continuous_swap).measurable
      ((continuous_wR κ c t _).comp continuous_fst).measurable).inter
      ((measurableSet_Od p3).preimage measurable_snd).compl
  exact measurable_area_section hs

/-- `|D₁ ∩ X|` is measurable in `x`. -/
theorem measurable_area_D1_inter (κ c t : ℝ) (p2 p3 : Pt) :
    Measurable fun x => area (D1d p2 ∩ gdisk κ c t (nrm p3) x) := by
  have hs : MeasurableSet {z : Pt × Pt | z.2 ∈ D1d p2 ∧ z.2 ∈ gdisk κ c t (nrm p3) z.1} :=
    ((measurableSet_D1d p2).preimage measurable_snd).inter
      (measurableSet_le (continuous_euclidDist.comp continuous_swap).measurable
        ((continuous_wR κ c t _).comp continuous_fst).measurable)
  exact measurable_area_section hs

theorem area_nonneg (A : Set Pt) : 0 ≤ area A := ENNReal.toReal_nonneg

theorem area_le_area {A B : Set Pt} (h : A ⊆ B) (hB : volume B ≠ ∞) : area A ≤ area B :=
  ENNReal.toReal_mono hB (measure_mono h)

/-! ## Poisson probabilities -/

open ProbabilityTheory

theorem poissonMeasure_apply_eq_tsum (r : ℝ≥0) (s : Set ℕ) :
    poissonMeasure r s =
      ∑' n, s.indicator (fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial)) n := by
  rw [poissonMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  congr 1
  ext n
  rw [smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul]
  by_cases hn : n ∈ s <;> simp [hn]

/-- A Poisson probability of a fixed set is measurable in the mean. -/
theorem measurable_poisson_toReal (s : Set ℕ) :
    Measurable fun A : ℝ => (poissonMeasure A.toNNReal s).toReal := by
  simp_rw [poissonMeasure_apply_eq_tsum, ENNReal.tsum_eq_iSup_sum]
  refine Measurable.ennreal_toReal (Measurable.iSup fun u => Finset.measurable_sum u fun n _ => ?_)
  have hc : Continuous fun A : ℝ => ((A.toNNReal : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  by_cases hn : n ∈ s
  · simp only [Set.indicator_of_mem hn]
    exact ENNReal.measurable_ofReal.comp
      (((Real.continuous_exp.comp hc.neg).mul (hc.pow n)).div_const _).measurable
  · simp only [Set.indicator_of_notMem hn]
    exact measurable_const

/-- `Po(a)(s) ≤ Po(b)(s)` for `a ≤ b` and an upper set `s`. -/
theorem poisson_upper_mono {a b : ℝ≥0} (hab : a ≤ b) {s : Set ℕ}
    (hs : ∀ ⦃n n' : ℕ⦄, n ≤ n' → n ∈ s → n' ∈ s) : poissonMeasure a s ≤ poissonMeasure b s := by
  have hb : poissonMeasure b = Measure.conv (poissonMeasure a) (poissonMeasure (b - a)) := by
    rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure, add_tsub_cancel_of_le hab]
  rw [hb, Measure.conv, Measure.map_apply measurable_add (MeasurableSet.of_discrete)]
  calc poissonMeasure a s = poissonMeasure a s * poissonMeasure (b - a) univ := by simp
    _ = ((poissonMeasure a).prod (poissonMeasure (b - a))) (s ×ˢ univ) :=
        (Measure.prod_prod _ _).symm
    _ ≤ _ := measure_mono fun z hz => hs (Nat.le_add_right z.1 z.2) hz.1

/-- `Po(b)(s) ≤ Po(a)(s)` for `a ≤ b` and a lower set `s`. -/
theorem poisson_lower_anti {a b : ℝ≥0} (hab : a ≤ b) {s : Set ℕ}
    (hs : ∀ ⦃n n' : ℕ⦄, n ≤ n' → n' ∈ s → n ∈ s) : poissonMeasure b s ≤ poissonMeasure a s := by
  have hb : poissonMeasure b = Measure.conv (poissonMeasure a) (poissonMeasure (b - a)) := by
    rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure, add_tsub_cancel_of_le hab]
  rw [hb, Measure.conv, Measure.map_apply measurable_add (MeasurableSet.of_discrete)]
  calc ((poissonMeasure a).prod (poissonMeasure (b - a))) ((fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' s)
      ≤ ((poissonMeasure a).prod (poissonMeasure (b - a))) (s ×ˢ univ) :=
        measure_mono fun z hz => ⟨hs (Nat.le_add_right z.1 z.2) hz, trivial⟩
    _ = poissonMeasure a s * poissonMeasure (b - a) univ := Measure.prod_prod _ _
    _ = poissonMeasure a s := by simp

theorem poisson_toReal_le_one (r : ℝ≥0) (s : Set ℕ) : (poissonMeasure r s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem Qf_nonneg (k : ℕ) (A : ℝ) : 0 ≤ Qf k A := ENNReal.toReal_nonneg

theorem Qf_le_one (k : ℕ) (A : ℝ) : Qf k A ≤ 1 := poisson_toReal_le_one _ _

theorem Sf_nonneg (k : ℕ) (A : ℝ) : 0 ≤ Sf k A := ENNReal.toReal_nonneg

theorem Sf_le_one (k : ℕ) (A : ℝ) : Sf k A ≤ 1 := poisson_toReal_le_one _ _

/-- `Q(k, A)` is nonincreasing in `k`. -/
theorem Qf_anti_k {k k' : ℕ} (h : k ≤ k') (A : ℝ) : Qf k' A ≤ Qf k A :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun n (hn : n + k' ≤ 2) =>
    (show n + k ≤ 2 by omega))

/-- `Q(k, A)` is nonincreasing in `A`. -/
theorem Qf_anti_A (k : ℕ) {A A' : ℝ} (h : A ≤ A') : Qf k A' ≤ Qf k A :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (poisson_lower_anti (Real.toNNReal_le_toNNReal h) fun n n' hnn' (hn' : n' + k ≤ 2) =>
      (show n + k ≤ 2 by omega))

/-- `P(Poisson(A) + k ≥ 3)` is nondecreasing in `k`. -/
theorem Sf_mono_k {k k' : ℕ} (h : k ≤ k') (A : ℝ) : Sf k A ≤ Sf k' A :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun n (hn : 3 ≤ n + k) =>
    (show 3 ≤ n + k' by omega))

/-- `P(Poisson(A) + k ≥ 3)` is nondecreasing in `A`. -/
theorem Sf_mono_A (k : ℕ) {A A' : ℝ} (h : A ≤ A') : Sf k A ≤ Sf k A' :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (poisson_upper_mono (Real.toNNReal_le_toNNReal h) fun n n' hnn' (hn : 3 ≤ n + k) =>
      (show 3 ≤ n' + k by omega))

theorem dQf_nonneg (k : ℕ) (A : ℝ) : 0 ≤ dQf k A := by
  unfold dQf; linarith [Qf_anti_k (Nat.le_succ k) A]

theorem dQf_le_one (k : ℕ) (A : ℝ) : dQf k A ≤ 1 := by
  unfold dQf; linarith [Qf_le_one k A, Qf_nonneg (k + 1) A]

/-- `Q(k₀ + χ) = Q(k₀) - χ dQ_{k₀}` for `χ ∈ {0, 1}`. -/
theorem Qf_add_bit (k : ℕ) {χ : ℕ} (hχ : χ ≤ 1) (A : ℝ) :
    Qf (k + χ) A = Qf k A - (χ : ℝ) * dQf k A := by
  interval_cases χ
  · simp
  · simp [dQf]

theorem measurable_Qf (k : ℕ) : Measurable (Qf k) := measurable_poisson_toReal _

theorem measurable_Sf (k : ℕ) : Measurable (Sf k) := measurable_poisson_toReal _

theorem measurable_Qf_uncurry : Measurable fun z : ℕ × ℝ => Qf z.1 z.2 :=
  measurable_from_prod_countable_right fun k => measurable_Qf k

theorem measurable_dQf_uncurry : Measurable fun z : ℕ × ℝ => dQf z.1 z.2 :=
  measurable_from_prod_countable_right fun k => (measurable_Qf k).sub (measurable_Qf (k + 1))

theorem measurable_Sf_uncurry : Measurable fun z : ℕ × ℝ => Sf z.1 z.2 :=
  measurable_from_prod_countable_right fun k => measurable_Sf k

/-! ## The atom law -/

instance atomLaw_isProb {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) :
    IsProbabilityMeasure (atomLaw S O) := by
  unfold atomLaw; infer_instance

theorem atomProb_eq_real {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (E : (Fin m → ℕ) → Prop) :
    atomProb S O E = (atomLaw S O).real {k | E (setCount k)} := rfl

theorem atomProb_nonneg {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (E : (Fin m → ℕ) → Prop) :
    0 ≤ atomProb S O E := ENNReal.toReal_nonneg

theorem atomProb_le_one {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (E : (Fin m → ℕ) → Prop) :
    atomProb S O E ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem atomProb_mono {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) {E E' : (Fin m → ℕ) → Prop}
    (h : ∀ N, E N → E' N) : atomProb S O E ≤ atomProb S O E' :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun k hk => h _ hk)

/-- `μ(A' ∩ B') - μ(A' ∩ B) - μ(A ∩ B') + μ(A ∩ B) = μ((A' \ A) ∩ (B' \ B)) ≥ 0`. -/
theorem real_rect_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A A' B B' : Set Ω} (hA : A ⊆ A') (hB : B ⊆ B') (hmA : MeasurableSet A)
    (hmA' : MeasurableSet A') (hmB : MeasurableSet B) :
    0 ≤ μ.real (A' ∩ B') - μ.real (A' ∩ B) - μ.real (A ∩ B') + μ.real (A ∩ B) := by
  have h1 : μ.real (A' ∩ B') - μ.real (A' ∩ B) = μ.real ((A' ∩ B') \ (A' ∩ B)) :=
    (measureReal_sdiff (inter_subset_inter_right _ hB) (hmA'.inter hmB)).symm
  have h2 : μ.real (A ∩ B') - μ.real (A ∩ B) = μ.real ((A ∩ B') \ (A ∩ B)) :=
    (measureReal_sdiff (inter_subset_inter_right _ hB) (hmA.inter hmB)).symm
  have h3 : μ.real ((A ∩ B') \ (A ∩ B)) ≤ μ.real ((A' ∩ B') \ (A' ∩ B)) := by
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro z ⟨⟨hzA, hzB'⟩, hz⟩
    exact ⟨⟨hA hzA, hzB'⟩, fun h => hz ⟨hzA, h.2⟩⟩
  linarith

/-! ## The two-set probability `Jg` and its Möbius coefficients -/

theorem Jg_nonneg (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) : 0 ≤ Jg κ c t p2 p3 n2 n3 :=
  atomProb_nonneg _ _ _

theorem Jg_le_one (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) : Jg κ c t p2 p3 n2 n3 ≤ 1 :=
  atomProb_le_one _ _ _

/-- More known points lower the thresholds: `J` is nondecreasing in both counts. -/
theorem Jg_mono (κ c t : ℝ) (p2 p3 : Pt) {n2 n2' n3 n3' : ℕ} (h2 : n2 ≤ n2') (h3 : n3 ≤ n3') :
    Jg κ c t p2 p3 n2 n3 ≤ Jg κ c t p2 p3 n2' n3' :=
  atomProb_mono _ _ fun N hN => ⟨by omega, by omega⟩

/-- The Möbius coefficients of `Jg` are nonnegative (`v_ab(i) ≥ 0`, `Δ_X ≥ 0`). -/
theorem mob_Jg_nonneg (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) (a b : Bool) :
    0 ≤ mob (Jg κ c t p2 p3) n2 n3 a b := by
  cases a <;> cases b
  · exact Jg_nonneg _ _ _ _ _ _ _
  · simp only [mob]; linarith [Jg_mono κ c t p2 p3 (le_refl n2) (Nat.le_succ n3)]
  · simp only [mob]; linarith [Jg_mono κ c t p2 p3 (Nat.le_succ n2) (le_refl n3)]
  · simp only [mob, Jg, atomProb_eq_real]
    have h := real_rect_nonneg (atomLaw ![gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3))
      (A := {k | 3 ≤ setCount k 0 + n2}) (A' := {k | 3 ≤ setCount k 0 + (n2 + 1)})
      (B := {k | 3 ≤ setCount k 1 + n3}) (B' := {k | 3 ≤ setCount k 1 + (n3 + 1)})
      (fun k hk => by simp only [mem_setOf_eq] at hk ⊢; omega)
      (fun k hk => by simp only [mem_setOf_eq] at hk ⊢; omega)
      (MeasurableSet.of_discrete) (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)
    exact h

theorem abs_mob_le {J : ℕ → ℕ → ℝ} (hJ0 : ∀ n2 n3, 0 ≤ J n2 n3) (hJ1 : ∀ n2 n3, J n2 n3 ≤ 1)
    (n2 n3 : ℕ) (a b : Bool) : |mob J n2 n3 a b| ≤ 4 := by
  rw [abs_le]
  have := hJ0 n2 n3; have := hJ1 n2 n3; have := hJ0 (n2 + 1) n3; have := hJ1 (n2 + 1) n3
  have := hJ0 n2 (n3 + 1); have := hJ1 n2 (n3 + 1); have := hJ0 (n2 + 1) (n3 + 1)
  have := hJ1 (n2 + 1) (n3 + 1)
  cases a <;> cases b <;> simp only [mob] <;> constructor <;> linarith

/-- **Möbius identity** on `{0,1}²`: `J(n₂ + e₂, n₃ + e₃) = ∑_{ab ≤ e} mob J n₂ n₃ a b`. -/
theorem eq_sum_mob (J : ℕ → ℕ → ℝ) (n2 n3 : ℕ) (P2 P3 : Prop) [Decidable P2] [Decidable P3] :
    J (n2 + if P2 then 1 else 0) (n3 + if P3 then 1 else 0) =
      ∑ a : Bool, ∑ b : Bool, if (a = true → P2) ∧ (b = true → P3) then mob J n2 n3 a b else 0 := by
  by_cases h2 : P2 <;> by_cases h3 : P3 <;> simp [Fintype.sum_bool, mob, h2, h3] <;> ring

theorem mem_patSet (B2 B3 : Set Pt) (a b : Bool) (p : Pt) :
    p ∈ patSet B2 B3 a b ↔ (a = true → p ∈ B2) ∧ (b = true → p ∈ B3) := by
  cases a <;> cases b <;> simp [patSet]

theorem measurableSet_patSet {B2 B3 : Set Pt} (h2 : MeasurableSet B2) (h3 : MeasurableSet B3)
    (a b : Bool) : MeasurableSet (patSet B2 B3 a b) := by
  cases a <;> cases b <;> simp [patSet, h2, h3, h2.inter h3]

/-- The Möbius identity at the pattern of a point `p` of the plane. -/
theorem eq_sum_mob_bit (J : ℕ → ℕ → ℝ) (n2 n3 : ℕ) (B2 B3 : Set Pt) (p : Pt) :
    J (n2 + bit B2 p) (n3 + bit B3 p) =
      ∑ a : Bool, ∑ b : Bool, mob J n2 n3 a b * patInd B2 B3 a b p := by
  classical
  rw [bit_eq, bit_eq, eq_sum_mob J n2 n3 (p ∈ B2) (p ∈ B3)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (a = true → p ∈ B2) ∧ (b = true → p ∈ B3)
  · rw [if_pos h, patInd, indicator_of_mem ((mem_patSet B2 B3 a b p).2 h)]; simp
  · rw [if_neg h, patInd, indicator_of_notMem (fun h' => h ((mem_patSet B2 B3 a b p).1 h'))]
    simp

/-! ## Coordinates of the cells -/

theorem nrm_eq_sqrt (p : Pt) : nrm p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  simp [nrm, BHHBounds.euclidDist, BHHBounds.sqDist]

theorem nrm_pt3 {r3 : ℝ} (h : 0 ≤ r3) : nrm (pt3 r3) = r3 := by
  rw [nrm_eq_sqrt, pt3]; simp [Real.sqrt_sq h]

theorem nrm_pt2 {r3 s : ℝ} (h : s ≤ r3) (φ : ℝ) : nrm (pt2 r3 s φ) = r3 - s := by
  rw [nrm_eq_sqrt, pt2]
  have : ((r3 - s) * Real.cos φ) ^ 2 + ((r3 - s) * Real.sin φ) ^ 2 = (r3 - s) ^ 2 := by
    linear_combination (r3 - s) ^ 2 * Real.cos_sq_add_sin_sq φ
  simp only [this, Real.sqrt_sq (sub_nonneg.mpr h)]

end Gap2

end

end TSPConstantL2
