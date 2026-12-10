/-
Copied from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d),
file BHHBounds/Upper/PoissonSuperposition.lean. Copyright (c) 2026 Devin O'Keefe. Released under the
MIT license; the license text is in the file LICENSE-OKeefe at the root of this Lean project.
Changes: Sections 1 and 2 (source lines 12-499) are copied, without the two local instances on
`exp1Measure` and `unifHMeasure` of `StripDPBound.lean` (comment marked port); the import path; the
module docstring is new; the deprecated lemma names `dif_pos` and `Measure.finsetSum_apply` were
replaced throughout by their new names `dite_eq_left` and `_root_.sum_apply`, which have the same
statements; the lints `linter.style.longLine`, `linter.style.multiGoal` and `linter.style.haveILetI`
of the Mathlib standard set are off.
-/
import TSPConstant.OKeefe.Upper.PoissonRenewal

-- port: lints of the Mathlib standard set that are off for this copied file
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.haveILetI false

/-!
# Strips of the unit square and histograms of assignments

Sections 1 and 2 of O'Keefe's `Upper/PoissonSuperposition.lean`:

* Section 1: the unit square is the union of the `M` strips `(0, 1] × (s / M, (s + 1) / M]`, so
  `unitSquareMeasure` is the sum of the measures `stripBoxMeasure M s`
  (`unitSquareMeasure_eq_sum_stripBox`) and `unitSquarePi r` is the sum over all assignments
  `a : Fin r → Fin M` of points to strips (`unitSquarePi_eq_sum_assignments`);
* Section 2: the histogram `hist a s` of an assignment, `sum_hist`, the multinomial identity
  `card_hist_mul_fact`, `card_hist_single`, and the union bound
  `bad_assignments_poisson_sum_le` for the assignments that put at least `N₀` points into a strip.

O'Keefe's coupling of the strips with `n` uniform points uses these declarations to distribute the
points over the strips; it takes the place of the passage from the strips to `β` in the paper
(Section 9.8, (U4)), and BLUEPRINT.md Section 4.3 (package WP-U4) generalises it.

Section 3 is not copied. Its results `multi_strip_renewal_gen` and `multi_strip_hist_sum` use the
strip law `stripFullMeasure` of `StripDPBound.lean`, the strip height `11 / 5` and the layout
`4 + m`. Its first lemma `measurePreserving_pi_sum` (source line 504) is generic: for finite
measures `μ₁`, `μ₂` on two finite index types, the map `Sum.elim` carries the product of
`Measure.pi μ₁` and `Measure.pi μ₂` to `Measure.pi (Sum.elim μ₁ μ₂)`; it is not copied either.
-/

namespace BHHBounds.Upper

open MeasureTheory Set Finset BigOperators
open scoped ENNReal NNReal

-- port: the local instances on `exp1Measure` and `unifHMeasure` of `StripDPBound.lean` are
-- dropped; only Section 3, which is not copied, uses them

/-! ## Section 1: Strip Partition of `unitSquareMeasure` and `unitSquarePi` -/

lemma Ioc_zero_one_eq_union_strips {M : ℕ} (hM : 0 < M) :
    Ioc (0 : ℝ) 1 = ⋃ s : Fin M, Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  ext y
  simp only [Set.mem_Ioc, Set.mem_iUnion]
  constructor
  · rintro ⟨hy0, hy1⟩
    let k : ℕ := Nat.ceil ((M : ℝ) * y) - 1
    have hMy_pos : 0 < (M : ℝ) * y := mul_pos hMpos hy0
    have hceil_pos : 1 ≤ Nat.ceil ((M : ℝ) * y) := Nat.ceil_pos.mpr hMy_pos
    have hceil_le : Nat.ceil ((M : ℝ) * y) ≤ M := Nat.ceil_le.mpr (by nlinarith)
    have hk_lt : k < M := by omega
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hMpos]
      have hk1 : k < Nat.ceil ((M : ℝ) * y) := by omega
      have hlt : (k : ℝ) < (M : ℝ) * y := by
        by_contra hle
        push Not at hle
        have := Nat.ceil_le.mpr hle
        omega
      linarith
    · rw [le_div_iff₀ hMpos]
      have hk_eq : ((k : ℝ) + 1) = (Nat.ceil ((M : ℝ) * y) : ℝ) := by
        exact_mod_cast (by omega : k + 1 = Nat.ceil ((M : ℝ) * y))
      rw [hk_eq]
      have := Nat.le_ceil ((M : ℝ) * y)
      linarith
  · rintro ⟨s, hs1, hs2⟩
    have hs0 : (0 : ℝ) ≤ (s.val : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos)
    have hsM : ((s.val : ℝ) + 1) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]
      exact_mod_cast s.isLt
    exact ⟨lt_of_le_of_lt hs0 hs1, le_trans hs2 hsM⟩

lemma stripIoc_pairwiseDisjoint {M : ℕ} (hM : 0 < M) :
    Pairwise (Function.onFun Disjoint fun s : Fin M =>
      Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  intro s1 s2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy1 hy2
  simp only [Set.mem_Ioc, div_lt_iff₀ hMpos, le_div_iff₀ hMpos] at hy1 hy2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have : (s1.val : ℝ) + 1 ≤ (s2.val : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have : (s2.val : ℝ) + 1 ≤ (s1.val : ℝ) := by exact_mod_cast hlt
    nlinarith

lemma unitSquareMeasure_eq_sum_stripBox {M : ℕ} (hM : 0 < M) :
    unitSquareMeasure = ∑ s : Fin M, stripBoxMeasure M s := by
  unfold unitSquareMeasure stripBoxMeasure
  have hIcc : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hIcc]
  have hsum_y : volume.restrict (Ioc (0 : ℝ) 1) =
      ∑ s : Fin M, volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ))) := by
    ext A hA
    rw [_root_.sum_apply]
    simp_rw [Measure.restrict_apply hA]
    rw [Ioc_zero_one_eq_union_strips hM, Set.inter_iUnion]
    have hdisj : Pairwise (Function.onFun Disjoint fun s : Fin M =>
        A ∩ Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ))) := by
      intro s1 s2 hne
      exact (stripIoc_pairwiseDisjoint hM hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [measure_iUnion hdisj (fun s => hA.inter measurableSet_Ioc), tsum_fintype]
  let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  change μx.prod (volume.restrict (Ioc (0 : ℝ) 1)) =
    ∑ s : Fin M, μx.prod (volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ))))
  rw [hsum_y]
  haveI : IsFiniteMeasure μx := by dsimp only [μx]; constructor; simp [Real.volume_Ioc]
  haveI : ∀ s : Fin M, IsFiniteMeasure (volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ)))) :=
    fun s => by constructor; simp [Real.volume_Ioc]
  haveI : IsFiniteMeasure (∑ s : Fin M, volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ)))) := by
    rw [← hsum_y]; infer_instance
  haveI : IsFiniteMeasure (∑ s : Fin M, μx.prod
      (volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ))))) := by
    constructor
    rw [_root_.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun s _ => measure_lt_top _ _
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [_root_.sum_apply, _root_.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact Measure.prod_prod _ _

lemma unitSquarePi_eq_sum_assignments {M : ℕ} (hM : 0 < M) (r : ℕ) :
    unitSquarePi r = ∑ a : Fin r → Fin M, Measure.pi (fun i : Fin r => stripBoxMeasure M (a i)) := by
  unfold unitSquarePi
  haveI : ∀ a : Fin r → Fin M, IsFiniteMeasure (Measure.pi fun i : Fin r => stripBoxMeasure M (a i)) :=
    fun _ => inferInstance
  haveI : IsFiniteMeasure (∑ a : Fin r → Fin M, Measure.pi fun i : Fin r => stripBoxMeasure M (a i)) := by
    constructor
    rw [_root_.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun a _ => measure_lt_top _ _
  refine Measure.pi_eq fun A hA => ?_
  rw [_root_.sum_apply]
  simp_rw [Measure.pi_pi, unitSquareMeasure_eq_sum_stripBox hM, _root_.sum_apply]
  exact (Fintype.prod_sum (fun i s => stripBoxMeasure M s (A i))).symm

/-! ## Section 2: Histogram Combinatorics & Multinomial Identity -/

/-- Histogram of an assignment `a : Fin r → Fin M`. -/
def hist {r M : ℕ} (a : Fin r → Fin M) (s : Fin M) : ℕ :=
  (Finset.univ.filter fun i : Fin r => a i = s).card

lemma sum_hist {r M : ℕ} (a : Fin r → Fin M) : ∑ s : Fin M, hist a s = r := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
    (t := (Finset.univ : Finset (Fin M))) (f := a) (fun i _ => Finset.mem_univ (a i))
  simpa [hist] using h.symm

/-- Multinomial coefficient identity: the number of `a : Fin r → Fin M` with histogram `k`
(where `∑ s, k s = r`) satisfies `card * ∏ s, (k s)! = r!`. -/
lemma card_hist_mul_fact :
    ∀ (M r : ℕ) (k : Fin M → ℕ), (∑ s : Fin M, k s = r) →
      (Finset.univ.filter fun a : Fin r → Fin M => hist a = k).card *
        (∏ s : Fin M, (k s).factorial) = r.factorial
  | 0, r, k, hr => by
    have hr0 : r = 0 := by simpa using hr.symm
    subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero]
    have hcard : (Finset.univ.filter fun a : Fin 0 → Fin 0 => hist a = k).card = 1 := by
      have huniv : (Finset.univ.filter fun a : Fin 0 → Fin 0 => hist a = k) = Finset.univ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext s; exact Fin.elim0 s
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; rfl
    exact hcard
  | M + 1, r, k, hr => by
    let q : ℕ := k (Fin.last M)
    let k' : Fin M → ℕ := fun s => k s.castSucc
    have hr_split : (∑ s : Fin M, k' s) + q = r := by
      simpa [k', q, Fin.sum_univ_castSucc] using hr
    have hq_le : q ≤ r := by omega
    let r' : ℕ := r - q
    have hr'_eq : ∑ s : Fin M, k' s = r' := by omega
    -- Partition `{a | hist a = k}` by `S := {i : Fin r | a i = Fin.last M} ∈ powersetCard q univ`
    let good : Finset (Fin r → Fin (M + 1)) := Finset.univ.filter fun a => hist a = k
    let fiber (S : Finset (Fin r)) : Finset (Fin r → Fin (M + 1)) :=
      good.filter fun a => (Finset.univ.filter fun i => a i = Fin.last M) = S
    have hpart : good.card = ∑ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin r)), (fiber S).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          fiber, Finset.mem_filter]
        constructor
        · intro ha
          refine ⟨Finset.univ.filter fun i => a i = Fin.last M, ?_, ha, rfl⟩
          have hhk : hist a = k := (Finset.mem_filter.mp ha).2
          simpa [hist, q] using congrFun hhk (Fin.last M)
        · rintro ⟨_, _, ha, _⟩; exact ha
      · intro S1 _ S2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha1 ha2
        exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    -- Every `S ∈ powersetCard q univ` has the same fiber size `card(M, r', k')`.
    have hfiber_card : ∀ S ∈ Finset.powersetCard q (Finset.univ : Finset (Fin r)),
        (fiber S).card = (Finset.univ.filter fun b : Fin r' → Fin M => hist b = k').card := by
      intro S hS
      have hScard : S.card = q := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : Sᶜ.card = r' := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      let eC : Fin r' ≃ {i : Fin r // i ∈ Sᶜ} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
      refine Finset.card_bij
        (fun a ha => fun j : Fin r' =>
          let i := (eC j).1
          let hne : a i ≠ Fin.last M := by
            have hfib := (Finset.mem_filter.mp ha).2
            intro heq
            have hiS : i ∈ S := by
              rw [← hfib]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            exact (Finset.mem_compl.mp (eC j).2) hiS
          ⟨(a i).val, by have := (a i).isLt; have : (a i).val ≠ M := fun h => hne (Fin.ext h); omega⟩)
        ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hhk : hist a = k := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have hfib : (Finset.univ.filter fun i => a i = Fin.last M) = S := (Finset.mem_filter.mp ha).2
        funext s
        have hs_eq := congrFun hhk s.castSucc
        dsimp only [hist, k'] at hs_eq ⊢
        rw [← hs_eq]
        refine Finset.card_bij (fun j _ => (eC j).1) ?_ ?_ ?_
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          have hval : (a (eC j).1).val = s.val := congrArg Fin.val hj'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hval⟩
        · intro j1 _ j2 _ heq
          exact eC.injective (Subtype.ext heq)
        · intro i hi
          have hai : a i = s.castSucc := (Finset.mem_filter.mp hi).2
          have hiC : i ∈ Sᶜ := by
            rw [Finset.mem_compl, ← hfib, Finset.mem_filter]
            rintro ⟨_, hlast⟩
            have : s.val = M := by simpa [hai] using congrArg Fin.val hlast
            omega
          refine ⟨eC.symm ⟨i, hiC⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Fin.ext; simp [hai]
      · intro a1 ha1 a2 ha2 heq
        have hfib1 : (Finset.univ.filter fun i => a1 i = Fin.last M) = S := (Finset.mem_filter.mp ha1).2
        have hfib2 : (Finset.univ.filter fun i => a2 i = Fin.last M) = S := (Finset.mem_filter.mp ha2).2
        funext i
        by_cases hiS : i ∈ S
        · have h1' : i ∈ Finset.univ.filter fun i => a1 i = Fin.last M := hfib1.symm ▸ hiS
          have h2' : i ∈ Finset.univ.filter fun i => a2 i = Fin.last M := hfib2.symm ▸ hiS
          have h1 : a1 i = Fin.last M := (Finset.mem_filter.mp h1').2
          have h2 : a2 i = Fin.last M := (Finset.mem_filter.mp h2').2
          rw [h1, h2]
        · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
          have hj := congrArg Fin.val (congrFun heq (eC.symm ⟨i, hiC⟩))
          simp only [Equiv.apply_symm_apply] at hj
          exact Fin.ext hj
      · intro b hb
        have hhb : hist b = k' := (Finset.mem_filter.mp hb).2
        let a : Fin r → Fin (M + 1) := fun i =>
          if h : i ∈ Sᶜ then (b (eC.symm ⟨i, h⟩)).castSucc else Fin.last M
        have hfib_a : (Finset.univ.filter fun i => a i = Fin.last M) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
          by_cases hiS : i ∈ S
          · have hnot : i ∉ Sᶜ := by simp [hiS]
            simp [hnot, hiS]
          · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
            simp only [hiC, ↓reduceDIte, hiS, iff_false]
            intro heq
            have : (b (eC.symm ⟨i, hiC⟩)).val = M := congrArg Fin.val heq
            omega
        have hhist_a : hist a = k := by
          funext s
          refine Fin.lastCases ?_ (fun s' => ?_) s
          · dsimp only [hist]; rw [hfib_a, hScard]
          · have hbs' := congrFun hhb s'
            dsimp only [hist, k'] at hbs' ⊢
            rw [← hbs']
            refine Finset.card_bij
              (fun i hi =>
                have hiC : i ∈ Sᶜ := by
                  rw [Finset.mem_compl, ← hfib_a, Finset.mem_filter]
                  rintro ⟨_, hlast⟩
                  have h1 := (Finset.mem_filter.mp hi).2
                  have : s'.val = M := by simpa [h1] using congrArg Fin.val hlast
                  omega
                eC.symm ⟨i, hiC⟩)
              ?_ ?_ ?_
            · intro i hi
              have h1 := (Finset.mem_filter.mp hi).2
              have hiC : i ∈ Sᶜ := by
                rw [Finset.mem_compl, ← hfib_a, Finset.mem_filter]
                rintro ⟨_, hlast⟩
                have : s'.val = M := by simpa [h1] using congrArg Fin.val hlast
                omega
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [a] at h1
              rw [dite_eq_left hiC] at h1
              exact Fin.ext (by simpa using congrArg Fin.val h1)
            · intro i1 _ i2 _ heq
              have := congrArg (fun x => (eC x).1) heq
              simpa using this
            · intro j hj
              have hbj : b j = s' := (Finset.mem_filter.mp hj).2
              refine ⟨(eC j).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, (eC j).2, ↓reduceDIte,
                Subtype.coe_eta, Equiv.symm_apply_apply, hbj]
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhist_a⟩, hfib_a⟩, ?_⟩
        funext j
        apply Fin.ext
        have hnot : (eC j).1 ∉ S := Finset.mem_compl.mp (eC j).2
        simp [a, hnot]
    rw [hpart, Finset.sum_congr rfl hfiber_card, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fin.prod_univ_castSucc]
    have hih := card_hist_mul_fact M r' k' hr'_eq
    have hchoose := Nat.choose_mul_factorial_mul_factorial hq_le
    calc r.choose q * (Finset.univ.filter fun b : Fin r' → Fin M => hist b = k').card *
          ((∏ s : Fin M, (k' s).factorial) * q.factorial)
        = (r.choose q * q.factorial) *
            ((Finset.univ.filter fun b : Fin r' → Fin M => hist b = k').card *
              ∏ s : Fin M, (k' s).factorial) := by ring
      _ = r.choose q * q.factorial * r'.factorial := by rw [hih]
      _ = r.choose q * q.factorial * (r - q).factorial := rfl
      _ = r.factorial := by linarith

/-- Number of assignments `a : Fin r → Fin M` with `hist a s₀ = j`. -/
lemma card_hist_single {r M : ℕ} (s₀ : Fin M) (j : ℕ) (_ : j ≤ r) :
    (Finset.univ.filter fun a : Fin r → Fin M => hist a s₀ = j).card =
      r.choose j * (M - 1) ^ (r - j) := by
  let good := Finset.univ.filter fun a : Fin r → Fin M => hist a s₀ = j
  let fiber (S : Finset (Fin r)) :=
    good.filter fun a => (Finset.univ.filter fun i => a i = s₀) = S
  have hpart : good.card = ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)), (fiber S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        fiber, Finset.mem_filter, good]
      constructor
      · intro ha; exact ⟨Finset.univ.filter fun i => a i = s₀, ha.2, ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro S1 _ S2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  have hfib : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)),
      (fiber S).card = (M - 1) ^ (r - j) := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hCcard : Sᶜ.card = r - j := by rw [Finset.card_compl, Fintype.card_fin, hScard]
    have hMcard : Fintype.card {s : Fin M // s ≠ s₀} = M - 1 := by
      have : Fintype.card {s : Fin M // s ≠ s₀} = (Finset.univ.erase s₀).card := by
        rw [← Fintype.card_coe]; apply Fintype.card_congr
        exact ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
               fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hbij : (fiber S).card = Fintype.card ({i : Fin r // i ∈ Sᶜ} → {s : Fin M // s ≠ s₀}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun a ha => fun i : {i : Fin r // i ∈ Sᶜ} =>
          ⟨a i.1, fun heq => by
            have hfibS := (Finset.mem_filter.mp ha).2
            have hiS : i.1 ∈ S :=
              Eq.mp (congrArg (fun T : Finset (Fin r) => i.1 ∈ T) hfibS)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
            exact (Finset.mem_compl.mp i.2) hiS⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a1 ha1 a2 ha2 heq
        have h1 := (Finset.mem_filter.mp ha1).2
        have h2 := (Finset.mem_filter.mp ha2).2
        funext i
        by_cases hiS : i ∈ S
        · have h1' : i ∈ Finset.univ.filter fun i => a1 i = s₀ := h1.symm ▸ hiS
          have h2' : i ∈ Finset.univ.filter fun i => a2 i = s₀ := h2.symm ▸ hiS
          exact ((Finset.mem_filter.mp h1').2).trans ((Finset.mem_filter.mp h2').2).symm
        · exact congrArg Subtype.val (congrFun heq ⟨i, Finset.mem_compl.mpr hiS⟩)
      · intro b _
        let a : Fin r → Fin M := fun i => if h : i ∈ Sᶜ then (b ⟨i, h⟩).1 else s₀
        have hfa : (Finset.univ.filter fun i => a i = s₀) = S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
          by_cases hiS : i ∈ S
          · have hnot : i ∉ Sᶜ := by simp [hiS]
            simp [hnot, hiS]
          · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
            simp [hiC, hiS, (b ⟨i, hiC⟩).2]
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [hist]; rw [hfa, hScard]⟩, hfa⟩, ?_⟩
        funext x
        apply Subtype.ext
        dsimp only [a]
        rw [dite_eq_left x.2]
    rw [hbij, Fintype.card_fun, hMcard, Fintype.card_coe, hCcard]
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Union bound on the Poisson-weighted sum of bad assignments (`∃ s, hist a s ≥ N₀`) over `r ∈ Icc n R`. -/
lemma bad_assignments_poisson_sum_le {M : ℕ} (hM : 0 < M) {μ : ℝ} (hμ : 0 ≤ μ) (N₀ n R : ℕ) :
    ∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * μ) r *
        (((Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s).card : ℝ) / (M : ℝ) ^ r) ≤
      (M : ℝ) * ∑ j ∈ Finset.Icc N₀ R, poissonProb μ j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Step 1: Bound the bad count for each `r` by `∑ s : Fin M, ∑ j ∈ Icc N₀ r, r.choose j * (M - 1)^(r - j)`
  have hcard_le : ∀ r : ℕ,
      ((Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s).card : ℝ) ≤
        (M : ℝ) * ∑ j ∈ Finset.Icc N₀ r, (r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j) := by
    intro r
    have hsub : (Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s) ⊆
        Finset.univ.biUnion fun s : Fin M =>
          (Finset.Icc N₀ r).biUnion fun j =>
            Finset.univ.filter fun a : Fin r → Fin M => hist a s = j := by
      intro a ha
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨hist a s, ?_, ?_⟩⟩
      · refine Finset.mem_Icc.mpr ⟨hs, ?_⟩
        calc hist a s ≤ ∑ s' : Fin M, hist a s' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
          _ = r := sum_hist a
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnat : (Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s).card ≤
        M * ∑ j ∈ Finset.Icc N₀ r, r.choose j * (M - 1) ^ (r - j) := by
      calc (Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s).card
          ≤ ∑ s : Fin M, ∑ j ∈ Finset.Icc N₀ r, (Finset.univ.filter fun a : Fin r → Fin M => hist a s = j).card :=
            (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
              (Finset.sum_le_sum fun s _ => Finset.card_biUnion_le))
        _ = ∑ s : Fin M, ∑ j ∈ Finset.Icc N₀ r, r.choose j * (M - 1) ^ (r - j) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj =>
              card_hist_single s j (Finset.mem_Icc.mp hj).2
        _ = M * ∑ j ∈ Finset.Icc N₀ r, r.choose j * (M - 1) ^ (r - j) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  -- Step 2: Substitute and swap the sums over `r` and `j`
  have hstep1 : ∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * μ) r *
        (((Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s).card : ℝ) / (M : ℝ) ^ r) ≤
      (M : ℝ) * ∑ r ∈ Finset.Icc n R, ∑ j ∈ Finset.Icc N₀ r,
        poissonProb ((M : ℝ) * μ) r * ((r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j) / (M : ℝ) ^ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    have hnn : 0 ≤ poissonProb ((M : ℝ) * μ) r := poissonProb_nonneg (mul_nonneg (le_of_lt hMpos) hμ) r
    have hdiv := div_le_div_of_nonneg_right (hcard_le r) (pow_nonneg (le_of_lt hMpos) r)
    calc poissonProb ((M : ℝ) * μ) r *
          (((Finset.univ.filter fun a : Fin r → Fin M => ∃ s : Fin M, N₀ ≤ hist a s).card : ℝ) / (M : ℝ) ^ r)
        ≤ poissonProb ((M : ℝ) * μ) r *
          (((M : ℝ) * ∑ j ∈ Finset.Icc N₀ r, (r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j)) / (M : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hdiv hnn
      _ = ∑ j ∈ Finset.Icc N₀ r, (M : ℝ) *
          (poissonProb ((M : ℝ) * μ) r * ((r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j) / (M : ℝ) ^ r)) := by
          rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
  refine hstep1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hMpos)
  -- For `j ≤ r`, the summand equals `poissonProb μ j * poissonProb ((M - 1) * μ) (r - j)`.
  have halg : ∀ r j : ℕ, j ≤ r →
      poissonProb ((M : ℝ) * μ) r * ((r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j) / (M : ℝ) ^ r) =
        poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) := by
    intro r j hj
    unfold poissonProb
    have hMcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
    have hexp : Real.exp (-((M : ℝ) * μ)) = Real.exp (-μ) * Real.exp (-(((M - 1 : ℕ) : ℝ) * μ)) := by
      rw [← Real.exp_add]; congr 1; nlinarith
    have hchoose : (r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) = (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hpow_r : ((M : ℝ) * μ) ^ r = (M : ℝ) ^ r * μ ^ j * μ ^ (r - j) := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    have hMne : (M : ℝ) ^ r ≠ 0 := pow_ne_zero r (ne_of_gt hMpos)
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hqf : ((r - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
    have hch_ne : (r.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
    rw [hexp, hpow_r, mul_pow, ← hchoose]
    field_simp
  -- Widen `r ∈ Icc n R` to `r ∈ Icc 0 R` (nonnegative terms) and swap sums.
  have hwid : ∑ r ∈ Finset.Icc n R, ∑ j ∈ Finset.Icc N₀ r,
        poissonProb ((M : ℝ) * μ) r * ((r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j) / (M : ℝ) ^ r) ≤
      ∑ r ∈ Finset.Icc 0 R, ∑ j ∈ Finset.Icc N₀ r,
        poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) := by
    have hsub : Finset.Icc n R ⊆ Finset.Icc 0 R := fun r hr =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hr).2⟩
    calc ∑ r ∈ Finset.Icc n R, ∑ j ∈ Finset.Icc N₀ r,
          poissonProb ((M : ℝ) * μ) r * ((r.choose j : ℝ) * ((M - 1 : ℕ) : ℝ) ^ (r - j) / (M : ℝ) ^ r)
        = ∑ r ∈ Finset.Icc n R, ∑ j ∈ Finset.Icc N₀ r,
          poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j hj => halg r j (Finset.mem_Icc.mp hj).2
      _ ≤ ∑ r ∈ Finset.Icc 0 R, ∑ j ∈ Finset.Icc N₀ r,
          poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
              Finset.sum_nonneg fun j _ =>
                mul_nonneg (poissonProb_nonneg hμ j) (poissonProb_nonneg (by positivity) _)
  refine hwid.trans ?_
  have hswap : ∑ r ∈ Finset.Icc 0 R, ∑ j ∈ Finset.Icc N₀ r,
        poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) =
      ∑ j ∈ Finset.Icc N₀ R, poissonProb μ j *
        ∑ r ∈ Finset.Icc j R, poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) := by
    have h1 : ∀ r ∈ Finset.Icc 0 R, ∑ j ∈ Finset.Icc N₀ r,
        poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) =
        ∑ j ∈ Finset.Icc N₀ R, if j ≤ r then poissonProb μ j * poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) else 0 := by
      intro r hr
      have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hswap]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
  have hsub1 : ∑ r ∈ Finset.Icc j R, poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) ≤ 1 := by
    have hbij : ∑ r ∈ Finset.Icc j R, poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j) =
        ∑ q ∈ Finset.Icc 0 (R - j), poissonProb (((M - 1 : ℕ) : ℝ) * μ) q := by
      refine Finset.sum_bij (fun r _ => r - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 heq; simp only [Finset.mem_Icc] at hr1 hr2; omega
      · intro q hq; simp only [Finset.mem_Icc] at hq
        exact ⟨q + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hbij]
    exact sum_poissonProb_le_one (by positivity) _
  calc poissonProb μ j * ∑ r ∈ Finset.Icc j R, poissonProb (((M - 1 : ℕ) : ℝ) * μ) (r - j)
      ≤ poissonProb μ j * 1 := mul_le_mul_of_nonneg_left hsub1 (poissonProb_nonneg hμ j)
    _ = poissonProb μ j := mul_one _

end BHHBounds.Upper
