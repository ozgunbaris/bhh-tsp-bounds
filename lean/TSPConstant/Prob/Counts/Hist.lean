/-
Copied from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d),
lines 123-303 of the file BHHBounds/Upper/PoissonSuperposition.lean (the definition `hist` and the
lemmas `sum_hist`, `card_hist_mul_fact`). Copyright (c) 2026 Devin O'Keefe. Released under the MIT
license; the license text is in the file LICENSE-OKeefe at the root of this Lean project. Changes:
the imports, the namespace (`BHHBounds.Upper` becomes `TSPConstant.WP_P4`, so that a later port of
the whole file does not clash), this header and the module docstring, and the changes needed for
Lean 4.36.0 and Mathlib v4.36.0 listed in the comments marked "port".
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

-- port: style lints of the Mathlib standard set are off for this copied file
set_option linter.style.longLine false
set_option linter.style.multiGoal false

/-!
# Histograms of assignments and the multinomial count

Helper module of package WP-P4 (`Prob/Counts`, BLUEPRINT.md Section 4.1). The histogram of an
assignment `a : Fin r → Fin M` counts the indices sent to each value; `card_hist_mul_fact` states
that the number of assignments with histogram `k` times `∏ s, (k s)!` is `r!`. `Prob/Counts` uses it
for the multinomial coefficient of `torPi_countVec_eq`.
-/

namespace TSPConstant.WP_P4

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
              -- port: `dif_pos` is deprecated in Mathlib v4.36.0; `dite_eq_left` has its statement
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

end TSPConstant.WP_P4
