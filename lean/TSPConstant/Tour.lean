/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Tours and the constraints that every tour satisfies

A closed tour through the points `0, …, n - 1` is a cyclic order, given by a permutation `σ`:
the tour visits `σ 0, σ 1, …, σ (n - 1)` and returns to `σ 0`.

This file proves the three facts about tours that the lower bound uses
(paper, Section 3 and Section 8.1):

* every point lies on two tour edges (`sum_edgeMat`),
* every pair of points is used at most once when `n ≥ 3` (`edgeMat_le_one`),
* a proper nonempty set `S` of points contains at most `|S| - 1` tour edges
  (`sum_offDiag_edgeMat_le`), the subtour elimination constraint.

The edges of a tour are recorded by a symmetric matrix `edgeMat`, so the same statements can be
used for fractional solutions of the linear programming relaxation.
-/

namespace TSPConstant

open Finset Equiv

variable {n : ℕ}

/-- Length of the closed tour that visits `σ 0, σ 1, …, σ (n - 1)` in this cyclic order, for a
distance function `d` on the points. -/
def tourLen (d : Fin n → Fin n → ℝ) (σ : Perm (Fin n)) : ℝ :=
  ∑ i, d (σ i) (σ (finRotate n i))

/-- The successor map of the tour `σ`: it sends every point to the next point of the tour. -/
def tourSucc (σ : Perm (Fin n)) : Perm (Fin n) := σ * finRotate n * σ⁻¹

/-- Edge matrix of a successor map `c`: the entry at `(u, v)` counts the steps of `c` from `u` to
`v` and from `v` to `u`. For a tour through at least three points the entry is `1` on the pairs
of consecutive points and `0` on all other pairs. -/
def edgeMat (c : Perm (Fin n)) (u v : Fin n) : ℝ :=
  (if c u = v then 1 else 0) + (if c v = u then 1 else 0)

/-- A permutation is a full cycle when no proper nonempty set of points is mapped into itself. -/
def IsFullCycle (c : Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → (∀ u ∈ S, c u ∈ S) → S = univ

theorem tourSucc_apply (σ : Perm (Fin n)) (i : Fin n) :
    tourSucc σ (σ i) = σ (finRotate n i) := by
  simp [tourSucc, Perm.mul_apply]

/-- The length of a tour is the sum of the distances from every point to its successor. -/
theorem tourLen_eq_sum_succ (d : Fin n → Fin n → ℝ) (σ : Perm (Fin n)) :
    tourLen d σ = ∑ u, d u (tourSucc σ u) := by
  unfold tourLen
  rw [← Equiv.sum_comp σ (fun u => d u (tourSucc σ u))]
  exact Finset.sum_congr rfl fun i _ => by rw [tourSucc_apply]

/-! ### The edge matrix -/

theorem edgeMat_symm (c : Perm (Fin n)) (u v : Fin n) : edgeMat c u v = edgeMat c v u := by
  unfold edgeMat
  exact add_comm _ _

theorem edgeMat_nonneg (c : Perm (Fin n)) (u v : Fin n) : 0 ≤ edgeMat c u v := by
  unfold edgeMat
  split_ifs <;> norm_num

theorem sum_edgeMat_mul (c : Perm (Fin n)) (u : Fin n) (f : Fin n → ℝ) :
    ∑ v, edgeMat c u v * f v = f (c u) + f (c.symm u) := by
  unfold edgeMat
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · simp
  · rw [Finset.sum_eq_single (c.symm u)]
    · simp
    · intro v _ hv
      rw [ite_eq_right]
      intro h
      exact hv (by rw [← h]; simp)
    · simp

/-- Every point lies on two edges: each row of the edge matrix sums to `2`. -/
theorem sum_edgeMat (c : Perm (Fin n)) (u : Fin n) : ∑ v, edgeMat c u v = 2 := by
  have h := sum_edgeMat_mul c u (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  norm_num

/-- The sum of a symmetric function over the entries of the edge matrix is twice its sum over the
steps of `c`. -/
theorem sum_edgeMat_mul_symm (c : Perm (Fin n)) (g : Fin n → Fin n → ℝ)
    (hg : ∀ u v, g u v = g v u) :
    ∑ u, ∑ v, edgeMat c u v * g u v = 2 * ∑ u, g u (c u) := by
  have h1 : ∀ u, ∑ v, edgeMat c u v * g u v = g u (c u) + g u (c.symm u) :=
    fun u => sum_edgeMat_mul c u (g u)
  simp only [h1]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  rw [← Equiv.sum_comp c (fun u => g u (c.symm u))]
  exact Finset.sum_congr rfl fun u _ => by rw [Equiv.symm_apply_apply, hg]

/-- The length of a tour, written with its edge matrix. -/
theorem tourLen_eq_sum_edgeMat (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) :
    2 * tourLen d σ = ∑ u, ∑ v, edgeMat (tourSucc σ) u v * d u v := by
  rw [sum_edgeMat_mul_symm (tourSucc σ) d hd, tourLen_eq_sum_succ]

/-! ### Full cycles -/

/-- A nonempty set of positions that the rotation maps into itself contains all positions. -/
theorem eq_univ_of_finRotate_mem (A : Finset (Fin n)) (hA : A.Nonempty)
    (hinv : ∀ i ∈ A, finRotate n i ∈ A) : A = univ := by
  obtain ⟨a, ha⟩ := hA
  rcases n with _ | _ | n
  · exact a.elim0
  · refine Finset.eq_univ_of_forall fun b => ?_
    have hb : b = a := Fin.ext (by have := b.isLt; have := a.isLt; omega)
    rwa [hb]
  · apply Finset.eq_univ_of_forall
    intro b
    have hmoved : ∀ x : Fin (n + 2), finRotate (n + 2) x ≠ x := by
      intro x
      have hx : x ∈ (finRotate (n + 2)).support := by
        rw [support_finRotate]
        exact mem_univ x
      exact Perm.mem_support.mp hx
    obtain ⟨k, hk⟩ := (isCycle_finRotate (n := n)).exists_pow_eq (hmoved a) (hmoved b)
    have hpow : ∀ k : ℕ, ((finRotate (n + 2)) ^ k) a ∈ A := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact hinv _ ih
    rw [← hk]
    exact hpow k

/-- The successor map of a tour is a full cycle. -/
theorem isFullCycle_tourSucc (σ : Perm (Fin n)) : IsFullCycle (tourSucc σ) := by
  intro S hS hinv
  have hA : S.map σ.symm.toEmbedding = univ := by
    apply eq_univ_of_finRotate_mem
    · exact hS.map
    · intro i hi
      rw [Finset.mem_map_equiv] at hi ⊢
      have h := hinv _ hi
      simp only [Equiv.symm_symm] at hi h ⊢
      rwa [tourSucc_apply] at h
  apply Finset.eq_univ_of_forall
  intro u
  have hu : σ.symm u ∈ S.map σ.symm.toEmbedding := by
    rw [hA]
    exact mem_univ _
  rw [Finset.mem_map_equiv] at hu
  simpa using hu

/-- A full cycle on at least two points has no fixed point. -/
theorem IsFullCycle.apply_ne {c : Perm (Fin n)} (hc : IsFullCycle c) (hn : 2 ≤ n) (u : Fin n) :
    c u ≠ u := by
  intro h
  have huniv : ({u} : Finset (Fin n)) = univ :=
    hc {u} (Finset.singleton_nonempty u) (by
      intro v hv
      rw [Finset.mem_singleton] at hv ⊢
      rw [hv, h])
  have hcard : (univ : Finset (Fin n)).card = 1 := by
    rw [← huniv]
    exact Finset.card_singleton u
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- A full cycle on at least three points has no cycle of length two. -/
theorem IsFullCycle.apply_apply_ne {c : Perm (Fin n)} (hc : IsFullCycle c) (hn : 3 ≤ n)
    (u : Fin n) : c (c u) ≠ u := by
  intro h
  have huniv : ({u, c u} : Finset (Fin n)) = univ :=
    hc {u, c u} (Finset.insert_nonempty _ _) (by
      intro v hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv
      · right
        rw [hv]
      · left
        rw [hv, h])
  have hcard : (univ : Finset (Fin n)).card ≤ 2 := by
    rw [← huniv]
    exact Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

theorem edgeMat_self {c : Perm (Fin n)} (hc : IsFullCycle c) (hn : 2 ≤ n) (u : Fin n) :
    edgeMat c u u = 0 := by
  unfold edgeMat
  rw [ite_eq_right (hc.apply_ne hn u)]
  norm_num

/-- Every pair of points is used at most once by a tour through at least three points. -/
theorem edgeMat_le_one {c : Perm (Fin n)} (hc : IsFullCycle c) (hn : 3 ≤ n) (u v : Fin n) :
    edgeMat c u v ≤ 1 := by
  unfold edgeMat
  by_cases h1 : c u = v
  · have h2 : c v ≠ u := by
      intro h
      apply hc.apply_apply_ne hn u
      rw [h1, h]
    rw [ite_eq_left h1, ite_eq_right h2]
    norm_num
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

/-! ### The subtour elimination constraint -/

theorem card_filter_apply_mem_lt {c : Perm (Fin n)} (hc : IsFullCycle c) (S : Finset (Fin n))
    (hS : S.Nonempty) (hne : S ≠ univ) : (S.filter fun u => c u ∈ S).card < S.card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨Finset.filter_subset _ _, fun h => hne (hc S hS ?_)⟩
  intro u hu
  have hu' : u ∈ S.filter fun u => c u ∈ S := by
    rw [h]
    exact hu
  exact (Finset.mem_filter.mp hu').2

/-- The subtour elimination constraint: a proper nonempty set `S` of points contains at most
`|S| - 1` edges of a tour. The sum runs over the ordered pairs of different points of `S`, so every
edge is counted twice. -/
theorem sum_offDiag_edgeMat_le {c : Perm (Fin n)} (hc : IsFullCycle c) (S : Finset (Fin n))
    (hS : S.Nonempty) (hne : S ≠ univ) :
    ∑ p ∈ S.offDiag, edgeMat c p.1 p.2 ≤ 2 * ((S.card : ℝ) - 1) := by
  have h1 : ∑ u ∈ S, ∑ v ∈ S, (if c u = v then (1 : ℝ) else 0) =
      ((S.filter fun u => c u ∈ S).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_eq]
  have h2 : ∑ u ∈ S, ∑ v ∈ S, (if c v = u then (1 : ℝ) else 0) =
      ((S.filter fun u => c u ∈ S).card : ℝ) := by
    rw [Finset.sum_comm]
    exact h1
  have hlt := card_filter_apply_mem_lt hc S hS hne
  have hcard : ((S.filter fun u => c u ∈ S).card : ℝ) + 1 ≤ (S.card : ℝ) := by
    exact_mod_cast hlt
  calc ∑ p ∈ S.offDiag, edgeMat c p.1 p.2
      ≤ ∑ p ∈ S ×ˢ S, edgeMat c p.1 p.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_offDiag] at hp
          exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
        · intro p _ _
          exact edgeMat_nonneg c _ _
    _ = ∑ u ∈ S, ∑ v ∈ S, edgeMat c u v := Finset.sum_product _ _ _
    _ = 2 * ((S.filter fun u => c u ∈ S).card : ℝ) := by
        unfold edgeMat
        simp only [Finset.sum_add_distrib]
        rw [h1, h2]
        ring
    _ ≤ 2 * ((S.card : ℝ) - 1) := by linarith

end TSPConstant
