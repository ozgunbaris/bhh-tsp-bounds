/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt.Family

/-!
# The third distance of the open vertex on the bins of Lemma 8.13

Helper module of `Prob/Poisson/Open` (package WP-P5b), free of the torus model: the pathwise parts
of Lemma 8.13(e),(f) (`lem:law3`, paper:1561-1614) for a finite point set with distance matrix
`d`, a triple `S = {q, e, f}` with open vertex `q`, near vertex `e` and far vertex `f`, and the
number `N(ρ)` of points outside `S` within distance `ρ` of `q` (the count `N_k(ρ)` of the paper,
`(univ.filter fun p => p ∉ S ∧ d q p ≤ ρ).card`). The third distance `t_k = d₃(q)` is Stage 1's
`third d q`.

* `third_le_iff_outside`: `d₃(q) ≤ ρ` exactly when `N(ρ) + [d(q, e) ≤ ρ] + [d(q, f) ≤ ρ] ≥ 3`
  (from Stage 1's `third_le_iff`); every other statement follows from it.
* The high bin of Lemma 8.13(e) (`N(ρ') = 2`, `N(ρ) ≤ 1`, `n_k ≤ ρ'`): `third_le_of_high_bin`
  (`t_k ≤ ρ'`), `le_third_of_high_bin` (`n_k ≤ t_k`), `lt_third_of_high_bin` (`t_k > ρ` if
  `n_k ≤ ρ < m_k`).
* The low bin of Lemma 8.13(f) (`N(ρ) ≤ 2`, `N(ρ') = 3`, `ρ < n_k`): `third_le_of_low_bin`
  (`t_k ≤ ρ'`), `lt_third_of_low_bin` (`t_k > ρ`).
* `le_openCount`: for `ρ ≤ m_k` the count `N(ρ)` is at most WP-P2b's `openCount d S q`
  (the number `j_S`), so the bins give `N_k(m_k) ≥ 2` and `≥ 3`, the count condition of the event
  `Q_k` (`strictQ`).

All declarations are in the namespace `TSPConstant.WP_P5b`.
-/

open Finset

namespace TSPConstant

namespace WP_P5b

variable {n : ℕ}

/-- **The third distance of the open vertex by counts** (proof of Lemma 8.13): for the triple
`S = {q, e, f}`, `d₃(q) ≤ ρ` exactly when the outside points within `ρ` of `q`, together with
`e` and `f` if they are within `ρ`, number at least three. -/
theorem third_le_iff_outside (hn : 4 ≤ n) (d : Fin n → Fin n → ℝ) {S : Finset (Fin n)}
    {q e f : Fin n} (hS : S = {q, e, f}) (hqe : q ≠ e) (hqf : q ≠ f) (hef : e ≠ f) (ρ : ℝ) :
    third d q ≤ ρ ↔ 3 ≤ (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ).card +
      (if d q e ≤ ρ then 1 else 0) + (if d q f ≤ ρ then 1 else 0) := by
  classical
  rw [third_le_iff hn d q ρ]
  have hsplit : (univ.erase q).filter (fun p => d q p ≤ ρ) =
      (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ) ∪ ({e, f} : Finset (Fin n)).filter
        (fun p => d q p ≤ ρ) := by
    ext p
    simp only [hS, mem_filter, mem_erase, mem_univ, and_true, true_and, mem_union, mem_insert,
      mem_singleton, not_or]
    constructor
    · rintro ⟨hpq, hp⟩
      by_cases hpe : p = e
      · exact Or.inr ⟨Or.inl hpe, hp⟩
      · by_cases hpf : p = f
        · exact Or.inr ⟨Or.inr hpf, hp⟩
        · exact Or.inl ⟨⟨hpq, hpe, hpf⟩, hp⟩
    · rintro (⟨⟨hpq, -, -⟩, hp⟩ | ⟨hpef, hp⟩)
      · exact ⟨hpq, hp⟩
      · rcases hpef with rfl | rfl
        · exact ⟨fun h => hqe h.symm, hp⟩
        · exact ⟨fun h => hqf h.symm, hp⟩
  have hdisj : Disjoint (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ)
      (({e, f} : Finset (Fin n)).filter fun p => d q p ≤ ρ) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [hS, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hp hp'
    rcases hp'.1 with rfl | rfl
    · exact hp.1.2.1 rfl
    · exact hp.1.2.2 rfl
  have hpair : (({e, f} : Finset (Fin n)).filter fun p => d q p ≤ ρ).card =
      (if d q e ≤ ρ then 1 else 0) + (if d q f ≤ ρ then 1 else 0) := by
    rw [filter_insert, filter_singleton]
    split_ifs with h1 h2 h2
    · rw [card_insert_of_notMem (by simpa using hef), card_singleton]
    · simp
    · simp
    · simp
  rw [hsplit, card_union_of_disjoint hdisj, hpair, add_assoc]

/-- The number of outside points within `ρ` grows with `ρ`. -/
theorem outside_card_mono (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (q : Fin n) {ρ ρ' : ℝ}
    (h : ρ ≤ ρ') :
    (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ).card ≤
      (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ').card := by
  refine card_le_card fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

/-- **Lemma 8.13(e)**, `t_k ≤ ρ'`: with `e` within `ρ'` of `q` and two outside points within
`ρ'`, the third distance of `q` is at most `ρ'`. -/
theorem third_le_of_high_bin (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q e f : Fin n} (hS : S = {q, e, f}) (hqe : q ≠ e) (hqf : q ≠ f) (hef : e ≠ f) {ρ' : ℝ}
    (he : d q e ≤ ρ') (hN : (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ').card = 2) :
    third d q ≤ ρ' := by
  rw [third_le_iff_outside hn d hS hqe hqf hef, hN, ite_eq_left he]
  split_ifs <;> omega

/-- **Lemma 8.13(e)**, `n_k ≤ t_k`: with `d(q, e) ≤ d(q, f)`, `d(q, e) ≤ ρ'` and at most two
outside points within `ρ'`, the third distance of `q` is at least `d(q, e)`. -/
theorem le_third_of_high_bin (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q e f : Fin n} (hS : S = {q, e, f}) (hqe : q ≠ e) (hqf : q ≠ f) (hef : e ≠ f) {ρ' : ℝ}
    (hle : d q e ≤ d q f) (he : d q e ≤ ρ')
    (hN : (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ').card ≤ 2) :
    d q e ≤ third d q := by
  by_contra h
  have hlt : third d q < d q e := lt_of_not_ge h
  have h3 := (third_le_iff_outside hn d hS hqe hqf hef (third d q)).mp le_rfl
  have hmono := outside_card_mono d S q (hlt.le.trans he)
  rw [ite_eq_right (not_le.mpr hlt), ite_eq_right (not_le.mpr (hlt.trans_le hle))] at h3
  omega

/-- **Lemma 8.13(e)**, `t_k > ρ` if `ρ ≥ n_k`: with `f` farther than `ρ` from `q` and at most one
outside point within `ρ`, the third distance of `q` exceeds `ρ`. -/
theorem lt_third_of_high_bin (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q e f : Fin n} (hS : S = {q, e, f}) (hqe : q ≠ e) (hqf : q ≠ f) (hef : e ≠ f) {ρ : ℝ}
    (hf : ρ < d q f) (hN : (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ).card ≤ 1) :
    ρ < third d q := by
  by_contra h
  have h3 := (third_le_iff_outside hn d hS hqe hqf hef ρ).mp (not_lt.mp h)
  rw [ite_eq_right (not_le.mpr hf)] at h3
  split_ifs at h3 <;> omega

/-- **Lemma 8.13(f)**, `t_k ≤ ρ'`: with three outside points within `ρ'` of `q`, the third
distance of `q` is at most `ρ'`. -/
theorem third_le_of_low_bin (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q e f : Fin n} (hS : S = {q, e, f}) (hqe : q ≠ e) (hqf : q ≠ f) (hef : e ≠ f) {ρ' : ℝ}
    (hN : (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ').card = 3) :
    third d q ≤ ρ' := by
  rw [third_le_iff_outside hn d hS hqe hqf hef, hN]
  split_ifs <;> omega

/-- **Lemma 8.13(f)**, `t_k > ρ`: with `e` and `f` farther than `ρ` from `q` and at most two
outside points within `ρ`, the third distance of `q` exceeds `ρ`. -/
theorem lt_third_of_low_bin (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q e f : Fin n} (hS : S = {q, e, f}) (hqe : q ≠ e) (hqf : q ≠ f) (hef : e ≠ f) {ρ : ℝ}
    (he : ρ < d q e) (hf : ρ < d q f)
    (hN : (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ).card ≤ 2) :
    ρ < third d q := by
  by_contra h
  have h3 := (third_le_iff_outside hn d hS hqe hqf hef ρ).mp (not_lt.mp h)
  rw [ite_eq_right (not_le.mpr he), ite_eq_right (not_le.mpr hf)] at h3
  omega

/-- **`N_k(m_k) ≥ N_k(ρ)`** (Lemma 8.13(e),(f)): for `ρ` at most the distance from `q` to the
vertex `f ≠ q` of `S`, the outside points within `ρ` are counted by `openCount d S q` (the
number `j_S` of the event `Q_k`). -/
theorem le_openCount (d : Fin n → Fin n → ℝ) {S : Finset (Fin n)} {q f : Fin n} (hf : f ∈ S)
    (hfq : f ≠ q) {ρ : ℝ} (hρ : ρ ≤ d q f) :
    (univ.filter fun p => p ∉ S ∧ d q p ≤ ρ).card ≤ openCount d S q := by
  unfold openCount
  refine card_le_card fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, f, hf, hfq, hp.2.trans hρ⟩

end WP_P5b

end TSPConstant
