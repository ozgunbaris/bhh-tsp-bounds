/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Joint
import TSPConstant.Gaps

/-!
# Theorem 8.38 for tours and the combined inequality of Lemma 8.48

* `joint_tour`: Theorem 8.38 of the paper for a tour through at least five points;
* `tourLen_ge_B5`: Lemma 8.48, the inequality behind the bound `B₅`. For every tour `σ` through
  `n ≥ 5` points, every choice of potentials `y` and every nearest-point data `N`,

  `tourLen d σ ≥ 2 ∑ y - ∑ w + ∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - M(G))`
  `              + ∑ u ∈ V_X, M(u) + (1/2) ∑ x, A(x)`.
-/

namespace TSPConstant

open Finset Equiv

variable {n : ℕ}

/-- `u` and `v` are joined by an edge of the tour with successor map `c`. -/
def TourEdge (c : Perm (Fin n)) (u v : Fin n) : Prop := c u = v ∨ c v = u

instance (c : Perm (Fin n)) : DecidableRel (TourEdge c) := fun u v =>
  inferInstanceAs (Decidable (c u = v ∨ c v = u))

theorem TourEdge.symm {c : Perm (Fin n)} {u v : Fin n} (h : TourEdge c u v) : TourEdge c v u :=
  Or.symm h

/-- Every point lies on at most two tour edges. -/
theorem card_tourEdge_le (c : Perm (Fin n)) (u : Fin n) :
    (univ.filter (TourEdge c u)).card ≤ 2 := by
  have hsub : univ.filter (TourEdge c u) ⊆ {c u, c.symm u} := by
    intro v hv
    rcases (mem_filter.mp hv).2 with h | h
    · rw [← h]
      exact mem_insert_self _ _
    · have : v = c.symm u := by rw [← h, Equiv.symm_apply_apply]
      rw [this]
      exact mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hsub).trans card_le_two

/-- In a full cycle, no proper nonempty set has two different tour neighbours of each of its
points inside the set. -/
theorem IsFullCycle.false_of_two_nbrs {c : Perm (Fin n)} (hc : IsFullCycle c)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hne : S ≠ univ)
    (h : ∀ s ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ TourEdge c s a ∧ TourEdge c s b) : False := by
  apply hne
  apply hc S hS
  intro s hs
  obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := h s hs
  rcases h1 with h1 | h1
  · rw [h1]
    exact ha
  · rcases h2 with h2 | h2
    · rw [h2]
      exact hb
    · exact absurd (c.injective (h1.trans h2.symm)) hab

/-- A tour through at least four points has no triangle of tour edges. -/
theorem tourEdge_no_triangle (hn : 4 ≤ n) {c : Perm (Fin n)} (hc : IsFullCycle c) :
    ∀ a b d, a ≠ b → a ≠ d → b ≠ d → TourEdge c a b → TourEdge c b d → TourEdge c d a →
      False := by
  intro a b d hab had hbd e1 e2 e3
  apply hc.false_of_two_nbrs {a, b, d} (insert_nonempty _ _)
  · intro h
    have h3 : ({a, b, d} : Finset (Fin n)).card ≤ 3 := card_le_three
    rw [h, card_univ, Fintype.card_fin] at h3
    omega
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨b, by simp, d, by simp, hbd, e1, e3.symm⟩
    · exact ⟨a, by simp, d, by simp, had, e1.symm, e2⟩
    · exact ⟨a, by simp, b, by simp, hab, e3, e2.symm⟩

/-- A tour through at least five points has no cycle of tour edges through four points. -/
theorem tourEdge_no_cycle4 (hn : 5 ≤ n) {c : Perm (Fin n)} (hc : IsFullCycle c) :
    ∀ a b d e, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      TourEdge c a b → TourEdge c b d → TourEdge c d e → TourEdge c e a → False := by
  intro a b d e hab had hae hbd hbe hde e1 e2 e3 e4
  apply hc.false_of_two_nbrs {a, b, d, e} (insert_nonempty _ _)
  · intro h
    have h4 : ({a, b, d, e} : Finset (Fin n)).card ≤ 4 := card_le_four
    rw [h, card_univ, Fintype.card_fin] at h4
    omega
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨b, by simp, e, by simp, hbe, e1, e4.symm⟩
    · exact ⟨a, by simp, d, by simp, had, e1.symm, e2⟩
    · exact ⟨b, by simp, e, by simp, hbe, e2.symm, e3⟩
    · exact ⟨d, by simp, a, by simp, had.symm, e3.symm, e4⟩

/-- For a tour through at least three points, the edge matrix is the indicator of the tour
edges. -/
theorem edgeMat_eq_ite (hn : 3 ≤ n) {c : Perm (Fin n)} (hc : IsFullCycle c) (u v : Fin n) :
    edgeMat c u v = if TourEdge c u v then 1 else 0 := by
  unfold edgeMat
  have key : ¬ (c u = v ∧ c v = u) := fun ⟨h1, h2⟩ => hc.apply_apply_ne hn u (by rw [h1, h2])
  by_cases h : TourEdge c u v
  · rw [ite_eq_left h]
    rcases h with h1 | h2
    · have h2 : c v ≠ u := fun h2 => key ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_right h2]
      ring
    · have h1 : c u ≠ v := fun h1 => key ⟨h1, h2⟩
      rw [ite_eq_right h1, ite_eq_left h2]
      ring
  · rw [ite_eq_right h]
    have h1 : c u ≠ v := fun h1 => h (Or.inl h1)
    have h2 : c v ≠ u := fun h2 => h (Or.inr h2)
    rw [ite_eq_right h1, ite_eq_right h2]
    ring

/-- **Theorem 8.38 of the paper.** For a tour `σ` through `n ≥ 5` points and a function `w ≥ 0` on
the pairs, the sum of `w` over the pairs that are not tour edges is at least
`∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - M(G)) + ∑ u ∈ V_X, M(u)`. Both sides are doubled because
the sum runs over ordered pairs. -/
theorem joint_tour (hn : 5 ≤ n) (N : NearData n) (σ : Perm (Fin n)) {w : Fin n → Fin n → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    2 * (∑ S ∈ N.famPlus, minPair w S +
        ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
          ∑ x ∈ G, N.degTerm w x) +
        ∑ u ∈ N.nearFull, N.degTerm w u)
      ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - edgeMat (tourSucc σ) p.1 p.2) * w p.1 p.2 := by
  have hc := isFullCycle_tourSucc σ
  have hrw : ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - edgeMat (tourSucc σ) p.1 p.2) * w p.1 p.2
      = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (if TourEdge (tourSucc σ) p.1 p.2 then 0 else 1) * w p.1 p.2 := by
    refine sum_congr rfl fun p _ => ?_
    rw [edgeMat_eq_ite (by omega) hc]
    split_ifs <;> ring
  rw [hrw]
  exact N.joint_abstract (by omega) (fun u v h => TourEdge.symm h) (card_tourEdge_le _)
    (tourEdge_no_triangle (by omega) hc) (tourEdge_no_cycle4 hn hc) hw0 hws

/-- **Lemma 8.48 of the paper.** Let `σ` be a tour through `n ≥ 5` points, `y` any potentials,
`w` the excess for these potentials, `N` nearest-point data for the points, and `A x` at most the
sum of the gaps of every two different pairs at `x`. Then
`tourLen d σ ≥ 2 ∑ y - ∑ w + ∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - M(G)) + ∑ u ∈ V_X, M(u)
  + (1/2) ∑ x, A x`. -/
theorem tourLen_ge_B5 (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) (y : Fin n → ℝ) (N : NearData n) (A : Fin n → ℝ)
    (hA : ∀ v a b, a ≠ v → b ≠ v → a ≠ b → A v ≤ gap d y v a + gap d y v b) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ N.famPlus, minExcess d y S +
      ∑ G ∈ N.groups, (pathMin (excess d y) G - ∑ S ∈ N.famPlus.filter (· ⊆ G),
        minExcess d y S - ∑ x ∈ G, N.degTerm (excess d y) x) +
      ∑ u ∈ N.nearFull, N.degTerm (excess d y) u + (1 / 2) * ∑ v, A v ≤ tourLen d σ := by
  have hc := isFullCycle_tourSucc σ
  have hx := isFracTwoMatching_edgeMat hc (by omega : 3 ≤ n)
  have hjoint := joint_tour hn N σ (excess_nonneg d y) (excess_symm d hd y)
  simp only [minPair_excess] at hjoint
  have hrows : ∑ v, A v ≤ ∑ v, ∑ u, edgeMat (tourSucc σ) v u * gap d y v u :=
    sum_le_sum fun v _ => le_sum_mul_gap (by omega) hx (gap d y) v (hA v)
  have hid := sum_mul_dist_eq d y hx
  have hcost := two_mul_lpCost d (edgeMat (tourSucc σ)) hd hx
  have hlen := lpCost_edgeMat d hd (by omega) σ
  have hxw : ∑ u, ∑ v, edgeMat (tourSucc σ) u v * excess d y u v =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag,
        edgeMat (tourSucc σ) p.1 p.2 * excess d y p.1 p.2 :=
    (sum_offDiag_univ_of_self _ fun u => by rw [hx.self u, zero_mul]).symm
  have hw2 := two_mul_pairSum (excess d y) (excess_symm d hd y)
  have hsplit : ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      (1 - edgeMat (tourSucc σ) p.1 p.2) * excess d y p.1 p.2 =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, excess d y p.1 p.2 -
        ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          edgeMat (tourSucc σ) p.1 p.2 * excess d y p.1 p.2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  linarith

/-! ### The statements in the paper's form -/

/-- The length of a tour through at least three points is the sum of `d` over the unordered pairs
that are tour edges (the paper's `len(H)`, Section 2). -/
theorem tourLen_eq_pairSum (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) :
    tourLen d σ = pairSum (fun u v => if TourEdge (tourSucc σ) u v then d u v else 0) := by
  rw [← lpCost_edgeMat d hd hn σ]
  unfold lpCost pairSum
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp only
  rw [edgeMat_eq_ite hn (isFullCycle_tourSucc σ)]
  split_ifs <;> ring

/-- **Theorem 8.38 of the paper in its form (8.25)**: the sum of `w` over the unordered pairs that
are not tour edges is at least
`∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - M(G)) + ∑ u ∈ V_X, M(u)`. -/
theorem joint_tour_pairSum (hn : 5 ≤ n) (N : NearData n) (σ : Perm (Fin n))
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    ∑ S ∈ N.famPlus, minPair w S +
        ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
          ∑ x ∈ G, N.degTerm w x) +
        ∑ u ∈ N.nearFull, N.degTerm w u
      ≤ pairSum (fun u v => if TourEdge (tourSucc σ) u v then 0 else w u v) := by
  have h := joint_tour hn N σ hw0 hws
  have hsym : ∀ u v, (fun u v => if TourEdge (tourSucc σ) u v then (0 : ℝ) else w u v) u v =
      (fun u v => if TourEdge (tourSucc σ) u v then (0 : ℝ) else w u v) v u := by
    intro u v
    dsimp only
    by_cases h1 : TourEdge (tourSucc σ) u v
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.symm), hws]
  have h2 := two_mul_pairSum (fun u v => if TourEdge (tourSucc σ) u v then (0 : ℝ) else w u v) hsym
  have h3 : ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - edgeMat (tourSucc σ) p.1 p.2) * w p.1 p.2
      = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (if TourEdge (tourSucc σ) p.1 p.2 then (0 : ℝ) else w p.1 p.2) := by
    refine sum_congr rfl fun p _ => ?_
    rw [edgeMat_eq_ite (by omega) (isFullCycle_tourSucc σ)]
    split_ifs <;> ring
  linarith

/-- Lemma 3.1 with the closed triples as the family (Step 1 of the proof of Theorem 4.1). -/
theorem tourLen_ge_closedTriples (hn : 4 ≤ n) (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, d u v = d v u) (σ : Perm (Fin n)) (y : Fin n → ℝ) (N : NearData n) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ N.closedTriples, minExcess d y S ≤
      tourLen d σ :=
  tourLen_ge_of_disjoint_triples hn d hd σ y N.closedTriples
    (fun _ hS => (NearData.mem_closedTriples.mp hS).1)
    (fun _ hS _ hS' hne => NearData.closedTriples_disjoint hS hS' hne)

/-- Lemma 8.19 with the family `𝓕⁺_X`, the inequality behind the bound `B₄` (Theorem 8.49). -/
theorem tourLen_ge_B4 (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) (y : Fin n → ℝ) (N : NearData n) (A : Fin n → ℝ)
    (hA : ∀ v a b, a ≠ v → b ≠ v → a ≠ b → A v ≤ gap d y v a + gap d y v b) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ N.famPlus, minExcess d y S +
      (1 / 2) * ∑ v, A v ≤ tourLen d σ :=
  tourLen_ge_with_gaps hn d hd σ y N.famPlus (fun _ hS => (NearData.mem_famPlus.mp hS).1)
    N.famPlus_link A hA

end TSPConstant
