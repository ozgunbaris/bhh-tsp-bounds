/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Triples

/-!
# Gaps of the tour edges (Lemma 8.19 and Remark 8.20)

The gap of a pair is `z(u, v) = (d u v - y u - y v)_+`, so that every pair satisfies
`d u v = y u + y v - w(u, v) + z(u, v)`. The proof of Lemma 8.1 drops the gaps of the tour edges;
Lemma 8.19 keeps half the sum of the two smallest gaps at every point. This file proves Lemma 8.19
for every point of the linear program of Remark 8.2(b) (`lpCost_ge_with_gaps`, Remark 8.20) and
for tours through at least five points (`tourLen_ge_with_gaps`).

The number `A v` may be any number that is at most the sum of the gaps of two different pairs at
`v`. Lemma 8.19 uses `A_X(v)`, and the proof of Theorem 8.49 uses `A(v)` computed in the whole
process; both are at most this sum for every two different points of `X` other than `v`.
-/

namespace TSPConstant

open Finset Equiv

variable {n : ℕ}

/-- The gap `z(u, v) = (d u v - y u - y v)_+` of a pair (Section 8.5). -/
def gap (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (u v : Fin n) : ℝ :=
  max (d u v - y u - y v) 0

theorem gap_nonneg (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (u v : Fin n) : 0 ≤ gap d y u v :=
  le_max_right _ _

/-- Every pair satisfies `d u v = y u + y v - w(u, v) + z(u, v)` (Section 8.5). -/
theorem dist_eq (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (u v : Fin n) :
    d u v = y u + y v - excess d y u v + gap d y u v := by
  unfold excess gap
  rcases le_total (y u + y v - d u v) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-! ### Sums in the linear program -/

theorem sum_sum_mul_left {x : Fin n → Fin n → ℝ} (hx : IsFracTwoMatching x) (y : Fin n → ℝ) :
    ∑ u, ∑ v, x u v * y u = 2 * ∑ u, y u := by
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul, hx.degree]

theorem sum_sum_mul_right {x : Fin n → Fin n → ℝ} (hx : IsFracTwoMatching x) (y : Fin n → ℝ) :
    ∑ u, ∑ v, x u v * y v = 2 * ∑ u, y u := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]
  have hcol : ∑ u, x u v = 2 := by
    rw [← hx.degree v]
    exact sum_congr rfl fun u _ => hx.symm u v
  rw [hcol]

/-- The identity (8.11) of the paper, summed with the weights `x`: the cost of `x` (counted over
ordered pairs) is `4 ∑ y - ∑ x w + ∑ x z`. -/
theorem sum_mul_dist_eq (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) {x : Fin n → Fin n → ℝ}
    (hx : IsFracTwoMatching x) :
    ∑ u, ∑ v, x u v * d u v = 4 * ∑ u, y u - ∑ u, ∑ v, x u v * excess d y u v +
      ∑ u, ∑ v, x u v * gap d y u v := by
  have h : ∀ u v, x u v * d u v = x u v * y u + x u v * y v - x u v * excess d y u v +
      x u v * gap d y u v := by
    intro u v
    rw [dist_eq d y u v]
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib]
  rw [sum_sum_mul_left hx, sum_sum_mul_right hx]
  ring

/-- Remark 8.20 for one point: in a point `x` of the degree-two linear program, the gaps of the
pairs at `v` weighted by `x` sum to at least every number `A` that is at most the sum of the gaps
of two different pairs at `v`. -/
theorem le_sum_mul_gap (hn : 2 ≤ n) {x : Fin n → Fin n → ℝ} (hx : IsFracTwoMatching x)
    (g : Fin n → Fin n → ℝ) (v : Fin n) {A : ℝ}
    (hA : ∀ a b, a ≠ v → b ≠ v → a ≠ b → A ≤ g v a + g v b) : A ≤ ∑ u, x v u * g v u := by
  have hne : (univ.erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, hjmin⟩ := exists_min_image (univ.erase v) (g v) hne
  have hjv : j ≠ v := ne_of_mem_erase hj
  have hrest : ∀ u ∈ univ.erase j, x v u * max (g v j) (A - g v j) ≤ x v u * g v u := by
    intro u hu
    have huj : u ≠ j := ne_of_mem_erase hu
    by_cases huv : u = v
    · rw [huv, hx.self v]
      simp
    · apply mul_le_mul_of_nonneg_left _ (hx.nonneg v u)
      exact max_le (hjmin u (mem_erase.mpr ⟨huv, mem_univ u⟩))
        (by linarith [hA j u hjv huv (Ne.symm huj)])
  have hsplit := add_sum_erase univ (fun u => x v u * g v u) (mem_univ j)
  have hsplit2 := add_sum_erase univ (fun u => x v u) (mem_univ j)
  have hdeg := hx.degree v
  have hle := sum_le_sum hrest
  rw [← sum_mul] at hle
  have hxj1 := hx.le_one v j
  have hm1 : g v j ≤ max (g v j) (A - g v j) := le_max_left _ _
  have hm2 : A - g v j ≤ max (g v j) (A - g v j) := le_max_right _ _
  have hS2 : ∑ u ∈ univ.erase j, x v u = 2 - x v j := by linarith
  rw [hS2] at hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hxj1) (sub_nonneg.mpr hm1)]

/-! ### Lemma 8.19 -/

/-- **Lemma 8.19 of the paper in linear programming form (Remark 8.20).** Under the hypotheses of
`lpCost_ge_of_linked_triples`, the cost of `x` is at least
`2 ∑ y - ∑ w + ∑ S ∈ 𝒮, γ S + (1/2) ∑ v, A v`. -/
theorem lpCost_ge_with_gaps (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (x : Fin n → Fin n → ℝ) (hx : IsFracTwoMatching x) (y : Fin n → ℝ)
    (𝒮 : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ)
    (h3 : ∀ S ∈ 𝒮, S.card = 3) (hγ0 : ∀ S ∈ 𝒮, 0 ≤ γ S)
    (hγ : ∀ S ∈ 𝒮, ∀ p ∈ S.offDiag, γ S ≤ excess d y p.1 p.2)
    (hlink : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
      2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'')
    (htri : ∀ S ∈ 𝒮, ∑ p ∈ S.offDiag, x p.1 p.2 ≤ 4)
    (hfour : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → 2 ≤ (S ∩ S').card →
      ∑ p ∈ (S ∪ S').offDiag, x p.1 p.2 ≤ 6)
    (A : Fin n → ℝ) (hA : ∀ v a b, a ≠ v → b ≠ v → a ≠ b → A v ≤ gap d y v a + gap d y v b) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ 𝒮, γ S + (1 / 2) * ∑ v, A v ≤ lpCost d x := by
  have hcharge := slack_charging x hx (excess d y) (excess_nonneg d y) 𝒮 γ h3 hγ0 hγ hlink
    htri hfour
  have hrows : ∑ v, A v ≤ ∑ v, ∑ u, x v u * gap d y v u :=
    sum_le_sum fun v _ => le_sum_mul_gap hn hx (gap d y) v (hA v)
  have hid := sum_mul_dist_eq d y hx
  have hcost := two_mul_lpCost d x hd hx
  have hxw : ∑ u, ∑ v, x u v * excess d y u v =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, x p.1 p.2 * excess d y p.1 p.2 :=
    (sum_offDiag_univ_of_self _ fun u => by rw [hx.self u, zero_mul]).symm
  have hw2 := two_mul_pairSum (excess d y) (excess_symm d hd y)
  have hsplit : ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - x p.1 p.2) * excess d y p.1 p.2 =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, excess d y p.1 p.2 -
        ∑ p ∈ (univ : Finset (Fin n)).offDiag, x p.1 p.2 * excess d y p.1 p.2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  linarith

/-- The edge matrix of a tour through at least five points has at most two edges inside every
three-point set and at most three edges among every four points, counted over ordered pairs. -/
theorem edgeMat_subtour (hn : 5 ≤ n) (σ : Perm (Fin n)) (S : Finset (Fin n))
    (hS : 0 < S.card) (hS4 : S.card ≤ 4) :
    ∑ p ∈ S.offDiag, edgeMat (tourSucc σ) p.1 p.2 ≤ 2 * ((S.card : ℝ) - 1) := by
  apply sum_offDiag_edgeMat_le (isFullCycle_tourSucc σ) S (card_pos.mp hS)
  intro h
  rw [h, card_univ, Fintype.card_fin] at hS4
  omega

/-- **Lemma 8.19 of the paper.** Let `σ` be a tour through `n ≥ 5` points, `y` any potentials and
`𝒮` a family of three-point sets in which every triple has a pair in common with at most one
other triple. Then
`2 ∑ y - ∑ w + ∑ S ∈ 𝒮, γ_S + (1/2) ∑ v, A v ≤ tourLen d σ`. -/
theorem tourLen_ge_with_gaps (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) (y : Fin n → ℝ) (𝒮 : Finset (Finset (Fin n)))
    (h3 : ∀ S ∈ 𝒮, S.card = 3)
    (hlink : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
      2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'')
    (A : Fin n → ℝ) (hA : ∀ v a b, a ≠ v → b ≠ v → a ≠ b → A v ≤ gap d y v a + gap d y v b) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ 𝒮, minExcess d y S + (1 / 2) * ∑ v, A v ≤
      tourLen d σ := by
  have hc := isFullCycle_tourSucc σ
  rw [← lpCost_edgeMat d hd (by omega) σ]
  apply lpCost_ge_with_gaps (by omega) d hd _ (isFracTwoMatching_edgeMat hc (by omega)) y 𝒮
    (minExcess d y) h3 (fun S _ => minExcess_nonneg d y S)
    (fun S _ p hp => minExcess_le d y S p hp) hlink
  · intro S hS
    have h := edgeMat_subtour hn σ S (by rw [h3 S hS]; norm_num) (by rw [h3 S hS]; norm_num)
    rw [h3 S hS] at h
    norm_num at h
    linarith
  · intro S hS S' hS' _ hint
    have hcard : (S ∪ S').card ≤ 4 := by
      have h1 := card_union_add_card_inter S S'
      rw [h3 S hS, h3 S' hS'] at h1
      omega
    have hpos : 0 < (S ∪ S').card := by
      have := card_le_card (subset_union_left : S ⊆ S ∪ S')
      rw [h3 S hS] at this
      omega
    have h := edgeMat_subtour hn σ (S ∪ S') hpos hcard
    have hcard' : ((S ∪ S').card : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith
  · exact hA

end TSPConstant
