/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Sample

/-!
# Pairs in two triples, closed groups and the bounds on the degree terms

Results (paper, Sections 8.2, 8.6, 8.7 and 8.8):
* `NearData.card_famPlus_pair_le`: every pair of points lies in at most two triples of `𝓕⁺_X`
  (Lemma 8.5(a)); `NearData.three_mul_sum_minPair_le`: hence three times the sum of the terms
  `γ_S` over `𝓕⁺_X` is at most twice the sum of `w` over the pairs (Theorem 8.49, Step 4);
* `four_mul_pathMin_le`: `Δ(G)` is at most half the sum of `w` over the six pairs of a four-point
  set `G` (Lemma 8.35(a)); `exists_pathPairs`: the members of a family of at most two
  three-point subsets of `G` contain different pairs of a given path through `G` (Lemma 8.35(b));
* `NearData.sum_minPair_add_sum_degTerm_le_pathMin`: in a closed group `G`, the terms `γ_S` of the
  triples of `𝓕⁺_X` inside `G` and the degree terms of the points of `G` sum to at most `Δ(G)`
  (Lemma 8.37);
* `NearData.groupTerm_nonneg`, `NearData.four_mul_groupTerm_le`, `NearData.sum_groupTerm_le`: the
  group term `Δ'(G) - M(G)` lies between `0` and half the sum of `w` over the pairs of `G`, and the
  sum of the group terms between `0` and half the sum of `w` over all pairs (Lemma 8.40(a));
  `NearData.sum_groupTerm_le_mul_sum`: for the excess of the potentials `y(x) = κ d_3(x) + c/2`
  with `κ ≥ 0` and `c ≤ 0`, the sum of the group terms is at most `2 κ ∑ x, d_3(x)` (Lemma 8.40(c),
  for every finite set);
* `NearData.le_two_mul_of_mem_n3`, `NearData.degTerm_le_of_mem_n3`,
  `NearData.sum_degTerm_le_mul_sum`: Lemma 8.26(a) with `d_3` computed in the larger set `𝒳`: for
  a point `p` among the three nearest points of `u`, `d_3(p) ≤ 2 d_3(u)`; for the potentials
  `y(x) = κ d_3(x) + c/2` with `κ ≥ 0` and `c ≤ 0`, `M(u) ≤ w(u, p)/2 ≤ (3/2) κ d_3(u)`; and
  `0 ≤ ∑ x ∈ V_X, M(x) ≤ (3/2) κ ∑ x, d_3(x)`;
* `third_le_two_mul_third`, `excess_le_three_mul_third`, `degTerm_le_sample`,
  `sum_degTerm_le_sample`: the same for a finite point set on its own, with the nearest points
  and `d_3` computed from the set, and `w(u, p) ≤ κ (d_3(u) + d_3(p)) ≤ 3 κ d_3(u)`.

## The third nearest distance of the larger set

The paper computes `N_3`, `d_3` and the excesses in the infinite set `𝒳` (for Theorem 8.49 in the
Poisson process). The theorems for `NearData` therefore take `d_3` as a function `τ` with three
properties, which hold for `τ = d_3` computed in `𝒳`, the instance of `lean/README.md`
(`n3 x = N_3(x) ∩ X` for a finite set `X ⊂ 𝒳`) and the distance `d` of the plane:
`τ ≥ 0`; every point of `n3 x` lies within distance `τ(x)` of `x`; and if three points of `X`
other than `x` lie within distance `r` of `x`, then `τ(x) ≤ r`, because they are three points of
`𝒳 \ {x}`. For `X = X_t` the set `nearFull` is `V_t`. For `u ∈ 𝒳` and `X = {u} ∪ N_3(u)` the
point `u` lies in `V_X`, and `M(u)` and `w(u, p)` for `p ∈ N_3(u)` depend only on the distances
among these four points and on `d_3` at them, so `NearData.degTerm_le_of_mem_n3` is (8.17) for
every `u ∈ 𝒳`.
-/

namespace TSPConstant

open Finset

variable {n : ℕ}

/-- Four different points of a four-point set `G` make up `G`. -/
theorem eq_of_four {G : Finset (Fin n)} (hG : G.card = 4) {a b c d : Fin n} (ha : a ∈ G)
    (hb : b ∈ G) (hc : c ∈ G) (hd : d ∈ G) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : G = {a, b, c, d} := by
  have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ G := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-! ### Paths through four points -/

/-- **Lemma 8.35(a) of the paper.** For a set `G` of four points and a symmetric `w`, the number
`Δ(G)` is at most half the sum of `w` over the six pairs of `G`, because the three pairs outside a
path through `G` form a path as well. The sum over the ordered pairs of `G` counts every pair
twice, so the inequality reads `4 Δ(G) ≤ ∑ (u, v) ∈ G.offDiag, w u v`. -/
theorem four_mul_pathMin_le {G : Finset (Fin n)} (hG : G.card = 4) {w : Fin n → Fin n → ℝ}
    (hws : ∀ u v, w u v = w v u) : 4 * pathMin w G ≤ ∑ p ∈ G.offDiag, w p.1 p.2 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := exists_four hG
  have h1 := pathMin_le (w := w) ha hb hc hd hab hac had hbc hbd hcd
  have h2 := pathMin_le (w := w) hc ha hd hb (Ne.symm hac) hcd (Ne.symm hbc) had hab
    (Ne.symm hbd)
  have hoff : G.offDiag = (G ×ˢ G).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp only [mem_offDiag, mem_filter, mem_product, and_assoc]
  have hsum : ∑ p ∈ G.offDiag, w p.1 p.2 =
      2 * (w a b + w a c + w a d + w b c + w b d + w c d) := by
    rw [hoff, sum_filter, sum_product, eq_of_four hG ha hb hc hd hab hac had hbc hbd hcd]
    simp only [sum_insert, mem_insert, mem_singleton, hab, hac, had, hbc, hbd, hcd,
      Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd, or_self,
      not_false_eq_true, sum_singleton, ne_eq, not_true_eq_false, ite_true, ite_false]
    linarith [hws b a, hws c a, hws d a, hws c b, hws d b, hws d c]
  linarith [hws c a, hws d b]

/-- A three-point subset of a four-point set `G` is `G` without one of its points. -/
theorem exists_eq_erase_of_card_three {G S : Finset (Fin n)} (hG : G.card = 4) (hSG : S ⊆ G)
    (hS : S.card = 3) : ∃ x ∈ G, S = G.erase x := by
  have h1 : (G \ S).card = 1 := by rw [card_sdiff_of_subset hSG, hG, hS]
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hxS : x ∈ G \ S := by
    rw [hx]
    exact mem_singleton_self x
  refine ⟨x, (mem_sdiff.mp hxS).1, ?_⟩
  ext z
  rw [mem_erase]
  constructor
  · intro hz
    exact ⟨fun h => (mem_sdiff.mp hxS).2 (h ▸ hz), hSG hz⟩
  · rintro ⟨hzx, hzG⟩
    by_contra hzS
    have hz : z ∈ G \ S := mem_sdiff.mpr ⟨hzG, hzS⟩
    rw [hx, mem_singleton] at hz
    exact hzx hz

/-- A pair of points of `G` other than `x` lies in `G` without `x`. -/
theorem pair_subset_erase {G : Finset (Fin n)} {u v x : Fin n} (hu : u ∈ G) (hv : v ∈ G)
    (hux : u ≠ x) (hvx : v ≠ x) : ({u, v} : Finset (Fin n)) ⊆ G.erase x := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_erase.mpr ⟨hux, hu⟩
  · rw [mem_singleton.mp hz]
    exact mem_erase.mpr ⟨hvx, hv⟩

/-- Two pairs are different when a point of the first pair is not in the second. -/
theorem pair_ne_pair {u z v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) :
    ({u, z} : Finset (Fin n)) ≠ {v, w} := by
  intro h
  have hu : u ∈ ({v, w} : Finset (Fin n)) := h ▸ mem_insert_self u {z}
  rcases mem_insert.mp hu with h' | h'
  · exact huv h'
  · exact huw (mem_singleton.mp h')

/-- **Lemma 8.35(b) of the paper.** Let `a, b, c, e` be a path through a four-point set `G`, with
the pairs `{a, b}`, `{b, c}` and `{c, e}`, and let `S` and `S'` be three-point subsets of `G`.
Then `S` and `S'` contain pairs `q` and `q'` of the path, with `q ≠ q'` when `S ≠ S'`. For the
family `{S, S'}`, which has one member when `S = S'` and two otherwise, this is the paper's
statement with `e_S = q` and `e_{S'} = q'`. -/
theorem exists_pathPairs {G : Finset (Fin n)} (hG : G.card = 4) {a b c e : Fin n} (ha : a ∈ G)
    (hb : b ∈ G) (hc : c ∈ G) (he : e ∈ G) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) {S S' : Finset (Fin n)} (hS : S ⊆ G)
    (hS3 : S.card = 3) (hS' : S' ⊆ G) (hS3' : S'.card = 3) :
    ∃ q ∈ ({{a, b}, {b, c}, {c, e}} : Finset (Finset (Fin n))),
      ∃ q' ∈ ({{a, b}, {b, c}, {c, e}} : Finset (Finset (Fin n))),
        q ⊆ S ∧ q' ⊆ S' ∧ (S ≠ S' → q ≠ q') := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_erase_of_card_three hG hS hS3
  obtain ⟨x', hx', rfl⟩ := exists_eq_erase_of_card_three hG hS' hS3'
  have hGeq := eq_of_four hG ha hb hc he hab hac hae hbc hbe hce
  have hQ1 : ({a, b} : Finset (Fin n)) ∈ ({{a, b}, {b, c}, {c, e}} : Finset (Finset (Fin n))) :=
    mem_insert_self _ _
  have hQ2 : ({b, c} : Finset (Fin n)) ∈ ({{a, b}, {b, c}, {c, e}} : Finset (Finset (Fin n))) :=
    mem_insert_of_mem (mem_insert_self _ _)
  have hQ3 : ({c, e} : Finset (Fin n)) ∈ ({{a, b}, {b, c}, {c, e}} : Finset (Finset (Fin n))) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have h12 : ({a, b} : Finset (Fin n)) ≠ {b, c} := pair_ne_pair hab hac
  have h13 : ({a, b} : Finset (Fin n)) ≠ {c, e} := pair_ne_pair hac hae
  have h23 : ({b, c} : Finset (Fin n)) ≠ {c, e} := pair_ne_pair hbc hbe
  -- the pairs of the path inside `G` without one point
  have sA2 := pair_subset_erase hb hc (Ne.symm hab) (Ne.symm hac)
  have sA3 := pair_subset_erase hc he (Ne.symm hac) (Ne.symm hae)
  have sB3 := pair_subset_erase hc he (Ne.symm hbc) (Ne.symm hbe)
  have sC1 := pair_subset_erase ha hb hac hbc
  have sE1 := pair_subset_erase ha hb hae hbe
  have sE2 := pair_subset_erase hb hc hbe hce
  have hx4 : x = a ∨ x = b ∨ x = c ∨ x = e := by
    rw [hGeq] at hx
    simpa only [mem_insert, mem_singleton] using hx
  have hx4' : x' = a ∨ x' = b ∨ x' = c ∨ x' = e := by
    rw [hGeq] at hx'
    simpa only [mem_insert, mem_singleton] using hx'
  rcases hx4 with rfl | rfl | rfl | rfl <;> rcases hx4' with rfl | rfl | rfl | rfl
  · exact ⟨_, hQ2, _, hQ2, sA2, sA2, fun h => absurd rfl h⟩
  · exact ⟨_, hQ2, _, hQ3, sA2, sB3, fun _ => h23⟩
  · exact ⟨_, hQ2, _, hQ1, sA2, sC1, fun _ => h12.symm⟩
  · exact ⟨_, hQ3, _, hQ1, sA3, sE1, fun _ => h13.symm⟩
  · exact ⟨_, hQ3, _, hQ2, sB3, sA2, fun _ => h23.symm⟩
  · exact ⟨_, hQ3, _, hQ3, sB3, sB3, fun h => absurd rfl h⟩
  · exact ⟨_, hQ3, _, hQ1, sB3, sC1, fun _ => h13.symm⟩
  · exact ⟨_, hQ3, _, hQ2, sB3, sE2, fun _ => h23.symm⟩
  · exact ⟨_, hQ1, _, hQ2, sC1, sA2, fun _ => h12⟩
  · exact ⟨_, hQ1, _, hQ3, sC1, sB3, fun _ => h13⟩
  · exact ⟨_, hQ1, _, hQ1, sC1, sC1, fun h => absurd rfl h⟩
  · exact ⟨_, hQ1, _, hQ2, sC1, sE2, fun _ => h12⟩
  · exact ⟨_, hQ1, _, hQ3, sE1, sA3, fun _ => h13⟩
  · exact ⟨_, hQ2, _, hQ3, sE2, sB3, fun _ => h23⟩
  · exact ⟨_, hQ2, _, hQ1, sE2, sC1, fun _ => h12.symm⟩
  · exact ⟨_, hQ1, _, hQ1, sE1, sE1, fun h => absurd rfl h⟩

namespace NearData

variable {N : NearData n}

/-! ### Pairs in two triples -/

/-- **Lemma 8.5(a) of the paper.** Every pair of points lies in at most two triples of `𝓕⁺_X`:
the second and the third triple through the pair would both have a pair in common with the
first one, so they are equal by Lemma 8.5(c) (`famPlus_link`). -/
theorem card_famPlus_pair_le {a b : Fin n} (hab : a ≠ b) :
    (N.famPlus.filter fun S => a ∈ S ∧ b ∈ S).card ≤ 2 := by
  by_contra h
  obtain ⟨S, hS, S', hS', S'', hS'', h1, h2, h3⟩ := two_lt_card.mp (not_le.mp h)
  rw [mem_filter] at hS hS' hS''
  have hp : ∀ {T : Finset (Fin n)}, a ∈ T ∧ b ∈ T → (a, b) ∈ T.offDiag :=
    fun hT => mem_offDiag.mpr ⟨hT.1, hT.2, hab⟩
  exact h3 (famPlus_link S hS.1 S' hS'.1 S'' hS''.1 (Ne.symm h1) (Ne.symm h2)
    (two_le_card_inter_of_mem_offDiag (hp hS.2) (hp hS'.2))
    (two_le_card_inter_of_mem_offDiag (hp hS.2) (hp hS''.2)))

/-- **Theorem 8.49 of the paper, Step 4, the bound from Lemma 8.5(a).** For a symmetric function
`w ≥ 0`, three times the sum of the terms `γ_S` over `𝓕⁺_X` is at most twice the sum of `w` over
the pairs of points: `γ_S` is at most `w` of each of the three pairs of `S`, and every pair lies in
at most two triples of `𝓕⁺_X` (`card_famPlus_pair_le`). In the proof, the six ordered pairs of
`S` count each of its three pairs twice. -/
theorem three_mul_sum_minPair_le {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v)
    (hws : ∀ u v, w u v = w v u) : 3 * ∑ S ∈ N.famPlus, minPair w S ≤ 2 * pairSum w := by
  have h1 : ∀ S ∈ N.famPlus, 6 * minPair w S ≤ ∑ p ∈ S.offDiag, w p.1 p.2 := by
    intro S hS
    have hcard : S.offDiag.card = 6 := by
      rw [offDiag_card, (mem_famPlus.mp hS).1]
    have h := card_nsmul_le_sum S.offDiag (fun p => w p.1 p.2) (minPair w S)
      fun p hp => minPair_le hp
    rw [hcard, nsmul_eq_mul] at h
    exact_mod_cast h
  have hswap : ∑ S ∈ N.famPlus, ∑ p ∈ S.offDiag, w p.1 p.2 =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag,
        ∑ S ∈ N.famPlus.filter (fun S => p ∈ S.offDiag), w p.1 p.2 := by
    apply sum_comm'
    intro S p
    simp only [mem_filter, mem_offDiag, mem_univ, true_and]
    tauto
  have h2 : ∑ S ∈ N.famPlus, ∑ p ∈ S.offDiag, w p.1 p.2 ≤
      2 * ∑ p ∈ (univ : Finset (Fin n)).offDiag, w p.1 p.2 := by
    rw [hswap, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hab := (mem_offDiag.mp hp).2.2
    have hfilt : (N.famPlus.filter fun S => p ∈ S.offDiag) =
        N.famPlus.filter fun S => p.1 ∈ S ∧ p.2 ∈ S := by
      refine filter_congr fun S _ => ?_
      rw [mem_offDiag]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hab⟩⟩
    have hc : ((N.famPlus.filter fun S => p ∈ S.offDiag).card : ℝ) ≤ 2 := by
      rw [hfilt]
      exact_mod_cast card_famPlus_pair_le hab
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (hw0 p.1 p.2)
  have h3 := sum_le_sum h1
  rw [← mul_sum] at h3
  have h4 := two_mul_pairSum w hws
  linarith

/-! ### Closed groups -/

/-- At most two triples of `𝓕⁺_X` lie in a closed group. Two three-point subsets of a four-point
set have a pair in common, so this follows from Lemma 8.5(c) of the paper (`famPlus_link`); it
also follows from Lemma 8.34(e). -/
theorem card_famPlus_subset_group_le {G : Finset (Fin n)} (hG : G ∈ N.groups) :
    (N.famPlus.filter (· ⊆ G)).card ≤ 2 := by
  have hG4 := (mem_groups.mp hG).1
  have hint : ∀ S ∈ N.famPlus.filter (· ⊆ G), ∀ S' ∈ N.famPlus.filter (· ⊆ G),
      2 ≤ (S ∩ S').card := by
    intro S hS S' hS'
    rw [mem_filter] at hS hS'
    have h1 := card_union_add_card_inter S S'
    have h2 := card_le_card (union_subset hS.2 hS'.2)
    have h3 := (mem_famPlus.mp hS.1).1
    have h4 := (mem_famPlus.mp hS'.1).1
    omega
  by_contra h
  obtain ⟨S, hS, S', hS', S'', hS'', h1, h2, h3⟩ := two_lt_card.mp (not_le.mp h)
  exact h3 (famPlus_link S (mem_filter.mp hS).1 S' (mem_filter.mp hS').1 S''
    (mem_filter.mp hS'').1 (Ne.symm h1) (Ne.symm h2) (hint S hS S' hS') (hint S hS S'' hS''))

/-- Inequality (8.24) of the paper inside a closed group `G`: for a three-point set `S ⊆ G` and
different points `u, v ∈ S`, `2 M(u) ≤ w(u, v) - γ_S`, because the other points of `G` are the
three nearest points of `u`. -/
theorem two_mul_degTerm_le_of_group {G S : Finset (Fin n)} (hG : G ∈ N.groups)
    (hS3 : S.card = 3) (hSG : S ⊆ G) (w : Fin n → Fin n → ℝ) {u v : Fin n} (hu : u ∈ S)
    (hv : v ∈ S) (huv : u ≠ v) : 2 * N.degTerm w u ≤ w u v - minPair w S := by
  obtain ⟨p, hpS, hpu, hpv, -⟩ := exists_third hS3 hu hv huv
  have hn3 := (mem_groups.mp hG).2 u (hSG hu)
  have hvn : v ∈ N.n3 u := by
    rw [hn3]
    exact mem_erase.mpr ⟨Ne.symm huv, hSG hv⟩
  have hpn : p ∈ N.n3 u := by
    rw [hn3]
    exact mem_erase.mpr ⟨hpu, hSG hpS⟩
  exact two_mul_degTerm_le hvn hpn (Ne.symm hpv)
    (minPair_le (p := (u, v)) (mem_offDiag.mpr ⟨hu, hv, huv⟩))
    (minPair_le (p := (v, p)) (mem_offDiag.mpr ⟨hv, hpS, Ne.symm hpv⟩))

/-- The inequality of Lemma 8.37 for a path `a, b, c, d` through a closed group `G`: the terms
`γ_S` of the triples of `𝓕⁺_X` inside `G` and the degree terms of the points of `G` sum to at most
`w(a, b) + w(b, c) + w(c, d)`.

Every three-point subset of `G` contains `{a, b}` or `{c, d}`, and at most two triples of `𝓕⁺_X`
lie in `G` (`card_famPlus_subset_group_le`). Each triple is charged to a pair of the path inside
it, different triples to different pairs, and each point to a pair of the path at it. As in the
proof of Lemma 8.37, the terms charged to a pair `{u, v}` of the path sum to at most `w(u, v)` by
(8.24) (`two_mul_degTerm_le_of_group`). -/
theorem sum_minPair_add_sum_degTerm_le_path {G : Finset (Fin n)} (hG : G ∈ N.groups)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u)
    {a b c d : Fin n} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G) (hd : d ∈ G) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S + ∑ x ∈ G, N.degTerm w x ≤
      w a b + w b c + w c d := by
  obtain ⟨hG4, hGn⟩ := mem_groups.mp hG
  have hsumM : ∑ x ∈ G, N.degTerm w x =
      N.degTerm w a + N.degTerm w b + N.degTerm w c + N.degTerm w d := by
    rw [eq_of_four hG4 ha hb hc hd hab hac had hbc hbd hcd, sum_insert (by simp [hab, hac, had]),
      sum_insert (by simp [hbc, hbd]), sum_pair hcd]
    ring
  -- the bounds on the degree terms
  have hpt : ∀ u ∈ G, ∀ v ∈ G, u ≠ v → 2 * N.degTerm w u ≤ w u v := by
    intro u hu v hv huv
    have hn3 := hGn u hu
    refine two_mul_degTerm_le_of_mem hw0 ?_ ?_
    · rw [hn3]
      exact mem_erase.mpr ⟨Ne.symm huv, hv⟩
    · rw [hn3, card_erase_of_mem hu, hG4]
  have htr : ∀ S ∈ N.famPlus.filter (· ⊆ G), ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      2 * N.degTerm w u ≤ w u v - minPair w S := fun S hS u hu v hv huv =>
    two_mul_degTerm_le_of_group hG (mem_famPlus.mp (mem_filter.mp hS).1).1
      (mem_filter.mp hS).2 w hu hv huv
  have hγ : ∀ S : Finset (Fin n), ∀ u ∈ S, ∀ v ∈ S, u ≠ v → minPair w S ≤ w u v :=
    fun S u hu v hv huv => minPair_le (p := (u, v)) (mem_offDiag.mpr ⟨hu, hv, huv⟩)
  -- every triple inside `G` contains `{a, b}` or `{c, d}`
  have hcover : ∀ S ∈ N.famPlus.filter (· ⊆ G), (a ∈ S ∧ b ∈ S) ∨ (c ∈ S ∧ d ∈ S) := by
    intro S hS
    have h3 := (mem_famPlus.mp (mem_filter.mp hS).1).1
    have hSG := (mem_filter.mp hS).2
    have hmiss : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → x ∉ S → y ∉ S → False := by
      intro x hx y hy hxy hxS hyS
      have hsub : S ⊆ (G.erase x).erase y := fun z hz =>
        mem_erase.mpr ⟨fun h => hyS (h ▸ hz), mem_erase.mpr ⟨fun h => hxS (h ▸ hz), hSG hz⟩⟩
      have h1 := card_le_card hsub
      have h2 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxy, hy⟩)
      have h4 := card_erase_of_mem hx
      omega
    by_contra hcon
    rw [not_or, not_and_or, not_and_or] at hcon
    rcases hcon with ⟨ha' | hb', hc' | hd'⟩
    · exact hmiss a ha c hc hac ha' hc'
    · exact hmiss a ha d hd had ha' hd'
    · exact hmiss b hb c hc hbc hb' hc'
    · exact hmiss b hb d hd hbd hb' hd'
  -- two different triples inside `G` together contain every point of `G`
  have hpair : ∀ S ∈ N.famPlus.filter (· ⊆ G), ∀ S' ∈ N.famPlus.filter (· ⊆ G), S ≠ S' →
      ∀ x ∈ G, x ∈ S ∨ x ∈ S' := by
    intro S hS S' hS' hne x hx
    have heq : ∀ T ∈ N.famPlus.filter (· ⊆ G), x ∉ T → T = G.erase x := by
      intro T hT hxT
      have h3 := (mem_famPlus.mp (mem_filter.mp hT).1).1
      have h4 := card_erase_of_mem hx
      refine eq_of_subset_of_card_le (fun z hz => mem_erase.mpr
        ⟨fun h => hxT (h ▸ hz), (mem_filter.mp hT).2 hz⟩) ?_
      omega
    by_contra hcon
    rw [not_or] at hcon
    exact hne ((heq S hS hcon.1).trans (heq S' hS' hcon.2).symm)
  have hcard := card_famPlus_subset_group_le hG
  have hpab := hpt a ha b hb hab
  have hpba := hpt b hb a ha (Ne.symm hab)
  have hpcd := hpt c hc d hd hcd
  have hpdc := hpt d hd c hc (Ne.symm hcd)
  have hw1 := hw0 a b
  have hw2 := hw0 b c
  have hw3 := hw0 c d
  have hs1 := hws b a
  have hs2 := hws c b
  have hs3 := hws d c
  rw [hsumM]
  rcases (by omega : (N.famPlus.filter (· ⊆ G)).card = 0 ∨
      (N.famPlus.filter (· ⊆ G)).card = 1 ∨ (N.famPlus.filter (· ⊆ G)).card = 2) with
    h0 | h1 | h2
  · -- no triple
    rw [card_eq_zero.mp h0, sum_empty]
    linarith
  · -- one triple `S`, charged to `{a, b}` or to `{c, d}`
    obtain ⟨S, hSeq⟩ := card_eq_one.mp h1
    have hS : S ∈ N.famPlus.filter (· ⊆ G) := by
      rw [hSeq]
      exact mem_singleton_self S
    rw [hSeq, sum_singleton]
    rcases hcover S hS with ⟨haS, hbS⟩ | ⟨hcS, hdS⟩
    · linarith [htr S hS a haS b hbS hab, htr S hS b hbS a haS (Ne.symm hab)]
    · linarith [htr S hS c hcS d hdS hcd, htr S hS d hdS c hcS (Ne.symm hcd)]
  · -- two triples `S` and `S'`
    obtain ⟨S, S', hSS', hSeq⟩ := card_eq_two.mp h2
    have hS : S ∈ N.famPlus.filter (· ⊆ G) := by
      rw [hSeq]
      exact mem_insert_self S {S'}
    have hS' : S' ∈ N.famPlus.filter (· ⊆ G) := by
      rw [hSeq]
      exact mem_insert_of_mem (mem_singleton_self S')
    have hcov := hpair S hS S' hS' hSS'
    rw [hSeq, sum_pair hSS']
    rcases hcover S hS with ⟨haS, hbS⟩ | ⟨hcS, hdS⟩ <;>
      rcases hcover S' hS' with ⟨haS', hbS'⟩ | ⟨hcS', hdS'⟩
    · -- both contain `{a, b}`; the one that contains `c` is charged to `{b, c}`
      rcases hcov c hc with hcS | hcS'
      · linarith [htr S' hS' a haS' b hbS' hab, htr S' hS' b hbS' a haS' (Ne.symm hab),
          htr S hS c hcS b hbS (Ne.symm hbc), hγ S b hbS c hcS hbc]
      · linarith [htr S hS a haS b hbS hab, htr S hS b hbS a haS (Ne.symm hab),
          htr S' hS' c hcS' b hbS' (Ne.symm hbc), hγ S' b hbS' c hcS' hbc]
    · linarith [htr S hS a haS b hbS hab, htr S hS b hbS a haS (Ne.symm hab),
        htr S' hS' c hcS' d hdS' hcd, htr S' hS' d hdS' c hcS' (Ne.symm hcd)]
    · linarith [htr S' hS' a haS' b hbS' hab, htr S' hS' b hbS' a haS' (Ne.symm hab),
        htr S hS c hcS d hdS hcd, htr S hS d hdS c hcS (Ne.symm hcd)]
    · -- both contain `{c, d}`; the one that contains `b` is charged to `{b, c}`
      rcases hcov b hb with hbS | hbS'
      · linarith [htr S' hS' c hcS' d hdS' hcd, htr S' hS' d hdS' c hcS' (Ne.symm hcd),
          htr S hS b hbS c hcS hbc, hγ S b hbS c hcS hbc]
      · linarith [htr S hS c hcS d hdS hcd, htr S hS d hdS c hcS (Ne.symm hcd),
          htr S' hS' b hbS' c hcS' hbc, hγ S' b hbS' c hcS' hbc]

/-- **Lemma 8.37 of the paper.** For a closed group `G` and a symmetric function `w ≥ 0`, the
terms `γ_S` of the triples of `𝓕⁺_X` inside `G` and the degree terms `M(x)` of the points of `G`
sum to at most `Δ(G)`, that is, `Δ'(G) - M(G) ≥ 0`. The inequality holds for every path through
`G` (`sum_minPair_add_sum_degTerm_le_path`), in particular for a path with the sum `Δ(G)`. -/
theorem sum_minPair_add_sum_degTerm_le_pathMin {G : Finset (Fin n)} (hG : G ∈ N.groups)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S + ∑ x ∈ G, N.degTerm w x ≤ pathMin w G := by
  have hne : (paths4 G).Nonempty := by
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
      exists_four (mem_groups.mp hG).1
    exact ⟨(a, b, c, d), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb,
      mem_product.mpr ⟨hc, hd⟩⟩⟩, hab, hac, had, hbc, hbd, hcd⟩⟩
  unfold pathMin minOn
  split_ifs
  refine (le_inf'_iff hne _).mpr ?_
  rintro ⟨a, b, c, d⟩ ht
  obtain ⟨hmem, hab, hac, had, hbc, hbd, hcd⟩ := mem_filter.mp ht
  obtain ⟨ha, hb, hc, hd⟩ : a ∈ G ∧ b ∈ G ∧ c ∈ G ∧ d ∈ G := by
    simpa only [mem_product] using hmem
  exact sum_minPair_add_sum_degTerm_le_path hG hw0 hws ha hb hc hd hab hac had hbc hbd hcd

/-- **Lemma 8.40(a) of the paper for one closed group, first inequality.** The group term
`Δ'(G) - M(G) = Δ(G) - ∑ S ∈ 𝓕⁺_X, S ⊆ G, γ_S - ∑ x ∈ G, M(x)` is nonnegative (Lemma 8.37). -/
theorem groupTerm_nonneg {G : Finset (Fin n)} (hG : G ∈ N.groups) {w : Fin n → Fin n → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    0 ≤ pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S - ∑ x ∈ G, N.degTerm w x := by
  have := sum_minPair_add_sum_degTerm_le_pathMin hG hw0 hws
  linarith

/-- **Lemma 8.40(a) of the paper for one closed group, second inequality.** The group term
`Δ'(G) - M(G)` is at most `Δ(G)`, hence at most half the sum of `w` over the six pairs of `G`
(Lemma 8.35(a)); the sum over the ordered pairs of `G` counts every pair twice. -/
theorem four_mul_groupTerm_le {G : Finset (Fin n)} (hG : G ∈ N.groups) {w : Fin n → Fin n → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    4 * (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S - ∑ x ∈ G, N.degTerm w x) ≤
      ∑ p ∈ G.offDiag, w p.1 p.2 := by
  have h1 := four_mul_pathMin_le (mem_groups.mp hG).1 hws
  have h2 : 0 ≤ ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S :=
    sum_nonneg fun S _ => minPair_nonneg hw0 S
  have h3 : 0 ≤ ∑ x ∈ G, N.degTerm w x := sum_nonneg fun x _ => degTerm_nonneg w x
  linarith

/-- **Lemma 8.40(a) of the paper, the bounds on `Δ_t`, for a finite set.** The sum of the group
terms `Δ'(G) - M(G)` over the closed groups is nonnegative and at most half the sum of `w` over the
pairs of points, because different closed groups have no common pair (Lemma 8.34(a)). -/
theorem sum_groupTerm_le {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v)
    (hws : ∀ u v, w u v = w v u) :
    0 ≤ ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
        ∑ x ∈ G, N.degTerm w x) ∧
      2 * ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
        ∑ x ∈ G, N.degTerm w x) ≤ pairSum w := by
  refine ⟨sum_nonneg fun G hG => groupTerm_nonneg hG hw0 hws, ?_⟩
  have hdisj : (N.groups : Set (Finset (Fin n))).PairwiseDisjoint offDiag := by
    intro G hG G' hG' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    exact disjoint_left.mp (groups_disjoint (mem_coe.mp hG) (mem_coe.mp hG') hne)
      (mem_offDiag.mp hp).1 (mem_offDiag.mp hp').1
  have hsub : N.groups.biUnion offDiag ⊆ (univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨G, -, hpG⟩ := mem_biUnion.mp hp
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hpG).2.2⟩
  have h1 : ∑ G ∈ N.groups, ∑ p ∈ G.offDiag, w p.1 p.2 ≤
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, w p.1 p.2 := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hw0 p.1 p.2
  have h2 := sum_le_sum fun G hG => four_mul_groupTerm_le (N := N) hG hw0 hws
  rw [← mul_sum] at h2
  have h3 := two_mul_pairSum w hws
  linarith

/-- **Lemma 8.40(c) of the paper, for every finite set.** Let `κ ≥ 0` and `τ ≥ 0`, and let `w ≥ 0`
satisfy `w(u, v) ≤ κ (τ(u) + τ(v))`; for `τ = d_3` this holds for the excess of the potentials
`y(x) = κ d_3(x) + c/2` with `c ≤ 0` (`excess_le_mul_add`). Then the sum of the group terms
`Δ'(G) - M(G)` over the closed groups is at most `2 κ ∑ x, τ(x)`. A group term is at most `Δ(G)`,
every point lies on at most two pairs of a path through `G`, so `Δ(G) ≤ 2 κ ∑ x ∈ G, τ(x)`, and
different closed groups have no common point (Lemma 8.34(a)). The paper states the bound for
`|X_t| ≤ 4`, where `X_t` contains at most one closed group. -/
theorem sum_groupTerm_le_mul_sum {w : Fin n → Fin n → ℝ} {τ : Fin n → ℝ} {κ : ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hwτ : ∀ u v, w u v ≤ κ * (τ u + τ v)) (hτ0 : ∀ x, 0 ≤ τ x)
    (hκ : 0 ≤ κ) :
    ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
        ∑ x ∈ G, N.degTerm w x) ≤ 2 * κ * ∑ x, τ x := by
  have hG : ∀ G ∈ N.groups, pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
      ∑ x ∈ G, N.degTerm w x ≤ 2 * κ * ∑ x ∈ G, τ x := by
    intro G hG
    have hG4 := (mem_groups.mp hG).1
    obtain ⟨a, b, c, e, ha, hb, hc, he, hab, hac, hae, hbc, hbe, hce⟩ := exists_four hG4
    have h1 := pathMin_le (w := w) ha hb hc he hab hac hae hbc hbe hce
    have h2 : 0 ≤ ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S :=
      sum_nonneg fun S _ => minPair_nonneg hw0 S
    have h3 : 0 ≤ ∑ x ∈ G, N.degTerm w x := sum_nonneg fun x _ => degTerm_nonneg w x
    have h4 : ∑ x ∈ G, τ x = τ a + τ b + τ c + τ e := by
      rw [eq_of_four hG4 ha hb hc he hab hac hae hbc hbe hce,
        sum_insert (by simp [hab, hac, hae]), sum_insert (by simp [hbc, hbe]), sum_pair hce]
      ring
    rw [h4]
    linarith [hwτ a b, hwτ b c, hwτ c e, mul_nonneg hκ (hτ0 a), mul_nonneg hκ (hτ0 e)]
  have hdisj : (N.groups : Set (Finset (Fin n))).PairwiseDisjoint id := fun G hG G' hG' hne =>
    groups_disjoint (mem_coe.mp hG) (mem_coe.mp hG') hne
  calc ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
        ∑ x ∈ G, N.degTerm w x)
      ≤ ∑ G ∈ N.groups, 2 * κ * ∑ x ∈ G, τ x := sum_le_sum hG
    _ = 2 * κ * ∑ x ∈ N.groups.biUnion id, τ x := by
        rw [sum_biUnion hdisj, mul_sum]
        rfl
    _ ≤ 2 * κ * ∑ x, τ x := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hτ0 x) (by linarith)

end NearData

/-! ### The degree terms for the third nearest distance of the larger set (Lemma 8.26(a)) -/

section Third

variable {d : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}

/-- The excess for the potentials `y(x) = κ τ(x) + c/2` with `κ ≥ 0`, `c ≤ 0`, `τ ≥ 0` and
`d ≥ 0` satisfies `w(u, p) ≤ κ (τ(u) + τ(p))` for all points `u` and `p` (proofs of Lemmas 8.26(a)
and 8.40(c)). -/
theorem excess_le_mul_add (hd0 : ∀ u v, 0 ≤ d u v) (hτ0 : ∀ x, 0 ≤ τ x) {κ c : ℝ} (hκ : 0 ≤ κ)
    (hc : c ≤ 0) (u p : Fin n) :
    excess d (fun x => κ * τ x + c / 2) u p ≤ κ * (τ u + τ p) := by
  unfold excess
  refine max_le ?_ (mul_nonneg hκ (add_nonneg (hτ0 u) (hτ0 p)))
  linarith [hd0 u p]

namespace NearData

variable {N : NearData n}

/-- **Lemma 8.26(a) of the paper, first step.** Let `d` be symmetric and nonnegative with the
triangle inequality, and let `τ(x)` be at least the distance from `x` to every point of `n3 x` and
at most every `r` such that three points other than `x` lie within distance `r` of `x`; the third
nearest distance `d_3` of the larger set `𝒳` is such a function (module docstring). For a point
`u` with three points in `n3 u` and a point `p` among them, `τ(p) ≤ 2 τ(u)`: the point `u` and the
other two points of `n3 u` lie within distance `2 τ(u)` of `p`. -/
theorem le_two_mul_of_mem_n3 (hds : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    (htri : ∀ u v z, d u z ≤ d u v + d v z) (hτn : ∀ x, ∀ q ∈ N.n3 x, d x q ≤ τ x)
    (hτr : ∀ x r, 3 ≤ ((univ.erase x).filter fun q => d x q ≤ r).card → τ x ≤ r) {u p : Fin n}
    (hu : (N.n3 u).card = 3) (hp : p ∈ N.n3 u) : τ p ≤ 2 * τ u := by
  apply hτr
  have hu' : u ∉ (N.n3 u).erase p := fun h => N.notMem_n3 u (mem_of_mem_erase h)
  have hcardT : (insert u ((N.n3 u).erase p)).card = 3 := by
    rw [card_insert_of_notMem hu', card_erase_of_mem hp, hu]
  have hup : d p u ≤ τ u := by
    rw [hds]
    exact hτn u p hp
  have h0 : 0 ≤ τ u := (hd0 u p).trans (hτn u p hp)
  have hsub : insert u ((N.n3 u).erase p) ⊆
      (univ.erase p).filter fun q => d p q ≤ 2 * τ u := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_n3 hp, mem_univ _⟩, by linarith⟩
    · obtain ⟨hqp, hq'⟩ := mem_erase.mp hq
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hqp, mem_univ _⟩, ?_⟩
      linarith [htri p u q, hτn u q hq']
  have := card_le_card hsub
  omega

/-- **Lemma 8.26(a) of the paper, inequality (8.17).** Let `d` and `τ` be as in
`le_two_mul_of_mem_n3` with `τ ≥ 0`, and let `w` be the excess for the potentials
`y(x) = κ τ(x) + c/2` with `κ ≥ 0` and `c ≤ 0`. For a point `u` with three points in `n3 u` and a
point `p` among them, `M(u) ≤ w(u, p)/2 ≤ (3/2) κ τ(u)`. With `τ = d_3` computed in `𝒳` and
`X = {u} ∪ N_3(u)` this is (8.17) for every `u ∈ 𝒳` (module docstring). -/
theorem degTerm_le_of_mem_n3 (hds : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    (htri : ∀ u v z, d u z ≤ d u v + d v z) (hτ0 : ∀ x, 0 ≤ τ x)
    (hτn : ∀ x, ∀ q ∈ N.n3 x, d x q ≤ τ x)
    (hτr : ∀ x r, 3 ≤ ((univ.erase x).filter fun q => d x q ≤ r).card → τ x ≤ r) {κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≤ 0) {u p : Fin n} (hu : (N.n3 u).card = 3) (hp : p ∈ N.n3 u) :
    N.degTerm (excess d (fun x => κ * τ x + c / 2)) u ≤
        (1 / 2) * excess d (fun x => κ * τ x + c / 2) u p ∧
      (1 / 2) * excess d (fun x => κ * τ x + c / 2) u p ≤ (3 / 2) * κ * τ u := by
  have h1 := two_mul_degTerm_le_of_mem (N := N) (excess_nonneg d (fun x => κ * τ x + c / 2)) hp
    hu
  have h2 := excess_le_mul_add hd0 hτ0 hκ hc u p
  have h3 := mul_le_mul_of_nonneg_left (le_two_mul_of_mem_n3 hds hd0 htri hτn hτr hu hp) hκ
  constructor
  · linarith
  · linarith

/-- **Lemma 8.26(a) of the paper, the sum of the degree terms.** With the hypotheses of
`degTerm_le_of_mem_n3`, `0 ≤ ∑ x ∈ V_X, M(x) ≤ (3/2) κ ∑ x, τ(x)`. For `X = X_t` and `τ = d_3`
computed in the Poisson process this is `0 ≤ ∑ x ∈ V_t, M(x) ≤ (3/2) κ ∑ x ∈ X_t, d_3(x)`. -/
theorem sum_degTerm_le_mul_sum (hds : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    (htri : ∀ u v z, d u z ≤ d u v + d v z) (hτ0 : ∀ x, 0 ≤ τ x)
    (hτn : ∀ x, ∀ q ∈ N.n3 x, d x q ≤ τ x)
    (hτr : ∀ x r, 3 ≤ ((univ.erase x).filter fun q => d x q ≤ r).card → τ x ≤ r) {κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≤ 0) :
    0 ≤ ∑ x ∈ N.nearFull, N.degTerm (excess d (fun x => κ * τ x + c / 2)) x ∧
      ∑ x ∈ N.nearFull, N.degTerm (excess d (fun x => κ * τ x + c / 2)) x ≤
        (3 / 2) * κ * ∑ x, τ x := by
  refine ⟨sum_nonneg fun x _ => degTerm_nonneg _ x, ?_⟩
  have hle : ∀ x ∈ N.nearFull, N.degTerm (excess d (fun x => κ * τ x + c / 2)) x ≤
      (3 / 2) * κ * τ x := by
    intro x hx
    have hx3 := mem_nearFull.mp hx
    obtain ⟨p, hp⟩ : (N.n3 x).Nonempty := card_pos.mp (by omega)
    obtain ⟨h1, h2⟩ := degTerm_le_of_mem_n3 hds hd0 htri hτ0 hτn hτr hκ hc hx3 hp
    linarith
  calc ∑ x ∈ N.nearFull, N.degTerm (excess d (fun x => κ * τ x + c / 2)) x
      ≤ ∑ x ∈ N.nearFull, (3 / 2) * κ * τ x := sum_le_sum hle
    _ ≤ ∑ x, (3 / 2) * κ * τ x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          mul_nonneg (by linarith) (hτ0 x)
    _ = (3 / 2) * κ * ∑ x, τ x := by rw [mul_sum]

end NearData

end Third

/-! ### The degree terms of a finite point set on its own (Lemma 8.26(a)) -/

section Sample

variable {d : Fin n → Fin n → ℝ}

/-- The third smallest distance from a point is nonnegative when `d ≥ 0`. -/
theorem third_nonneg (hd0 : ∀ u v, 0 ≤ d u v) (x : Fin n) : 0 ≤ third d x := by
  unfold third
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (hd0 x p).trans (le_sup' (d x) hp)
  · exact le_rfl

/-- **Lemma 8.26(a) of the paper, first step, for a finite point set.** For a symmetric distance
`d ≥ 0` with the triangle inequality and a point `p` among the three nearest points of `u`,
`d_3(p) ≤ 2 d_3(u)`, with the nearest points and `d_3` computed from the set. This is
`NearData.le_two_mul_of_mem_n3` for `sampleNear d` and `τ = third d`. -/
theorem third_le_two_mul_third (hn : 4 ≤ n) (hds : ∀ u v, d u v = d v u)
    (hd0 : ∀ u v, 0 ≤ d u v) (htri : ∀ u v z, d u z ≤ d u v + d v z) {u p : Fin n}
    (hp : p ∈ nearest d 3 u) : third d p ≤ 2 * third d u :=
  NearData.le_two_mul_of_mem_n3 (N := sampleNear d) hds hd0 htri (fun _ _ hq => le_third hq)
    (fun x r h => (third_le_iff hn d x r).mpr h) (card_nearest d (by omega) u) hp

/-- The excess for the potentials `y(x) = κ d_3(x) + c/2` with `κ ≥ 0` and `c ≤ 0` (Definition
2.2(b) and (c) of the paper) satisfies `w(u, p) ≤ κ (d_3(u) + d_3(p))` for all points `u` and
`p` (proof of Lemma 8.26(a)). -/
theorem excess_le_mul_third_add (hd0 : ∀ u v, 0 ≤ d u v) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0)
    (u p : Fin n) :
    excess d (fun x => κ * third d x + c / 2) u p ≤ κ * (third d u + third d p) :=
  excess_le_mul_add hd0 (third_nonneg hd0) hκ hc u p

/-- **Lemma 8.26(a) of the paper, the bound on the excess.** For a symmetric distance `d ≥ 0`
with the triangle inequality, potentials `y(x) = κ d_3(x) + c/2` with `κ ≥ 0` and `c ≤ 0`, and a
point `p` among the three nearest points of `u`,
`w(u, p) ≤ κ (d_3(u) + d_3(p)) ≤ 3 κ d_3(u)`. -/
theorem excess_le_three_mul_third (hn : 4 ≤ n) (hds : ∀ u v, d u v = d v u)
    (hd0 : ∀ u v, 0 ≤ d u v) (htri : ∀ u v z, d u z ≤ d u v + d v z) {κ c : ℝ} (hκ : 0 ≤ κ)
    (hc : c ≤ 0) {u p : Fin n} (hp : p ∈ nearest d 3 u) :
    excess d (fun x => κ * third d x + c / 2) u p ≤ κ * (third d u + third d p) ∧
      κ * (third d u + third d p) ≤ 3 * κ * third d u := by
  refine ⟨excess_le_mul_third_add hd0 hκ hc u p, ?_⟩
  have := mul_le_mul_of_nonneg_left (third_le_two_mul_third hn hds hd0 htri hp) hκ
  linarith

/-- **Lemma 8.26(a) of the paper, inequality (8.17), for a finite point set.** With the nearest
points computed from the set (`sampleNear d`), the potentials `y(x) = κ d_3(x) + c/2` with
`κ ≥ 0` and `c ≤ 0`, and a point `p` among the three nearest points of `u`, the degree term
satisfies `M(u) ≤ w(u, p)/2 ≤ (3/2) κ d_3(u)`. This is `NearData.degTerm_le_of_mem_n3` for
`sampleNear d` and `τ = third d`. -/
theorem degTerm_le_sample (hn : 4 ≤ n) (hds : ∀ u v, d u v = d v u) (hd0 : ∀ u v, 0 ≤ d u v)
    (htri : ∀ u v z, d u z ≤ d u v + d v z) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0) {u p : Fin n}
    (hp : p ∈ nearest d 3 u) :
    (sampleNear d).degTerm (excess d (fun x => κ * third d x + c / 2)) u ≤
        (1 / 2) * excess d (fun x => κ * third d x + c / 2) u p ∧
      (1 / 2) * excess d (fun x => κ * third d x + c / 2) u p ≤ (3 / 2) * κ * third d u :=
  NearData.degTerm_le_of_mem_n3 (N := sampleNear d) hds hd0 htri (third_nonneg hd0)
    (fun _ _ hq => le_third hq) (fun x r h => (third_le_iff hn d x r).mpr h) hκ hc
    (card_nearest d (by omega) u) hp

/-- **Lemma 8.26(a) of the paper, the sum of the degree terms, for a finite point set.** With the
quantities of `degTerm_le_sample`, `0 ≤ ∑ x ∈ V_X, M(x) ≤ (3/2) κ ∑ x, d_3(x)`. This is
`NearData.sum_degTerm_le_mul_sum` for `sampleNear d` and `τ = third d`. -/
theorem sum_degTerm_le_sample (hn : 4 ≤ n) (hds : ∀ u v, d u v = d v u)
    (hd0 : ∀ u v, 0 ≤ d u v) (htri : ∀ u v z, d u z ≤ d u v + d v z) {κ c : ℝ} (hκ : 0 ≤ κ)
    (hc : c ≤ 0) :
    0 ≤ ∑ x ∈ (sampleNear d).nearFull,
        (sampleNear d).degTerm (excess d (fun x => κ * third d x + c / 2)) x ∧
      ∑ x ∈ (sampleNear d).nearFull,
        (sampleNear d).degTerm (excess d (fun x => κ * third d x + c / 2)) x ≤
        (3 / 2) * κ * ∑ x, third d x :=
  NearData.sum_degTerm_le_mul_sum (N := sampleNear d) hds hd0 htri (third_nonneg hd0)
    (fun _ _ hq => le_third hq) (fun x r h => (third_le_iff hn d x r).mpr h) hκ hc

end Sample

end TSPConstant
