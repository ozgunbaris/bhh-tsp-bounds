/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Triples

/-!
# Nearest points, the family `𝓕⁺` of triples and closed groups

The families of triples and of groups in Section 8 of the paper are defined by nearest points in
the whole point set (in the proof of the bound, the Poisson process), whereas a tour visits the
points of a finite set `X`, here `Fin n`. The structure `NearData` records what the tour
inequalities use about the nearest points of the points of `X`.

Definitions (paper, Sections 2, 8.2, 8.6 and 8.7):
* `N.IsClosedIn v S`: the two nearest points of `v` are the other two points of `S`;
* `N.famPlus`: the three-point sets with at least two closed vertices (the family `𝓕⁺_X`);
* `N.closedTriples`: the closed triples (Definition 2.2(d));
* `N.groups`: the closed groups (Definition 8.33);
* `N.nearFull`: the points whose three nearest points lie in `X` (the set `V_X`).

Results:
* `famPlus_link`: every triple of `𝓕⁺_X` has a pair in common with at most one other triple of
  `𝓕⁺_X` (Lemma 8.5(c)), which is the hypothesis of Lemma 8.1;
* `closedTriples_disjoint`: different closed triples have no common point (Lemma 2.3(a));
* `groups_disjoint`, `subset_group`: Lemma 8.34(a) and (c);
* `exists_assignment`: every triple of a subfamily of `𝓕⁺_X` receives a pair that is not a tour
  edge, with different pairs for different triples (Lemma 8.36), and with the property that the
  proof of Theorem 8.38 uses (`GoodPair.edge_of_far`).
-/

namespace TSPConstant

open Finset

variable {n : ℕ}

/-! ### Small finite sets -/

theorem three_le_card_of_distinct {S : Finset (Fin n)} {a b c : Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem h1, card_pair hbc]
  have := card_le_card hsub
  omega

theorem four_le_card_of_distinct {S : Finset (Fin n)} {a b c d : Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h1 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc, hbd]
  have h2 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab, hac, had]
  have hcard : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem h2, card_insert_of_notMem h1, card_pair hcd]
  have := card_le_card hsub
  omega

/-- A three-point set that contains two different points `a` and `b` has a third point. -/
theorem exists_third {S : Finset (Fin n)} (h3 : S.card = 3) {a b : Fin n} (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) : ∃ q ∈ S, q ≠ a ∧ q ≠ b ∧ S = {q, a, b} := by
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hc : ((S.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha, h3]
  obtain ⟨q, hq⟩ := card_eq_one.mp hc
  have hqmem : q ∈ (S.erase a).erase b := by
    rw [hq]
    exact mem_singleton_self q
  simp only [mem_erase] at hqmem
  obtain ⟨hqb, hqa, hqS⟩ := hqmem
  refine ⟨q, hqS, hqa, hqb, ?_⟩
  have hsub : ({q, a, b} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({q, a, b} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hqa, hqb]), card_pair hab]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- A four-point set consists of four different points. -/
theorem exists_four {G : Finset (Fin n)} (h4 : G.card = 4) :
    ∃ a b c d : Fin n, a ∈ G ∧ b ∈ G ∧ c ∈ G ∧ d ∈ G ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
      b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ : G.Nonempty := card_pos.mp (by omega)
  have h3 : (G.erase a).card = 3 := by rw [card_erase_of_mem ha, h4]
  obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := card_eq_three.mp h3
  have hb : b ∈ G.erase a := by rw [hbcd]; simp
  have hc : c ∈ G.erase a := by rw [hbcd]; simp
  have hd : d ∈ G.erase a := by rw [hbcd]; simp
  exact ⟨a, b, c, d, ha, mem_of_mem_erase hb, mem_of_mem_erase hc, mem_of_mem_erase hd,
    (ne_of_mem_erase hb).symm, (ne_of_mem_erase hc).symm, (ne_of_mem_erase hd).symm, hbc, hbd, hcd⟩

/-! ### Nearest-point data -/

/-- Data about the nearest points of the points of a finite set `X = Fin n` inside a larger set
`𝒳` (paper, Sections 8.2 and 8.6). For `x ∈ X`, `n2 x` and `n3 x` are the points of `X` among the
two and the three nearest points of `x` in `𝒳 \ {x}`, and `δ x p` is the distance from `x` to
`p`. A point of `X` among the two (three) nearest points of `x` is nearer to `x` than every other
point of `X`, which holds when all distances between points of `𝒳` are different. -/
structure NearData (n : ℕ) where
  /-- the distance from the first point to the second -/
  δ : Fin n → Fin n → ℝ
  /-- the points of `X` among the two nearest points -/
  n2 : Fin n → Finset (Fin n)
  /-- the points of `X` among the three nearest points -/
  n3 : Fin n → Finset (Fin n)
  notMem_n3 : ∀ x, x ∉ n3 x
  n2_subset_n3 : ∀ x, n2 x ⊆ n3 x
  card_n2_le : ∀ x, (n2 x).card ≤ 2
  lt_of_mem_n2 : ∀ x p z, p ∈ n2 x → z ∉ n2 x → z ≠ x → δ x p < δ x z
  lt_of_mem_n3 : ∀ x p z, p ∈ n3 x → z ∉ n3 x → z ≠ x → δ x p < δ x z

namespace NearData

variable (N : NearData n)

/-- The vertex `v` is closed in `S` when the two nearest points of `v` are the other points of
`S` (paper, Section 8.2). -/
def IsClosedIn (v : Fin n) (S : Finset (Fin n)) : Prop := S = insert v (N.n2 v)

instance (v : Fin n) (S : Finset (Fin n)) : Decidable (N.IsClosedIn v S) :=
  inferInstanceAs (Decidable (S = insert v (N.n2 v)))

/-- The family `𝓕⁺_X` (Definition 8.3): three-point sets with at least two closed vertices. -/
def famPlus : Finset (Finset (Fin n)) :=
  (univ.powersetCard 3).filter fun S =>
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ N.IsClosedIn a S ∧ N.IsClosedIn b S

/-- The closed triples (Definition 2.2(d)): three-point sets all of whose vertices are closed. -/
def closedTriples : Finset (Finset (Fin n)) :=
  (univ.powersetCard 3).filter fun S => ∀ v ∈ S, N.IsClosedIn v S

/-- The closed groups (Definition 8.33): four-point sets `G` such that the three nearest points
of every `x ∈ G` are the other points of `G`. -/
def groups : Finset (Finset (Fin n)) :=
  (univ.powersetCard 4).filter fun G => ∀ x ∈ G, N.n3 x = G.erase x

/-- The set `V_X` (Section 8.7): the points whose three nearest points lie in `X`. -/
def nearFull : Finset (Fin n) := univ.filter fun u => (N.n3 u).card = 3

variable {N}

theorem mem_famPlus {S : Finset (Fin n)} : S ∈ N.famPlus ↔
    S.card = 3 ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ N.IsClosedIn a S ∧ N.IsClosedIn b S := by
  simp only [famPlus, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem mem_closedTriples {S : Finset (Fin n)} :
    S ∈ N.closedTriples ↔ S.card = 3 ∧ ∀ v ∈ S, N.IsClosedIn v S := by
  simp only [closedTriples, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem mem_groups {G : Finset (Fin n)} :
    G ∈ N.groups ↔ G.card = 4 ∧ ∀ x ∈ G, N.n3 x = G.erase x := by
  simp only [groups, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem mem_nearFull {u : Fin n} : u ∈ N.nearFull ↔ (N.n3 u).card = 3 := by
  simp only [nearFull, mem_filter, mem_univ, true_and]

theorem notMem_n2 (x : Fin n) : x ∉ N.n2 x := fun h => N.notMem_n3 x (N.n2_subset_n3 x h)

theorem IsClosedIn.mem {v : Fin n} {S : Finset (Fin n)} (h : N.IsClosedIn v S) : v ∈ S := by
  unfold IsClosedIn at h
  rw [h]
  exact mem_insert_self v _

/-- A closed vertex determines its triple. -/
theorem IsClosedIn.eq {v : Fin n} {S S' : Finset (Fin n)} (h : N.IsClosedIn v S)
    (h' : N.IsClosedIn v S') : S = S' := by
  unfold IsClosedIn at h h'
  rw [h, h']

/-! ### The family `𝓕⁺` -/

/-- In a triple of `𝓕⁺`, if a vertex is not closed, every other vertex is closed. -/
theorem isClosedIn_of_not {S : Finset (Fin n)} (hS : S ∈ N.famPlus) {p q : Fin n} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) (hnp : ¬ N.IsClosedIn p S) : N.IsClosedIn q S := by
  obtain ⟨h3, a, ha, b, hb, hab, hca, hcb⟩ := mem_famPlus.mp hS
  by_contra hnq
  have hap : p ≠ a := fun h => hnp (by rw [h]; exact hca)
  have hbp : p ≠ b := fun h => hnp (by rw [h]; exact hcb)
  have haq : q ≠ a := fun h => hnq (by rw [h]; exact hca)
  have hbq : q ≠ b := fun h => hnq (by rw [h]; exact hcb)
  have := four_le_card_of_distinct hp hq ha hb hpq hap hbp haq hbq hab
  omega

/-- Every pair of a triple of `𝓕⁺` contains a closed vertex. -/
theorem isClosedIn_or {S : Finset (Fin n)} (hS : S ∈ N.famPlus) {p q : Fin n} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) : N.IsClosedIn p S ∨ N.IsClosedIn q S := by
  by_cases h : N.IsClosedIn p S
  · exact Or.inl h
  · exact Or.inr (isClosedIn_of_not hS hp hq hpq h)

/-- Two different triples of `𝓕⁺` with a common pair (proof of Lemma 8.5): some common vertex is
not closed in the first triple and is closed in the second. -/
theorem exists_open_of_link {S S' : Finset (Fin n)} (hS : S ∈ N.famPlus) (hS' : S' ∈ N.famPlus)
    (hne : S ≠ S') (hint : 2 ≤ (S ∩ S').card) :
    ∃ q ∈ S ∩ S', ¬ N.IsClosedIn q S ∧ N.IsClosedIn q S' := by
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (S ∩ S').card)
  rw [mem_inter] at hp hq
  rcases isClosedIn_or hS hp.1 hq.1 hpq with hc | hc
  · have hnp' : ¬ N.IsClosedIn p S' := fun h => hne (hc.eq h)
    have hcq' := isClosedIn_of_not hS' hp.2 hq.2 hpq hnp'
    exact ⟨q, mem_inter.mpr hq, fun h => hne (h.eq hcq'), hcq'⟩
  · have hnq' : ¬ N.IsClosedIn q S' := fun h => hne (hc.eq h)
    have hcp' := isClosedIn_of_not hS' hq.2 hp.2 hpq.symm hnq'
    exact ⟨p, mem_inter.mpr hp, fun h => hne (h.eq hcp'), hcp'⟩

/-- **Lemma 8.5(c) of the paper.** Every triple of `𝓕⁺_X` has a pair in common with at most one
other triple of `𝓕⁺_X`. This is the hypothesis of Lemma 8.1 (`tourLen_ge_of_linked_triples`). -/
theorem famPlus_link : ∀ S ∈ N.famPlus, ∀ S' ∈ N.famPlus, ∀ S'' ∈ N.famPlus, S' ≠ S → S'' ≠ S →
    2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'' := by
  intro S hS S' hS' S'' hS'' h1 h2 hi1 hi2
  obtain ⟨q, hq, hnq, hcq⟩ := exists_open_of_link hS hS' (Ne.symm h1) hi1
  obtain ⟨q', hq', hnq', hcq'⟩ := exists_open_of_link hS hS'' (Ne.symm h2) hi2
  have hqq : q = q' := by
    by_contra hne
    exact hnq' (isClosedIn_of_not hS (mem_inter.mp hq).1 (mem_inter.mp hq').1 hne hnq)
  subst hqq
  exact hcq.eq hcq'

theorem closedTriples_subset_famPlus : N.closedTriples ⊆ N.famPlus := by
  intro S hS
  obtain ⟨h3, hall⟩ := mem_closedTriples.mp hS
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
  exact mem_famPlus.mpr ⟨h3, a, ha, b, hb, hab, hall a ha, hall b hb⟩

/-- **Lemma 2.3(a) of the paper.** Different closed triples have no common point. -/
theorem closedTriples_disjoint {S S' : Finset (Fin n)} (hS : S ∈ N.closedTriples)
    (hS' : S' ∈ N.closedTriples) (hne : S ≠ S') : Disjoint S S' := by
  rw [disjoint_left]
  intro v hv hv'
  exact hne (((mem_closedTriples.mp hS).2 v hv).eq ((mem_closedTriples.mp hS').2 v hv'))

/-! ### Closed groups -/

/-- **Lemma 8.34(a) of the paper, first part.** A closed group consists of each of its points and
the three nearest points of that point. -/
theorem eq_insert_n3 {G : Finset (Fin n)} (hG : G ∈ N.groups) {x : Fin n} (hx : x ∈ G) :
    G = insert x (N.n3 x) := by
  rw [(mem_groups.mp hG).2 x hx, insert_erase hx]

/-- A point lies in at most one closed group. -/
theorem eq_of_mem_groups {G G' : Finset (Fin n)} (hG : G ∈ N.groups) (hG' : G' ∈ N.groups)
    {x : Fin n} (hx : x ∈ G) (hx' : x ∈ G') : G = G' :=
  (eq_insert_n3 hG hx).trans (eq_insert_n3 hG' hx').symm

/-- **Lemma 8.34(a) of the paper, second part.** Different closed groups have no common point. -/
theorem groups_disjoint {G G' : Finset (Fin n)} (hG : G ∈ N.groups) (hG' : G' ∈ N.groups)
    (hne : G ≠ G') : Disjoint G G' := by
  rw [disjoint_left]
  intro x hx hx'
  exact hne (eq_of_mem_groups hG hG' hx hx')

/-- The points of a closed group belong to `V_X`. -/
theorem mem_nearFull_of_mem_group {G : Finset (Fin n)} (hG : G ∈ N.groups) {x : Fin n}
    (hx : x ∈ G) : x ∈ N.nearFull := by
  rw [mem_nearFull, (mem_groups.mp hG).2 x hx, card_erase_of_mem hx, (mem_groups.mp hG).1]

/-- **Lemma 8.34(c) of the paper, first clause.** A triple in which a point of a closed group is
closed lies in the group. -/
theorem subset_group_of_isClosedIn {S G : Finset (Fin n)} (hG : G ∈ N.groups) {v : Fin n}
    (hv : v ∈ G) (hc : N.IsClosedIn v S) : S ⊆ G := by
  unfold IsClosedIn at hc
  rw [hc, eq_insert_n3 hG hv]
  exact insert_subset_insert v (N.n2_subset_n3 v)

/-- **Lemma 8.34(c) of the paper, second clause.** A triple of `𝓕⁺_X` with two points in a closed
group lies in the group. -/
theorem subset_group {S G : Finset (Fin n)} (hS : S ∈ N.famPlus) (hG : G ∈ N.groups)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (haG : a ∈ G) (hbG : b ∈ G) :
    S ⊆ G := by
  have key : ∀ v ∈ G, N.IsClosedIn v S → S ⊆ G := fun v hv hc =>
    subset_group_of_isClosedIn hG hv hc
  rcases isClosedIn_or hS ha hb hab with h | h
  · exact key a haG h
  · exact key b hbG h

/-! ### The pair of a triple outside the tour (Lemma 8.36) -/

variable (N) in
/-- The rule of Lemma 8.36 for the pair `z` that a triple `S` receives: `z` is a pair of `S` that
is not an edge (of the relation `E`, the tour edges), and when a vertex `q` of `S` is not closed
and the vertex `m` is strictly nearer to `q` than the third vertex `f`, the pair `{q, m}` is
chosen only if `{q, f}` and `{m, f}` are edges.

For a triple of `𝓕⁺_X` these are exactly the pairs that the rule of the paper may choose: in a
triple that is not closed, `q` is the open vertex, `m` the near vertex `b` and `f` the far vertex,
so `z ∉ E`, and `z = {q, b}` only when both reserved pairs `{q, f}` and `{b, f}` lie in `E`; in a
closed triple every pair is reserved and both rules require only `z ∉ E`. The hypotheses "no
triangle and no cycle through four points" on `E` are the paper's hypothesis "at most two of the
three pairs of every three-point set and at most three of the six pairs of every four-point set",
because four edges among four points contain a cycle through three or four points. -/
def GoodPair (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (z : Sym2 (Fin n)) : Prop :=
  (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ z = s(a, b) ∧ ¬ E a b) ∧
  ∀ q ∈ S, ∀ f ∈ S, ∀ m ∈ S, q ≠ f → q ≠ m → f ≠ m → ¬ N.IsClosedIn q S →
    N.δ q m < N.δ q f → z = s(q, m) → E q f ∧ E m f

/-- A triple with the closed vertices `f` and `m` and the third vertex `q`, where `m` is at most as
far from `q` as `f`, has a pair by the rule. -/
theorem exists_goodPair_of_open {E : Fin n → Fin n → Prop} (hEs : ∀ u v, E u v → E v u)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    {q f m : Fin n} (hqf : q ≠ f) (hqm : q ≠ m) (hfm : f ≠ m)
    (hf : N.IsClosedIn f {q, f, m}) (hm : N.IsClosedIn m {q, f, m})
    (hle : N.δ q m ≤ N.δ q f) :
    ∃ z, N.GoodPair E {q, f, m} z := by
  have mq : q ∈ ({q, f, m} : Finset (Fin n)) := by simp
  have mf : f ∈ ({q, f, m} : Finset (Fin n)) := by simp
  have mm : m ∈ ({q, f, m} : Finset (Fin n)) := by simp
  -- a labelling as in the rule is `(q, f, m)`
  have hlab : ∀ q' ∈ ({q, f, m} : Finset (Fin n)), ∀ f' ∈ ({q, f, m} : Finset (Fin n)),
      ∀ m' ∈ ({q, f, m} : Finset (Fin n)), q' ≠ f' → q' ≠ m' → f' ≠ m' →
      ¬ N.IsClosedIn q' {q, f, m} → N.δ q' m' < N.δ q' f' → q' = q ∧ f' = f ∧ m' = m := by
    intro q' hq' f' hf' m' hm' h1 h2 h3 hc hlt
    simp only [mem_insert, mem_singleton] at hq' hf' hm'
    have hq'q : q' = q := by
      rcases hq' with h | h | h
      · exact h
      · exact (hc (by rw [h]; exact hf)).elim
      · exact (hc (by rw [h]; exact hm)).elim
    rw [hq'q] at h1 h2 hlt
    refine ⟨hq'q, ?_⟩
    rcases hf' with h | h | h
    · exact absurd h.symm h1
    · rcases hm' with h' | h' | h'
      · exact absurd h'.symm h2
      · exact absurd (h.trans h'.symm) h3
      · exact ⟨h, h'⟩
    · rcases hm' with h' | h' | h'
      · exact absurd h'.symm h2
      · rw [h, h'] at hlt
        exact absurd hlt (not_lt.mpr hle)
      · exact absurd (h.trans h'.symm) h3
  by_cases h1 : E q f
  · by_cases h2 : E m f
    · refine ⟨s(q, m), ⟨q, mq, m, mm, hqm, rfl,
        fun h3 => htri q f m hqf hqm hfm h1 (hEs _ _ h2) (hEs _ _ h3)⟩, ?_⟩
      intro q' hq' f' hf' m' hm' a1 a2 a3 hc hlt _
      obtain ⟨e1, e2, e3⟩ := hlab q' hq' f' hf' m' hm' a1 a2 a3 hc hlt
      rw [e1, e2, e3]
      exact ⟨h1, h2⟩
    · refine ⟨s(m, f), ⟨m, mm, f, mf, hfm.symm, rfl, h2⟩, ?_⟩
      intro q' hq' f' hf' m' hm' a1 a2 a3 hc hlt hz
      obtain ⟨e1, -, e3⟩ := hlab q' hq' f' hf' m' hm' a1 a2 a3 hc hlt
      rw [e1, e3] at hz
      exfalso
      rcases Sym2.eq_iff.mp hz with ⟨e4, -⟩ | ⟨-, e5⟩
      · exact hqm e4.symm
      · exact hqf e5.symm
  · refine ⟨s(q, f), ⟨q, mq, f, mf, hqf, rfl, h1⟩, ?_⟩
    intro q' hq' f' hf' m' hm' a1 a2 a3 hc hlt hz
    obtain ⟨e1, -, e3⟩ := hlab q' hq' f' hf' m' hm' a1 a2 a3 hc hlt
    rw [e1, e3] at hz
    exfalso
    rcases Sym2.eq_iff.mp hz with ⟨-, e5⟩ | ⟨e4, -⟩
    · exact hfm e5
    · exact hqm e4

/-- Every triple of `𝓕⁺_X` has a pair by the rule of Lemma 8.36. -/
theorem exists_goodPair {E : Fin n → Fin n → Prop} (hEs : ∀ u v, E u v → E v u)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    {S : Finset (Fin n)} (hS : S ∈ N.famPlus) : ∃ z, N.GoodPair E S z := by
  obtain ⟨h3, a, ha, b, hb, hab, hca, hcb⟩ := mem_famPlus.mp hS
  obtain ⟨q, hqS, hqa, hqb, hSeq⟩ := exists_third h3 ha hb hab
  by_cases hq : N.IsClosedIn q S
  · -- a closed triple: any pair that is not an edge
    have hall : ∀ v ∈ S, N.IsClosedIn v S := by
      intro v hv
      rw [hSeq] at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h
      · rw [h]; exact hq
      · rw [h]; exact hca
      · rw [h]; exact hcb
    have hpair : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ E u v := by
      by_cases e1 : E q a
      · by_cases e2 : E a b
        · exact ⟨b, hb, q, hqS, hqb.symm, fun e3 => htri q a b hqa hqb hab e1 e2 e3⟩
        · exact ⟨a, ha, b, hb, hab, e2⟩
      · exact ⟨q, hqS, a, ha, hqa, e1⟩
    obtain ⟨u, hu, v, hv, huv, he⟩ := hpair
    refine ⟨s(u, v), ⟨u, hu, v, hv, huv, rfl, he⟩, ?_⟩
    intro q' hq' _ _ _ _ _ _ _ hc _ _
    exact absurd (hall q' hq') hc
  · rcases le_total (N.δ q a) (N.δ q b) with hle | hle
    · have hSeq' : S = {q, b, a} := by rw [hSeq, pair_comm]
      rw [hSeq'] at hca hcb ⊢
      exact exists_goodPair_of_open hEs htri hqb hqa hab.symm hcb hca hle
    · rw [hSeq] at hca hcb ⊢
      exact exists_goodPair_of_open hEs htri hqa hqb hab hca hcb hle

/-- Two different triples of `𝓕⁺_X` do not receive the same pair by the rule (proof of
Lemma 8.36): otherwise the four other pairs of the two triples are edges and form a cycle through
four points. -/
theorem goodPair_inj {E : Fin n → Fin n → Prop} (hEs : ∀ u v, E u v → E v u)
    (hC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      E a b → E b c → E c d → E d a → False)
    {S S' : Finset (Fin n)} (hS : S ∈ N.famPlus) (hS' : S' ∈ N.famPlus) {z : Sym2 (Fin n)}
    (hz : N.GoodPair E S z) (hz' : N.GoodPair E S' z) : S = S' := by
  by_contra hne
  obtain ⟨⟨a, ha, b, hb, hab, hzab, -⟩, hrule⟩ := hz
  obtain ⟨⟨a', ha', b', hb', -, hzab', -⟩, hrule'⟩ := hz'
  have h3 := (mem_famPlus.mp hS).1
  have h3' := (mem_famPlus.mp hS').1
  have habS' : a ∈ S' ∧ b ∈ S' := by
    rw [hzab] at hzab'
    rcases Sym2.eq_iff.mp hzab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ ha', e2 ▸ hb'⟩
    · exact ⟨e1 ▸ hb', e2 ▸ ha'⟩
  have hint : 2 ≤ (S ∩ S').card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ S ∩ S' := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨ha, habS'.1⟩
      · exact mem_inter.mpr ⟨hb, habS'.2⟩
    have := card_le_card hsub
    rw [card_pair hab] at this
    exact this
  -- a point of `S` outside `{p, q}` lies outside `S'`
  have hout : ∀ x ∈ S, x ∈ S' → ∀ p ∈ S ∩ S', ∀ q ∈ S ∩ S', p ≠ q → x = p ∨ x = q := by
    intro x hx hx' p hp q hq hpq
    by_contra hcon
    rw [not_or] at hcon
    have h4 := three_le_card_of_distinct (mem_inter.mpr ⟨hx, hx'⟩) hp hq hcon.1 hcon.2 hpq
    have hsub : S ∩ S' ⊆ S := inter_subset_left
    have e1 : S ∩ S' = S := eq_of_subset_of_card_le hsub (by omega)
    have e2 : S ∩ S' = S' := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  obtain ⟨q, hq, hnq, hcq⟩ := exists_open_of_link hS hS' hne hint
  obtain ⟨p, hp, hnp, hcp⟩ := exists_open_of_link hS' hS (Ne.symm hne) (by rwa [inter_comm])
  rw [inter_comm] at hp
  have hpq : p ≠ q := fun h => hnp (h ▸ hcq)
  -- the third points
  obtain ⟨s, hsS, hsq, hsp, -⟩ := exists_third h3 (mem_inter.mp hq).1 (mem_inter.mp hp).1 hpq.symm
  obtain ⟨s', hs'S', hs'q, hs'p, -⟩ :=
    exists_third h3' (mem_inter.mp hq).2 (mem_inter.mp hp).2 hpq.symm
  have hsS' : s ∉ S' := fun h => by
    rcases hout s hsS h p hp q hq hpq with h' | h'
    · exact hsp h'
    · exact hsq h'
  have hs'S : s' ∉ S := fun h => by
    rcases hout s' h hs'S' p hp q hq hpq with h' | h'
    · exact hs'p h'
    · exact hs'q h'
  have hss' : s ≠ s' := fun h => hsS' (h ▸ hs'S')
  -- the common pair is `{q, p}`
  have hzqp : z = s(q, p) := by
    have hab' : (a = q ∨ a = p) ∧ (b = q ∨ b = p) := by
      constructor
      · rcases hout a ha habS'.1 p hp q hq hpq with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rcases hout b hb habS'.2 p hp q hq hpq with h | h
        · exact Or.inr h
        · exact Or.inl h
    rcases hab' with ⟨ha1 | ha1, hb1 | hb1⟩
    · exact absurd (ha1.trans hb1.symm) hab
    · rw [hzab, ha1, hb1]
    · rw [hzab, ha1, hb1, Sym2.eq_swap]
    · exact absurd (ha1.trans hb1.symm) hab
  -- in `S`, the vertex `q` is not closed, and `p` is nearer to `q` than `s`
  have hpn2 : p ∈ N.n2 q := by
    have := (mem_inter.mp hp).2
    unfold IsClosedIn at hcq
    rw [hcq, mem_insert] at this
    exact this.resolve_left hpq
  have hsn2 : s ∉ N.n2 q := by
    intro h
    apply hsS'
    unfold IsClosedIn at hcq
    rw [hcq]
    exact mem_insert_of_mem h
  have hlt := N.lt_of_mem_n2 q p s hpn2 hsn2 hsq
  obtain ⟨e1, e2⟩ := hrule q (mem_inter.mp hq).1 s hsS p (mem_inter.mp hp).1 (Ne.symm hsq)
    hpq.symm hsp hnq hlt hzqp
  -- in `S'`, the vertex `p` is not closed, and `q` is nearer to `p` than `s'`
  have hqn2 : q ∈ N.n2 p := by
    have := (mem_inter.mp hq).1
    unfold IsClosedIn at hcp
    rw [hcp, mem_insert] at this
    exact this.resolve_left hpq.symm
  have hs'n2 : s' ∉ N.n2 p := by
    intro h
    apply hs'S
    unfold IsClosedIn at hcp
    rw [hcp]
    exact mem_insert_of_mem h
  have hlt' := N.lt_of_mem_n2 p q s' hqn2 hs'n2 hs'p
  obtain ⟨e3, e4⟩ := hrule' p (mem_inter.mp hp).2 s' hs'S' q (mem_inter.mp hq).2 (Ne.symm hs'p)
    hpq hs'q hnp hlt' (by rw [hzqp, Sym2.eq_swap])
  exact hC4 s q s' p hsq hss' hsp (Ne.symm hs'q) hpq.symm hs'p (hEs _ _ e1) e4 (hEs _ _ e3) e2

/-- **Lemma 8.36 of the paper.** For a subfamily `𝒮` of `𝓕⁺_X` and a symmetric relation `E` without
triangles and without cycles through four points (the tour edges), every triple of `𝒮` receives
a pair by the rule `GoodPair`, and different triples receive different pairs. -/
theorem exists_assignment (hn : 0 < n) {E : Fin n → Fin n → Prop} (hEs : ∀ u v, E u v → E v u)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    (hC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      E a b → E b c → E c d → E d a → False)
    (𝒮 : Finset (Finset (Fin n))) (h𝒮 : 𝒮 ⊆ N.famPlus) :
    ∃ eS : Finset (Fin n) → Sym2 (Fin n), (∀ S ∈ 𝒮, N.GoodPair E S (eS S)) ∧
      ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, eS S = eS S' → S = S' := by
  have : Nonempty (Sym2 (Fin n)) := ⟨s(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have h : ∀ S ∈ 𝒮, ∃ z, N.GoodPair E S z := fun S hS => exists_goodPair hEs htri (h𝒮 hS)
  choose! eS heS using h
  refine ⟨eS, heS, fun S hS S' hS' heq => ?_⟩
  exact goodPair_inj hEs hC4 (h𝒮 hS) (h𝒮 hS') (heS S hS) (heq ▸ heS S' hS')

/-- The property of the chosen pairs that the proof of Theorem 8.38 uses: if the pair of `S` is
`{u, p}`, the point `p` is among the three nearest points of `u` and the third vertex `p'` is not,
then `{u, p'}` is an edge. -/
theorem GoodPair.edge_of_far {E : Fin n → Fin n → Prop} {S : Finset (Fin n)} {z : Sym2 (Fin n)}
    (hz : N.GoodPair E S z) {u p p' : Fin n} (hu : u ∈ S) (hp : p ∈ S) (hp' : p' ∈ S)
    (hup : u ≠ p) (hup' : u ≠ p') (hpp' : p ≠ p') (hzu : z = s(u, p)) (hpn : p ∈ N.n3 u)
    (hp'n : p' ∉ N.n3 u) : E u p' := by
  have hnc : ¬ N.IsClosedIn u S := by
    intro hc
    unfold IsClosedIn at hc
    have : p' ∈ insert u (N.n2 u) := hc ▸ hp'
    rw [mem_insert] at this
    rcases this with h | h
    · exact hup' h.symm
    · exact hp'n (N.n2_subset_n3 u h)
  exact (hz.2 u hu p' hp' p hp hup' hup (Ne.symm hpp') hnc
    (N.lt_of_mem_n3 u p p' hpn hp'n (Ne.symm hup')) hzu).1

end NearData

end TSPConstant
