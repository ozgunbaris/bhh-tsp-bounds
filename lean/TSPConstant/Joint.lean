/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Families

/-!
# Degree terms, closed groups of four and Theorem 8.38

For a function `w ≥ 0` on the pairs of `X` and a tour through at least five points, Theorem 8.38
of the paper bounds the sum of `w` over the pairs that are not tour edges from below by
`∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - M(G)) + ∑ u ∈ V_X, M(u)`.

The theorem is proved here for any symmetric relation `E` (the tour edges) in which every point
has at most two neighbours and there is no triangle and no cycle through four points
(`joint_abstract`); `Combined.lean` applies it to tours.

Definitions:
* `minPair w S`: the term `γ_S`, the smallest value of `w` on the pairs of `S` (Definition 8.6);
* `N.degTerm w u`: the degree term `M(u)` (Definition 8.25);
* `pathMin w G`: the number `Δ(G)`, the smallest sum of `w` along a path through `G`
  (Lemma 8.35).
-/

namespace TSPConstant

open Finset

variable {n : ℕ}

/-! ### Minima over finite sets -/

/-- The smallest value of `f` on `s`, and `0` when `s` is empty. -/
noncomputable def minOn {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  if h : s.Nonempty then s.inf' h f else 0

theorem minOn_le {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    minOn s f ≤ f a := by
  unfold minOn
  split_ifs with h
  · exact (inf'_le_iff h).mpr ⟨a, ha, le_rfl⟩
  · exact absurd ⟨a, ha⟩ h

theorem minOn_nonneg {α : Type*} {s : Finset α} {f : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ minOn s f := by
  unfold minOn
  split_ifs with h
  · exact (le_inf'_iff h f).mpr hf
  · exact le_rfl

/-- The term `γ_S` of a triple (Definition 8.6): the smallest value of `w` on the pairs of `S`. -/
noncomputable def minPair (w : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  minOn S.offDiag fun p => w p.1 p.2

theorem minPair_le {w : Fin n → Fin n → ℝ} {S : Finset (Fin n)} {p : Fin n × Fin n}
    (hp : p ∈ S.offDiag) : minPair w S ≤ w p.1 p.2 := by
  unfold minPair
  exact minOn_le hp

theorem minPair_nonneg {w : Fin n → Fin n → ℝ} (hw : ∀ u v, 0 ≤ w u v) (S : Finset (Fin n)) :
    0 ≤ minPair w S :=
  minOn_nonneg fun p _ => hw p.1 p.2

/-- For the excess, `minPair` is the term `minExcess` of `Triples.lean`. -/
theorem minPair_excess (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (S : Finset (Fin n)) :
    minPair (excess d y) S = minExcess d y S := rfl

/-! ### Degree terms -/

namespace NearData

variable (N : NearData n)

/-- The degree term `M(u)` (Definition 8.25): half the positive part of the smallest difference
`w u p - w p p'` over two different points `p, p'` among the three nearest points of `u`. -/
noncomputable def degTerm (w : Fin n → Fin n → ℝ) (u : Fin n) : ℝ :=
  (1 / 2) * max (minOn (N.n3 u).offDiag fun p => w u p.1 - w p.1 p.2) 0

variable {N}

theorem ne_of_mem_n3 {x p : Fin n} (h : p ∈ N.n3 x) : x ≠ p := by
  rintro rfl
  exact N.notMem_n3 x h

theorem degTerm_nonneg (w : Fin n → Fin n → ℝ) (u : Fin n) : 0 ≤ N.degTerm w u := by
  unfold degTerm
  have := le_max_right (minOn (N.n3 u).offDiag fun p => w u p.1 - w p.1 p.2) 0
  linarith

/-- Inequality (8.24) of the paper: for different `p, p'` among the three nearest points of `u` and
a number `g` that is at most `w u p` and at most `w p p'` (for instance `γ_S` for
`S = {u, p, p'}`), `2 M(u) ≤ w u p - g`. -/
theorem two_mul_degTerm_le {w : Fin n → Fin n → ℝ} {u p p' : Fin n} (hp : p ∈ N.n3 u)
    (hp' : p' ∈ N.n3 u) (hpp : p ≠ p') {g : ℝ} (hg1 : g ≤ w u p) (hg2 : g ≤ w p p') :
    2 * N.degTerm w u ≤ w u p - g := by
  unfold degTerm
  have hmin : minOn (N.n3 u).offDiag (fun q => w u q.1 - w q.1 q.2) ≤ w u p - w p p' :=
    minOn_le (a := (p, p')) (mem_offDiag.mpr ⟨hp, hp', hpp⟩)
  have hmax : max (minOn (N.n3 u).offDiag fun q => w u q.1 - w q.1 q.2) 0 ≤ w u p - g :=
    max_le (by linarith) (by linarith)
  linarith

/-- `2 M(u) ≤ w u p` for each of the three nearest points `p` of `u`. -/
theorem two_mul_degTerm_le_of_mem {w : Fin n → Fin n → ℝ} (hw : ∀ a b, 0 ≤ w a b) {u p : Fin n}
    (hp : p ∈ N.n3 u) (hcard : (N.n3 u).card = 3) : 2 * N.degTerm w u ≤ w u p := by
  obtain ⟨p', hp', hne⟩ := exists_mem_ne (by omega : 1 < (N.n3 u).card) p
  have := two_mul_degTerm_le hp hp' (Ne.symm hne) (hw u p) (hw p p')
  linarith

end NearData

/-! ### Paths through four points -/

/-- The paths through a set `G`: the ordered quadruples of different points of `G`. -/
def paths4 (G : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  (G ×ˢ G ×ˢ G ×ˢ G).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

/-- The number `Δ(G)` of Lemma 8.35: the smallest sum of `w` over the three pairs of a path
through `G`. -/
noncomputable def pathMin (w : Fin n → Fin n → ℝ) (G : Finset (Fin n)) : ℝ :=
  minOn (paths4 G) fun t => w t.1 t.2.1 + w t.2.1 t.2.2.1 + w t.2.2.1 t.2.2.2

theorem pathMin_le {w : Fin n → Fin n → ℝ} {G : Finset (Fin n)} {a b c d : Fin n} (ha : a ∈ G)
    (hb : b ∈ G) (hc : c ∈ G) (hd : d ∈ G) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : pathMin w G ≤ w a b + w b c + w c d := by
  unfold pathMin
  exact minOn_le (a := (a, b, c, d))
    (mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, mem_product.mpr ⟨hc, hd⟩⟩⟩,
      hab, hac, had, hbc, hbd, hcd⟩)

/-- A finite check on the four points `0, 1, 2, 3`: if no point is joined to the three others and
there is no triangle and no cycle through all four points, then some path through the four points
uses no edge. The six arguments say which pairs are edges; the twelve disjuncts are the twelve
paths. -/
theorem path4_bool : ∀ b01 b02 b03 b12 b13 b23 : Bool,
    (b01 && (b02 && b03)) = false → (b01 && (b12 && b13)) = false →
    (b02 && (b12 && b23)) = false → (b03 && (b13 && b23)) = false →
    (b01 && (b12 && b02)) = false → (b01 && (b13 && b03)) = false →
    (b02 && (b23 && b03)) = false → (b12 && (b23 && b13)) = false →
    (b01 && (b12 && (b23 && b03))) = false → (b01 && (b13 && (b23 && b02))) = false →
    (b02 && (b12 && (b13 && b03))) = false →
    ((!b01 && (!b12 && !b23)) || ((!b01 && (!b13 && !b23)) || ((!b02 && (!b12 && !b13)) ||
    ((!b02 && (!b23 && !b13)) || ((!b03 && (!b13 && !b12)) || ((!b03 && (!b23 && !b12)) ||
    ((!b01 && (!b02 && !b23)) || ((!b01 && (!b03 && !b23)) || ((!b02 && (!b01 && !b13)) ||
    ((!b02 && (!b03 && !b13)) || ((!b03 && (!b01 && !b12)) ||
    (!b03 && (!b02 && !b12))))))))))))) = true := by
  decide

/-- Lemma 8.35 and Part A of the proof of Theorem 8.38: a four-point set `G` has a path through
its points that uses no edge of `E`. -/
theorem exists_path_avoiding {E : Fin n → Fin n → Prop} [DecidableRel E]
    (hEs : ∀ u v, E u v → E v u) (hdeg : ∀ u, (univ.filter (E u)).card ≤ 2)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    (hC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      E a b → E b c → E c d → E d a → False)
    {G : Finset (Fin n)} (hG : G.card = 4) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ¬ E a b ∧ ¬ E b c ∧ ¬ E c d := by
  obtain ⟨g0, g1, g2, g3, m0, m1, m2, m3, h01, h02, h03, h12, h13, h23⟩ := exists_four hG
  have nE : ∀ {a b : Fin n}, ¬ E a b → ¬ E b a := fun h h' => h (hEs _ _ h')
  have deg3 : ∀ u a b c, a ≠ b → a ≠ c → b ≠ c → E u a → E u b → E u c → False := by
    intro u a b c hab hac hbc ha hb hc
    have := three_le_card_of_distinct (S := univ.filter (E u)) (mem_filter.mpr ⟨mem_univ _, ha⟩)
      (mem_filter.mpr ⟨mem_univ _, hb⟩) (mem_filter.mpr ⟨mem_univ _, hc⟩) hab hac hbc
    have := hdeg u
    omega
  have key := path4_bool (decide (E g0 g1)) (decide (E g0 g2)) (decide (E g0 g3))
    (decide (E g1 g2)) (decide (E g1 g3)) (decide (E g2 g3))
  simp only [Bool.and_eq_false_iff, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at key
  -- the eleven conditions
  have c1 := deg3 g0 g1 g2 g3 h12 h13 h23
  have c2 := deg3 g1 g0 g2 g3 h02 h03 h23
  have c3 := deg3 g2 g0 g1 g3 h01 h03 h13
  have c4 := deg3 g3 g0 g1 g2 h01 h02 h12
  have t1 := htri g0 g1 g2 h01 h02 h12
  have t2 := htri g0 g1 g3 h01 h03 h13
  have t3 := htri g0 g2 g3 h02 h03 h23
  have t4 := htri g1 g2 g3 h12 h13 h23
  have q1 := hC4 g0 g1 g2 g3 h01 h02 h03 h12 h13 h23
  have q2 := hC4 g0 g1 g3 g2 h01 h03 h02 h13 h12 h23.symm
  have q3 := hC4 g0 g2 g1 g3 h02 h01 h03 h12.symm h23 h13
  have path := key
    (by by_contra h; push Not at h; exact c1 h.1 h.2.1 h.2.2)
    (by by_contra h; push Not at h; exact c2 (hEs _ _ h.1) h.2.1 h.2.2)
    (by by_contra h; push Not at h; exact c3 (hEs _ _ h.1) (hEs _ _ h.2.1) h.2.2)
    (by by_contra h; push Not at h; exact c4 (hEs _ _ h.1) (hEs _ _ h.2.1) (hEs _ _ h.2.2))
    (by by_contra h; push Not at h; exact t1 h.1 h.2.1 (hEs _ _ h.2.2))
    (by by_contra h; push Not at h; exact t2 h.1 h.2.1 (hEs _ _ h.2.2))
    (by by_contra h; push Not at h; exact t3 h.1 h.2.1 (hEs _ _ h.2.2))
    (by by_contra h; push Not at h; exact t4 h.1 h.2.1 (hEs _ _ h.2.2))
    (by by_contra h; push Not at h; exact q1 h.1 h.2.1 h.2.2.1 (hEs _ _ h.2.2.2))
    (by by_contra h; push Not at h; exact q2 h.1 h.2.1 (hEs _ _ h.2.2.1) (hEs _ _ h.2.2.2))
    (by by_contra h; push Not at h; exact q3 h.1 (hEs _ _ h.2.1) h.2.2.1 (hEs _ _ h.2.2.2))
  rcases path with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩
  · exact ⟨g0, m0, g1, m1, g2, m2, g3, m3, h01, h02, h03, h12, h13, h23, e1, e2, e3⟩
  · exact ⟨g0, m0, g1, m1, g3, m3, g2, m2, h01, h03, h02, h13, h12, h23.symm, e1, e2, nE e3⟩
  · exact ⟨g0, m0, g2, m2, g1, m1, g3, m3, h02, h01, h03, h12.symm, h23, h13, e1, nE e2, e3⟩
  · exact ⟨g0, m0, g2, m2, g3, m3, g1, m1, h02, h03, h01, h23, h12.symm, h13.symm, e1, e2, nE e3⟩
  · exact ⟨g0, m0, g3, m3, g1, m1, g2, m2, h03, h01, h02, h13.symm, h23.symm, h12, e1, nE e2, e3⟩
  · exact ⟨g0, m0, g3, m3, g2, m2, g1, m1, h03, h02, h01, h23.symm, h13.symm, h12.symm, e1,
      nE e2, nE e3⟩
  · exact ⟨g1, m1, g0, m0, g2, m2, g3, m3, h01.symm, h12, h13, h02, h03, h23, nE e1, e2, e3⟩
  · exact ⟨g1, m1, g0, m0, g3, m3, g2, m2, h01.symm, h13, h12, h03, h02, h23.symm, nE e1, e2,
      nE e3⟩
  · exact ⟨g2, m2, g0, m0, g1, m1, g3, m3, h02.symm, h12.symm, h23, h01, h03, h13, nE e1, e2, e3⟩
  · exact ⟨g2, m2, g0, m0, g3, m3, g1, m1, h02.symm, h23, h12.symm, h03, h01, h13.symm, nE e1,
      e2, nE e3⟩
  · exact ⟨g3, m3, g0, m0, g1, m1, g2, m2, h03.symm, h13.symm, h23.symm, h01, h02, h12, nE e1,
      e2, e3⟩
  · exact ⟨g3, m3, g0, m0, g2, m2, g1, m1, h03.symm, h23.symm, h13.symm, h02, h01, h12.symm,
      nE e1, e2, nE e3⟩

/-- Part A of the proof of Theorem 8.38: the pairs of a four-point set `G` that are not edges
carry at least `Δ(G)` (each unordered pair is counted twice in the sum over ordered pairs). -/
theorem two_mul_pathMin_le {E : Fin n → Fin n → Prop} [DecidableRel E]
    (hEs : ∀ u v, E u v → E v u) (hdeg : ∀ u, (univ.filter (E u)).card ≤ 2)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    (hC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      E a b → E b c → E c d → E d a → False)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u)
    {G : Finset (Fin n)} (hG : G.card = 4) :
    2 * pathMin w G ≤ ∑ p ∈ G.offDiag, (if E p.1 p.2 then 0 else 1) * w p.1 p.2 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, e1, e2, e3⟩ :=
    exists_path_avoiding hEs hdeg htri hC4 hG
  have hle := pathMin_le (w := w) ha hb hc hd hab hac had hbc hbd hcd
  have hsub : ({(a, b), (b, a), (b, c), (c, b), (c, d), (d, c)} : Finset (Fin n × Fin n)) ⊆
      G.offDiag := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_offDiag.mpr ⟨ha, hb, hab⟩
    · exact mem_offDiag.mpr ⟨hb, ha, hab.symm⟩
    · exact mem_offDiag.mpr ⟨hb, hc, hbc⟩
    · exact mem_offDiag.mpr ⟨hc, hb, hbc.symm⟩
    · exact mem_offDiag.mpr ⟨hc, hd, hcd⟩
    · exact mem_offDiag.mpr ⟨hd, hc, hcd.symm⟩
  have hge := sum_le_sum_of_subset_of_nonneg hsub (f := fun p : Fin n × Fin n =>
    (if E p.1 p.2 then 0 else 1) * w p.1 p.2) (fun p _ _ => by
      split_ifs
      · simp
      · rw [one_mul]; exact hw0 _ _)
  have n1 : ¬ E b a := fun h => e1 (hEs _ _ h)
  have n2 : ¬ E c b := fun h => e2 (hEs _ _ h)
  have n3 : ¬ E d c := fun h => e3 (hEs _ _ h)
  rw [sum_insert (by simp [hab, hac, had, hbc, hbd, hab.symm]),
    sum_insert (by simp [hab, hac, had, hbc, hbd]),
    sum_insert (by simp [hbc, hbd, hcd, hbc.symm]),
    sum_insert (by simp [hbc, hbd, hcd]),
    sum_insert (by simp [hcd, hcd.symm]), sum_singleton] at hge
  simp only [e1, e2, e3, n1, n2, n3, ite_false, one_mul] at hge
  rw [hws b a, hws c b, hws d c] at hge
  linarith

/-! ### Sums over disjoint families -/

/-- If at most one member `G` of `𝒢` satisfies `P G`, the sum of the indicator values is the
indicator of the existence of such a member. -/
theorem sum_ite_unique {ι : Type*} (𝒢 : Finset ι) (P : ι → Prop) [DecidablePred P] (a : ℝ)
    (huniq : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, P G → P G' → G = G') :
    ∑ G ∈ 𝒢, (if P G then a else 0) = if ∃ G ∈ 𝒢, P G then a else 0 := by
  by_cases h : ∃ G ∈ 𝒢, P G
  · obtain ⟨G0, hG0, hP0⟩ := h
    rw [ite_eq_left ⟨G0, hG0, hP0⟩, sum_eq_single_of_mem G0 hG0, ite_eq_left hP0]
    intro G hG hne
    rw [ite_eq_right]
    intro hP
    exact hne (huniq G hG G0 hG0 hP hP0)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun G hG => ite_eq_right fun hP => h ⟨G, hG, hP⟩

/-- The fibre of a pair `s(a, b)` with `a ≠ b` over a set of ordered pairs that contains both
orders consists of two ordered pairs. -/
theorem card_filter_eq_mk {P : Finset (Fin n × Fin n)} {z : Sym2 (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (h1 : (a, b) ∈ P) (h2 : (b, a) ∈ P) (hz : z = s(a, b)) :
    (P.filter fun p => z = s(p.1, p.2)).card = 2 := by
  subst hz
  have : (P.filter fun p => s(a, b) = s(p.1, p.2)) = {(a, b), (b, a)} := by
    ext p
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hp⟩
      rcases Sym2.eq_iff.mp hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        exact Prod.ext e1.symm e2.symm
      · right
        exact Prod.ext e2.symm e1.symm
    · rintro (rfl | rfl)
      · exact ⟨h1, rfl⟩
      · exact ⟨h2, Sym2.eq_swap⟩
  rw [this, card_pair]
  intro h
  exact hab (Prod.ext_iff.mp h).1

namespace NearData

variable {N : NearData n}

/-! ### Part B of the proof of Theorem 8.38 -/

/-- Part B of the proof of Theorem 8.38. The triples of `𝒮` and the points of `V0` are charged to
the ordered pairs of `P` (pairs that are not tour edges): each triple to both orders of its pair
`eS S`, each point `x` to both orders of the pair `{x, px x}`. The hypotheses say that these pairs
lie in `P` and that a point is charged only to a pair `{x, p}` whose triple, if it has one, has its
third point among the three nearest points of `x`. -/
theorem outside_bound {E : Fin n → Fin n → Prop} {w : Fin n → Fin n → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u)
    (𝒮 : Finset (Finset (Fin n))) (h𝒮 : 𝒮 ⊆ N.famPlus) (V0 : Finset (Fin n))
    (hV0 : V0 ⊆ N.nearFull) (P : Finset (Fin n × Fin n))
    (hPsw : ∀ a b, (a, b) ∈ P → (b, a) ∈ P) (hPoff : ∀ p ∈ P, p.1 ≠ p.2)
    (eS : Finset (Fin n) → Sym2 (Fin n)) (heS : ∀ S ∈ 𝒮, N.GoodPair E S (eS S))
    (hinj : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, eS S = eS S' → S = S')
    (heSP : ∀ S ∈ 𝒮, ∀ a b, eS S = s(a, b) → (a, b) ∈ P)
    (px : Fin n → Fin n)
    (hpx : ∀ x ∈ V0, px x ∈ N.n3 x ∧ (x, px x) ∈ P ∧
      ∀ S ∈ 𝒮, eS S = s(x, px x) → ∀ p' ∈ S, p' ≠ x → p' ≠ px x → p' ∈ N.n3 x) :
    2 * (∑ S ∈ 𝒮, minPair w S + ∑ x ∈ V0, N.degTerm w x) ≤ ∑ p ∈ P, w p.1 p.2 := by
  classical
  -- the pairs of the triples
  have hpairS : ∀ S ∈ 𝒮, ∀ a b, eS S = s(a, b) → a ∈ S ∧ b ∈ S := by
    intro S hS a b hz
    obtain ⟨⟨a', ha', b', hb', -, hz', -⟩, -⟩ := heS S hS
    rw [hz] at hz'
    rcases Sym2.eq_iff.mp hz' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ ha', e2 ▸ hb'⟩
    · exact ⟨e1 ▸ hb', e2 ▸ ha'⟩
  -- fibre sums
  have hF1 : ∑ p ∈ P, ∑ S ∈ 𝒮.filter (fun S => eS S = s(p.1, p.2)), minPair w S =
      2 * ∑ S ∈ 𝒮, minPair w S := by
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨⟨a, -, b, -, hab, hz, -⟩, -⟩ := heS S hS
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_eq_mk hab (heSP S hS a b hz) (hPsw a b (heSP S hS a b hz)) hz]
    push_cast
    ring
  have hF2 : ∑ p ∈ P, ∑ x ∈ V0.filter (fun x => s(x, px x) = s(p.1, p.2)), N.degTerm w x =
      2 * ∑ x ∈ V0, N.degTerm w x := by
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hpxn, hxP, -⟩ := hpx x hx
    have hxp : x ≠ px x := N.ne_of_mem_n3 hpxn
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_eq_mk hxp hxP (hPsw _ _ hxP) rfl]
    push_cast
    ring
  -- the bound for one pair
  have hslot : ∀ p ∈ P, ∑ S ∈ 𝒮.filter (fun S => eS S = s(p.1, p.2)), minPair w S +
      ∑ x ∈ V0.filter (fun x => s(x, px x) = s(p.1, p.2)), N.degTerm w x ≤ w p.1 p.2 := by
    rintro ⟨a, b⟩ hp
    have hab : a ≠ b := hPoff _ hp
    dsimp only
    have hT1 : (𝒮.filter fun S => eS S = s(a, b)).card ≤ 1 := by
      refine card_le_one.mpr fun S hS S' hS' => ?_
      rw [mem_filter] at hS hS'
      exact hinj S hS.1 S' hS'.1 (hS.2.trans hS'.2.symm)
    have hT2 : (V0.filter fun x => s(x, px x) = s(a, b)) ⊆ {a, b} := by
      intro x hx
      rcases Sym2.eq_iff.mp (mem_filter.mp hx).2 with ⟨e1, -⟩ | ⟨e1, -⟩
      · rw [e1]
        exact mem_insert_self _ _
      · rw [e1]
        exact mem_insert_of_mem (mem_singleton_self _)
    have hwx : ∀ x ∈ V0.filter (fun x => s(x, px x) = s(a, b)), w x (px x) = w a b := by
      intro x hx
      rcases Sym2.eq_iff.mp (mem_filter.mp hx).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e2, e1]
      · rw [e2, e1, hws]
    have hM1 : ∀ x ∈ V0.filter (fun x => s(x, px x) = s(a, b)), 2 * N.degTerm w x ≤ w a b := by
      intro x hx
      have hxV := (mem_filter.mp hx).1
      have := two_mul_degTerm_le_of_mem hw0 (hpx x hxV).1 (mem_nearFull.mp (hV0 hxV))
      rw [hwx x hx] at this
      exact this
    have hM2 : ∀ S ∈ 𝒮.filter (fun S => eS S = s(a, b)),
        ∀ x ∈ V0.filter (fun x => s(x, px x) = s(a, b)),
        2 * N.degTerm w x ≤ w a b - minPair w S := by
      intro S hS x hx
      have hS𝒮 := (mem_filter.mp hS).1
      have hxV := (mem_filter.mp hx).1
      have hSz : eS S = s(x, px x) := (mem_filter.mp hS).2.trans (mem_filter.mp hx).2.symm
      obtain ⟨hpxn, -, hfar⟩ := hpx x hxV
      have hxS := hpairS S hS𝒮 x (px x) hSz
      have hxp : x ≠ px x := N.ne_of_mem_n3 hpxn
      obtain ⟨p', hp'S, hp'x, hp'p, -⟩ :=
        exists_third (mem_famPlus.mp (h𝒮 hS𝒮)).1 hxS.1 hxS.2 hxp
      have hp'n := hfar S hS𝒮 hSz p' hp'S hp'x hp'p
      have hg1 : minPair w S ≤ w x (px x) :=
        minPair_le (p := (x, px x)) (mem_offDiag.mpr ⟨hxS.1, hxS.2, hxp⟩)
      have hg2 : minPair w S ≤ w (px x) p' :=
        minPair_le (p := (px x, p')) (mem_offDiag.mpr ⟨hxS.2, hp'S, Ne.symm hp'p⟩)
      have := N.two_mul_degTerm_le hpxn hp'n (Ne.symm hp'p) hg1 hg2
      rw [hwx x hx] at this
      exact this
    have hsum2 : ∑ x ∈ V0.filter (fun x => s(x, px x) = s(a, b)), N.degTerm w x =
        ∑ x ∈ ({a, b} : Finset (Fin n)),
          if x ∈ V0.filter (fun x => s(x, px x) = s(a, b)) then N.degTerm w x else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr hT2]
    rw [hsum2, sum_pair hab]
    rcases (𝒮.filter fun S => eS S = s(a, b)).eq_empty_or_nonempty with h0 | ⟨S, hS⟩
    · rw [h0, sum_empty]
      have hi : ∀ x, (if x ∈ V0.filter (fun x => s(x, px x) = s(a, b)) then N.degTerm w x
          else 0) ≤ (1 / 2) * w a b := by
        intro x
        split_ifs with h
        · linarith [hM1 x h]
        · linarith [hw0 a b]
      linarith [hi a, hi b]
    · have hT1eq : (𝒮.filter fun S => eS S = s(a, b)) = {S} :=
        eq_singleton_iff_unique_mem.mpr ⟨hS, fun S' hS' => card_le_one.mp hT1 S' hS' S hS⟩
      rw [hT1eq, sum_singleton]
      have hS' := mem_filter.mp hS
      have hγ : minPair w S ≤ w a b := by
        have := hpairS S hS'.1 a b hS'.2
        exact minPair_le (p := (a, b)) (mem_offDiag.mpr ⟨this.1, this.2, hab⟩)
      have hi : ∀ x, (if x ∈ V0.filter (fun x => s(x, px x) = s(a, b)) then N.degTerm w x
          else 0) ≤ (1 / 2) * (w a b - minPair w S) := by
        intro x
        split_ifs with h
        · linarith [hM2 S hS x h]
        · linarith
      linarith [hi a, hi b]
  have hsum := sum_le_sum hslot
  rw [sum_add_distrib, hF1, hF2] at hsum
  linarith

/-! ### Theorem 8.38 -/

/-- The triples of `𝓕⁺_X` that lie in no closed group. -/
def outsideTriples (N : NearData n) : Finset (Finset (Fin n)) :=
  N.famPlus.filter fun S => ¬ ∃ G ∈ N.groups, S ⊆ G

/-- The points of `V_X` that lie in no closed group. -/
def outsidePoints (N : NearData n) : Finset (Fin n) :=
  N.nearFull.filter fun u => ¬ ∃ G ∈ N.groups, u ∈ G

/-- **Theorem 8.38 of the paper**, for a symmetric relation `E` in place of the tour edges: every
point has at most two neighbours, and `E` has no triangle and no cycle through four points. For
`w ≥ 0`, the sum of `w` over the ordered pairs of different points that are not edges is at least
twice `∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - M(G)) + ∑ u ∈ V_X, M(u)`, where
`Δ'(G) = Δ(G) - ∑ S ∈ 𝓕⁺_X, S ⊆ G, γ_S` and `M(G) = ∑ x ∈ G, M(x)`. -/
theorem joint_abstract (hn : 0 < n) (N : NearData n) {E : Fin n → Fin n → Prop} [DecidableRel E]
    (hEs : ∀ u v, E u v → E v u) (hdeg : ∀ u, (univ.filter (E u)).card ≤ 2)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    (hC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      E a b → E b c → E c d → E d a → False)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    2 * (∑ S ∈ N.famPlus, minPair w S +
        ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
          ∑ x ∈ G, N.degTerm w x) +
        ∑ u ∈ N.nearFull, N.degTerm w u)
      ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag, (if E p.1 p.2 then 0 else 1) * w p.1 p.2 := by
  classical
  -- uniqueness of the group of a triple, a point or a pair
  have huniqS : ∀ S ∈ N.famPlus, ∀ G ∈ N.groups, ∀ G' ∈ N.groups, S ⊆ G → S ⊆ G' → G = G' := by
    intro S hS G hG G' hG' h1 h2
    obtain ⟨a, ha⟩ : S.Nonempty := card_pos.mp (by rw [(mem_famPlus.mp hS).1]; norm_num)
    exact eq_of_mem_groups hG hG' (h1 ha) (h2 ha)
  -- Step 0: the right side of (8.25) without the groups' subtractions
  have hdS : ∑ G ∈ N.groups, ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S =
      ∑ S ∈ N.famPlus.filter (fun S => ∃ G ∈ N.groups, S ⊆ G), minPair w S := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    exact sum_ite_unique N.groups (fun G => S ⊆ G) (minPair w S)
      (fun G hG G' hG' => huniqS S hS G hG G' hG')
  have hdx : ∑ G ∈ N.groups, ∑ x ∈ G, N.degTerm w x =
      ∑ u ∈ N.nearFull.filter (fun u => ∃ G ∈ N.groups, u ∈ G), N.degTerm w u := by
    have h1 : ∀ G ∈ N.groups, ∑ x ∈ G, N.degTerm w x =
        ∑ u ∈ N.nearFull, if u ∈ G then N.degTerm w u else 0 := by
      intro G hG
      rw [sum_ite_mem, inter_eq_right.mpr (fun x hx => mem_nearFull_of_mem_group hG hx)]
    rw [sum_congr rfl h1, sum_comm, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    exact sum_ite_unique N.groups (fun G => u ∈ G) _
      (fun G hG G' hG' h1 h2 => eq_of_mem_groups hG hG' h1 h2)
  have hsplitF := sum_filter_add_sum_filter_not N.famPlus (fun S => ∃ G ∈ N.groups, S ⊆ G)
    (minPair w)
  have hsplitV := sum_filter_add_sum_filter_not N.nearFull (fun u => ∃ G ∈ N.groups, u ∈ G)
    (N.degTerm w)
  have hG3 : ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
      ∑ x ∈ G, N.degTerm w x) = ∑ G ∈ N.groups, pathMin w G -
        ∑ G ∈ N.groups, ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
        ∑ G ∈ N.groups, ∑ x ∈ G, N.degTerm w x := by
    rw [sum_sub_distrib, sum_sub_distrib]
  -- the pairs inside closed groups and the other pairs
  set f : Fin n × Fin n → ℝ := fun p => (if E p.1 p.2 then 0 else 1) * w p.1 p.2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    rw [hf]
    dsimp only
    split_ifs
    · simp
    · rw [one_mul]
      exact hw0 _ _
  have hsplitP := sum_filter_add_sum_filter_not (univ : Finset (Fin n)).offDiag
    (fun p => ∃ G ∈ N.groups, p.1 ∈ G ∧ p.2 ∈ G) f
  have hin : ∑ p ∈ (univ : Finset (Fin n)).offDiag.filter
      (fun p => ∃ G ∈ N.groups, p.1 ∈ G ∧ p.2 ∈ G), f p = ∑ G ∈ N.groups, ∑ p ∈ G.offDiag, f p := by
    have h1 : ∀ G ∈ N.groups, ∑ p ∈ G.offDiag, f p =
        ∑ p ∈ (univ : Finset (Fin n)).offDiag, if (p.1 ∈ G ∧ p.2 ∈ G) then f p else 0 := by
      intro G _
      rw [← sum_filter]
      congr 1
      ext p
      simp only [mem_filter, mem_offDiag, mem_univ, true_and]
      tauto
    rw [sum_congr rfl h1, sum_comm, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    exact (sum_ite_unique N.groups (fun G => p.1 ∈ G ∧ p.2 ∈ G) (f p)
      (fun G hG G' hG' h1 h2 => eq_of_mem_groups hG hG' h1.1 h2.1)).symm
  -- Part A
  have hA : 2 * ∑ G ∈ N.groups, pathMin w G ≤ ∑ G ∈ N.groups, ∑ p ∈ G.offDiag, f p := by
    rw [mul_sum]
    exact sum_le_sum fun G hG => two_mul_pathMin_le hEs hdeg htri hC4 hw0 hws
      (mem_groups.mp hG).1
  -- Part B: the pairs for the triples and the points outside the groups
  set P : Finset (Fin n × Fin n) := (univ : Finset (Fin n)).offDiag.filter
    (fun p => ¬ (∃ G ∈ N.groups, p.1 ∈ G ∧ p.2 ∈ G) ∧ ¬ E p.1 p.2) with hP
  obtain ⟨eS, heS, hinj⟩ := exists_assignment hn hEs htri hC4 N.outsideTriples
    (filter_subset _ _)
  have hPsw : ∀ a b, (a, b) ∈ P → (b, a) ∈ P := by
    intro a b h
    rw [hP, mem_filter, mem_offDiag] at h ⊢
    obtain ⟨⟨-, -, hab⟩, hng, hnE⟩ := h
    refine ⟨⟨mem_univ _, mem_univ _, Ne.symm hab⟩, fun ⟨G, hG, h1, h2⟩ => hng ⟨G, hG, h2, h1⟩,
      fun h => hnE (hEs _ _ h)⟩
  have hPoff : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).2.2
  have heSP : ∀ S ∈ N.outsideTriples, ∀ a b, eS S = s(a, b) → (a, b) ∈ P := by
    intro S hS a b hz
    obtain ⟨hSF, hSnot⟩ := mem_filter.mp hS
    obtain ⟨⟨a', ha', b', hb', hab', hz', hE'⟩, -⟩ := heS S hS
    rw [hz] at hz'
    have hfacts : a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ E a b := by
      rcases Sym2.eq_iff.mp hz' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
        exact ⟨ha', hb', hab', hE'⟩
      · rw [e1, e2]
        exact ⟨hb', ha', Ne.symm hab', fun h => hE' (hEs _ _ h)⟩
    obtain ⟨haS, hbS, hab, hE⟩ := hfacts
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hab⟩, ?_, hE⟩
    rintro ⟨G, hG, haG, hbG⟩
    exact hSnot ⟨G, hG, subset_group hSF hG haS hbS hab haG hbG⟩
  -- the pair of a point outside the groups
  have hpt : ∀ x ∈ N.outsidePoints, ∃ p ∈ N.n3 x, (x, p) ∈ P ∧
      ∀ S ∈ N.outsideTriples, eS S = s(x, p) → ∀ p' ∈ S, p' ≠ x → p' ≠ p → p' ∈ N.n3 x := by
    intro x hx
    obtain ⟨hxV, hxG⟩ := mem_filter.mp hx
    have hcard := mem_nearFull.mp hxV
    -- near points joined to `x`, far points joined to `x`, excluded near points
    set A := (N.n3 x).filter fun p => E x p with hA'
    set B := (univ : Finset (Fin n)).filter fun p => E x p ∧ p ∉ N.n3 x with hB'
    set Ex := (N.n3 x).filter fun p => ∃ S ∈ N.outsideTriples, eS S = s(x, p) ∧
      ∃ p' ∈ S, p' ≠ x ∧ p' ≠ p ∧ p' ∉ N.n3 x with hEx'
    have hAB : A.card + B.card ≤ 2 := by
      have hdisj : Disjoint A B := by
        rw [disjoint_left]
        intro p hpA hpB
        exact (mem_filter.mp hpB).2.2 (mem_filter.mp hpA).1
      have hsub : A ∪ B ⊆ univ.filter (E x) := by
        intro p hp
        rcases mem_union.mp hp with h | h
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_card hsub).trans (hdeg x)
    have hExB : Ex.card ≤ B.card := by
      refine card_le_card_of_forall_subsingleton
        (fun p p' => ∃ S ∈ N.outsideTriples, eS S = s(x, p) ∧ p' ∈ S ∧ p' ≠ x ∧ p' ≠ p ∧
          p' ∉ N.n3 x) ?_ ?_
      · intro p hp
        obtain ⟨hpn, S, hS, hz, p', hp'S, hp'x, hp'p, hp'n⟩ := mem_filter.mp hp
        refine ⟨p', mem_filter.mpr ⟨mem_univ _, ?_, hp'n⟩, S, hS, hz, hp'S, hp'x, hp'p, hp'n⟩
        have hxS := (heS S hS).1
        obtain ⟨a', ha', b', hb', -, hz', -⟩ := hxS
        have hxpS : x ∈ S ∧ p ∈ S := by
          rw [hz] at hz'
          rcases Sym2.eq_iff.mp hz' with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ ha', e2 ▸ hb'⟩
          · exact ⟨e1 ▸ hb', e2 ▸ ha'⟩
        have hxp : x ≠ p := N.ne_of_mem_n3 hpn
        exact (heS S hS).edge_of_far hxpS.1 hxpS.2 hp'S hxp (Ne.symm hp'x) (Ne.symm hp'p) hz hpn
          hp'n
      · intro p' _ p1 hp1 p2 hp2
        obtain ⟨-, S1, hS1, hz1, hp'1, hp'x1, hp'p1, hp'n1⟩ := hp1
        obtain ⟨-, S2, hS2, hz2, hp'2, hp'x2, hp'p2, hp'n2⟩ := hp2
        -- `p'` is closed in both triples, so the triples are equal
        have hcl : ∀ S ∈ N.outsideTriples, ∀ q, eS S = s(x, q) → p' ∈ S → p' ≠ x → p' ≠ q →
            p' ∉ N.n3 x → N.IsClosedIn p' S := by
          intro S hS q hz hp' hp'x hp'q hp'n
          have hSF := (mem_filter.mp hS).1
          obtain ⟨a', ha', b', hb', -, hz', -⟩ := (heS S hS).1
          have hxS : x ∈ S := by
            rw [hz] at hz'
            rcases Sym2.eq_iff.mp hz' with ⟨e1, -⟩ | ⟨e1, -⟩
            · exact e1 ▸ ha'
            · exact e1 ▸ hb'
          have hnc : ¬ N.IsClosedIn x S := by
            intro hc
            unfold IsClosedIn at hc
            have : p' ∈ insert x (N.n2 x) := hc ▸ hp'
            rw [mem_insert] at this
            rcases this with h | h
            · exact hp'x h
            · exact hp'n (N.n2_subset_n3 x h)
          exact isClosedIn_of_not hSF hxS hp' (Ne.symm hp'x) hnc
        have hS12 : S1 = S2 := (hcl S1 hS1 p1 hz1 hp'1 hp'x1 hp'p1 hp'n1).eq
          (hcl S2 hS2 p2 hz2 hp'2 hp'x2 hp'p2 hp'n2)
        rw [hS12, hz2] at hz1
        rcases Sym2.eq_iff.mp hz1 with ⟨-, e⟩ | ⟨e1, e2⟩
        · exact e.symm
        · rw [← e1, e2]
    -- a near pair of `x` that is neither an edge nor excluded
    have hex : ((N.n3 x).filter (fun p => ¬ E x p) \ Ex).Nonempty := by
      have h1 := card_filter_add_card_filter_not (s := N.n3 x) (fun p => E x p)
      rw [← hA', hcard] at h1
      have h2 := le_card_sdiff Ex ((N.n3 x).filter fun p => ¬ E x p)
      rw [← card_pos]
      omega
    obtain ⟨p, hp⟩ := hex
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hpn, hnE⟩ := mem_filter.mp hp1
    refine ⟨p, hpn, ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
        N.ne_of_mem_n3 hpn⟩, ?_, hnE⟩
      rintro ⟨G, hG, hxG', -⟩
      exact hxG ⟨G, hG, hxG'⟩
    · intro S hS hz p' hp'S hp'x hp'p
      by_contra hp'n
      exact hp2 (mem_filter.mpr ⟨hpn, S, hS, hz, p', hp'S, hp'x, hp'p, hp'n⟩)
  have hn' : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose! px hpx using hpt
  have hB := outside_bound hw0 hws N.outsideTriples (filter_subset _ _) N.outsidePoints
    (filter_subset _ _) P hPsw hPoff eS heS hinj heSP px
    (fun x hx => ⟨(hpx x hx).1, (hpx x hx).2.1, (hpx x hx).2.2⟩)
  -- the pairs outside the groups carry at least the sum over `P`
  have hout : ∑ p ∈ P, w p.1 p.2 ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag.filter
      (fun p => ¬ ∃ G ∈ N.groups, p.1 ∈ G ∧ p.2 ∈ G), f p := by
    have hsub : P ⊆ (univ : Finset (Fin n)).offDiag.filter
        (fun p => ¬ ∃ G ∈ N.groups, p.1 ∈ G ∧ p.2 ∈ G) := by
      intro p hp
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h1, h2⟩
    calc ∑ p ∈ P, w p.1 p.2 = ∑ p ∈ P, f p := by
          refine sum_congr rfl fun p hp => ?_
          rw [hf]
          dsimp only
          rw [ite_eq_right (mem_filter.mp hp).2.2, one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
  unfold outsideTriples outsidePoints at hB
  rw [hG3, hdS, hdx]
  linarith

end NearData

end TSPConstant
