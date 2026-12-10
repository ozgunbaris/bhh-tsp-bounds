/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Tour

/-!
# The tour inequality with pairs and triples

For arbitrary numbers `y u` (the potentials) the excess of a pair is
`w u v = max (y u + y v - d u v) 0`. This file proves, for every tour `σ` through `n ≥ 5` points,

  `2 * ∑ u, y u - ∑ {u,v}, w u v + ∑ S ∈ 𝒮, min {w u v : {u,v} ⊆ S} ≤ tourLen d σ`

for every family `𝒮` of three-point sets in which every triple has a pair in common with at most
one other triple (`tourLen_ge_of_linked_triples`; paper, Lemma 8.1), and the same inequality for
`n ≥ 4` and pairwise disjoint triples (`tourLen_ge_of_disjoint_triples`; paper, Lemma 3.1).

The proofs use the tour only through linear constraints: two edges at every point, every pair used
at most once, at most two edges inside a triple of `𝒮`, and at most three edges among the four
points of two triples of `𝒮` with a common pair. The inequality is therefore proved for every
point of that linear program (`lpCost_ge_of_linked_triples`; paper, Remarks 3.2 and 8.2(b)).
-/

namespace TSPConstant

open Finset Equiv

variable {n : ℕ}

/-! ### Sums over pairs -/

/-- Sum of `f u v` over the unordered pairs `{u, v}` of different points, written with `u < v`. -/
def pairSum (f : Fin n → Fin n → ℝ) : ℝ := ∑ u, ∑ v ∈ Finset.Ioi u, f u v

theorem offDiag_univ_eq :
    (univ : Finset (Fin n)).offDiag = (univ ×ˢ univ).filter fun p => p.1 ≠ p.2 := by
  ext p
  simp [Finset.mem_offDiag]

theorem sum_offDiag_univ (f : Fin n → Fin n → ℝ) :
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, f p.1 p.2 = ∑ u, ∑ v, if u ≠ v then f u v else 0 := by
  rw [offDiag_univ_eq, Finset.sum_filter, Finset.sum_product]

theorem sum_offDiag_univ_of_self (f : Fin n → Fin n → ℝ) (hf : ∀ u, f u u = 0) :
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, f p.1 p.2 = ∑ u, ∑ v, f u v := by
  rw [sum_offDiag_univ]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : u = v
  · subst h
    simp [hf]
  · simp [h]

/-- For a symmetric function, the sum over ordered pairs of different points is twice the sum over
unordered pairs. -/
theorem two_mul_pairSum (f : Fin n → Fin n → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * pairSum f = ∑ p ∈ (univ : Finset (Fin n)).offDiag, f p.1 p.2 := by
  have hA : pairSum f = ∑ u, ∑ v, if u < v then f u v else 0 := by
    unfold pairSum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  have hB : pairSum f = ∑ u, ∑ v, if v < u then f u v else 0 := by
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hf]
  rw [sum_offDiag_univ, two_mul]
  nth_rewrite 1 [hA]
  rw [hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy u v with h | h | h
  · simp [h, h.ne, not_lt_of_gt h]
  · simp [h]
  · simp [h, h.ne', not_lt_of_gt h]

/-! ### The linear program -/

/-- A point of the degree-two linear program: a symmetric matrix with zero diagonal, entries
between `0` and `1`, and row sums `2`. The edge matrix of a tour through at least three points is
such a point (`isFracTwoMatching_edgeMat`). -/
structure IsFracTwoMatching (x : Fin n → Fin n → ℝ) : Prop where
  symm : ∀ u v, x u v = x v u
  self : ∀ u, x u u = 0
  nonneg : ∀ u v, 0 ≤ x u v
  le_one : ∀ u v, x u v ≤ 1
  degree : ∀ u, ∑ v, x u v = 2

/-- Cost of a point `x` of the linear program: the sum of `x u v * d u v` over unordered pairs. -/
def lpCost (d x : Fin n → Fin n → ℝ) : ℝ := pairSum fun u v => x u v * d u v

/-- The excess of the pair `{u, v}` for the potentials `y`. -/
def excess (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (u v : Fin n) : ℝ :=
  max (y u + y v - d u v) 0

/-- The smallest excess among the pairs of a set of points. For a set with fewer than two points
the value is `0`. -/
noncomputable def minExcess (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if h : S.offDiag.Nonempty then S.offDiag.inf' h fun p => excess d y p.1 p.2 else 0

theorem excess_nonneg (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (u v : Fin n) :
    0 ≤ excess d y u v := le_max_right _ _

theorem excess_symm (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u) (y : Fin n → ℝ)
    (u v : Fin n) : excess d y u v = excess d y v u := by
  unfold excess
  rw [hd u v, add_comm]

theorem minExcess_nonneg (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (S : Finset (Fin n)) :
    0 ≤ minExcess d y S := by
  unfold minExcess
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun p _ => excess_nonneg d y _ _
  · exact le_rfl

theorem minExcess_le (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (S : Finset (Fin n))
    (p : Fin n × Fin n) (hp : p ∈ S.offDiag) : minExcess d y S ≤ excess d y p.1 p.2 := by
  unfold minExcess
  split_ifs with h
  · exact (Finset.inf'_le_iff h).mpr ⟨p, hp, le_rfl⟩
  · exact absurd ⟨p, hp⟩ h

theorem two_mul_lpCost (d x : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (hx : IsFracTwoMatching x) : 2 * lpCost d x = ∑ u, ∑ v, x u v * d u v := by
  unfold lpCost
  rw [two_mul_pairSum (fun u v => x u v * d u v) fun u v => by
    show x u v * d u v = x v u * d v u
    rw [hx.symm u v, hd u v]]
  exact sum_offDiag_univ_of_self (fun u v => x u v * d u v) fun u => by
    show x u u * d u u = 0
    rw [hx.self u, zero_mul]

/-- The pair inequality in the linear program: weak duality with the potentials `y`. -/
theorem pair_inequality (d x : Fin n → Fin n → ℝ) (hx : IsFracTwoMatching x) (y : Fin n → ℝ) :
    4 * ∑ u, y u - ∑ u, ∑ v, x u v * excess d y u v ≤ ∑ u, ∑ v, x u v * d u v := by
  have ha : ∑ u, ∑ v, x u v * y u = 2 * ∑ u, y u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hx.degree]
  have hb : ∑ u, ∑ v, x u v * y v = 2 * ∑ u, y u := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]
    have hcol : ∑ u, x u v = 2 := by
      rw [← hx.degree v]
      exact Finset.sum_congr rfl fun u _ => hx.symm u v
    rw [hcol]
  have hsum : 4 * ∑ u, y u - ∑ u, ∑ v, x u v * excess d y u v =
      ∑ u, ∑ v, (x u v * y u + x u v * y v - x u v * excess d y u v) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ha, hb]
    ring
  rw [hsum]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hw : y u + y v - d u v ≤ excess d y u v := le_max_left _ _
  nlinarith [hx.nonneg u v]

/-! ### Charging the pairs outside the tour to the triples -/

theorem two_le_card_inter_of_mem_offDiag {S T : Finset (Fin n)} {p : Fin n × Fin n}
    (hS : p ∈ S.offDiag) (hT : p ∈ T.offDiag) : 2 ≤ (S ∩ T).card := by
  rw [Finset.mem_offDiag] at hS hT
  have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ S ∩ T := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hS.1, hT.1⟩
    · exact Finset.mem_inter.mpr ⟨hS.2.1, hT.2.1⟩
  calc 2 = ({p.1, p.2} : Finset (Fin n)).card := (Finset.card_pair hS.2.2).symm
    _ ≤ (S ∩ T).card := Finset.card_le_card hsub

/-- One triple: its pairs outside the tour carry at least its term. -/
theorem triple_bound {u w : Fin n → Fin n → ℝ} (hu0 : ∀ a b, 0 ≤ u a b) {S : Finset (Fin n)}
    {g : ℝ} (hg0 : 0 ≤ g) (hle : ∀ p ∈ S.offDiag, g ≤ w p.1 p.2)
    (htri : 2 ≤ ∑ p ∈ S.offDiag, u p.1 p.2) :
    2 * g ≤ ∑ p ∈ S.offDiag, u p.1 p.2 * w p.1 p.2 := by
  calc 2 * g ≤ (∑ p ∈ S.offDiag, u p.1 p.2) * g := by nlinarith
    _ = ∑ p ∈ S.offDiag, u p.1 p.2 * g := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ S.offDiag, u p.1 p.2 * w p.1 p.2 :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hle p hp) (hu0 _ _)

/-- Two triples with a common pair: the only ordered pairs among their four points that lie in
neither triple are the two orders of the pair that joins the two points outside the common
pair. -/
theorem card_offDiag_union_sdiff_le {S S' : Finset (Fin n)} (hS : S.card = 3) (hS' : S'.card = 3)
    (hint : 2 ≤ (S ∩ S').card) :
    ((S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag)).card ≤ 2 := by
  have h1 : (S \ S').card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_inter S S'
    omega
  have h2 : (S' \ S).card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_inter S' S
    rw [Finset.inter_comm] at h
    omega
  have hsub : (S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag) ⊆
      (S \ S') ×ˢ (S' \ S) ∪ (S' \ S) ×ˢ (S \ S') := by
    intro p hp
    obtain ⟨hpU, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h1u, h2u, hne⟩ := Finset.mem_offDiag.mp hpU
    have h1u' := Finset.mem_union.mp h1u
    have h2u' := Finset.mem_union.mp h2u
    have hnS : ¬ (p.1 ∈ S ∧ p.2 ∈ S) := fun h =>
      hnot (Finset.mem_union_left _ (Finset.mem_offDiag.mpr ⟨h.1, h.2, hne⟩))
    have hnS' : ¬ (p.1 ∈ S' ∧ p.2 ∈ S') := fun h =>
      hnot (Finset.mem_union_right _ (Finset.mem_offDiag.mpr ⟨h.1, h.2, hne⟩))
    by_cases ha : p.1 ∈ S
    · have hb : p.2 ∉ S := fun hb => hnS ⟨ha, hb⟩
      have hb' : p.2 ∈ S' := h2u'.resolve_left hb
      have ha' : p.1 ∉ S' := fun ha' => hnS' ⟨ha', hb'⟩
      exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ha, ha'⟩, Finset.mem_sdiff.mpr ⟨hb', hb⟩⟩)
    · have ha' : p.1 ∈ S' := h1u'.resolve_left ha
      have hb' : p.2 ∉ S' := fun hb' => hnS' ⟨ha', hb'⟩
      have hb : p.2 ∈ S := h2u'.resolve_right hb'
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ha', ha⟩, Finset.mem_sdiff.mpr ⟨hb, hb'⟩⟩)
  calc ((S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag)).card
      ≤ ((S \ S') ×ˢ (S' \ S) ∪ (S' \ S) ×ˢ (S \ S')).card := Finset.card_le_card hsub
    _ ≤ ((S \ S') ×ˢ (S' \ S)).card + ((S' \ S) ×ˢ (S \ S')).card := Finset.card_union_le _ _
    _ = (S \ S').card * (S' \ S).card + (S' \ S).card * (S \ S').card := by
        rw [Finset.card_product, Finset.card_product]
    _ ≤ 1 * 1 + 1 * 1 := Nat.add_le_add (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h2 h1)
    _ = 2 := by norm_num

/-- Two triples with a common pair: their pairs outside the tour carry at least the sum of their
terms. This is the computation at the end of the proof of Lemma 8.1 of the paper. -/
theorem couple_bound {u w : Fin n → Fin n → ℝ} (hu0 : ∀ a b, 0 ≤ u a b)
    (hu1 : ∀ a b, u a b ≤ 1) {S S' : Finset (Fin n)} (hS : S.card = 3) (hS' : S'.card = 3)
    (hint : 2 ≤ (S ∩ S').card) {g g' : ℝ} (hg' : 0 ≤ g') (hgg : g' ≤ g)
    (hle : ∀ p ∈ S.offDiag, g ≤ w p.1 p.2) (hle' : ∀ p ∈ S'.offDiag, g' ≤ w p.1 p.2)
    (htri : 2 ≤ ∑ p ∈ S.offDiag, u p.1 p.2)
    (hfour : 6 ≤ ∑ p ∈ (S ∪ S').offDiag, u p.1 p.2) :
    2 * (g + g') ≤ ∑ p ∈ S.offDiag ∪ S'.offDiag, u p.1 p.2 * w p.1 p.2 := by
  set A := S.offDiag with hA
  set B := S'.offDiag \ S.offDiag with hB
  have hAB : A ∪ B = S.offDiag ∪ S'.offDiag := Finset.union_sdiff_self_eq_union
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  -- the slack on the pairs of the two triples
  have hsub : S.offDiag ∪ S'.offDiag ⊆ (S ∪ S').offDiag :=
    Finset.union_subset (Finset.offDiag_mono Finset.subset_union_left)
      (Finset.offDiag_mono Finset.subset_union_right)
  have hD : ∑ p ∈ (S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag), u p.1 p.2 ≤ 2 := by
    calc ∑ p ∈ (S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag), u p.1 p.2
        ≤ ∑ _p ∈ (S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag), (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => hu1 _ _
      _ = (((S ∪ S').offDiag \ (S.offDiag ∪ S'.offDiag)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 := by exact_mod_cast card_offDiag_union_sdiff_le hS hS' hint
  have hsplit := Finset.sum_sdiff (f := fun p : Fin n × Fin n => u p.1 p.2) hsub
  have hsumAB : ∑ p ∈ A, u p.1 p.2 + ∑ p ∈ B, u p.1 p.2 =
      ∑ p ∈ S.offDiag ∪ S'.offDiag, u p.1 p.2 := by
    rw [← hAB, Finset.sum_union hdisj]
  have h4 : 4 ≤ ∑ p ∈ A, u p.1 p.2 + ∑ p ∈ B, u p.1 p.2 := by
    rw [hsumAB]
    linarith
  -- the excess on the pairs of the two triples
  have hwA : g * ∑ p ∈ A, u p.1 p.2 ≤ ∑ p ∈ A, u p.1 p.2 * w p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hle p hp) (hu0 _ _)
  have hwB : g' * ∑ p ∈ B, u p.1 p.2 ≤ ∑ p ∈ B, u p.1 p.2 * w p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hle' p (Finset.mem_sdiff.mp hp).1) (hu0 _ _)
  have hBnonneg : 0 ≤ ∑ p ∈ B, u p.1 p.2 := Finset.sum_nonneg fun p _ => hu0 _ _
  rw [← hAB, Finset.sum_union hdisj]
  nlinarith [mul_nonneg (sub_nonneg.mpr hgg) (sub_nonneg.mpr htri),
    mul_nonneg hg' (sub_nonneg.mpr h4)]

/-- The hypotheses on a family of triples under which the pairs outside the tour can be charged to
the triples: `u` is the slack `1 - x` of a pair, `w` its excess and `γ S` the term of a triple. -/
structure Chargeable (u w : Fin n → Fin n → ℝ) (γ : Finset (Fin n) → ℝ)
    (𝒮 : Finset (Finset (Fin n))) : Prop where
  card : ∀ S ∈ 𝒮, S.card = 3
  nonneg : ∀ S ∈ 𝒮, 0 ≤ γ S
  le : ∀ S ∈ 𝒮, ∀ p ∈ S.offDiag, γ S ≤ w p.1 p.2
  link : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
    2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S''
  tri : ∀ S ∈ 𝒮, 2 ≤ ∑ p ∈ S.offDiag, u p.1 p.2
  four : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → 2 ≤ (S ∩ S').card →
    6 ≤ ∑ p ∈ (S ∪ S').offDiag, u p.1 p.2

theorem Chargeable.mono {u w : Fin n → Fin n → ℝ} {γ : Finset (Fin n) → ℝ}
    {𝒮 𝒯 : Finset (Finset (Fin n))} (h : Chargeable u w γ 𝒮) (hsub : 𝒯 ⊆ 𝒮) :
    Chargeable u w γ 𝒯 where
  card S hS := h.card S (hsub hS)
  nonneg S hS := h.nonneg S (hsub hS)
  le S hS := h.le S (hsub hS)
  link S hS S' hS' S'' hS'' := h.link S (hsub hS) S' (hsub hS') S'' (hsub hS'')
  tri S hS := h.tri S (hsub hS)
  four S hS S' hS' := h.four S (hsub hS) S' (hsub hS')

/-- The charging lemma: the slack-weighted excess of any set `P` of ordered pairs that contains
the pairs of all triples of the family is at least twice the sum of the terms. (Every unordered
pair appears in both orders, which gives the factor `2`.) -/
theorem charging {u w : Fin n → Fin n → ℝ} {γ : Finset (Fin n) → ℝ} (hu0 : ∀ a b, 0 ≤ u a b)
    (hu1 : ∀ a b, u a b ≤ 1) (hw : ∀ a b, 0 ≤ w a b) :
    ∀ 𝒮 : Finset (Finset (Fin n)), Chargeable u w γ 𝒮 →
      ∀ P : Finset (Fin n × Fin n), (∀ S ∈ 𝒮, S.offDiag ⊆ P) →
        2 * ∑ S ∈ 𝒮, γ S ≤ ∑ p ∈ P, u p.1 p.2 * w p.1 p.2 := by
  intro 𝒮
  induction 𝒮 using Finset.strongInduction with
  | H 𝒮 ih =>
    intro hC P hP
    rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
    · rw [Finset.sum_empty, mul_zero]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hu0 _ _) (hw _ _)
    · by_cases hex : ∃ S' ∈ 𝒮, S' ≠ S ∧ 2 ≤ (S ∩ S').card
      · -- `S` and `S'` have a common pair: remove both
        obtain ⟨S', hS', hne, hint⟩ := hex
        have hS'e : S' ∈ 𝒮.erase S := Finset.mem_erase.mpr ⟨hne, hS'⟩
        have hint' : 2 ≤ (S' ∩ S).card := by rwa [Finset.inter_comm]
        have hsubfam : (𝒮.erase S).erase S' ⊆ 𝒮 :=
          (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hss : (𝒮.erase S).erase S' ⊂ 𝒮 :=
          Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) (Finset.erase_ssubset hS)
        have hQ : S.offDiag ∪ S'.offDiag ⊆ P := Finset.union_subset (hP S hS) (hP S' hS')
        have hrest : ∀ T ∈ (𝒮.erase S).erase S', T.offDiag ⊆ P \ (S.offDiag ∪ S'.offDiag) := by
          intro T hT p hp
          have hT1 := Finset.mem_erase.mp hT
          have hT2 := Finset.mem_erase.mp hT1.2
          refine Finset.mem_sdiff.mpr ⟨hP T hT2.2 hp, fun hmem => ?_⟩
          rcases Finset.mem_union.mp hmem with h | h
          · exact hT1.1 (hC.link S hS T hT2.2 S' hS' hT2.1 hne
              (two_le_card_inter_of_mem_offDiag h hp) hint)
          · exact hT2.1 (hC.link S' hS' T hT2.2 S hS hT1.1 (Ne.symm hne)
              (two_le_card_inter_of_mem_offDiag h hp) hint')
        have hih := ih _ hss (hC.mono hsubfam) _ hrest
        have hcouple : 2 * (γ S + γ S') ≤
            ∑ p ∈ S.offDiag ∪ S'.offDiag, u p.1 p.2 * w p.1 p.2 := by
          rcases le_total (γ S') (γ S) with hgg | hgg
          · exact couple_bound hu0 hu1 (hC.card S hS) (hC.card S' hS') hint (hC.nonneg S' hS') hgg
              (hC.le S hS) (hC.le S' hS') (hC.tri S hS) (hC.four S hS S' hS' (Ne.symm hne) hint)
          · have h := couple_bound hu0 hu1 (hC.card S' hS') (hC.card S hS) hint' (hC.nonneg S hS)
              hgg (hC.le S' hS') (hC.le S hS) (hC.tri S' hS')
              (hC.four S' hS' S hS hne hint')
            rw [Finset.union_comm, add_comm]
            exact h
        have hsumfam : γ S + (γ S' + ∑ T ∈ (𝒮.erase S).erase S', γ T) = ∑ T ∈ 𝒮, γ T := by
          rw [Finset.add_sum_erase _ _ hS'e, Finset.add_sum_erase _ _ hS]
        have hsplit := Finset.sum_sdiff (f := fun p : Fin n × Fin n => u p.1 p.2 * w p.1 p.2) hQ
        linarith
      · -- `S` has no pair in common with another triple: remove it
        have hss : 𝒮.erase S ⊂ 𝒮 := Finset.erase_ssubset hS
        have hrest : ∀ T ∈ 𝒮.erase S, T.offDiag ⊆ P \ S.offDiag := by
          intro T hT p hp
          have hT1 := Finset.mem_erase.mp hT
          refine Finset.mem_sdiff.mpr ⟨hP T hT1.2 hp, fun hmem => ?_⟩
          exact hex ⟨T, hT1.2, hT1.1, two_le_card_inter_of_mem_offDiag hmem hp⟩
        have hih := ih _ hss (hC.mono (Finset.erase_subset _ _)) _ hrest
        have hone := triple_bound hu0 (hC.nonneg S hS) (hC.le S hS) (hC.tri S hS)
        have hsumfam : γ S + ∑ T ∈ 𝒮.erase S, γ T = ∑ T ∈ 𝒮, γ T :=
          Finset.add_sum_erase _ _ hS
        have hsplit := Finset.sum_sdiff (f := fun p : Fin n × Fin n => u p.1 p.2 * w p.1 p.2)
          (hP S hS)
        linarith

/-! ### The inequality in the linear program -/

/-- The charging step in the linear program (proof of Lemma 8.1 and Remark 8.2(b) of the paper).
If `x` has at most two edges inside every triple of `𝒮` and at most three edges among the four
points of two triples of `𝒮` with a common pair, then the values `(1 - x u v) * w u v` over the
ordered pairs of different points sum to at least twice the sum of the terms `γ S`. -/
theorem slack_charging (x : Fin n → Fin n → ℝ) (hx : IsFracTwoMatching x)
    (w : Fin n → Fin n → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (𝒮 : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ)
    (h3 : ∀ S ∈ 𝒮, S.card = 3) (hγ0 : ∀ S ∈ 𝒮, 0 ≤ γ S)
    (hγ : ∀ S ∈ 𝒮, ∀ p ∈ S.offDiag, γ S ≤ w p.1 p.2)
    (hlink : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
      2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'')
    (htri : ∀ S ∈ 𝒮, ∑ p ∈ S.offDiag, x p.1 p.2 ≤ 4)
    (hfour : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → 2 ≤ (S ∩ S').card →
      ∑ p ∈ (S ∪ S').offDiag, x p.1 p.2 ≤ 6) :
    2 * ∑ S ∈ 𝒮, γ S ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - x p.1 p.2) * w p.1 p.2 := by
  -- slack of a pair
  have hslack : ∀ T : Finset (Fin n), ∑ p ∈ T.offDiag, (1 - x p.1 p.2) =
      (T.card : ℝ) * (T.card : ℝ) - (T.card : ℝ) - ∑ p ∈ T.offDiag, x p.1 p.2 := by
    intro T
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card]
    have hle : T.card ≤ T.card * T.card := Nat.le_mul_self _
    rw [Nat.cast_sub hle, Nat.cast_mul]
  have hC : Chargeable (fun a b => 1 - x a b) w γ 𝒮 :=
    { card := h3
      nonneg := hγ0
      le := hγ
      link := hlink
      tri := by
        intro S hS
        have h := hslack S
        rw [h3 S hS] at h
        have := htri S hS
        rw [h]
        norm_num
        linarith
      four := by
        intro S hS S' hS' hne hint
        have hcard : (S ∪ S').card = 4 := by
          have h1 := Finset.card_union_add_card_inter S S'
          have h2 : (S ∩ S').card ≤ 2 := by
            by_contra hcon
            have h3' : (S ∩ S').card = 3 := by
              have := Finset.card_le_card (Finset.inter_subset_left : S ∩ S' ⊆ S)
              rw [h3 S hS] at this
              omega
            have e1 : S ∩ S' = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [h3', h3 S hS])
            have e2 : S ∩ S' = S' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [h3', h3 S' hS'])
            exact hne (e1.symm.trans e2)
          rw [h3 S hS, h3 S' hS'] at h1
          omega
        change 6 ≤ ∑ p ∈ (S ∪ S').offDiag, (1 - x p.1 p.2)
        have h := hslack (S ∪ S')
        rw [hcard] at h
        have := hfour S hS S' hS' hne hint
        rw [h]
        norm_num
        linarith }
  exact charging (fun a b => sub_nonneg.mpr (hx.le_one a b))
    (fun a b => by linarith [hx.nonneg a b]) hw 𝒮 hC
    (univ : Finset (Fin n)).offDiag (fun S _ => Finset.offDiag_mono (Finset.subset_univ S))

/-- **Lemma 8.1 of the paper in linear programming form** (Remark 8.2(b)). Let `x` be a point of
the degree-two linear program, and let `𝒮` be a family of three-point sets in which every triple
has a pair in common with at most one other triple. Suppose that `x` has at most two edges inside
every triple of `𝒮` and at most three edges among the four points of two triples of `𝒮` with a
common pair (the sums below count every edge twice). If `γ S` is at most the excess of every pair
of `S`, then the cost of `x` is at least
`2 * ∑ u, y u - ∑ {u,v}, w u v + ∑ S ∈ 𝒮, γ S`. -/
theorem lpCost_ge_of_linked_triples (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (x : Fin n → Fin n → ℝ) (hx : IsFracTwoMatching x) (y : Fin n → ℝ)
    (𝒮 : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ)
    (h3 : ∀ S ∈ 𝒮, S.card = 3) (hγ0 : ∀ S ∈ 𝒮, 0 ≤ γ S)
    (hγ : ∀ S ∈ 𝒮, ∀ p ∈ S.offDiag, γ S ≤ excess d y p.1 p.2)
    (hlink : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
      2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'')
    (htri : ∀ S ∈ 𝒮, ∑ p ∈ S.offDiag, x p.1 p.2 ≤ 4)
    (hfour : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → 2 ≤ (S ∩ S').card →
      ∑ p ∈ (S ∪ S').offDiag, x p.1 p.2 ≤ 6) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ 𝒮, γ S ≤ lpCost d x := by
  have hcharge := slack_charging x hx (excess d y) (excess_nonneg d y) 𝒮 γ h3 hγ0 hγ hlink
    htri hfour
  have hpair := pair_inequality d x hx y
  have hcost := two_mul_lpCost d x hd hx
  have hxw : ∑ u, ∑ v, x u v * excess d y u v =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, x p.1 p.2 * excess d y p.1 p.2 :=
    (sum_offDiag_univ_of_self _ fun u => by rw [hx.self u, zero_mul]).symm
  have hw2 := two_mul_pairSum (excess d y) (excess_symm d hd y)
  have hsplit : ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - x p.1 p.2) * excess d y p.1 p.2 =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, excess d y p.1 p.2 -
        ∑ p ∈ (univ : Finset (Fin n)).offDiag, x p.1 p.2 * excess d y p.1 p.2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith

/-! ### Tours -/

/-- The edge matrix of a tour through at least three points is a point of the degree-two linear
program. -/
theorem isFracTwoMatching_edgeMat {c : Perm (Fin n)} (hc : IsFullCycle c) (hn : 3 ≤ n) :
    IsFracTwoMatching (edgeMat c) where
  symm := edgeMat_symm c
  self := edgeMat_self hc (by omega)
  nonneg := edgeMat_nonneg c
  le_one := edgeMat_le_one hc hn
  degree := sum_edgeMat c

/-- The cost of the edge matrix of a tour is the length of the tour. -/
theorem lpCost_edgeMat (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u) (hn : 3 ≤ n)
    (σ : Perm (Fin n)) : lpCost d (edgeMat (tourSucc σ)) = tourLen d σ := by
  have h1 := two_mul_lpCost d _ hd (isFracTwoMatching_edgeMat (isFullCycle_tourSucc σ) hn)
  have h2 := tourLen_eq_sum_edgeMat d hd σ
  linarith

/-- **Lemma 8.1 of the paper.** Let `σ` be a tour through `n ≥ 5` points, `y` any potentials, and
`𝒮` a family of three-point sets in which every triple has a pair in common with at most one other
triple. If `γ S` is nonnegative and at most the excess of every pair of `S`, then
`2 * ∑ u, y u - ∑ {u,v}, w u v + ∑ S ∈ 𝒮, γ S ≤ tourLen d σ`. -/
theorem tourLen_ge_of_linked_triples' (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, d u v = d v u) (σ : Perm (Fin n)) (y : Fin n → ℝ)
    (𝒮 : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ)
    (h3 : ∀ S ∈ 𝒮, S.card = 3) (hγ0 : ∀ S ∈ 𝒮, 0 ≤ γ S)
    (hγ : ∀ S ∈ 𝒮, ∀ p ∈ S.offDiag, γ S ≤ excess d y p.1 p.2)
    (hlink : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
      2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'') :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ 𝒮, γ S ≤ tourLen d σ := by
  have hc := isFullCycle_tourSucc σ
  rw [← lpCost_edgeMat d hd (by omega) σ]
  have hproper : ∀ T : Finset (Fin n), T.card ≤ 4 → T ≠ univ := by
    intro T hT h
    rw [h, Finset.card_univ, Fintype.card_fin] at hT
    omega
  apply lpCost_ge_of_linked_triples d hd _ (isFracTwoMatching_edgeMat hc (by omega)) y 𝒮 γ h3 hγ0
    hγ hlink
  · intro S hS
    have hS3 := h3 S hS
    have h := sum_offDiag_edgeMat_le hc S (Finset.card_pos.mp (by omega))
      (hproper S (by omega))
    rw [hS3] at h
    norm_num at h
    linarith
  · intro S hS S' hS' _ hint
    have hcard : (S ∪ S').card ≤ 4 := by
      have h1 := Finset.card_union_add_card_inter S S'
      rw [h3 S hS, h3 S' hS'] at h1
      omega
    have hpos : 0 < (S ∪ S').card := by
      have := Finset.card_le_card (Finset.subset_union_left : S ⊆ S ∪ S')
      rw [h3 S hS] at this
      omega
    have h := sum_offDiag_edgeMat_le hc (S ∪ S') (Finset.card_pos.mp hpos) (hproper _ hcard)
    have hcard' : ((S ∪ S').card : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith

/-- **Lemma 8.1 of the paper**, with the smallest excess of every triple as its term. -/
theorem tourLen_ge_of_linked_triples (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, d u v = d v u) (σ : Perm (Fin n)) (y : Fin n → ℝ)
    (𝒮 : Finset (Finset (Fin n))) (h3 : ∀ S ∈ 𝒮, S.card = 3)
    (hlink : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ∀ S'' ∈ 𝒮, S' ≠ S → S'' ≠ S →
      2 ≤ (S ∩ S').card → 2 ≤ (S ∩ S'').card → S' = S'') :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ 𝒮, minExcess d y S ≤ tourLen d σ :=
  tourLen_ge_of_linked_triples' hn d hd σ y 𝒮 (minExcess d y) h3
    (fun S _ => minExcess_nonneg d y S) (fun S _ p hp => minExcess_le d y S p hp) hlink

/-- **Lemma 3.1 of the paper.** Let `σ` be a tour through `n ≥ 4` points, `y` any potentials, and
`𝒮` a family of pairwise disjoint three-point sets. Then
`2 * ∑ u, y u - ∑ {u,v}, w u v + ∑ S ∈ 𝒮, min {w u v : {u,v} ⊆ S} ≤ tourLen d σ`. -/
theorem tourLen_ge_of_disjoint_triples (hn : 4 ≤ n) (d : Fin n → Fin n → ℝ)
    (hd : ∀ u v, d u v = d v u) (σ : Perm (Fin n)) (y : Fin n → ℝ)
    (𝒮 : Finset (Finset (Fin n))) (h3 : ∀ S ∈ 𝒮, S.card = 3)
    (hdisj : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → Disjoint S S') :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ 𝒮, minExcess d y S ≤ tourLen d σ := by
  have hc := isFullCycle_tourSucc σ
  rw [← lpCost_edgeMat d hd (by omega) σ]
  have hno : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, S ≠ S' → ¬ 2 ≤ (S ∩ S').card := by
    intro S hS S' hS' hne h
    have h0 : (S ∩ S').card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (hdisj S hS S' hS' hne))
    omega
  apply lpCost_ge_of_linked_triples d hd _ (isFracTwoMatching_edgeMat hc (by omega)) y 𝒮
    (minExcess d y) h3 (fun S _ => minExcess_nonneg d y S)
    (fun S _ p hp => minExcess_le d y S p hp)
  · intro S hS S' hS' _ _ hne' _ hint _
    exact absurd hint (hno S hS S' hS' (Ne.symm hne'))
  · intro S hS
    have hS3 := h3 S hS
    have hproper : S ≠ univ := by
      intro h
      rw [h, Finset.card_univ, Fintype.card_fin] at hS3
      omega
    have h := sum_offDiag_edgeMat_le hc S (Finset.card_pos.mp (by omega)) hproper
    rw [hS3] at h
    norm_num at h
    linarith
  · intro S hS S' hS' hne hint
    exact absurd hint (hno S hS S' hS' hne)

end TSPConstant
