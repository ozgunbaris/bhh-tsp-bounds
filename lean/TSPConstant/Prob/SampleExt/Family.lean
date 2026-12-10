/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt.Degree

/-!
# The events `O_k`, `Q_k` of the triples of `𝓕⁺`

Helper module of `Prob/SampleExt` (package WP-P2b), free of the torus model. The family `𝓕⁺`
(Definition 8.4, paper:1160-1170) is rank-based through `N₂`, so `famSum` is invariant under
relabelling only without ties (`famSum_comp_perm` of WP-P2a). The term packages WP-T4 and WP-T5
bound it through strict events instead (`arch_probability.md` Sections 5.5, 5.6), which this
module defines for a three-point set `S` and a vertex `q ∈ S`:

* `strictVertex d S v`: every point outside `S` is strictly farther from `v` than the other
  vertices (the condition `t_v > m_v`, paper:716, :1345); the event `C` of WP-P2a is
  `strictC d S ↔ ∀ v ∈ S, strictVertex d S v` (`strictC_iff_forall_strictVertex`);
* `openCount d S q`: the number `j_S` of points outside `S` within distance `m_q` of `q`
  (Definition 8.4), `m_q` the longer side of `S` at `q`;
* `strictO d S q`: the event `O_k` with `q = v_k` (paper:1322, :1345): the two other vertices
  strictly closed and `j_S = 1`; `strictQ d S q`: the event `Q_k` (paper:1553), the same with
  `j_S ≥ 2`.

On these events `S ∈ 𝓕⁺` (`mem_famPlus_of_strictVertex`), `d₃` of a strictly closed vertex is its
distance to the nearest outside point (`third_eq_of_strictVertex`, Lemma 8.5(a)), on `O_k` the
open vertex has `d₃(q) = m_q` (`third_eq_of_strictO`, Lemma 8.5(b)), and on `Q_k`
`d₃(q) ≤ m_q` (`third_le_of_strictQ`). At most one of the seven events `C`, `O_k`, `Q_k`
(`k = 1, 2, 3`) occurs (paper:1323; `not_strictO_of_strictC` and the other lemmas of the section
"Disjointness"), so `sum_strictEvents_le_famSum` bounds `famSum` pathwise. The events are strict
and value-based: `strictVertex_comp_perm`, `openCount_comp_perm`, `strictO_comp_perm`,
`strictQ_comp_perm`; `measurableSet_strictVertex`, `measurableSet_strictO`,
`measurableSet_strictQ`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

variable {n : ℕ}

/-! ### The events -/

/-- The vertex `v` of `S` is **strictly closed** in `S`: every point outside `S` is strictly
farther from `v` than every other vertex of `S` (the condition `t_v > m_v` of paper:716 and
paper:1345). -/
def strictVertex (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d v u < d v q

/-- The `Decidable` instance of `strictVertex` (classical). -/
instance decidableStrictVertex (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (v : Fin n) :
    Decidable (strictVertex d S v) :=
  Classical.dec _

/-- The event `C` of WP-P2a is the event that every vertex is strictly closed. -/
theorem strictC_iff_forall_strictVertex (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    strictC d S ↔ ∀ v ∈ S, strictVertex d S v := Iff.rfl

/-- The number `j_S` of Definition 8.4 (paper:1166): the points outside `S` within distance `m_q`
of `q`, where `m_q` is the longer side of `S` at `q` (a point `p` counts when `d q p ≤ d q u` for
some other vertex `u`). -/
def openCount (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (q : Fin n) : ℕ :=
  (Finset.univ.filter fun p => p ∉ S ∧ ∃ u ∈ S, u ≠ q ∧ d q p ≤ d q u).card

/-- **The event `O_k`** for the set `S` and its vertex `q = v_k` (paper:1322, :1345): the two other
vertices are strictly closed (`t_e > m_e`, `t_f > m_f`) and exactly one point outside `S` lies
within distance `m_q` of `q` (`N_k = 1`). -/
def strictO (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (q : Fin n) : Prop :=
  (∀ v ∈ S, v ≠ q → strictVertex d S v) ∧ openCount d S q = 1

/-- **The event `Q_k`** for the set `S` and its vertex `q = v_k` (paper:1322, :1553): the two other
vertices are strictly closed and at least two points outside `S` lie within distance `m_q` of `q`
(`N_k(m_k) ≥ 2`). -/
def strictQ (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (q : Fin n) : Prop :=
  (∀ v ∈ S, v ≠ q → strictVertex d S v) ∧ 2 ≤ openCount d S q

/-- The `Decidable` instance of `strictO` (classical), for functionals written with `if`. -/
instance decidableStrictO (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (q : Fin n) :
    Decidable (strictO d S q) :=
  Classical.dec _

/-- The `Decidable` instance of `strictQ` (classical), for functionals written with `if`. -/
instance decidableStrictQ (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (q : Fin n) :
    Decidable (strictQ d S q) :=
  Classical.dec _

/-! ### Consequences -/

/-- A strictly closed vertex of a three-point set has the other two vertices as its two nearest
points (`nearest_eq_of_strict`). -/
theorem nearest_two_eq_of_strictVertex {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card = 3) {v : Fin n} (hv : v ∈ S) (h : strictVertex d S v) :
    nearest d 2 v = S.erase v :=
  WP_P2b.nearest_eq_of_strict_matrix (Finset.notMem_erase v S)
    (by rw [Finset.card_erase_of_mem hv, hS])
    fun p hp q hq hqv => h p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp) q
      fun hqS => hq (Finset.mem_erase.mpr ⟨hqv, hqS⟩)

/-- A strictly closed vertex is closed (paper:1159). -/
theorem isClosedIn_of_strictVertex {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card = 3) {v : Fin n} (hv : v ∈ S) (h : strictVertex d S v) :
    (sampleNear d).IsClosedIn v S := by
  change S = insert v (nearest d 2 v)
  rw [nearest_two_eq_of_strictVertex hS hv h, Finset.insert_erase hv]

/-- **Lemma 8.5(a) on the strict events**: `d₃` of a strictly closed vertex `v` of a three-point
set is its distance to the nearest point outside the set (`t_v`), for `n ≥ 4`; the same
`minOn` form as `closed_of_strict`. -/
theorem third_eq_of_strictVertex (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card = 3) {v : Fin n} (hv : v ∈ S) (h : strictVertex d S v) :
    third d v = minOn (Finset.univ.filter fun q => q ∉ S) (d v) := by
  set T := Finset.univ.filter fun q => q ∉ S with hT
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := fun q _ => by
      by_contra hq
      exact hne (Finset.mem_univ q) hq
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hmin : minOn T (d v) = T.inf' hTne (d v) := by
    unfold minOn
    simp only [hTne, ↓reduceDIte]
  obtain ⟨q₀, hq₀T, hq₀⟩ := Finset.exists_mem_eq_inf' hTne (d v)
  have hq₀S : q₀ ∉ S := (Finset.mem_filter.mp hq₀T).2
  have hq₀v : q₀ ≠ v := fun e => hq₀S (e ▸ hv)
  apply le_antisymm
  · rw [third_le_iff hn, hmin, hq₀]
    have hsub : insert q₀ (S.erase v) ⊆
        (Finset.univ.erase v).filter fun p => d v p ≤ d v q₀ := by
      intro p hp
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq₀v, Finset.mem_univ _⟩, le_rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hp,
          Finset.mem_univ _⟩, (h p (Finset.mem_of_mem_erase hp)
            (Finset.ne_of_mem_erase hp) q₀ hq₀S).le⟩
    have hcard : (insert q₀ (S.erase v)).card = 3 := by
      rw [Finset.card_insert_of_notMem (fun e => hq₀S (Finset.mem_of_mem_erase e)),
        Finset.card_erase_of_mem hv, hS]
    have := Finset.card_le_card hsub
    omega
  · have h3 := card_nearest d (k := 3) (by omega) v
    have h2 : (S.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hS]
    obtain ⟨q, hq3, hqS⟩ : ∃ q ∈ nearest d 3 v, q ∉ S.erase v := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show nearest d 3 v ⊆ S.erase v from hall)
      omega
    have hqv := (mem_nearest.mp hq3).1
    have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e => hqS (Finset.mem_erase.mpr ⟨hqv, e⟩)⟩
    exact (minOn_le hqT).trans (le_third hq3)

/-- A three-point set with two strictly closed vertices (the vertices other than `q`) belongs to
`𝓕⁺` (Definition 8.4): this holds on `C`, `O_k` and `Q_k`. -/
theorem mem_famPlus_of_strictVertex {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card = 3) {q : Fin n} (hq : q ∈ S) (h : ∀ v ∈ S, v ≠ q → strictVertex d S v) :
    S ∈ (sampleNear d).famPlus := by
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp
    (show (S.erase q).card = 2 by rw [Finset.card_erase_of_mem hq, hS])
  have ha : a ∈ S.erase q := by rw [hSab]; simp
  have hb : b ∈ S.erase q := by rw [hSab]; simp
  refine NearData.mem_famPlus.mpr ⟨hS, a, Finset.mem_of_mem_erase ha, b,
    Finset.mem_of_mem_erase hb, hab, ?_, ?_⟩
  · exact isClosedIn_of_strictVertex hS (Finset.mem_of_mem_erase ha)
      (h a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha))
  · exact isClosedIn_of_strictVertex hS (Finset.mem_of_mem_erase hb)
      (h b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))

/-- At a strictly closed vertex no outside point is within the longer side. -/
theorem openCount_eq_zero_of_strictVertex {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q : Fin n} (h : strictVertex d S q) : openCount d S q = 0 := by
  unfold openCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨hpS, u, hu, huq, hle⟩
  exact absurd hle (not_le.mpr (h u hu huq p hpS))

/-- **Lemma 8.5(b) on the event `O_k`**: if `f` is a vertex at the longer side `m_q` of `S` at the
open vertex `q` (the far vertex), then `d₃(q) = d(q, f) = m_q`: the three nearest points of `q`
are the two other vertices and the one outside point within `m_q`. -/
theorem third_eq_of_strictO {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} (hS : S.card = 3)
    {q f : Fin n} (hq : q ∈ S) (hf : f ∈ S) (hfq : f ≠ q)
    (hmax : ∀ u ∈ S, u ≠ q → d q u ≤ d q f) (h : strictO d S q) : third d q = d q f := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp h.2
  have hp₀mem : p₀ ∈ Finset.univ.filter fun p => p ∉ S ∧ ∃ u ∈ S, u ≠ q ∧ d q p ≤ d q u := by
    rw [hp₀]
    exact Finset.mem_singleton_self p₀
  obtain ⟨hp₀S, u₀, hu₀, hu₀q, hp₀u⟩ := (Finset.mem_filter.mp hp₀mem).2
  have hp₀f : d q p₀ ≤ d q f := hp₀u.trans (hmax u₀ hu₀ hu₀q)
  have hp₀q : p₀ ≠ q := fun e => hp₀S (e ▸ hq)
  -- every other outside point is farther than every other vertex
  have hfar : ∀ q', q' ∉ S → q' ≠ p₀ → d q f < d q q' := by
    intro q' hq'S hq'p
    by_contra hle
    push Not at hle
    have : q' ∈ Finset.univ.filter fun p => p ∉ S ∧ ∃ u ∈ S, u ≠ q ∧ d q p ≤ d q u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'S, f, hf, hfq, hle⟩
    rw [hp₀, Finset.mem_singleton] at this
    exact hq'p this
  set P := insert p₀ (S.erase q) with hP
  have hNP : nearest d 3 q = P := by
    refine WP_P2b.nearest_eq_of_strict_matrix ?_ ?_ ?_
    · rw [hP, Finset.mem_insert, not_or]
      exact ⟨hp₀q.symm, Finset.notMem_erase q S⟩
    · rw [hP, Finset.card_insert_of_notMem (fun e => hp₀S (Finset.mem_of_mem_erase e)),
        Finset.card_erase_of_mem hq, hS]
    · intro p hp q' hq' hq'q
      rw [hP, Finset.mem_insert, not_or] at hq'
      have hq'S : q' ∉ S := fun e => hq'.2 (Finset.mem_erase.mpr ⟨hq'q, e⟩)
      have hlt := hfar q' hq'S hq'.1
      rw [hP, Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact lt_of_le_of_lt hp₀f hlt
      · exact lt_of_le_of_lt (hmax p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
          hlt
  apply le_antisymm
  · refine WP_P2a.third_le_of_forall ⟨p₀, by rw [hNP]; exact Finset.mem_insert_self _ _⟩
      fun p hp => ?_
    rw [hNP, hP, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hp₀f
    · exact hmax p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  · exact le_third (by rw [hNP, hP]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hfq, hf⟩))

/-- On the event `Q_k`, `d₃` of the open vertex is at most the longer side `m_q = d(q, f)`, for
`n ≥ 4` (at least two outside points and the far vertex lie within `m_q`). -/
theorem third_le_of_strictQ (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {q f : Fin n} (hq : q ∈ S) (hf : f ∈ S) (hfq : f ≠ q)
    (hmax : ∀ u ∈ S, u ≠ q → d q u ≤ d q f) (h : strictQ d S q) : third d q ≤ d q f := by
  rw [third_le_iff hn]
  set K := Finset.univ.filter fun p => p ∉ S ∧ ∃ u ∈ S, u ≠ q ∧ d q p ≤ d q u with hK
  have hsub : insert f K ⊆ (Finset.univ.erase q).filter fun p => d q p ≤ d q f := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hfq, Finset.mem_univ _⟩, le_rfl⟩
    · obtain ⟨hpS, u, hu, huq, hpu⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hpS (e ▸ hq),
        Finset.mem_univ _⟩, hpu.trans (hmax u hu huq)⟩
  have hfK : f ∉ K := fun e => (Finset.mem_filter.mp e).2.1 hf
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hfK] at hcard
  have h2 : 2 ≤ K.card := h.2
  omega

/-! ### Disjointness of the seven events (paper:1323) -/

/-- On the event `C` no vertex is the open vertex of `O_k`. -/
theorem not_strictO_of_strictC {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} {q : Fin n}
    (h : strictC d S) (hq : q ∈ S) : ¬ strictO d S q := fun hO => by
  have := openCount_eq_zero_of_strictVertex (h q hq)
  rw [hO.2] at this
  exact one_ne_zero this

/-- On the event `C` no vertex is the open vertex of `Q_k`. -/
theorem not_strictQ_of_strictC {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} {q : Fin n}
    (h : strictC d S) (hq : q ∈ S) : ¬ strictQ d S q := fun hQ => by
  have := openCount_eq_zero_of_strictVertex (h q hq)
  have := hQ.2
  omega

/-- On `O_k` at `q`, no other vertex is the open vertex of `O` or `Q`, because it is strictly
closed. -/
theorem openCount_eq_zero_of_strictO {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} {q q' : Fin n}
    (h : strictO d S q) (hq' : q' ∈ S) (hne : q' ≠ q) : openCount d S q' = 0 :=
  openCount_eq_zero_of_strictVertex (h.1 q' hq' hne)

/-- On `Q_k` at `q`, no other vertex is the open vertex of `O` or `Q`. -/
theorem openCount_eq_zero_of_strictQ {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} {q q' : Fin n}
    (h : strictQ d S q) (hq' : q' ∈ S) (hne : q' ≠ q) : openCount d S q' = 0 :=
  openCount_eq_zero_of_strictVertex (h.1 q' hq' hne)

/-- `O_k` and `Q_k` at the same vertex exclude each other (`j_S = 1` against `j_S ≥ 2`). -/
theorem not_strictQ_of_strictO {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} {q : Fin n}
    (h : strictO d S q) : ¬ strictQ d S q := fun hQ => by
  have := h.2
  have := hQ.2
  omega

/-! ### The pathwise bound of the triple terms of `𝓕⁺` -/

/-- **Pathwise bound of `famSum` by the events `C`, `O_k`, `Q_k`** (`arch_probability.md`
Section 5.4; paper:1322-1323): for every three-point set at most one of the seven events occurs,
and each of them puts the set into `𝓕⁺`, so the triple terms on the events sum to at most
`famSum`. -/
theorem sum_strictEvents_le_famSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard 3,
      ((if strictC d S then minExcess d (pot κ c d) S else 0) +
        ∑ q ∈ S, (if strictO d S q then minExcess d (pot κ c d) S else 0) +
        ∑ q ∈ S, (if strictQ d S q then minExcess d (pot κ c d) S else 0)) ≤
      famSum κ c d := by
  have hfam : famSum κ c d = ∑ S ∈ Finset.univ.powersetCard 3,
      if (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (sampleNear d).IsClosedIn a S ∧
        (sampleNear d).IsClosedIn b S) then minExcess d (pot κ c d) S else 0 := by
    unfold famSum NearData.famPlus
    rw [Finset.sum_filter]
  rw [hfam]
  refine Finset.sum_le_sum fun S hS => ?_
  have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
  have hm : 0 ≤ minExcess d (pot κ c d) S := minExcess_nonneg _ _ _
  -- the right side is the triple term once two vertices are strictly closed
  have hR : ∀ q ∈ S, (∀ v ∈ S, v ≠ q → strictVertex d S v) →
      (if (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (sampleNear d).IsClosedIn a S ∧
        (sampleNear d).IsClosedIn b S) then minExcess d (pot κ c d) S else 0) =
        minExcess d (pot κ c d) S := fun q hq h =>
    ite_eq_left (NearData.mem_famPlus.mp (mem_famPlus_of_strictVertex hS3 hq h)).2
  have hR0 : 0 ≤ (if (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (sampleNear d).IsClosedIn a S ∧
      (sampleNear d).IsClosedIn b S) then minExcess d (pot κ c d) S else 0) := by
    split_ifs
    · exact hm
    · exact le_rfl
  by_cases hC : strictC d S
  · obtain ⟨q, hq⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [hR q hq fun v hv _ => hC v hv, ite_eq_left hC,
      Finset.sum_eq_zero fun q hq => ite_eq_right (not_strictO_of_strictC hC hq),
      Finset.sum_eq_zero fun q hq => ite_eq_right (not_strictQ_of_strictC hC hq)]
    linarith
  rw [ite_eq_right hC, zero_add]
  by_cases hO : ∃ q ∈ S, strictO d S q
  · obtain ⟨q, hq, hOq⟩ := hO
    rw [hR q hq hOq.1, Finset.sum_eq_single_of_mem q hq fun q' hq' hne =>
      ite_eq_right fun h' => by
        have := openCount_eq_zero_of_strictO hOq hq' hne
        rw [h'.2] at this
        exact one_ne_zero this,
      ite_eq_left hOq, Finset.sum_eq_zero fun q' hq' => ite_eq_right fun h' => by
        by_cases hne : q' = q
        · subst hne
          exact not_strictQ_of_strictO hOq h'
        · have := openCount_eq_zero_of_strictO hOq hq' hne
          have := h'.2
          omega]
    linarith
  push Not at hO
  rw [Finset.sum_eq_zero fun q hq => ite_eq_right (hO q hq), zero_add]
  by_cases hQ : ∃ q ∈ S, strictQ d S q
  · obtain ⟨q, hq, hQq⟩ := hQ
    rw [hR q hq hQq.1, Finset.sum_eq_single_of_mem q hq fun q' hq' hne =>
      ite_eq_right fun h' => by
        have := openCount_eq_zero_of_strictQ hQq hq' hne
        have := h'.2
        omega,
      ite_eq_left hQq]
  push Not at hQ
  rw [Finset.sum_eq_zero fun q hq => ite_eq_right (hQ q hq)]
  exact hR0

/-! ### Relabelling -/

/-- Strict closedness in the relabelled matrix is strict closedness of the image vertex in the
image set. -/
theorem strictVertex_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (v : Fin n) :
    strictVertex (fun a b => d (σ a) (σ b)) S v ↔ strictVertex d (S.map σ.toEmbedding) (σ v) := by
  constructor
  · intro h u hu huv q hq
    rw [Finset.mem_map_equiv] at hu hq
    have := h _ hu (fun e => huv (by rw [← e, Equiv.apply_symm_apply])) (σ.symm q) hq
    simpa only [Equiv.apply_symm_apply] using this
  · intro h u hu huv q hq
    exact h (σ u) (Finset.mem_map_of_mem _ hu) (fun e => huv (σ.injective e)) (σ q)
      (by rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply])

/-- The count `j_S` of the relabelled matrix is the count of the image set at the image vertex. -/
theorem openCount_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (q : Fin n) :
    openCount (fun a b => d (σ a) (σ b)) S q = openCount d (S.map σ.toEmbedding) (σ q) := by
  unfold openCount
  refine Finset.card_equiv σ fun p => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨u, hu, huq, hle⟩
    exact ⟨σ u, by rwa [Equiv.symm_apply_apply], fun e => huq (σ.injective e), hle⟩
  · rintro ⟨u, hu, huq, hle⟩
    refine ⟨σ.symm u, hu, fun e => huq (by rw [← e, Equiv.apply_symm_apply]), ?_⟩
    rwa [Equiv.apply_symm_apply]

/-- The event `O_k` of the relabelled matrix is the event `O_k` of the image set at the image
vertex. -/
theorem strictO_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (q : Fin n) :
    strictO (fun a b => d (σ a) (σ b)) S q ↔ strictO d (S.map σ.toEmbedding) (σ q) := by
  unfold strictO
  rw [openCount_comp_perm, Finset.forall_mem_map]
  refine and_congr (forall₂_congr fun v _ => ?_) Iff.rfl
  rw [strictVertex_comp_perm, Equiv.coe_toEmbedding, Ne, Ne, EmbeddingLike.apply_eq_iff_eq]

/-- The event `Q_k` of the relabelled matrix is the event `Q_k` of the image set at the image
vertex. -/
theorem strictQ_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (q : Fin n) :
    strictQ (fun a b => d (σ a) (σ b)) S q ↔ strictQ d (S.map σ.toEmbedding) (σ q) := by
  unfold strictQ
  rw [openCount_comp_perm, Finset.forall_mem_map]
  refine and_congr (forall₂_congr fun v _ => ?_) Iff.rfl
  rw [strictVertex_comp_perm, Equiv.coe_toEmbedding, Ne, Ne, EmbeddingLike.apply_eq_iff_eq]

/-! ### Measurability -/

/-- Strict closedness is measurable in the distance matrix. -/
theorem measurableSet_strictVertex (S : Finset (Fin n)) (v : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | strictVertex d S v} := by
  refine measurableSet_setOfPred.2 ?_
  exact Measurable.forall fun u => Measurable.imp measurable_const <|
    Measurable.imp measurable_const <| Measurable.forall fun q =>
      Measurable.imp measurable_const <| measurableSet_setOfPred.1 <|
        measurableSet_lt (WP_P2a.measurable_entry v u) (WP_P2a.measurable_entry v q)

/-- Every condition on the count `j_S` is measurable in the distance matrix. -/
theorem measurableSet_openCount (S : Finset (Fin n)) (q : Fin n) (Q : ℕ → Prop) :
    MeasurableSet {d : Fin n → Fin n → ℝ | Q (openCount d S q)} := by
  have hmem : ∀ p, MeasurableSet {d : Fin n → Fin n → ℝ |
      p ∈ Finset.univ.filter fun p => p ∉ S ∧ ∃ u ∈ S, u ≠ q ∧ d q p ≤ d q u} := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine measurableSet_setOfPred.2 (Measurable.and measurable_const ?_)
    exact Measurable.exists fun u => Measurable.and measurable_const <|
      Measurable.and measurable_const <| measurableSet_setOfPred.1 <|
        measurableSet_le (WP_P2a.measurable_entry q p) (WP_P2a.measurable_entry q u)
  exact WP_P2a.measurableSet_setOf_of_fibers (WP_P2a.measurableSet_fiber_of_mem hmem)
    fun P => Q P.card

/-- The event that the vertices other than `q` are strictly closed is measurable. -/
theorem measurableSet_strictVertex_others (S : Finset (Fin n)) (q : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | ∀ v ∈ S, v ≠ q → strictVertex d S v} := by
  refine measurableSet_setOfPred.2 ?_
  exact Measurable.forall fun v => Measurable.imp measurable_const <|
    Measurable.imp measurable_const <| measurableSet_setOfPred.1 (measurableSet_strictVertex S v)

/-- The event `O_k` is measurable in the distance matrix. -/
theorem measurableSet_strictO (S : Finset (Fin n)) (q : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | strictO d S q} :=
  (measurableSet_strictVertex_others S q).inter (measurableSet_openCount S q fun k => k = 1)

/-- The event `Q_k` is measurable in the distance matrix. -/
theorem measurableSet_strictQ (S : Finset (Fin n)) (q : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | strictQ d S q} :=
  (measurableSet_strictVertex_others S q).inter (measurableSet_openCount S q fun k => 2 ≤ k)

end

end TSPConstant
