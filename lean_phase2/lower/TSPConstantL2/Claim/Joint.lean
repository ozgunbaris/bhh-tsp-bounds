/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Sample
import TSPConstantL2.Claim.Term

/-!
# The tour inequality with claims (Theorem 5.4 and Lemma 5.6 of the proof note; label C1)

Phase-1 Theorem 8.38 (`TSPConstant.NearData.joint_abstract`, `Joint.lean`) with the claims
`N.claimTerm w` of Mfc.5t in place of the degree terms `N.degTerm w`, and the length inequality
Lemma 8.48 (`tourLen_ge_B5`, `tourLen_ge_B5_sample`, `Combined.lean`, `Sample.lean`) in the same
form:

* `NearData.outside_bound_claim`: Part B of the proof of Theorem 5.4 (the pairs outside the closed
  groups); it replaces `NearData.outside_bound`, whose step `2 M(u) ≤ w(u, p) - γ_S` becomes
  `C(u) ≤ s_u(p) (w(u, p) - γ_S)` (Lemma 5.3(b)), and the two ends of a pair charged together have
  shares that add up to at most `1` (`share_add_share`);
* `NearData.joint_abstract_claim`: Theorem 5.4 for a symmetric relation `E` (the tour edges) with
  at most two neighbours per point, no triangle and no cycle through four points;
* `joint_tour_claim`, `tourLen_ge_B5C`, `tourLen_ge_B5C_sample`: the same for a tour, and the
  length inequality with the gap term `(1/2) ∑ A`.
-/

namespace TSPConstant

open Finset Equiv

variable {n : ℕ}

namespace NearData

variable {N : NearData n}

/-- **Part B of the proof of Theorem 5.4** (the phase-1 `outside_bound` with claims). The triples
of `𝒮` and the points of `V0` are charged to the ordered pairs of `P` (pairs that are not tour
edges): each triple to both orders of its pair `eS S`, each point `x` to both orders of the pair
`{x, px x}`. A pair `{a, b}` carries at most one triple `S` and the claims of `a` and `b`; with
`g = γ_S` (or `g = 0` without triple) each charged claim is at most `s_x(y) (w(a, b) - g)` by
Lemma 5.3(a), (b), and the shares of the charged ends add up to at most `1` (a pair charged by both
ends is mutual), so the pair carries at most `w(a, b)`. -/
theorem outside_bound_claim {E : Fin n → Fin n → Prop} {w : Fin n → Fin n → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u)
    (𝒮 : Finset (Finset (Fin n))) (h𝒮 : 𝒮 ⊆ N.famPlus) (V0 : Finset (Fin n))
    (_hV0 : V0 ⊆ N.nearFull) (P : Finset (Fin n × Fin n))
    (hPsw : ∀ a b, (a, b) ∈ P → (b, a) ∈ P) (hPoff : ∀ p ∈ P, p.1 ≠ p.2)
    (eS : Finset (Fin n) → Sym2 (Fin n)) (heS : ∀ S ∈ 𝒮, N.GoodPair E S (eS S))
    (hinj : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, eS S = eS S' → S = S')
    (heSP : ∀ S ∈ 𝒮, ∀ a b, eS S = s(a, b) → (a, b) ∈ P)
    (px : Fin n → Fin n)
    (hpx : ∀ x ∈ V0, px x ∈ N.n3 x ∧ (x, px x) ∈ P ∧
      ∀ S ∈ 𝒮, eS S = s(x, px x) → ∀ p' ∈ S, p' ≠ x → p' ≠ px x → p' ∈ N.n3 x) :
    2 * (∑ S ∈ 𝒮, minPair w S + ∑ x ∈ V0, N.claimTerm w x) ≤ ∑ p ∈ P, w p.1 p.2 := by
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
  have hF2 : ∑ p ∈ P, ∑ x ∈ V0.filter (fun x => s(x, px x) = s(p.1, p.2)), N.claimTerm w x =
      2 * ∑ x ∈ V0, N.claimTerm w x := by
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hpxn, hxP, -⟩ := hpx x hx
    have hxp : x ≠ px x := N.ne_of_mem_n3 hpxn
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_eq_mk hxp hxP (hPsw _ _ hxP) rfl]
    push_cast
    ring
  -- the bound for one pair
  -- the bound for one charged point: `C(x) ≤ s_x(px x) (w(x, px x) - g)` with `g = 0` or `g = γ_S`
  -- for the triple charged to the pair `{x, px x}`
  have hbound0 : ∀ x ∈ V0, N.claimTerm w x ≤ N.share x (px x) * (w x (px x) - 0) := by
    intro x hx
    rw [sub_zero]
    exact claimTerm_le_share_mul hw0 (hpx x hx).1
  have hboundS : ∀ x ∈ V0, ∀ S ∈ 𝒮, eS S = s(x, px x) →
      N.claimTerm w x ≤ N.share x (px x) * (w x (px x) - minPair w S) := by
    intro x hx S hS hSz
    obtain ⟨hpxn, -, hfar⟩ := hpx x hx
    have hxS := hpairS S hS x (px x) hSz
    have hxp : x ≠ px x := N.ne_of_mem_n3 hpxn
    obtain ⟨p', hp'S, hp'x, hp'p, hSeq⟩ :=
      exists_third (mem_famPlus.mp (h𝒮 hS)).1 hxS.1 hxS.2 hxp
    have hp'n := hfar S hS hSz p' hp'S hp'x hp'p
    have hS3 : ({x, px x, p'} : Finset (Fin n)) ∈ N.famPlus := by
      have : ({x, px x, p'} : Finset (Fin n)) = S := by
        rw [hSeq]
        ext z
        simp only [mem_insert, mem_singleton]
        tauto
      rw [this]
      exact h𝒮 hS
    have hg1 : minPair w S ≤ w x (px x) :=
      minPair_le (p := (x, px x)) (mem_offDiag.mpr ⟨hxS.1, hxS.2, hxp⟩)
    have hg2 : minPair w S ≤ w (px x) p' :=
      minPair_le (p := (px x, p')) (mem_offDiag.mpr ⟨hxS.2, hp'S, Ne.symm hp'p⟩)
    exact claimTerm_le_of_famPlus hpxn hp'n hp'p hS3 hg1 hg2
  -- the bound for one pair
  have hslot : ∀ p ∈ P, ∑ S ∈ 𝒮.filter (fun S => eS S = s(p.1, p.2)), minPair w S +
      ∑ x ∈ V0.filter (fun x => s(x, px x) = s(p.1, p.2)), N.claimTerm w x ≤ w p.1 p.2 := by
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
    -- the partner of a charged end is the other end
    have hpxa : a ∈ V0.filter (fun x => s(x, px x) = s(a, b)) → px a = b := by
      intro h
      rcases Sym2.eq_iff.mp (mem_filter.mp h).2 with ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e hab
    have hpxb : b ∈ V0.filter (fun x => s(x, px x) = s(a, b)) → px b = a := by
      intro h
      rcases Sym2.eq_iff.mp (mem_filter.mp h).2 with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm hab
      · exact e
    have hsum2 : ∑ x ∈ V0.filter (fun x => s(x, px x) = s(a, b)), N.claimTerm w x =
        ∑ x ∈ ({a, b} : Finset (Fin n)),
          if x ∈ V0.filter (fun x => s(x, px x) = s(a, b)) then N.claimTerm w x else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr hT2]
    rw [hsum2, sum_pair hab]
    -- `g`: the term of the triple charged to the pair, or `0`
    obtain ⟨g, hgsum, hg0, hgw, hga, hgb⟩ : ∃ g : ℝ,
        ∑ S ∈ 𝒮.filter (fun S => eS S = s(a, b)), minPair w S = g ∧ 0 ≤ g ∧ g ≤ w a b ∧
        (a ∈ V0.filter (fun x => s(x, px x) = s(a, b)) →
          N.claimTerm w a ≤ N.share a b * (w a b - g)) ∧
        (b ∈ V0.filter (fun x => s(x, px x) = s(a, b)) →
          N.claimTerm w b ≤ N.share b a * (w a b - g)) := by
      rcases (𝒮.filter fun S => eS S = s(a, b)).eq_empty_or_nonempty with h0 | ⟨S, hS⟩
      · refine ⟨0, by rw [h0, sum_empty], le_rfl, hw0 a b, fun h => ?_, fun h => ?_⟩
        · have := hbound0 a (mem_filter.mp h).1
          rwa [hpxa h] at this
        · have := hbound0 b (mem_filter.mp h).1
          rwa [hpxb h, hws b a] at this
      · have hT1eq : (𝒮.filter fun S => eS S = s(a, b)) = {S} :=
          eq_singleton_iff_unique_mem.mpr ⟨hS, fun S' hS' => card_le_one.mp hT1 S' hS' S hS⟩
        have hS' := mem_filter.mp hS
        have hγ : minPair w S ≤ w a b := by
          have := hpairS S hS'.1 a b hS'.2
          exact minPair_le (p := (a, b)) (mem_offDiag.mpr ⟨this.1, this.2, hab⟩)
        refine ⟨minPair w S, by rw [hT1eq, sum_singleton], minPair_nonneg hw0 S, hγ,
          fun h => ?_, fun h => ?_⟩
        · have := hboundS a (mem_filter.mp h).1 S hS'.1 (by rw [hpxa h]; exact hS'.2)
          rwa [hpxa h] at this
        · have := hboundS b (mem_filter.mp h).1 S hS'.1
            (by rw [hpxb h, hS'.2, Sym2.eq_swap])
          rwa [hpxb h, hws b a] at this
    rw [hgsum]
    have hwg : 0 ≤ w a b - g := by linarith
    have hsa := share_le_one (N := N) a b
    have hsb := share_le_one (N := N) b a
    have hsa0 := share_nonneg (N := N) a b
    have hsb0 := share_nonneg (N := N) b a
    by_cases hA : a ∈ V0.filter (fun x => s(x, px x) = s(a, b)) <;>
      by_cases hB : b ∈ V0.filter (fun x => s(x, px x) = s(a, b))
    · -- both ends charged: the pair is mutual and the shares add up to `1`
      simp only [hA, hB, ↓reduceIte]
      have hba : b ∈ N.n3 a := by
        have := (hpx a (mem_filter.mp hA).1).1
        rwa [hpxa hA] at this
      have hab' : a ∈ N.n3 b := by
        have := (hpx b (mem_filter.mp hB).1).1
        rwa [hpxb hB] at this
      have h1 := hga hA
      have h2 := hgb hB
      have h3 := share_add_share (N := N) hab' hba
      have h4 : N.share a b * (w a b - g) + N.share b a * (w a b - g) = w a b - g := by
        linear_combination (w a b - g) * h3
      linarith
    · simp only [hA, hB, ↓reduceIte]
      have h1 := hga hA
      have h2 : N.share a b * (w a b - g) ≤ w a b - g := mul_le_of_le_one_left hwg hsa
      linarith
    · simp only [hA, hB, ↓reduceIte]
      have h1 := hgb hB
      have h2 : N.share b a * (w a b - g) ≤ w a b - g := mul_le_of_le_one_left hwg hsb
      linarith
    · simp only [hA, hB, ↓reduceIte]
      linarith
  have hsum := sum_le_sum hslot
  rw [sum_add_distrib, hF1, hF2] at hsum
  linarith


/-- **Theorem 5.4 of the proof note**, for a symmetric relation `E` in place of the tour edges: the
sum of `w ≥ 0` over the ordered pairs of different points that are not edges is at least twice
`∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - C(G)) + ∑ u ∈ V_X, C(u)`. The proof is that of the
phase-1 `joint_abstract` (Theorem 8.38) with `outside_bound_claim` in Part B; Part A and the
identity of the sums are unchanged. -/
theorem joint_abstract_claim (hn : 0 < n) (N : NearData n) {E : Fin n → Fin n → Prop} [DecidableRel E]
    (hEs : ∀ u v, E u v → E v u) (hdeg : ∀ u, (univ.filter (E u)).card ≤ 2)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a b → E b c → E c a → False)
    (hC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      E a b → E b c → E c d → E d a → False)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    2 * (∑ S ∈ N.famPlus, minPair w S +
        ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
          ∑ x ∈ G, N.claimTerm w x) +
        ∑ u ∈ N.nearFull, N.claimTerm w u)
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
  have hdx : ∑ G ∈ N.groups, ∑ x ∈ G, N.claimTerm w x =
      ∑ u ∈ N.nearFull.filter (fun u => ∃ G ∈ N.groups, u ∈ G), N.claimTerm w u := by
    have h1 : ∀ G ∈ N.groups, ∑ x ∈ G, N.claimTerm w x =
        ∑ u ∈ N.nearFull, if u ∈ G then N.claimTerm w u else 0 := by
      intro G hG
      rw [sum_ite_mem, inter_eq_right.mpr (fun x hx => mem_nearFull_of_mem_group hG hx)]
    rw [sum_congr rfl h1, sum_comm, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    exact sum_ite_unique N.groups (fun G => u ∈ G) _
      (fun G hG G' hG' h1 h2 => eq_of_mem_groups hG hG' h1 h2)
  have hsplitF := sum_filter_add_sum_filter_not N.famPlus (fun S => ∃ G ∈ N.groups, S ⊆ G)
    (minPair w)
  have hsplitV := sum_filter_add_sum_filter_not N.nearFull (fun u => ∃ G ∈ N.groups, u ∈ G)
    (N.claimTerm w)
  have hG3 : ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
      ∑ x ∈ G, N.claimTerm w x) = ∑ G ∈ N.groups, pathMin w G -
        ∑ G ∈ N.groups, ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
        ∑ G ∈ N.groups, ∑ x ∈ G, N.claimTerm w x := by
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
  have hB := outside_bound_claim hw0 hws N.outsideTriples (filter_subset _ _) N.outsidePoints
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

/-- Theorem 5.4 for a tour through `n ≥ 5` points, both sides doubled (ordered pairs). -/
theorem joint_tour_claim (hn : 5 ≤ n) (N : NearData n) (σ : Perm (Fin n))
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    2 * (∑ S ∈ N.famPlus, minPair w S +
        ∑ G ∈ N.groups, (pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S -
          ∑ x ∈ G, N.claimTerm w x) +
        ∑ u ∈ N.nearFull, N.claimTerm w u)
      ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - edgeMat (tourSucc σ) p.1 p.2) * w p.1 p.2 := by
  have hc := isFullCycle_tourSucc σ
  have hrw : ∑ p ∈ (univ : Finset (Fin n)).offDiag, (1 - edgeMat (tourSucc σ) p.1 p.2) * w p.1 p.2
      = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (if TourEdge (tourSucc σ) p.1 p.2 then 0 else 1) * w p.1 p.2 := by
    refine sum_congr rfl fun p _ => ?_
    rw [edgeMat_eq_ite (by omega) hc]
    split_ifs <;> ring
  rw [hrw]
  exact N.joint_abstract_claim (by omega) (fun u v h => TourEdge.symm h) (card_tourEdge_le _)
    (tourEdge_no_triangle (by omega) hc) (tourEdge_no_cycle4 hn hc) hw0 hws

/-- **Lemma 5.6 of the proof note** (Lemma 8.48 with claims): for a tour `σ` through `n ≥ 5`
points, any potentials `y`, the excess `w` of `y`, nearest-point data `N` and numbers `A x` at most
the sum of the gaps of every two different pairs at `x`,
`tourLen d σ ≥ 2 ∑ y - ∑ w + ∑ S ∈ 𝓕⁺_X, γ_S + ∑ G ∈ 𝒢_X, (Δ'(G) - C(G)) + ∑ u ∈ V_X, C(u)
  + (1/2) ∑ x, A x`. -/
theorem tourLen_ge_B5C (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) (y : Fin n → ℝ) (N : NearData n) (A : Fin n → ℝ)
    (hA : ∀ v a b, a ≠ v → b ≠ v → a ≠ b → A v ≤ gap d y v a + gap d y v b) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ N.famPlus, minExcess d y S +
      ∑ G ∈ N.groups, (pathMin (excess d y) G - ∑ S ∈ N.famPlus.filter (· ⊆ G),
        minExcess d y S - ∑ x ∈ G, N.claimTerm (excess d y) x) +
      ∑ u ∈ N.nearFull, N.claimTerm (excess d y) u + (1 / 2) * ∑ v, A v ≤ tourLen d σ := by
  have hc := isFullCycle_tourSucc σ
  have hx := isFracTwoMatching_edgeMat hc (by omega : 3 ≤ n)
  have hjoint := joint_tour_claim hn N σ (excess_nonneg d y) (excess_symm d hd y)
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

/-- Lemma 5.6 for a finite point set with all quantities computed from the set itself (the form of
the phase-1 `tourLen_ge_B5_sample`). -/
theorem tourLen_ge_B5C_sample (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) (y : Fin n → ℝ) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ (sampleNear d).famPlus, minExcess d y S +
      ∑ G ∈ (sampleNear d).groups, (pathMin (excess d y) G -
        ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d y S -
        ∑ x ∈ G, (sampleNear d).claimTerm (excess d y) x) +
      ∑ u ∈ (sampleNear d).nearFull, (sampleNear d).claimTerm (excess d y) u +
      (1 / 2) * ∑ v, sampleA d y v ≤ tourLen d σ :=
  tourLen_ge_B5C hn d hd σ y (sampleNear d) (sampleA d y) (sampleA_le d y)

end TSPConstant
