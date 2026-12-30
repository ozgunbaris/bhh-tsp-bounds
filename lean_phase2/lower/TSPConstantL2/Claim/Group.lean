/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Support
import TSPConstantL2.Claim.Term

/-!
# The group term of the claims is nonnegative (Lemma 5.3(c) of the proof note; label C2)

For a closed group `G` and a symmetric `w ≥ 0`, the terms `γ_S` of the triples of `𝓕⁺_X` inside
`G` and the claims of the four points of `G` sum to at most `Δ(G)`; hence the group term
`Δ'(G) - C(G)` is nonnegative. The proof is that of the phase-1 Lemma 8.37
(`TSPConstant.NearData.sum_minPair_add_sum_degTerm_le_pathMin`, `Support.lean`) with Lemma 5.3(a),
(b) and the share sum `s_u(v) + s_v(u) = 1` of the mutual pairs of a closed group in place of
(8.24).
-/

namespace TSPConstant

open Finset

variable {n : ℕ}

namespace NearData

variable {N : NearData n}

/-- The two points of a pair of a closed group are among the three nearest points of each other. -/
theorem mem_n3_of_group {G : Finset (Fin n)} (hG : G ∈ N.groups) {u v : Fin n} (hu : u ∈ G)
    (hv : v ∈ G) (huv : u ≠ v) : v ∈ N.n3 u := by
  rw [(mem_groups.mp hG).2 u hu]
  exact mem_erase.mpr ⟨Ne.symm huv, hv⟩

/-- The claims of the two ends of a pair of a closed group sum to at most the excess of the pair:
`C(u) ≤ s_u(v) w(u, v)`, `C(v) ≤ s_v(u) w(u, v)` (Lemma 5.3(a)) and `s_u(v) + s_v(u) = 1` (the
pair is mutual). -/
theorem claimTerm_add_le_of_group {G : Finset (Fin n)} (hG : G ∈ N.groups)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) {u v : Fin n}
    (hu : u ∈ G) (hv : v ∈ G) (huv : u ≠ v) : N.claimTerm w u + N.claimTerm w v ≤ w u v := by
  have hvu := mem_n3_of_group hG hu hv huv
  have huv' := mem_n3_of_group hG hv hu (Ne.symm huv)
  have h1 := claimTerm_le_share_mul (N := N) hw0 hvu
  have h2 := claimTerm_le_share_mul (N := N) hw0 huv'
  have h3 := share_add_share (N := N) huv' hvu
  rw [hws v u] at h2
  have h4 : N.share u v * w u v + N.share v u * w u v = w u v := by
    linear_combination w u v * h3
  linarith

/-- Lemma 5.3(b) inside a closed group, for both ends of a pair: for a triple `S ∈ 𝓕⁺_X` inside
`G` and different `u, v ∈ S`, `C(u) + C(v) ≤ w(u, v) - γ_S`. -/
theorem claimTerm_add_le_of_triple {G S : Finset (Fin n)} (hG : G ∈ N.groups)
    (hS : S ∈ N.famPlus) (hSG : S ⊆ G) {w : Fin n → Fin n → ℝ} (hws : ∀ u v, w u v = w v u)
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    N.claimTerm w u + N.claimTerm w v ≤ w u v - minPair w S := by
  obtain ⟨q, hqS, hqu, hqv, hSeq⟩ := exists_third (mem_famPlus.mp hS).1 hu hv huv
  have hS1 : ({u, v, q} : Finset (Fin n)) ∈ N.famPlus := by
    have : ({u, v, q} : Finset (Fin n)) = S := by
      rw [hSeq]
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    rw [this]
    exact hS
  have hS2 : ({v, u, q} : Finset (Fin n)) ∈ N.famPlus := by
    have : ({v, u, q} : Finset (Fin n)) = S := by
      rw [hSeq]
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    rw [this]
    exact hS
  have hγ1 : minPair w S ≤ w u v := minPair_le (p := (u, v)) (mem_offDiag.mpr ⟨hu, hv, huv⟩)
  have hγ2 : minPair w S ≤ w v q :=
    minPair_le (p := (v, q)) (mem_offDiag.mpr ⟨hv, hqS, Ne.symm hqv⟩)
  have hγ3 : minPair w S ≤ w v u :=
    minPair_le (p := (v, u)) (mem_offDiag.mpr ⟨hv, hu, Ne.symm huv⟩)
  have hγ4 : minPair w S ≤ w u q :=
    minPair_le (p := (u, q)) (mem_offDiag.mpr ⟨hu, hqS, Ne.symm hqu⟩)
  have h1 := claimTerm_le_of_famPlus (N := N) (mem_n3_of_group hG (hSG hu) (hSG hv) huv)
    (mem_n3_of_group hG (hSG hu) (hSG hqS) (Ne.symm hqu)) hqv hS1 hγ1 hγ2
  have h2 := claimTerm_le_of_famPlus (N := N) (mem_n3_of_group hG (hSG hv) (hSG hu) (Ne.symm huv))
    (mem_n3_of_group hG (hSG hv) (hSG hqS) (Ne.symm hqv)) hqu hS2 hγ3 hγ4
  have h3 := share_add_share (N := N) (mem_n3_of_group hG (hSG hv) (hSG hu) (Ne.symm huv))
    (mem_n3_of_group hG (hSG hu) (hSG hv) huv)
  rw [hws v u] at h2
  have h4 : N.share u v * (w u v - minPair w S) + N.share v u * (w u v - minPair w S) =
      w u v - minPair w S := by
    linear_combination (w u v - minPair w S) * h3
  linarith

/-- The inequality of Lemma 5.3(c) for a path `a, b, c, d` through a closed group `G`: the terms
`γ_S` of the triples of `𝓕⁺_X` inside `G` and the claims of the points of `G` sum to at most
`w(a, b) + w(b, c) + w(c, d)`. The charging is that of the phase-1
`sum_minPair_add_sum_degTerm_le_path`: the claims of `a`, `b` go to `{a, b}`, those of `c`, `d` to
`{c, d}`, and every triple to a pair of the path inside it, different triples to different
pairs. -/
theorem sum_minPair_add_sum_claimTerm_le_path {G : Finset (Fin n)} (hG : G ∈ N.groups)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u)
    {a b c d : Fin n} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G) (hd : d ∈ G) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S + ∑ x ∈ G, N.claimTerm w x ≤
      w a b + w b c + w c d := by
  obtain ⟨hG4, -⟩ := mem_groups.mp hG
  have hsumC : ∑ x ∈ G, N.claimTerm w x =
      N.claimTerm w a + N.claimTerm w b + N.claimTerm w c + N.claimTerm w d := by
    rw [eq_of_four hG4 ha hb hc hd hab hac had hbc hbd hcd, sum_insert (by simp [hab, hac, had]),
      sum_insert (by simp [hbc, hbd]), sum_pair hcd]
    ring
  have htr : ∀ S ∈ N.famPlus.filter (· ⊆ G), ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      N.claimTerm w u + N.claimTerm w v ≤ w u v - minPair w S := fun S hS u hu v hv huv =>
    claimTerm_add_le_of_triple hG (mem_filter.mp hS).1 (mem_filter.mp hS).2 hws hu hv huv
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
  have hpab := claimTerm_add_le_of_group hG hw0 hws ha hb hab
  have hpcd := claimTerm_add_le_of_group hG hw0 hws hc hd hcd
  have hw2 := hw0 b c
  have hs1 := hws b a
  have hs2 := hws c b
  have hs3 := hws d c
  rw [hsumC]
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
    · linarith [htr S hS a haS b hbS hab]
    · linarith [htr S hS c hcS d hdS hcd]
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
      · linarith [htr S' hS' a haS' b hbS' hab, hγ S b hbS c hcS hbc]
      · linarith [htr S hS a haS b hbS hab, hγ S' b hbS' c hcS' hbc]
    · linarith [htr S hS a haS b hbS hab, htr S' hS' c hcS' d hdS' hcd]
    · linarith [htr S' hS' a haS' b hbS' hab, htr S hS c hcS d hdS hcd]
    · -- both contain `{c, d}`; the one that contains `b` is charged to `{b, c}`
      rcases hcov b hb with hbS | hbS'
      · linarith [htr S' hS' c hcS' d hdS' hcd, hγ S b hbS c hcS hbc]
      · linarith [htr S hS c hcS d hdS hcd, hγ S' b hbS' c hcS' hbc]

/-- **Lemma 5.3(c) of the proof note**: in a closed group `G`, the terms `γ_S` of the triples of
`𝓕⁺_X` inside `G` and the claims of the points of `G` sum to at most `Δ(G)`. -/
theorem sum_minPair_add_sum_claimTerm_le_pathMin {G : Finset (Fin n)} (hG : G ∈ N.groups)
    {w : Fin n → Fin n → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S + ∑ x ∈ G, N.claimTerm w x ≤ pathMin w G := by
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
  exact sum_minPair_add_sum_claimTerm_le_path hG hw0 hws ha hb hc hd hab hac had hbc hbd hcd

/-- The group term `Δ'(G) - C(G)` of a closed group is nonnegative. -/
theorem groupTermC_nonneg {G : Finset (Fin n)} (hG : G ∈ N.groups) {w : Fin n → Fin n → ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hws : ∀ u v, w u v = w v u) :
    0 ≤ pathMin w G - ∑ S ∈ N.famPlus.filter (· ⊆ G), minPair w S - ∑ x ∈ G, N.claimTerm w x := by
  have := sum_minPair_add_sum_claimTerm_le_pathMin hG hw0 hws
  linarith

end NearData

end TSPConstant
