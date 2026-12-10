/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Sample

/-!
# Relabelling and measurability of the sample sums of a distance matrix

Helper module of `Prob/Sample` (package WP-P2a), which imports it. The facts concern a distance
matrix `d : Fin n → Fin n → ℝ` and use no torus object, so this module imports only
`Limit/Sample`, and the torus-free `Limit/GroupFacts` (`measurable_chi4`, `chi4_comp_perm`) can
use them. `Prob/Sample` states the same facts for the rescaled sample matrix `Dn x`.

* Relabelling (`hperm` of `le_liminf_tuples`): `third_comp_perm` holds for every `n`, because
  `d₃` (Definition 2.2(a), paper:420) depends only on the distances; `pot_comp_perm`,
  `wPair_comp_perm`, `minExcess_comp_perm`, `minExcess_pot_comp_perm`, `pairSum_comp_perm` (for a
  symmetric function) and `strict_comp_perm` (the event `C`). The rank-based sums
  `closedSum_comp_perm` and `famSum_comp_perm` need a matrix without ties among the distances
  from each point, because `sampleNear` breaks ties by the index.
* Measurability in the matrix (`hmeas`, Fatou's lemma, dominated convergence):
  `measurableSet_nearest_eq`, `measurable_third`, `measurable_pot`, `measurable_wPair`,
  `measurable_minExcess_pot`, `measurable_closedSum`, `measurable_famSum`,
  `measurable_pairSum_wPair`, `measurableSet_strict`.
* The event `C` of a set as the named predicate `strictC`, with one `Decidable` instance, so that a
  functional written with `if strictC d S` is measurable by `Measurable.ite` and
  `measurableSet_strictC`; `strictC_comp_perm` is its relabelling. For a three-point set, `C` is
  the condition `t_i > m_i` of paper:716, under which the set is a closed triple (Lemma 2.3(b),
  `closed_of_strict`).

The declarations before the section on `strictC` were moved from `Prob/Sample.lean` with their
names, namespaces and proofs (review of WP-P2a, finding 1); the helpers are in
`TSPConstant.WP_P2a`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

variable {n : ℕ}

/-! ### Relabelling (`hperm` of `le_liminf_tuples`) -/

namespace WP_P2a

/-- For `n ≤ 3` the three nearest points of a point are all other points. -/
theorem nearest_three_eq_of_lt (hn : n < 4) (d : Fin n → Fin n → ℝ) (x : Fin n) :
    nearest d 3 x = Finset.univ.erase x := by
  ext p
  rw [mem_nearest, Finset.mem_erase]
  constructor
  · rintro ⟨hpx, -⟩
    exact ⟨hpx, Finset.mem_univ p⟩
  · rintro ⟨hpx, -⟩
    have := rank_lt d hpx
    exact ⟨hpx, by omega⟩

/-- `d₃` of `x` is at most `r` when the three nearest points of `x` exist and all lie within
`r` of `x`. -/
theorem third_le_of_forall {d : Fin n → Fin n → ℝ} {x : Fin n} {r : ℝ}
    (hne : (nearest d 3 x).Nonempty) (h : ∀ p ∈ nearest d 3 x, d x p ≤ r) : third d x ≤ r := by
  unfold third
  simp only [hne, ↓reduceDIte]
  exact Finset.sup'_le _ _ h

/-- `d₃` of `x` is `0` when `x` has no other point (a sample of one point). -/
theorem third_of_not_nonempty {d : Fin n → Fin n → ℝ} {x : Fin n}
    (hne : ¬ (nearest d 3 x).Nonempty) : third d x = 0 := by
  unfold third
  simp only [hne, ↓reduceDIte]

/-- `d₃` is determined by the three nearest points and the distances to them. -/
theorem third_eq_of_nearest {d d' : Fin n → Fin n → ℝ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hnear : ∀ p, p ∈ nearest d' 3 i ↔ σ p ∈ nearest d 3 (σ i))
    (hd : ∀ p, d' i p = d (σ i) (σ p)) : third d' i = third d (σ i) := by
  by_cases hne : (nearest d' 3 i).Nonempty
  · have hne' : (nearest d 3 (σ i)).Nonempty := by
      obtain ⟨p, hp⟩ := hne
      exact ⟨σ p, (hnear p).mp hp⟩
    apply le_antisymm
    · exact third_le_of_forall hne fun p hp => (hd p).trans_le (le_third ((hnear p).mp hp))
    · refine third_le_of_forall hne' fun q hq => ?_
      have hq' : σ.symm q ∈ nearest d' 3 i := (hnear _).mpr (by rwa [Equiv.apply_symm_apply])
      have := le_third hq'
      rwa [hd, Equiv.apply_symm_apply] at this
  · have hne' : ¬ (nearest d 3 (σ i)).Nonempty := by
      rintro ⟨q, hq⟩
      exact hne ⟨σ.symm q, (hnear _).mpr (by rwa [Equiv.apply_symm_apply])⟩
    rw [third_of_not_nonempty hne, third_of_not_nonempty hne']

end WP_P2a

/-- `d₃` is value-based, so it is invariant under relabelling, for every `n`
(`arch_probability.md` Section 2, item 2): for `n ≥ 4` by `third_le_iff`, for `n ≤ 3` because the
three nearest points are all other points. -/
theorem third_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    third (fun a b => d (σ a) (σ b)) i = third d (σ i) := by
  rcases le_or_gt 4 n with hn | hn
  · have hiff : ∀ r, third (fun a b => d (σ a) (σ b)) i ≤ r ↔ third d (σ i) ≤ r := by
      intro r
      rw [third_le_iff hn, third_le_iff hn]
      have hc : ((Finset.univ.erase i).filter fun p => d (σ i) (σ p) ≤ r).card =
          ((Finset.univ.erase (σ i)).filter fun q => d (σ i) q ≤ r).card := by
        refine Finset.card_equiv σ fun p => ?_
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
          EmbeddingLike.apply_eq_iff_eq]
      rw [hc]
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
  · refine WP_P2a.third_eq_of_nearest (fun p => ?_) fun p => rfl
    rw [WP_P2a.nearest_three_eq_of_lt hn, WP_P2a.nearest_three_eq_of_lt hn]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Relabelling the points relabels the potentials. -/
theorem pot_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pot κ c (fun a b => d (σ a) (σ b)) i = pot κ c d (σ i) := by
  simp only [pot, third_comp_perm]

/-- Relabelling the points relabels the excess of the pairs. -/
theorem wPair_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : wPair κ c (fun a b => d (σ a) (σ b)) i j = wPair κ c d (σ i) (σ j) := by
  simp only [wPair, excess, pot_comp_perm]

namespace WP_P2a

/-- The minimum over the image of a finite set under an embedding. -/
theorem minOn_map {α β : Type*} (s : Finset α) (e : α ↪ β) (f : β → ℝ) :
    minOn (s.map e) f = minOn s (f ∘ e) := by
  unfold minOn
  by_cases hs : s.Nonempty
  · have hs' : (s.map e).Nonempty := Finset.map_nonempty.mpr hs
    simp only [hs, hs', ↓reduceDIte]
    exact Finset.inf'_map f hs'
  · have hs' : ¬ (s.map e).Nonempty := fun h => hs (Finset.map_nonempty.mp h)
    simp only [hs, hs', ↓reduceDIte]

/-- The ordered pairs of different points of the image of `S` under `σ` are the images of the
ordered pairs of `S` under `σ × σ`. -/
theorem offDiag_map_perm (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (S.map σ.toEmbedding).offDiag = S.offDiag.map (σ.prodCongr σ).toEmbedding := by
  ext p
  simp only [Finset.mem_offDiag, Finset.mem_map_equiv, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, ne_eq, EmbeddingLike.apply_eq_iff_eq]

end WP_P2a

/-- Relabelling the points moves the smallest excess of a set to the image set. -/
theorem minExcess_comp_perm (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    minExcess (fun a b => d (σ a) (σ b)) (fun a => y (σ a)) S =
      minExcess d y (S.map σ.toEmbedding) := by
  have h1 : minExcess (fun a b => d (σ a) (σ b)) (fun a => y (σ a)) S =
      minOn S.offDiag ((fun p : Fin n × Fin n => excess d y p.1 p.2) ∘ (σ.prodCongr σ)) := rfl
  have h2 : minExcess d y (S.map σ.toEmbedding) =
      minOn (S.map σ.toEmbedding).offDiag (fun p => excess d y p.1 p.2) := rfl
  rw [h1, h2, WP_P2a.offDiag_map_perm, WP_P2a.minOn_map]
  rfl

/-- The triple term of a set, with the potentials of the relabelled matrix, is the triple term
of the image set. -/
theorem minExcess_pot_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    minExcess (fun a b => d (σ a) (σ b)) (pot κ c fun a b => d (σ a) (σ b)) S =
      minExcess d (pot κ c d) (S.map σ.toEmbedding) := by
  have h : (pot κ c fun a b => d (σ a) (σ b)) = fun a => pot κ c d (σ a) :=
    funext fun a => pot_comp_perm κ c d σ a
  rw [h, minExcess_comp_perm]

/-- A sum over the unordered pairs of a symmetric function is invariant under relabelling. -/
theorem pairSum_comp_perm (f : Fin n → Fin n → ℝ) (hf : ∀ u v, f u v = f v u)
    (σ : Equiv.Perm (Fin n)) : pairSum (fun a b => f (σ a) (σ b)) = pairSum f := by
  have h1 := two_mul_pairSum (fun a b => f (σ a) (σ b)) fun u v => hf _ _
  have h2 := two_mul_pairSum f hf
  have h3 : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f (σ p.1) (σ p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 :=
    Finset.sum_equiv (σ.prodCongr σ) (fun p => by
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
        Prod.map_fst, Prod.map_snd, ne_eq, EmbeddingLike.apply_eq_iff_eq]) fun p _ => rfl
  linarith

/-! #### The event `C` under relabelling -/

/-- The event `C` of a set for the relabelled matrix is the event `C` of the image set; with
`minExcess_comp_perm` this gives `hperm` for functionals built on the event `C`. -/
theorem strict_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d (σ v) (σ u) < d (σ v) (σ q)) ↔
      ∀ v ∈ S.map σ.toEmbedding, ∀ u ∈ S.map σ.toEmbedding, u ≠ v →
        ∀ q, q ∉ S.map σ.toEmbedding → d v u < d v q := by
  constructor
  · intro h v hv u hu huv q hq
    rw [Finset.mem_map_equiv] at hv hu hq
    have := h _ hv _ hu (fun e => huv (σ.symm.injective e)) (σ.symm q) hq
    simpa only [Equiv.apply_symm_apply] using this
  · intro h v hv u hu huv q hq
    exact h (σ v) (Finset.mem_map_of_mem _ hv) (σ u) (Finset.mem_map_of_mem _ hu)
      (fun e => huv (σ.injective e)) (σ q)
      (by rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply])

/-! #### The rank-based sums without ties -/

namespace WP_P2a

/-- Without ties among the distances from `σ i`, the order of the relabelled matrix at `i` is
the order at `σ i`. -/
theorem before_comp_perm_iff {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {i p q : Fin n}
    (hd : ∀ a b, a ≠ σ i → b ≠ σ i → a ≠ b → d (σ i) a ≠ d (σ i) b) (hp : p ≠ i) (hq : q ≠ i) :
    Before (fun a b => d (σ a) (σ b)) i q p ↔ Before d (σ i) (σ q) (σ p) := by
  unfold Before
  by_cases hqp : q = p
  · subst hqp
    simp only [lt_irrefl, and_false, or_false]
  · have hne : d (σ i) (σ q) ≠ d (σ i) (σ p) := hd _ _ (fun h => hq (σ.injective h))
      (fun h => hp (σ.injective h)) fun h => hqp (σ.injective h)
    simp only [hne, false_and, or_false]

/-- Without ties among the distances from `σ i`, the rank of `p` around `i` in the relabelled
matrix is the rank of `σ p` around `σ i`. -/
theorem rank_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {i p : Fin n}
    (hd : ∀ a b, a ≠ σ i → b ≠ σ i → a ≠ b → d (σ i) a ≠ d (σ i) b) (hp : p ≠ i) :
    rank (fun a b => d (σ a) (σ b)) i p = rank d (σ i) (σ p) := by
  unfold rank
  refine Finset.card_equiv σ fun q => ?_
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hq, hb⟩
    exact ⟨hq, (before_comp_perm_iff σ hd hp hq).mp hb⟩
  · rintro ⟨hq, hb⟩
    exact ⟨hq, (before_comp_perm_iff σ hd hp hq).mpr hb⟩

/-- Without ties among the distances from `σ i`, `p` is one of the `k` nearest points of `i` in
the relabelled matrix exactly when `σ p` is one of the `k` nearest points of `σ i`. -/
theorem mem_nearest_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hd : ∀ a b, a ≠ σ i → b ≠ σ i → a ≠ b → d (σ i) a ≠ d (σ i) b) (k : ℕ) (p : Fin n) :
    p ∈ nearest (fun a b => d (σ a) (σ b)) k i ↔ σ p ∈ nearest d k (σ i) := by
  rw [mem_nearest, mem_nearest]
  by_cases hp : p = i
  · subst hp
    simp only [ne_eq, not_true_eq_false, false_and]
  · rw [rank_comp_perm σ hd hp]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, hp, not_false_eq_true, true_and]

/-- Without ties among the distances from `σ i`, `σ` maps the `k` nearest points of `i` in the
relabelled matrix onto the `k` nearest points of `σ i`. -/
theorem nearest_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hd : ∀ a b, a ≠ σ i → b ≠ σ i → a ≠ b → d (σ i) a ≠ d (σ i) b) (k : ℕ) :
    (nearest (fun a b => d (σ a) (σ b)) k i).map σ.toEmbedding = nearest d k (σ i) := by
  ext q
  rw [Finset.mem_map_equiv, mem_nearest_comp_perm σ hd k, Equiv.apply_symm_apply]

/-- Without ties, a vertex is closed in a set for the relabelled matrix exactly when its image is
closed in the image set. -/
theorem isClosedIn_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (v : Fin n) (S : Finset (Fin n)) :
    (sampleNear fun a b => d (σ a) (σ b)).IsClosedIn v S ↔
      (sampleNear d).IsClosedIn (σ v) (S.map σ.toEmbedding) := by
  change S = insert v (nearest (fun a b => d (σ a) (σ b)) 2 v) ↔
    S.map σ.toEmbedding = insert (σ v) (nearest d 2 (σ v))
  have h := Finset.map_insert σ.toEmbedding v (nearest (fun a b => d (σ a) (σ b)) 2 v)
  rw [nearest_comp_perm σ (hd (σ v)) 2] at h
  simp only [Equiv.coe_toEmbedding] at h
  rw [← h, Finset.map_inj]

/-- Without ties, a set is a closed triple of the relabelled matrix exactly when its image
under `σ` is a closed triple (Definition 2.2(d), paper:423). -/
theorem mem_closedTriples_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (S : Finset (Fin n)) :
    S ∈ (sampleNear fun a b => d (σ a) (σ b)).closedTriples ↔
      S.map σ.toEmbedding ∈ (sampleNear d).closedTriples := by
  rw [NearData.mem_closedTriples, NearData.mem_closedTriples, Finset.card_map,
    Finset.forall_mem_map]
  simp only [isClosedIn_comp_perm σ hd]
  rfl

/-- Without ties, a set belongs to `𝓕⁺` of the relabelled matrix exactly when its image under
`σ` belongs to `𝓕⁺` (Definition 8.3, paper:1174). -/
theorem mem_famPlus_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (S : Finset (Fin n)) :
    S ∈ (sampleNear fun a b => d (σ a) (σ b)).famPlus ↔
      S.map σ.toEmbedding ∈ (sampleNear d).famPlus := by
  rw [NearData.mem_famPlus, NearData.mem_famPlus, Finset.card_map]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
    exact ⟨σ a, Finset.mem_map_of_mem _ ha, σ b, Finset.mem_map_of_mem _ hb,
      fun h => hab (σ.injective h), (isClosedIn_comp_perm σ hd a S).mp hca,
      (isClosedIn_comp_perm σ hd b S).mp hcb⟩
  · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact ⟨a', ha', b', hb', fun h => hab (h ▸ rfl), (isClosedIn_comp_perm σ hd a' S).mpr hca,
      (isClosedIn_comp_perm σ hd b' S).mpr hcb⟩

end WP_P2a

/-- Without ties among the distances from each point, the sum over the closed triples is
invariant under relabelling. With ties the index order enters `sampleNear`, so the term packages
meet `hperm` of `le_liminf_tuples` through the event `C` (`sum_strict_le_closedSum`) instead. -/
theorem closedSum_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (σ : Equiv.Perm (Fin n)) :
    closedSum κ c (fun a b => d (σ a) (σ b)) = closedSum κ c d := by
  unfold closedSum
  have hpot : (pot κ c fun a b => d (σ a) (σ b)) = fun a => pot κ c d (σ a) :=
    funext fun a => pot_comp_perm κ c d σ a
  rw [hpot]
  refine Finset.sum_equiv σ.finsetCongr (fun S => ?_) fun S _ => ?_
  · rw [Equiv.finsetCongr_apply]
    exact WP_P2a.mem_closedTriples_comp_perm σ hd S
  · rw [Equiv.finsetCongr_apply]
    exact minExcess_comp_perm d (pot κ c d) σ S

/-- Without ties among the distances from each point, the sum over `𝓕⁺` is invariant under
relabelling. -/
theorem famSum_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (σ : Equiv.Perm (Fin n)) :
    famSum κ c (fun a b => d (σ a) (σ b)) = famSum κ c d := by
  unfold famSum
  have hpot : (pot κ c fun a b => d (σ a) (σ b)) = fun a => pot κ c d (σ a) :=
    funext fun a => pot_comp_perm κ c d σ a
  rw [hpot]
  refine Finset.sum_equiv σ.finsetCongr (fun S => ?_) fun S _ => ?_
  · rw [Equiv.finsetCongr_apply]
    exact WP_P2a.mem_famPlus_comp_perm σ hd S
  · rw [Equiv.finsetCongr_apply]
    exact minExcess_comp_perm d (pot κ c d) σ S

/-! ### Measurability (`hmeas` of `le_liminf_tuples`, Fatou's lemma, dominated convergence) -/

namespace WP_P2a

/-- An entry of a distance matrix is a measurable function of the matrix. -/
theorem measurable_entry (i j : Fin n) : Measurable fun d : Fin n → Fin n → ℝ => d i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- A function into a finite type with measurable fibres has measurable preimages. -/
theorem measurableSet_setOf_of_fibers {β α : Type*} [MeasurableSpace β] [Finite α] {K : β → α}
    (hK : ∀ a, MeasurableSet {b | K b = a}) (Q : α → Prop) : MeasurableSet {b | Q (K b)} := by
  have h : {b | Q (K b)} = ⋃ a ∈ {a | Q a}, {b | K b = a} := by
    ext b
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ => hK a

/-- A function `b ↦ G (K b) b`, with `K` into a finite type with measurable fibres and every
`G a` measurable, is measurable. -/
theorem measurable_of_fibers {β α : Type*} [MeasurableSpace β] [Finite α]
    {K : β → α} (hK : ∀ a, MeasurableSet {b | K b = a}) {G : α → β → ℝ}
    (hG : ∀ a, Measurable (G a)) : Measurable fun b => G (K b) b := by
  classical
  have := Fintype.ofFinite α
  have h : (fun b => G (K b) b) = fun b => ∑ a, if K b = a then G a b else 0 := by
    funext b
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [h]
  exact Finset.measurable_sum _ fun a _ => Measurable.ite (hK a) (hG a) measurable_const

/-- A finset-valued function whose membership sets are measurable has measurable fibres. -/
theorem measurableSet_fiber_of_mem {β γ : Type*} [MeasurableSpace β] [Finite γ]
    {K : β → Finset γ} (hK : ∀ q, MeasurableSet {b | q ∈ K b}) (P : Finset γ) :
    MeasurableSet {b | K b = P} := by
  have h : {b | K b = P} = ⋂ q, {b | q ∈ K b ↔ q ∈ P} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : q ∈ P
  · simpa only [hq, iff_true] using hK q
  · simp only [hq, iff_false]
    exact (hK q).compl

/-- The minimum of finitely many measurable functions is measurable. -/
theorem measurable_inf' {ι δ : Type*} [MeasurableSpace δ] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → δ → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun b => s.inf' hs fun i => f i b := by
  have h : Measurable (s.inf' hs f) :=
    Finset.inf'_induction hs f (fun _ h1 _ h2 => h1.inf h2) hf
  convert h using 1
  funext b
  rw [Finset.inf'_apply]

/-- The maximum of finitely many measurable functions is measurable. -/
theorem measurable_sup' {ι δ : Type*} [MeasurableSpace δ] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → δ → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun b => s.sup' hs fun i => f i b := by
  convert Finset.measurable_sup' hs hf using 1
  funext b
  rw [Finset.sup'_apply]

/-- The event that `r` comes before `q` in the order of the distances from `v` (ties broken by
the index, `Before`) is measurable in the distance matrix. -/
theorem measurableSet_before (v r q : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | Before d v r q} := by
  have h : {d : Fin n → Fin n → ℝ | Before d v r q} =
      {d | d v r < d v q} ∪ ({d | d v r = d v q} ∩ {_d | r < q}) := by
    ext d
    simp only [Before, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [h]
  exact (measurableSet_lt (measurable_entry v r) (measurable_entry v q)).union
    ((measurableSet_eq_fun (measurable_entry v r) (measurable_entry v q)).inter
      (MeasurableSet.const _))

/-- The event that the rank of `q` around `v` is below `k` is measurable in the distance
matrix. -/
theorem measurableSet_rank_lt (v q : Fin n) (k : ℕ) :
    MeasurableSet {d : Fin n → Fin n → ℝ | rank d v q < k} := by
  have hfib := measurableSet_fiber_of_mem (K := fun d : Fin n → Fin n → ℝ =>
    (Finset.univ.erase v).filter fun r => Before d v r q) fun r => by
      have h : {d : Fin n → Fin n → ℝ |
          r ∈ (Finset.univ.erase v).filter fun r => Before d v r q} =
          {_d | r ≠ v} ∩ {d | Before d v r q} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [h]
      exact (MeasurableSet.const _).inter (measurableSet_before v r q)
  exact measurableSet_setOf_of_fibers hfib fun P => P.card < k

/-- The event that `q` is one of the `k` nearest points of `v` is measurable in the distance
matrix. -/
theorem measurableSet_mem_nearest (k : ℕ) (v q : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | q ∈ nearest d k v} := by
  have h : {d : Fin n → Fin n → ℝ | q ∈ nearest d k v} =
      {_d | q ≠ v} ∩ {d | rank d v q < k} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_nearest]
  rw [h]
  exact (MeasurableSet.const _).inter (measurableSet_rank_lt v q k)

end WP_P2a

/-- The event that the `k` nearest points of `v` form a given set is measurable in the distance
matrix: it is a finite Boolean combination of comparisons of entries (`arch_probability.md`
Section 4.5). -/
theorem measurableSet_nearest_eq (k : ℕ) (v : Fin n) (P : Finset (Fin n)) :
    MeasurableSet {d : Fin n → Fin n → ℝ | nearest d k v = P} :=
  WP_P2a.measurableSet_fiber_of_mem (WP_P2a.measurableSet_mem_nearest k v) P

namespace WP_P2a

/-- The event that the map `v ↦ nearest d k v` equals a given map `N` is measurable in the
distance matrix (used for closedness and for `𝓕⁺`). -/
theorem measurableSet_nearestFun_eq (k : ℕ) (N : Fin n → Finset (Fin n)) :
    MeasurableSet {d : Fin n → Fin n → ℝ | (fun v => nearest d k v) = N} := by
  have h : {d : Fin n → Fin n → ℝ | (fun v => nearest d k v) = N} =
      ⋂ v, {d | nearest d k v = N v} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
  rw [h]
  exact MeasurableSet.iInter fun v => measurableSet_nearest_eq k v (N v)

end WP_P2a

/-- `d₃` of a point is a measurable function of the distance matrix. -/
theorem measurable_third (v : Fin n) : Measurable fun d : Fin n → Fin n → ℝ => third d v := by
  have hG : ∀ P : Finset (Fin n), Measurable fun d : Fin n → Fin n → ℝ =>
      if h : P.Nonempty then P.sup' h (fun p => d v p) else 0 := by
    intro P
    by_cases h : P.Nonempty
    · simp only [h, ↓reduceDIte]
      exact WP_P2a.measurable_sup' h fun p _ => WP_P2a.measurable_entry v p
    · simp only [h, ↓reduceDIte]
      exact measurable_const
  unfold third
  exact WP_P2a.measurable_of_fibers (K := fun d : Fin n → Fin n → ℝ => nearest d 3 v)
    (measurableSet_nearest_eq 3 v) hG

/-- The potential of a point is a measurable function of the distance matrix. -/
theorem measurable_pot (κ c : ℝ) (v : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => pot κ c d v :=
  ((measurable_third v).const_mul κ).add_const _

/-- The excess of a pair is a measurable function of the distance matrix. -/
theorem measurable_wPair (κ c : ℝ) (u v : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => wPair κ c d u v :=
  (((measurable_pot κ c u).add (measurable_pot κ c v)).sub
    (WP_P2a.measurable_entry u v)).max measurable_const

/-- The triple term of a fixed set is a measurable function of the distance matrix. -/
theorem measurable_minExcess_pot (κ c : ℝ) (S : Finset (Fin n)) :
    Measurable fun d : Fin n → Fin n → ℝ => minExcess d (pot κ c d) S := by
  unfold minExcess
  by_cases h : S.offDiag.Nonempty
  · simp only [h, ↓reduceDIte]
    exact WP_P2a.measurable_inf' h fun p _ => measurable_wPair κ c p.1 p.2
  · simp only [h, ↓reduceDIte]
    exact measurable_const

/-- The sum over the closed triples is a measurable function of the distance matrix. -/
theorem measurable_closedSum (κ c : ℝ) :
    Measurable fun d : Fin n → Fin n → ℝ => closedSum κ c d := by
  have h : (fun d : Fin n → Fin n → ℝ => closedSum κ c d) = fun d =>
      ∑ S ∈ Finset.univ.powersetCard 3,
        if (∀ v ∈ S, (sampleNear d).IsClosedIn v S) then minExcess d (pot κ c d) S else 0 := by
    funext d
    unfold closedSum NearData.closedTriples
    rw [Finset.sum_filter]
  rw [h]
  refine Finset.measurable_sum _ fun S _ =>
    Measurable.ite ?_ (measurable_minExcess_pot κ c S) measurable_const
  exact WP_P2a.measurableSet_setOf_of_fibers (WP_P2a.measurableSet_nearestFun_eq 2)
    (fun N => ∀ v ∈ S, S = insert v (N v))

/-- The sum over `𝓕⁺` is a measurable function of the distance matrix. -/
theorem measurable_famSum (κ c : ℝ) :
    Measurable fun d : Fin n → Fin n → ℝ => famSum κ c d := by
  have h : (fun d : Fin n → Fin n → ℝ => famSum κ c d) = fun d =>
      ∑ S ∈ Finset.univ.powersetCard 3,
        if (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (sampleNear d).IsClosedIn a S ∧
          (sampleNear d).IsClosedIn b S) then minExcess d (pot κ c d) S else 0 := by
    funext d
    unfold famSum NearData.famPlus
    rw [Finset.sum_filter]
  rw [h]
  refine Finset.measurable_sum _ fun S _ =>
    Measurable.ite ?_ (measurable_minExcess_pot κ c S) measurable_const
  exact WP_P2a.measurableSet_setOf_of_fibers (WP_P2a.measurableSet_nearestFun_eq 2)
    (fun N => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ S = insert a (N a) ∧ S = insert b (N b))

/-- The excess summed over the pairs is a measurable function of the distance matrix. -/
theorem measurable_pairSum_wPair (κ c : ℝ) :
    Measurable fun d : Fin n → Fin n → ℝ => pairSum (wPair κ c d) :=
  Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => measurable_wPair κ c u v

/-- The event `C` of a fixed set is measurable in the distance matrix. -/
theorem measurableSet_strict (S : Finset (Fin n)) :
    MeasurableSet {d : Fin n → Fin n → ℝ |
      ∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d v u < d v q} := by
  refine measurableSet_setOfPred.2 ?_
  refine Measurable.forall fun v => Measurable.imp measurable_const <| Measurable.forall fun u =>
    Measurable.imp measurable_const <| Measurable.imp measurable_const <| Measurable.forall fun q =>
      Measurable.imp measurable_const <| measurableSet_setOfPred.1 <|
        measurableSet_lt (WP_P2a.measurable_entry v u) (WP_P2a.measurable_entry v q)

/-! ### The event `C` as a named predicate -/

/-- The event `C` of a set `S` (`arch_probability.md` Section 5.4): every point outside `S` is
strictly farther from each vertex `v` of `S` than every other vertex of `S`. For a three-point set
this is the condition `t_i > m_i` of paper:716, under which `S` is a closed triple and `d₃` at a
vertex is the distance to the nearest outside point (Definition 2.2(d), (e), paper:423-424;
Lemma 2.3(b), paper:436). The body is the hypothesis `hstrict` of `closed_of_strict`, which
therefore accepts a proof of `strictC d S`. -/
def strictC (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d v u < d v q

/-- The `Decidable` instance of `strictC` (classical). A condition `if strictC d S` then has this
single instance, so `Measurable.ite` applies with `measurableSet_strictC`; the unfolded condition
has two instances, and `Measurable.ite` fails on it. -/
instance decidableStrictC (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    Decidable (strictC d S) :=
  Classical.dec _

/-- `strict_comp_perm` with `strictC`: the event `C` of a set for the relabelled matrix is the
event `C` of the image set. -/
theorem strictC_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    strictC (fun a b => d (σ a) (σ b)) S ↔ strictC d (S.map σ.toEmbedding) :=
  strict_comp_perm d σ S

/-- `measurableSet_strict` with `strictC`: the event `C` of a fixed set is measurable in the
distance matrix. -/
theorem measurableSet_strictC (S : Finset (Fin n)) :
    MeasurableSet {d : Fin n → Fin n → ℝ | strictC d S} :=
  measurableSet_strict S

end

end TSPConstant
