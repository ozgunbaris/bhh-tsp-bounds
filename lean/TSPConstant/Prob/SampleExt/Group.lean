/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt.Degree
import TSPConstant.Limit.Group

/-!
# The group terms of a distance matrix and the restriction lemma

Helper module of `Prob/SampleExt` (package WP-P2b), free of the torus model, so that the
torus-free `Limit/GroupFacts` (WP-T8) can import it. The group term `Δ'(G) - M(G)` of a closed
group (Definition 8.33, paper:2420; the summand of `groupSum`) uses the rank-based sets `N₂`, `N₃`
of `sampleNear`, which depend on the index order at ties.

* `groupTerm κ c d G`: the summand of `groupSum` (`groupSum_eq_sum_groupTerm`), and `chi4` is
  `groupTerm` of the four plane points (`chi4_eq_groupTerm`, by definition).
* `groupTerm_map`: the transport of `groupTerm` by an embedding `e : Fin m ↪ Fin n` that keeps the
  distances, the `d₃` and the sets `N₂`, `N₃` of the points of the set; two cases:
  - `groupTerm_comp_perm`: relabelling, for a matrix without ties at the points of the set, with
    `mem_groups_comp_perm` and `groupSum_comp_perm`;
  - **the restriction lemma** `groupTerm_eq_of_strictC`: on the event `Ecg` (every point outside
    the four points `t` strictly farther from each of them than the other three, `strictC d
    (univ.map t)`, `arch_probability.md` Section 4.5) and without ties among the distances from
    each of the four points to the other three (implied by `Distinct6`, `ties_of_Distinct6`), the
    group term of the four points computed in the whole sample equals `groupTerm` of the `4 × 4`
    matrix of their distances, which is `chi4` of their positions when these distances are plane
    distances; the four points then form a closed group (`mem_groups_of_strictC`).
* `groupTerm_nonneg_of_mem`, `groupSum_nonneg` (symmetric matrix), `measurable_groupTerm`,
  `measurable_groupSum`.
* `sum_groupEvent_le_groupSum`: the pathwise bound `∑_t 1{P t} groupTerm(t) ≤ 4 groupSum` over the
  ordered quadruples `t`, for every condition `P` that implies `Ecg`, the absence of ties and that
  `{t 0, t 1}` is the strictly longest pair (at most four orderings of a closed group have it,
  `WP_P2b.card_longest_le_four`; `arch_probability.md` Section 5.9, the factor `1/4` of (8.29)).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

variable {n : ℕ}

/-- The group term `Δ'(G) - M(G)` of a set `G` (Lemma 8.37; Definition 8.33, paper:2420): the
smallest path weight `Δ(G)`, minus the triple terms of the sets of `𝓕⁺` inside `G`, minus the
degree terms of the points of `G`; the summand of `groupSum`. -/
def groupTerm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (G : Finset (Fin n)) : ℝ :=
  pathMin (wPair κ c d) G -
    ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d (pot κ c d) S -
    ∑ x ∈ G, (sampleNear d).degTerm (wPair κ c d) x

/-- `groupSum` is the sum of `groupTerm` over the closed groups. -/
theorem groupSum_eq_sum_groupTerm (κ c : ℝ) (d : Fin n → Fin n → ℝ) :
    groupSum κ c d = ∑ G ∈ (sampleNear d).groups, groupTerm κ c d G := rfl

/-- `chi4` is `groupTerm` of the matrix of plane distances of the four points. -/
theorem chi4_eq_groupTerm (κ c : ℝ) (x : Fin 4 → Pt) :
    chi4 κ c x = groupTerm κ c (fun i j => euclidDist (x i) (x j)) Finset.univ := rfl

/-- The group term of a closed group is nonnegative, for a symmetric matrix (Lemma 8.37 through
Stage 1's `NearData.groupTerm_nonneg`). -/
theorem groupTerm_nonneg_of_mem (κ c : ℝ) {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u)
    {G : Finset (Fin n)} (hG : G ∈ (sampleNear d).groups) : 0 ≤ groupTerm κ c d G :=
  NearData.groupTerm_nonneg hG (excess_nonneg d (pot κ c d)) (excess_symm d hd (pot κ c d))

/-- The sum of the group terms is nonnegative, for a symmetric matrix (needed by WP-T9 for the
split of `perPoint` in B5). -/
theorem groupSum_nonneg (κ c : ℝ) {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u) :
    0 ≤ groupSum κ c d :=
  Finset.sum_nonneg fun _ hG => groupTerm_nonneg_of_mem κ c hd hG

/-! ### Transport by an embedding -/

namespace WP_P2b

/-- The paths through the image of `G` are the images of the paths through `G`. -/
theorem paths4_map {m : ℕ} (G : Finset (Fin m)) (e : Fin m ↪ Fin n) :
    paths4 (G.map e) = (paths4 G).map (e.prodMap (e.prodMap (e.prodMap e))) := by
  ext ⟨a, b, c, d⟩
  simp only [paths4, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
    Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, ⟨c', hc', rfl⟩, ⟨d', hd', rfl⟩⟩, hab, hac, had, hbc,
      hbd, hcd⟩
    exact ⟨a', b', c', d', ⟨⟨ha', hb', hc', hd'⟩, fun h => hab (h ▸ rfl),
      fun h => hac (h ▸ rfl), fun h => had (h ▸ rfl), fun h => hbc (h ▸ rfl),
      fun h => hbd (h ▸ rfl), fun h => hcd (h ▸ rfl)⟩, rfl, rfl, rfl, rfl⟩
  · rintro ⟨a', b', c', d', ⟨⟨ha', hb', hc', hd'⟩, hab, hac, had, hbc, hbd, hcd⟩, rfl, rfl, rfl,
      rfl⟩
    exact ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, ⟨c', hc', rfl⟩, ⟨d', hd', rfl⟩⟩,
      fun h => hab (e.injective h), fun h => hac (e.injective h), fun h => had (e.injective h),
      fun h => hbc (e.injective h), fun h => hbd (e.injective h), fun h => hcd (e.injective h)⟩

/-- `pathMin` transported by an embedding. -/
theorem pathMin_map {m : ℕ} {w : Fin n → Fin n → ℝ} {w' : Fin m → Fin m → ℝ}
    (e : Fin m ↪ Fin n) (hw : ∀ a b, w' a b = w (e a) (e b)) (G : Finset (Fin m)) :
    pathMin w (G.map e) = pathMin w' G := by
  unfold pathMin
  rw [paths4_map, WP_P2a.minOn_map]
  congr 1
  funext t
  simp only [Function.comp_apply, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, hw]

/-- `minExcess` transported by an embedding. -/
theorem minExcess_map {m : ℕ} {d : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {d' : Fin m → Fin m → ℝ}
    {y' : Fin m → ℝ} (e : Fin m ↪ Fin n)
    (hw : ∀ a b, excess d' y' a b = excess d y (e a) (e b)) (S : Finset (Fin m)) :
    minExcess d y (S.map e) = minExcess d' y' S := by
  have h1 : minExcess d y (S.map e) = minOn (S.map e).offDiag fun p => excess d y p.1 p.2 := rfl
  have h2 : minExcess d' y' S = minOn S.offDiag fun p => excess d' y' p.1 p.2 := rfl
  rw [h1, h2, WP_P2b.offDiag_map_emb, WP_P2a.minOn_map]
  congr 1
  funext p
  simp only [Function.comp_apply, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, hw]

/-- Closedness transported by an embedding that maps `N₂(i)` onto `N₂(e i)`. -/
theorem isClosedIn_map {m : ℕ} {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ}
    (e : Fin m ↪ Fin n) {i : Fin m} (h2 : (nearest d' 2 i).map e = nearest d 2 (e i))
    (T : Finset (Fin m)) :
    (sampleNear d).IsClosedIn (e i) (T.map e) ↔ (sampleNear d').IsClosedIn i T := by
  change T.map e = insert (e i) (nearest d 2 (e i)) ↔ T = insert i (nearest d' 2 i)
  rw [← h2, ← Finset.map_insert, Finset.map_inj]

/-- Membership in `𝓕⁺` transported by an embedding that maps `N₂` onto `N₂` at the points of `G`,
for a set `T ⊆ G`. -/
theorem mem_famPlus_map {m : ℕ} {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ}
    (e : Fin m ↪ Fin n) {G : Finset (Fin m)}
    (h2 : ∀ i ∈ G, (nearest d' 2 i).map e = nearest d 2 (e i)) {T : Finset (Fin m)}
    (hT : T ⊆ G) : T.map e ∈ (sampleNear d).famPlus ↔ T ∈ (sampleNear d').famPlus := by
  rw [NearData.mem_famPlus, NearData.mem_famPlus, Finset.card_map]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact ⟨a', ha', b', hb', fun h => hab (h ▸ rfl),
      (isClosedIn_map e (h2 a' (hT ha')) T).mp hca, (isClosedIn_map e (h2 b' (hT hb')) T).mp hcb⟩
  · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
    exact ⟨e a, Finset.mem_map_of_mem e ha, e b, Finset.mem_map_of_mem e hb,
      fun h => hab (e.injective h), (isClosedIn_map e (h2 a (hT ha)) T).mpr hca,
      (isClosedIn_map e (h2 b (hT hb)) T).mpr hcb⟩

end WP_P2b

/-- **The group term transported by an embedding** `e : Fin m ↪ Fin n`: if `d' a b = d (e a) (e b)`,
the `d₃` agree at every point, and `e` maps `N₂` and `N₃` of each point of `G` for `d'` onto `N₂`
and `N₃` of its image for `d`, then the group term of the image of `G` for `d` is the group term
of `G` for `d'`. -/
theorem groupTerm_map {m : ℕ} {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ}
    (e : Fin m ↪ Fin n) (κ c : ℝ) (hd : ∀ a b, d' a b = d (e a) (e b))
    (h3 : ∀ a, third d' a = third d (e a)) {G : Finset (Fin m)}
    (h2G : ∀ i ∈ G, (nearest d' 2 i).map e = nearest d 2 (e i))
    (h3G : ∀ i ∈ G, (nearest d' 3 i).map e = nearest d 3 (e i)) :
    groupTerm κ c d (G.map e) = groupTerm κ c d' G := by
  have hw := wPair_map e κ c hd h3
  unfold groupTerm
  -- the triple terms of the sets of `𝓕⁺` inside the image of `G`
  have hfam : (sampleNear d).famPlus.filter (· ⊆ G.map e) =
      ((sampleNear d').famPlus.filter (· ⊆ G)).map (Finset.mapEmbedding e).toEmbedding := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨hS, hSG⟩
      obtain ⟨T, hTG, rfl⟩ := Finset.subset_map_iff.mp hSG
      exact ⟨T, ⟨(WP_P2b.mem_famPlus_map e h2G hTG).mp hS, hTG⟩, rfl⟩
    · rintro ⟨T, ⟨hT, hTG⟩, rfl⟩
      exact ⟨(WP_P2b.mem_famPlus_map e h2G hTG).mpr hT, Finset.map_subset_map.mpr hTG⟩
  have hsum1 : ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G.map e), minExcess d (pot κ c d) S =
      ∑ T ∈ (sampleNear d').famPlus.filter (· ⊆ G), minExcess d' (pot κ c d') T := by
    rw [hfam, Finset.sum_map]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    exact WP_P2b.minExcess_map e (fun a b => hw a b) T
  have hsum2 : ∑ x ∈ G.map e, (sampleNear d).degTerm (wPair κ c d) x =
      ∑ i ∈ G, (sampleNear d').degTerm (wPair κ c d') i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i hi => degTerm_map e κ c hd h3 (h3G i hi)
  rw [hsum1, hsum2, WP_P2b.pathMin_map e (fun a b => hw a b)]

/-! ### Relabelling -/

/-- Without ties among the distances from the images of the points of `G`, the group term of `G`
in the relabelled matrix is the group term of the image of `G`. -/
theorem groupTerm_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    {G : Finset (Fin n)}
    (hd : ∀ x ∈ G, ∀ a b, a ≠ σ x → b ≠ σ x → a ≠ b → d (σ x) a ≠ d (σ x) b) :
    groupTerm κ c (fun a b => d (σ a) (σ b)) G = groupTerm κ c d (G.map σ.toEmbedding) :=
  (groupTerm_map σ.toEmbedding κ c (fun _ _ => rfl) (fun a => third_comp_perm d σ a)
    (fun x hx => WP_P2a.nearest_comp_perm σ (hd x hx) 2)
    (fun x hx => WP_P2a.nearest_comp_perm σ (hd x hx) 3)).symm

/-- Without ties, a set is a closed group of the relabelled matrix exactly when its image is a
closed group (Definition 8.33). -/
theorem mem_groups_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (G : Finset (Fin n)) :
    G ∈ (sampleNear fun a b => d (σ a) (σ b)).groups ↔
      G.map σ.toEmbedding ∈ (sampleNear d).groups := by
  rw [NearData.mem_groups, NearData.mem_groups, Finset.card_map, Finset.forall_mem_map]
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  change nearest (fun a b => d (σ a) (σ b)) 3 x = G.erase x ↔
    nearest d 3 (σ.toEmbedding x) = (G.map σ.toEmbedding).erase (σ.toEmbedding x)
  have hN : (nearest (fun a b => d (σ a) (σ b)) 3 x).map σ.toEmbedding =
      nearest d 3 (σ.toEmbedding x) := WP_P2a.nearest_comp_perm σ (hd (σ x)) 3
  rw [← hN, ← Finset.map_erase, Finset.map_inj]

/-- Without ties among the distances from each point, the sum of the group terms is invariant
under relabelling. With ties the index order enters `N₂`, `N₃`, so the term packages bound the
group terms through the event `Ecg` and `Distinct6` instead (`groupTerm_eq_of_strictC`). -/
theorem groupSum_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (σ : Equiv.Perm (Fin n)) :
    groupSum κ c (fun a b => d (σ a) (σ b)) = groupSum κ c d := by
  rw [groupSum_eq_sum_groupTerm, groupSum_eq_sum_groupTerm]
  refine Finset.sum_equiv σ.finsetCongr (fun G => ?_) fun G _ => ?_
  · rw [Equiv.finsetCongr_apply]
    exact mem_groups_comp_perm σ hd G
  · rw [Equiv.finsetCongr_apply]
    exact groupTerm_comp_perm κ c σ fun x _ => hd (σ x)

/-! ### The restriction lemma -/

namespace WP_P2b

/-- On the event `Ecg` of the image of an embedding `e : Fin m ↪ Fin n`, without ties among the
distances from `e i` to the other image points, the rank of `e p` around `e i` is the rank of `p`
around `i` in the matrix of the image points. -/
theorem rank_map_of_strictC {m : ℕ} {d : Fin n → Fin n → ℝ} (e : Fin m ↪ Fin n)
    (hstrict : strictC d (Finset.univ.map e))
    (hties : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (e i) (e j) ≠ d (e i) (e k)) {i p : Fin m}
    (hp : p ≠ i) : rank d (e i) (e p) = rank (fun a b => d (e a) (e b)) i p := by
  unfold rank
  have h : ((Finset.univ.erase (e i)).filter fun q => Before d (e i) q (e p)) =
      ((Finset.univ.erase i).filter fun r => Before (fun a b => d (e a) (e b)) i r p).map e := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map]
    by_cases hq : q ∈ Finset.univ.map e
    · obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hq
      constructor
      · rintro ⟨hri, hb⟩
        refine ⟨r, ⟨fun h => hri (h ▸ rfl), ?_⟩, rfl⟩
        have hri' : r ≠ i := fun h => hri (h ▸ rfl)
        by_cases hrp : r = p
        · subst hrp
          exact absurd hb (before_irrefl d (e i) (e r))
        · rcases hb with hb | ⟨hb, -⟩
          · exact Or.inl hb
          · exact absurd hb (hties i r p hri' hp hrp)
      · rintro ⟨r', ⟨hri, hb⟩, he⟩
        obtain rfl := e.injective he
        refine ⟨fun h => hri (e.injective h), ?_⟩
        by_cases hrp : r' = p
        · subst hrp
          exact absurd hb (before_irrefl _ i r')
        · rcases hb with hb | ⟨hb, -⟩
          · exact Or.inl hb
          · exact absurd hb (hties i r' p hri hp hrp)
    · constructor
      · rintro ⟨-, hb⟩
        exfalso
        have hlt := hstrict (e i) (Finset.mem_map_of_mem e (Finset.mem_univ i)) (e p)
          (Finset.mem_map_of_mem e (Finset.mem_univ p)) (fun h => hp (e.injective h)) q hq
        rcases hb with hb | ⟨hb, -⟩
        · linarith
        · linarith
      · rintro ⟨r, -, rfl⟩
        exact absurd (Finset.mem_map_of_mem e (Finset.mem_univ r)) hq
  rw [h, Finset.card_map]

end WP_P2b

/-- On the event `Ecg` of the image of `e : Fin m ↪ Fin n` (`strictC`), without ties among the
distances from each image point to the others, `e` maps the `k` nearest points of `i` in the
matrix of the image points onto the `k` nearest points of `e i`, for `k ≤ m - 1`. -/
theorem nearest_map_of_strictC {m : ℕ} {d : Fin n → Fin n → ℝ} (e : Fin m ↪ Fin n)
    (hstrict : strictC d (Finset.univ.map e))
    (hties : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (e i) (e j) ≠ d (e i) (e k)) (i : Fin m)
    {k : ℕ} (hk : k ≤ m - 1) :
    (nearest (fun a b => d (e a) (e b)) k i).map e = nearest d k (e i) := by
  ext q
  rw [Finset.mem_map, mem_nearest]
  by_cases hq : q ∈ Finset.univ.map e
  · obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hq
    constructor
    · rintro ⟨p', hp', he⟩
      obtain rfl := e.injective he
      obtain ⟨hpi, hrank⟩ := mem_nearest.mp hp'
      refine ⟨fun h => hpi (e.injective h), ?_⟩
      rw [WP_P2b.rank_map_of_strictC e hstrict hties hpi]
      exact hrank
    · rintro ⟨hpi, hrank⟩
      have hpi' : p ≠ i := fun h => hpi (h ▸ rfl)
      refine ⟨p, mem_nearest.mpr ⟨hpi', ?_⟩, rfl⟩
      rwa [WP_P2b.rank_map_of_strictC e hstrict hties hpi'] at hrank
  · constructor
    · rintro ⟨p, -, rfl⟩
      exact absurd (Finset.mem_map_of_mem e (Finset.mem_univ p)) hq
    · rintro ⟨hqi, hrank⟩
      exfalso
      -- all `m - 1` other image points come before `q`
      have hsub : (Finset.univ.erase i).map e ⊆
          (Finset.univ.erase (e i)).filter fun r => Before d (e i) r q := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
        have hr'i := Finset.ne_of_mem_erase hr'
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hr'i (e.injective h),
          Finset.mem_univ _⟩, Or.inl ?_⟩
        exact hstrict (e i) (Finset.mem_map_of_mem e (Finset.mem_univ i)) (e r')
          (Finset.mem_map_of_mem e (Finset.mem_univ r')) (fun h => hr'i (e.injective h)) q hq
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin] at hc
      unfold rank at hrank
      omega

/-- On the event `Ecg` of the image of `e` without ties at the image points, `d₃` of an image
point is `d₃` in the matrix of the image points, for `m ≥ 4`. -/
theorem third_map_of_strictC {m : ℕ} (hm : 4 ≤ m) {d : Fin n → Fin n → ℝ} (e : Fin m ↪ Fin n)
    (hstrict : strictC d (Finset.univ.map e))
    (hties : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (e i) (e j) ≠ d (e i) (e k)) (i : Fin m) :
    third (fun a b => d (e a) (e b)) i = third d (e i) :=
  kth_eq_of_nearest_map (nearest_map_of_strictC e hstrict hties i (by omega)) fun _ => rfl

/-- On the event `Ecg` (`strictC`) a set of four points is a closed group (Definition 8.33): the
three nearest points of each of its points are the other three (`nearest_eq_of_strict`). -/
theorem mem_groups_of_strictC {d : Fin n → Fin n → ℝ} {G : Finset (Fin n)} (hG : G.card = 4)
    (h : strictC d G) : G ∈ (sampleNear d).groups := by
  refine NearData.mem_groups.mpr ⟨hG, fun x hx => ?_⟩
  change nearest d 3 x = G.erase x
  exact WP_P2b.nearest_eq_of_strict_matrix (Finset.notMem_erase x G)
    (by rw [Finset.card_erase_of_mem hx, hG])
    fun p hp q hq hqx => h x hx p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp) q
      fun hqG => hq (Finset.mem_erase.mpr ⟨hqx, hqG⟩)

/-- **Restriction lemma for closed groups** (`arch_probability.md` Section 4.5; BLUEPRINT.md
Section 4.1, row `Prob/SampleExt`). Let `t : Fin m ↪ Fin n` with `m ≥ 4`. On the event `Ecg` of
its image (`strictC`: every outside point strictly farther from each image point than the other
image points), and without ties among the distances from each image point to the others, the
group term of the image computed in the whole matrix equals `groupTerm` of the `m × m` matrix of
the distances among the image points. For `m = 4` and plane distances this is `chi4` of the four
positions (`chi4_eq_groupTerm`), and `Distinct6` gives the condition on ties
(`ties_of_Distinct6`). -/
theorem groupTerm_eq_of_strictC (κ c : ℝ) {m : ℕ} (hm : 4 ≤ m) {d : Fin n → Fin n → ℝ}
    (t : Fin m ↪ Fin n) (hstrict : strictC d (Finset.univ.map t))
    (hties : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (t i) (t j) ≠ d (t i) (t k)) :
    groupTerm κ c d (Finset.univ.map t) = groupTerm κ c (fun i j => d (t i) (t j)) Finset.univ :=
  groupTerm_map t κ c (fun _ _ => rfl) (third_map_of_strictC hm t hstrict hties)
    (fun i _ => nearest_map_of_strictC t hstrict hties i (by omega))
    (fun i _ => nearest_map_of_strictC t hstrict hties i (by omega))

/-- Six different distances among four plane points (`Distinct6`) exclude ties among the
distances from each of the four points to the other three. -/
theorem ties_of_Distinct6 {x : Fin 4 → Pt} (hx : Distinct6 x) (i j k : Fin 4) (hji : j ≠ i)
    (hki : k ≠ i) (hjk : j ≠ k) : euclidDist (x i) (x j) ≠ euclidDist (x i) (x k) := by
  rcases lt_or_gt_of_ne hji with hj | hj <;> rcases lt_or_gt_of_ne hki with hk | hk
  · rw [BHHBounds.euclidDist_symm (x i) (x j), BHHBounds.euclidDist_symm (x i) (x k)]
    exact hx j i k i hj hk fun h => hjk (Prod.mk.inj h).1
  · rw [BHHBounds.euclidDist_symm (x i) (x j)]
    exact hx j i i k hj hk fun h => hji (Prod.mk.inj h).1
  · rw [BHHBounds.euclidDist_symm (x i) (x k)]
    exact hx i j k i hj hk fun h => hki (Prod.mk.inj h).1.symm
  · exact hx i j i k hj hk fun h => hjk (Prod.mk.inj h).2

/-! ### Measurability -/

/-- The path weight `Δ(G)` of the excess is a measurable function of the distance matrix. -/
theorem measurable_pathMin_wPair (κ c : ℝ) (G : Finset (Fin n)) :
    Measurable fun d : Fin n → Fin n → ℝ => pathMin (wPair κ c d) G := by
  unfold pathMin minOn
  by_cases h : (paths4 G).Nonempty
  · simp only [h, ↓reduceDIte]
    exact WP_P2a.measurable_inf' h fun p _ =>
      ((measurable_wPair κ c _ _).add (measurable_wPair κ c _ _)).add (measurable_wPair κ c _ _)
  · simp only [h, ↓reduceDIte]
    exact measurable_const

/-- The sum of the triple terms of the sets of `𝓕⁺` inside `G` is a measurable function of the
distance matrix. -/
theorem measurable_sum_famPlus_subset (κ c : ℝ) (G : Finset (Fin n)) :
    Measurable fun d : Fin n → Fin n → ℝ =>
      ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d (pot κ c d) S := by
  have h : (fun d : Fin n → Fin n → ℝ =>
      ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d (pot κ c d) S) = fun d =>
      ∑ S ∈ Finset.univ.powersetCard 3,
        if (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (sampleNear d).IsClosedIn a S ∧
          (sampleNear d).IsClosedIn b S) then
            (if S ⊆ G then minExcess d (pot κ c d) S else 0) else 0 := by
    funext d
    rw [Finset.sum_filter]
    unfold NearData.famPlus
    rw [Finset.sum_filter]
  rw [h]
  refine Finset.measurable_sum _ fun S _ => Measurable.ite ?_ ?_ measurable_const
  · exact WP_P2a.measurableSet_setOf_of_fibers (WP_P2a.measurableSet_nearestFun_eq 2)
      (fun N => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ S = insert a (N a) ∧ S = insert b (N b))
  · by_cases hSG : S ⊆ G
    · simp only [hSG, ↓reduceIte]
      exact measurable_minExcess_pot κ c S
    · simp only [hSG, ↓reduceIte]
      exact measurable_const

/-- The group term of a fixed set is a measurable function of the distance matrix. -/
theorem measurable_groupTerm (κ c : ℝ) (G : Finset (Fin n)) :
    Measurable fun d : Fin n → Fin n → ℝ => groupTerm κ c d G :=
  ((measurable_pathMin_wPair κ c G).sub (measurable_sum_famPlus_subset κ c G)).sub
    (Finset.measurable_sum _ fun x _ => measurable_degTerm κ c x)

/-- The sum of the group terms is a measurable function of the distance matrix. -/
theorem measurable_groupSum (κ c : ℝ) :
    Measurable fun d : Fin n → Fin n → ℝ => groupSum κ c d := by
  have h : (fun d : Fin n → Fin n → ℝ => groupSum κ c d) = fun d =>
      ∑ G ∈ Finset.univ.powersetCard 4,
        if (∀ x ∈ G, (sampleNear d).n3 x = G.erase x) then groupTerm κ c d G else 0 := by
    funext d
    rw [groupSum_eq_sum_groupTerm]
    unfold NearData.groups
    rw [Finset.sum_filter]
  rw [h]
  refine Finset.measurable_sum _ fun G _ =>
    Measurable.ite ?_ (measurable_groupTerm κ c G) measurable_const
  exact WP_P2a.measurableSet_setOf_of_fibers (WP_P2a.measurableSet_nearestFun_eq 3)
    (fun N => ∀ x ∈ G, N x = G.erase x)

/-! ### The pathwise bound of the group terms -/

namespace WP_P2b

/-- For a symmetric matrix and four points `t` whose pair `{t 0, t 1}` is strictly longer than the
other five pairs, every ordered pair of different indices other than `(0, 1)` and `(1, 0)` is
strictly shorter than `d (t 0) (t 1)`. -/
theorem lt_longest_of_ne {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u)
    {t : Fin (3 + 1) ↪ Fin n}
    (hlong : ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) → d (t i) (t j) < d (t 0) (t 1))
    {i j : Fin (3 + 1)} (hij : i ≠ j) (h01 : (i, j) ≠ (0, 1)) (h10 : (i, j) ≠ (1, 0)) :
    d (t i) (t j) < d (t 0) (t 1) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlong i j h h01
  · rw [hd]
    exact hlong j i h fun e => h10 (by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl)

/-- Two orderings `t`, `t'` of the same four points, each with the strictly longest pair at the
positions `0, 1`, put the same two points at the positions `0, 1`. -/
theorem longest_pair_unique {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u)
    {t t' : Fin (3 + 1) ↪ Fin n} (himg : Finset.univ.map t' = Finset.univ.map t)
    (hlong : ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) → d (t i) (t j) < d (t 0) (t 1))
    (hlong' : ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) → d (t' i) (t' j) < d (t' 0) (t' 1)) :
    (t' 0 = t 0 ∧ t' 1 = t 1) ∨ (t' 0 = t 1 ∧ t' 1 = t 0) := by
  have hmem : ∀ k, ∃ i, t i = t' k := fun k => by
    have : t' k ∈ Finset.univ.map t := himg ▸ Finset.mem_map_of_mem t' (Finset.mem_univ k)
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp this
    exact ⟨i, hi⟩
  have hmem' : ∀ k, ∃ i, t' i = t k := fun k => by
    have : t k ∈ Finset.univ.map t' := himg.symm ▸ Finset.mem_map_of_mem t (Finset.mem_univ k)
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp this
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hmem 0
  obtain ⟨i₁, hi₁⟩ := hmem 1
  have hi01 : i₀ ≠ i₁ := fun e => by
    have := hi₀.symm.trans (e ▸ hi₁)
    exact absurd (t'.injective this) (by decide)
  by_cases hA : (i₀, i₁) = (0, 1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hA
    exact Or.inl ⟨hi₀.symm, hi₁.symm⟩
  by_cases hB : (i₀, i₁) = (1, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hB
    exact Or.inr ⟨hi₀.symm, hi₁.symm⟩
  exfalso
  -- `{t' 0, t' 1}` is a shorter pair of `t`, so `t 0, t 1` sit at another pair of `t'`
  have h1 : d (t' 0) (t' 1) < d (t 0) (t 1) := by
    rw [← hi₀, ← hi₁]
    exact lt_longest_of_ne hd hlong hi01 hA hB
  obtain ⟨j₀, hj₀⟩ := hmem' 0
  obtain ⟨j₁, hj₁⟩ := hmem' 1
  have hj01 : j₀ ≠ j₁ := fun e => by
    have := hj₀.symm.trans (e ▸ hj₁)
    exact absurd (t.injective this) (by decide)
  by_cases hA' : (j₀, j₁) = (0, 1)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hA'
    rw [hj₀, hj₁] at h1
    exact lt_irrefl _ h1
  by_cases hB' : (j₀, j₁) = (1, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hB'
    rw [← hj₀, ← hj₁, hd] at h1
    exact lt_irrefl _ h1
  have h2 : d (t 0) (t 1) < d (t' 0) (t' 1) := by
    rw [← hj₀, ← hj₁]
    exact lt_longest_of_ne hd hlong' hj01 hA' hB'
  exact lt_asymm h1 h2

/-- At most four orderings of a set of four points have the strictly longest pair at the positions
`0, 1`, for a symmetric matrix. -/
theorem card_longest_le_four {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u)
    (P : (Fin (3 + 1) ↪ Fin n) → Prop) [DecidablePred P]
    (hP : ∀ t, P t → ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) →
      d (t i) (t j) < d (t 0) (t 1))
    (G : Finset (Fin n)) :
    (Finset.univ.filter fun t => P t ∧ Finset.univ.map t = G).card ≤ 4 := by
  set A := Finset.univ.filter fun t : Fin (3 + 1) ↪ Fin n => P t ∧ Finset.univ.map t = G with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · rw [h0, Finset.card_empty]
    omega
  have hne : ∀ t : Fin (3 + 1) ↪ Fin n, ∀ i j : Fin (3 + 1), i ≠ j → t i ≠ t j :=
    fun t i j hij e => hij (t.injective e)
  rw [hA, Finset.mem_filter] at ht₀
  obtain ⟨-, hP₀, hG₀⟩ := ht₀
  -- every member puts `{t₀ 0, t₀ 1}` at `0, 1` and `{t₀ 2, t₀ 3}` at `2, 3`
  have hkey : ∀ t ∈ A, ((t 0 = t₀ 0 ∧ t 1 = t₀ 1) ∨ (t 0 = t₀ 1 ∧ t 1 = t₀ 0)) ∧
      (t 2 = t₀ 2 ∨ t 2 = t₀ 3) ∧ (t 3 = t₀ 2 ∨ t 3 = t₀ 3) := by
    intro t ht
    rw [hA, Finset.mem_filter] at ht
    obtain ⟨-, hPt, hGt⟩ := ht
    have himg : Finset.univ.map t = Finset.univ.map t₀ := hGt.trans hG₀.symm
    have h01 := longest_pair_unique hd himg (hP t₀ hP₀) (hP t hPt)
    have hrest : ∀ k : Fin (3 + 1), k ≠ 0 → k ≠ 1 → t k = t₀ 2 ∨ t k = t₀ 3 := by
      intro k hk0 hk1
      have : t k ∈ Finset.univ.map t₀ := himg ▸ Finset.mem_map_of_mem t (Finset.mem_univ k)
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp this
      have hi0 : i ≠ 0 := by
        rintro rfl
        rcases h01 with ⟨e0, -⟩ | ⟨-, e1⟩
        · exact hne t k 0 hk0 (hi.symm.trans e0.symm)
        · exact hne t k 1 hk1 (hi.symm.trans e1.symm)
      have hi1 : i ≠ 1 := by
        rintro rfl
        rcases h01 with ⟨-, e1⟩ | ⟨e0, -⟩
        · exact hne t k 1 hk1 (hi.symm.trans e1.symm)
        · exact hne t k 0 hk0 (hi.symm.trans e0.symm)
      match i, hi0, hi1 with
      | 2, _, _ => exact Or.inl hi.symm
      | 3, _, _ => exact Or.inr hi.symm
    exact ⟨h01, hrest 2 (by decide) (by decide), hrest 3 (by decide) (by decide)⟩
  have hsub : ∀ t ∈ A, (fun t : Fin (3 + 1) ↪ Fin n => (t 0, t 2)) t ∈
      ({t₀ 0, t₀ 1} : Finset (Fin n)) ×ˢ ({t₀ 2, t₀ 3} : Finset (Fin n)) := by
    intro t ht
    obtain ⟨h01, h2, -⟩ := hkey t ht
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rcases h01 with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
    · rcases h2 with e | e <;> simp [e]
  have hinj : Set.InjOn (fun t : Fin (3 + 1) ↪ Fin n => (t 0, t 2)) A := by
    intro t ht t' ht' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e0, e2⟩ := h
    obtain ⟨h01, h2, h3⟩ := hkey t ht
    obtain ⟨h01', h2', h3'⟩ := hkey t' ht'
    have e1 : t 1 = t' 1 := by
      have n0 := hne t₀ 0 1 (by decide)
      rcases h01 with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases h01' with ⟨b0, b1⟩ | ⟨b0, b1⟩
      · exact a1.trans b1.symm
      · exact absurd (a0.symm.trans (e0.trans b0)) n0
      · exact absurd (b0.symm.trans (e0.symm.trans a0)) n0
      · exact a1.trans b1.symm
    have e3 : t 3 = t' 3 := by
      have m23 := hne t 2 3 (by decide)
      have m23' := hne t' 2 3 (by decide)
      rcases h3 with a3 | a3 <;> rcases h3' with b3 | b3
      · exact a3.trans b3.symm
      · exfalso
        rcases h2 with a2 | a2
        · exact m23 (a2.trans a3.symm)
        · exact m23' (e2.symm.trans (a2.trans b3.symm))
      · exfalso
        rcases h2 with a2 | a2
        · exact m23' (e2.symm.trans (a2.trans b3.symm))
        · exact m23 (a2.trans a3.symm)
      · exact a3.trans b3.symm
    refine Function.Embedding.ext fun i => ?_
    match i with
    | 0 => exact e0
    | 1 => exact e1
    | 2 => exact e2
    | 3 => exact e3
  calc A.card ≤ (({t₀ 0, t₀ 1} : Finset (Fin n)) ×ˢ ({t₀ 2, t₀ 3} : Finset (Fin n))).card :=
        Finset.card_le_card_of_injOn _ hsub hinj
    _ ≤ 4 := by
        rw [Finset.card_product]
        have h1 := Finset.card_le_two (a := t₀ 0) (b := t₀ 1)
        have h2 := Finset.card_le_two (a := t₀ 2) (b := t₀ 3)
        calc _ ≤ 2 * 2 := Nat.mul_le_mul h1 h2
          _ = 4 := by norm_num

end WP_P2b

/-- **Pathwise bound of the group terms by the event `Ecg`** (`arch_probability.md` Section 5.9,
the factor `1/4` of (8.29)): for a symmetric matrix and any condition `P` on the ordered
quadruples `t` that implies the event `Ecg` of `t` (`strictC`), the absence of ties among the
distances from each of the four points to the other three (for instance six different distances,
`Distinct6`), and that `{t 0, t 1}` is strictly longer than the other five pairs, the group terms
`groupTerm` of the `4 × 4` matrices of the points `t` with `P` sum to at most `4 groupSum`: each
such `t` gives a closed group (`mem_groups_of_strictC`) whose group term is that value
(`groupTerm_eq_of_strictC`), and at most four orderings of a closed group have `P`. -/
theorem sum_groupEvent_le_groupSum (κ c : ℝ) {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u)
    (P : (Fin (3 + 1) ↪ Fin n) → Prop) [DecidablePred P]
    (hP : ∀ t, P t → strictC d (Finset.univ.map t) ∧
      (∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (t i) (t j) ≠ d (t i) (t k)) ∧
      ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) → d (t i) (t j) < d (t 0) (t 1)) :
    ∑ t : Fin (3 + 1) ↪ Fin n, (if P t then
        groupTerm κ c (fun i j => d (t i) (t j)) Finset.univ else 0) ≤ 4 * groupSum κ c d := by
  rw [groupSum_eq_sum_groupTerm]
  exact WP_P2b.sum_ite_le_mul_sum P (fun t => Finset.univ.map t) (sampleNear d).groups
    (fun t => groupTerm κ c (fun i j => d (t i) (t j)) Finset.univ) (fun G => groupTerm κ c d G)
    (fun G hG => groupTerm_nonneg_of_mem κ c hd hG)
    (fun t ht => ⟨mem_groups_of_strictC (by rw [Finset.card_map, Finset.card_univ,
      Fintype.card_fin]) (hP t ht).1,
      (groupTerm_eq_of_strictC κ c (by norm_num) t (hP t ht).1 (hP t ht).2.1).symm⟩)
    4 fun G _ => WP_P2b.card_longest_le_four hd P (fun t ht => (hP t ht).2.2) G

end

end TSPConstant
