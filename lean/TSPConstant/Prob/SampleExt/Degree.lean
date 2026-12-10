/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt.Kth

/-!
# The degree terms of a distance matrix and the event `E(a, b, c)`

Helper module of `Prob/SampleExt` (package WP-P2b), free of the torus model like
`Prob/SampleExt/Kth`. The degree term `M(u)` (Definition 8.25, paper:2140-2147) uses the three
nearest points `N₃(u)`, which `sampleNear` ranks with ties broken by the index, so the sum
`degSum` is invariant under relabelling only for a matrix without ties (`degSum_comp_perm`).
For every matrix the degree term is bounded through the strict event `E(a, b, c)` of the paper's
proof of Proposition 8.32 (paper:2184-2186; `arch_probability.md` Section 5.8): `a` and `b` are
strictly nearer to `u` than `c`, and every other point is strictly farther than `c`.

* `degTermOn w u P`: the degree term of `u` with a given set `P` in place of `N₃(u)`;
  `degTerm_eq_degTermOn`, `degTermOn_map`, `degTermOn_comp_perm`.
* `nearFull_sampleNear`, `nearFull_eq_univ`: every point is in `V_X` once `n ≥ 4`.
* `degSum_nonneg`, `measurable_degTermOn`, `measurable_degTerm`, `measurable_degSum`,
  `degTerm_map`, `degTerm_comp_perm`, `degSum_comp_perm`.
* `strictE`: on it `N₃(u) = {a, b, c}` (`nearest_three_eq_of_strictE`), `d₃(u) = d(u, c)`
  (`third_eq_of_strictE`) and `M(u) = degTermOn w u {a, b, c}` (`degTerm_eq_of_strictE`); two
  ordered triples with the event at `u` share `c` and the pair `{a, b}` (`strictE_unique`), so at
  most two ordered triples have it (`card_strictE_le_two`); `strictE_comp_perm`,
  `measurableSet_strictE`.
* `sum_strictE_le_degSum`: the pathwise bound `∑_t 1{E} M = (number of triples) M ≤ 2 ∑ M` over
  the ordered quadruples `t = (u, a, b, c)`, for `n ≥ 4`.
* `WP_P2b.sum_ite_le_mul_sum`: the counting step (a functional that equals a nonnegative term of
  its index, with at most `m` arguments per index, sums to at most `m` times the sum of the
  terms).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

variable {n : ℕ}

/-! ### Counting and maps of finite sets -/

namespace WP_P2b

/-- **Counting step of the pathwise bounds.** If `f t = τ (idx t)` with `idx t ∈ s` whenever `A t`
holds, the terms `τ` are nonnegative on `s`, and at most `m` arguments with `A` have the same
index `idx t`, then `∑_t 1{A t} f t ≤ m ∑_{G ∈ s} τ G`. -/
theorem sum_ite_le_mul_sum {ι κ' : Type*} [Fintype ι] [DecidableEq κ'] (A : ι → Prop)
    [DecidablePred A] (idx : ι → κ') (s : Finset κ') (f : ι → ℝ) (τ : κ' → ℝ)
    (hτ : ∀ G ∈ s, 0 ≤ τ G) (hA : ∀ t, A t → idx t ∈ s ∧ f t = τ (idx t)) (m : ℕ)
    (hm : ∀ G ∈ s, (Finset.univ.filter fun t => A t ∧ idx t = G).card ≤ m) :
    ∑ t, (if A t then f t else 0) ≤ m * ∑ G ∈ s, τ G := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter A) (t := s) (g := idx)
    fun t ht => (hA t (Finset.mem_filter.mp ht).2).1]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun G hG => ?_
  have h1 : ∑ t ∈ (Finset.univ.filter A).filter (fun t => idx t = G), f t =
      ∑ t ∈ (Finset.univ.filter A).filter (fun t => idx t = G), τ G := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_filter, Finset.mem_filter] at ht
    rw [(hA t ht.1.2).2, ht.2]
  have h2 : (Finset.univ.filter A).filter (fun t => idx t = G) =
      Finset.univ.filter fun t => A t ∧ idx t = G := by
    rw [Finset.filter_filter]
  rw [h1, Finset.sum_const, nsmul_eq_mul, h2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm G hG) (hτ G hG)

/-- The ordered pairs of different points of the image of `S` under an embedding are the images
of the ordered pairs of `S`. -/
theorem offDiag_map_emb {m : ℕ} (S : Finset (Fin m)) (e : Fin m ↪ Fin n) :
    (S.map e).offDiag = S.offDiag.map (e.prodMap e) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_offDiag, Finset.mem_map, Function.Embedding.coe_prodMap, Prod.exists,
    Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, hab⟩
    exact ⟨a', b', ⟨ha', hb', fun h => hab (h ▸ rfl)⟩, rfl, rfl⟩
  · rintro ⟨a', b', ⟨ha', hb', hab⟩, rfl, rfl⟩
    exact ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, fun h => hab (e.injective h)⟩

/-- The strict-event lemma `nearest_eq_of_strict` of `Prob/Sample` (AP:120-157), repeated here
with its proof so that this module stays free of the torus model: if a set `P` of `k` other
points is strictly nearer to `x` than every point outside `P ∪ {x}`, then `nearest d k x = P`. -/
theorem nearest_eq_of_strict_matrix {d : Fin n → Fin n → ℝ} {x : Fin n} {P : Finset (Fin n)} {k : ℕ}
    (hxP : x ∉ P) (hk : P.card = k)
    (hstrict : ∀ p ∈ P, ∀ q, q ∉ P → q ≠ x → d x p < d x q) : nearest d k x = P := by
  ext p
  rw [mem_nearest]
  constructor
  · rintro ⟨hpx, hrank⟩
    by_contra hpP
    have hsub : P ⊆ (Finset.univ.erase x).filter fun q => Before d x q p := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h => hxP (h ▸ hq), Finset.mem_univ q⟩,
          Or.inl (hstrict q hq p hpP hpx)⟩
    have := Finset.card_le_card hsub
    unfold rank at hrank
    omega
  · intro hpP
    refine ⟨fun h => hxP (h ▸ hpP), ?_⟩
    have hsub : ((Finset.univ.erase x).filter fun q => Before d x q p) ⊆ P.erase p := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_erase] at hq
      obtain ⟨⟨hqx, -⟩, hb⟩ := hq
      by_cases hqP : q ∈ P
      · refine Finset.mem_erase.mpr ⟨?_, hqP⟩
        rintro rfl
        exact before_irrefl d x q hb
      · exfalso
        have h1 := hstrict p hpP q hqP hqx
        rcases hb with hb | ⟨hb, -⟩
        · linarith
        · linarith
    have h2 := Finset.card_le_card hsub
    have h3 : 0 < P.card := Finset.card_pos.mpr ⟨p, hpP⟩
    rw [Finset.card_erase_of_mem hpP] at h2
    unfold rank
    omega

end WP_P2b

/-- The excess of a matrix transported by an embedding: if `d' a b = d (e a) (e b)` and the `d₃`
agree, the excesses agree. -/
theorem wPair_map {m : ℕ} {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ} (e : Fin m ↪ Fin n)
    (κ c : ℝ) (hd : ∀ a b, d' a b = d (e a) (e b)) (h3 : ∀ a, third d' a = third d (e a))
    (a b : Fin m) : wPair κ c d' a b = wPair κ c d (e a) (e b) := by
  simp only [wPair, excess, pot, hd, h3]

/-! ### The degree term with a given set of three points -/

/-- The degree term `M(u)` (Definition 8.25) computed with a given set `P` in place of the three
nearest points `N₃(u)`: half the positive part of the smallest `w u p - w p p'` over two different
points `p, p'` of `P`. On the event `E(a, b, c)` it is the degree term with `P = {a, b, c}`
(`degTerm_eq_of_strictE`). -/
def degTermOn (w : Fin n → Fin n → ℝ) (u : Fin n) (P : Finset (Fin n)) : ℝ :=
  (1 / 2) * max (minOn P.offDiag fun p => w u p.1 - w p.1 p.2) 0

/-- The degree term of `sampleNear d` is `degTermOn` with the three nearest points. -/
theorem degTerm_eq_degTermOn (d w : Fin n → Fin n → ℝ) (u : Fin n) :
    (sampleNear d).degTerm w u = degTermOn w u (nearest d 3 u) := rfl

/-- `degTermOn` is nonnegative. -/
theorem degTermOn_nonneg (w : Fin n → Fin n → ℝ) (u : Fin n) (P : Finset (Fin n)) :
    0 ≤ degTermOn w u P := by
  unfold degTermOn
  have := le_max_right (minOn P.offDiag fun p => w u p.1 - w p.1 p.2) 0
  linarith

/-- `degTermOn` transported by an embedding. -/
theorem degTermOn_map {m : ℕ} {w : Fin n → Fin n → ℝ} {w' : Fin m → Fin m → ℝ}
    (e : Fin m ↪ Fin n) (hw : ∀ a b, w' a b = w (e a) (e b)) (u : Fin m) (P : Finset (Fin m)) :
    degTermOn w (e u) (P.map e) = degTermOn w' u P := by
  unfold degTermOn
  rw [WP_P2b.offDiag_map_emb, WP_P2a.minOn_map]
  congr 3
  funext p
  simp only [Function.comp_apply, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, hw]

/-- `degTermOn` of the relabelled excess. -/
theorem degTermOn_comp_perm (w : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u : Fin n)
    (P : Finset (Fin n)) :
    degTermOn (fun a b => w (σ a) (σ b)) u P = degTermOn w (σ u) (P.map σ.toEmbedding) :=
  (degTermOn_map σ.toEmbedding (fun _ _ => rfl) u P).symm

/-- `degTermOn` of the relabelled excess of the potentials, for a set of three points. -/
theorem degTermOn_wPair_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (u a b c' : Fin n) :
    degTermOn (wPair κ c fun a b => d (σ a) (σ b)) u {a, b, c'} =
      degTermOn (wPair κ c d) (σ u) {σ a, σ b, σ c'} := by
  have h : (wPair κ c fun a b => d (σ a) (σ b)) = fun a b => wPair κ c d (σ a) (σ b) :=
    funext fun a => funext fun b => wPair_comp_perm κ c d σ a b
  rw [h, degTermOn_comp_perm]
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]

/-- `degTermOn` of the excess is a measurable function of the distance matrix. -/
theorem measurable_degTermOn (κ c : ℝ) (u : Fin n) (P : Finset (Fin n)) :
    Measurable fun d : Fin n → Fin n → ℝ => degTermOn (wPair κ c d) u P := by
  unfold degTermOn minOn
  by_cases h : P.offDiag.Nonempty
  · simp only [h, ↓reduceDIte]
    exact (((WP_P2a.measurable_inf' h fun p _ =>
      (measurable_wPair κ c u p.1).sub (measurable_wPair κ c p.1 p.2)).max
        measurable_const).const_mul _)
  · simp only [h, ↓reduceDIte]
    exact measurable_const

/-! ### The degree term and its sum -/

/-- `V_X` of `sampleNear d` does not depend on `d`: the points with three nearest points. -/
theorem nearFull_sampleNear (d : Fin n → Fin n → ℝ) :
    (sampleNear d).nearFull = Finset.univ.filter fun _ => min 3 (n - 1) = 3 := by
  ext u
  rw [NearData.mem_nearFull, Finset.mem_filter]
  change (nearest d 3 u).card = 3 ↔ _
  rw [card_nearest_eq_min]
  simp only [Finset.mem_univ, true_and]

/-- For `n ≥ 4` every point is in `V_X`. -/
theorem nearFull_eq_univ (hn : 4 ≤ n) (d : Fin n → Fin n → ℝ) :
    (sampleNear d).nearFull = Finset.univ := by
  rw [nearFull_sampleNear]
  exact Finset.filter_true_of_mem fun _ _ => by omega

/-- The sum of the degree terms is nonnegative. -/
theorem degSum_nonneg (κ c : ℝ) (d : Fin n → Fin n → ℝ) : 0 ≤ degSum κ c d :=
  Finset.sum_nonneg fun u _ => NearData.degTerm_nonneg _ u

/-- The degree term of a point is a measurable function of the distance matrix. -/
theorem measurable_degTerm (κ c : ℝ) (u : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => (sampleNear d).degTerm (wPair κ c d) u :=
  WP_P2a.measurable_of_fibers (K := fun d : Fin n → Fin n → ℝ => nearest d 3 u)
    (G := fun P d => degTermOn (wPair κ c d) u P) (measurableSet_nearest_eq 3 u)
    fun P => measurable_degTermOn κ c u P

/-- The sum of the degree terms is a measurable function of the distance matrix. -/
theorem measurable_degSum (κ c : ℝ) :
    Measurable fun d : Fin n → Fin n → ℝ => degSum κ c d := by
  have h : (fun d : Fin n → Fin n → ℝ => degSum κ c d) = fun d =>
      ∑ u ∈ Finset.univ.filter (fun _ : Fin n => min 3 (n - 1) = 3),
        (sampleNear d).degTerm (wPair κ c d) u := by
    funext d
    unfold degSum
    rw [nearFull_sampleNear]
  rw [h]
  exact Finset.measurable_sum _ fun u _ => measurable_degTerm κ c u

/-- The degree term transported by an embedding: if `d' a b = d (e a) (e b)`, the `d₃` agree and
`e` maps the three nearest points of `i` for `d'` onto those of `e i` for `d`, the degree terms
agree. -/
theorem degTerm_map {m : ℕ} {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ} (e : Fin m ↪ Fin n)
    (κ c : ℝ) (hd : ∀ a b, d' a b = d (e a) (e b)) (h3 : ∀ a, third d' a = third d (e a))
    {i : Fin m} (hnear : (nearest d' 3 i).map e = nearest d 3 (e i)) :
    (sampleNear d).degTerm (wPair κ c d) (e i) = (sampleNear d').degTerm (wPair κ c d') i := by
  rw [degTerm_eq_degTermOn, degTerm_eq_degTermOn, ← hnear]
  exact degTermOn_map e (wPair_map e κ c hd h3) i _

/-- Without ties among the distances from `σ u`, the degree term of `u` in the relabelled
matrix is the degree term of `σ u`. -/
theorem degTerm_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {u : Fin n}
    (hd : ∀ a b, a ≠ σ u → b ≠ σ u → a ≠ b → d (σ u) a ≠ d (σ u) b) :
    (sampleNear fun a b => d (σ a) (σ b)).degTerm (wPair κ c fun a b => d (σ a) (σ b)) u =
      (sampleNear d).degTerm (wPair κ c d) (σ u) :=
  (degTerm_map σ.toEmbedding κ c (fun _ _ => rfl) (fun a => third_comp_perm d σ a)
    (WP_P2a.nearest_comp_perm σ hd 3)).symm

/-- Without ties among the distances from each point, the sum of the degree terms is invariant
under relabelling. With ties the index order enters `N₃`, so the term packages bound the degree
terms through the event `E(a, b, c)` instead (`sum_strictE_le_degSum`). -/
theorem degSum_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ x a b, a ≠ x → b ≠ x → a ≠ b → d x a ≠ d x b) (σ : Equiv.Perm (Fin n)) :
    degSum κ c (fun a b => d (σ a) (σ b)) = degSum κ c d := by
  unfold degSum
  rw [nearFull_sampleNear, nearFull_sampleNear]
  refine Finset.sum_equiv σ (fun u => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    fun u _ => degTerm_comp_perm κ c σ (hd (σ u))

/-! ### The event `E(a, b, c)` of the degree term -/

/-- **The event `E(a, b, c)` at `u`** (`arch_probability.md` Section 5.8; the event `A_D` of the
paper's formula (8.18) for `N₃(u) = {a, b, c}`, paper:2184-2186): `a` and `b` are strictly nearer
to `u` than `c`, and every point other than `u, a, b, c` is strictly farther from `u` than `c`.
It is strict and value-based, so it is invariant under relabelling (`strictE_comp_perm`). -/
def strictE (d : Fin n → Fin n → ℝ) (u a b c : Fin n) : Prop :=
  d u a < d u c ∧ d u b < d u c ∧ ∀ j, j ≠ u → j ≠ a → j ≠ b → j ≠ c → d u c < d u j

/-- The `Decidable` instance of `strictE` (classical), so that a functional written with
`if strictE d u a b c` is measurable by `Measurable.ite` and `measurableSet_strictE`. -/
instance decidableStrictE (d : Fin n → Fin n → ℝ) (u a b c : Fin n) :
    Decidable (strictE d u a b c) :=
  Classical.dec _

/-- On `E(a, b, c)` with four different points, `N₃(u) = {a, b, c}` (`nearest_eq_of_strict`). -/
theorem nearest_three_eq_of_strictE {d : Fin n → Fin n → ℝ} {u a b c : Fin n} (hau : a ≠ u)
    (hbu : b ≠ u) (hcu : c ≠ u) (hab : a ≠ b) (h : strictE d u a b c) :
    nearest d 3 u = {a, b, c} := by
  obtain ⟨h1, h2, h3⟩ := h
  have hac : a ≠ c := fun e => lt_irrefl _ (e ▸ h1)
  have hbc : b ≠ c := fun e => lt_irrefl _ (e ▸ h2)
  refine WP_P2b.nearest_eq_of_strict_matrix ?_ ?_ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hau.symm, hbu.symm, hcu.symm⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  · intro p hp q hq hqu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq
    have hcq := h3 q hqu hq.1 hq.2.1 hq.2.2
    rcases hp with rfl | rfl | rfl
    · exact h1.trans hcq
    · exact h2.trans hcq
    · exact hcq

/-- On `E(a, b, c)` with four different points, `d₃(u) = d(u, c)`. -/
theorem third_eq_of_strictE {d : Fin n → Fin n → ℝ} {u a b c : Fin n} (hau : a ≠ u)
    (hbu : b ≠ u) (hcu : c ≠ u) (hab : a ≠ b) (h : strictE d u a b c) : third d u = d u c := by
  have hN := nearest_three_eq_of_strictE hau hbu hcu hab h
  apply le_antisymm
  · refine WP_P2a.third_le_of_forall ⟨c, by rw [hN]; simp⟩ fun p hp => ?_
    rw [hN] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h.1.le
    · exact h.2.1.le
    · exact le_rfl
  · exact le_third (by rw [hN]; simp)

/-- On `E(a, b, c)` with four different points, the degree term of `u` is `degTermOn` with the set
`{a, b, c}`, an expression in the six excesses among `u, a, b, c`. -/
theorem degTerm_eq_of_strictE {d : Fin n → Fin n → ℝ} (w : Fin n → Fin n → ℝ) {u a b c : Fin n}
    (hau : a ≠ u) (hbu : b ≠ u) (hcu : c ≠ u) (hab : a ≠ b) (h : strictE d u a b c) :
    (sampleNear d).degTerm w u = degTermOn w u {a, b, c} := by
  rw [degTerm_eq_degTermOn, nearest_three_eq_of_strictE hau hbu hcu hab h]

/-- Two ordered triples with the event `E` at `u` have the same third point, and the same pair of
the two nearer points. -/
theorem strictE_unique {d : Fin n → Fin n → ℝ} {u a b c a' b' c' : Fin n} (hau : a ≠ u)
    (hbu : b ≠ u) (hcu : c ≠ u) (hab : a ≠ b) (h : strictE d u a b c) (hau' : a' ≠ u)
    (hbu' : b' ≠ u) (hcu' : c' ≠ u) (hab' : a' ≠ b') (h' : strictE d u a' b' c') :
    c' = c ∧ (a' = a ∨ a' = b) ∧ (b' = a ∨ b' = b) := by
  have hN := nearest_three_eq_of_strictE hau hbu hcu hab h
  have hN' := nearest_three_eq_of_strictE hau' hbu' hcu' hab' h'
  have hmem : ∀ p, p = a ∨ p = b ∨ p = c ↔ p = a' ∨ p = b' ∨ p = c' := by
    intro p
    have := congrArg (p ∈ ·) (hN.symm.trans hN')
    simpa only [Finset.mem_insert, Finset.mem_singleton, eq_iff_iff] using this
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h1', h2', -⟩ := h'
  have hcc : c' = c := by
    rcases (hmem c').mpr (Or.inr (Or.inr rfl)) with e | e | e
    · -- `c' = a`: then `c` is `a'` or `b'`, both nearer than `c' = a`, which is nearer than `c`
      subst e
      rcases (hmem c).mp (Or.inr (Or.inr rfl)) with e' | e' | e'
      · subst e'
        linarith
      · subst e'
        linarith
      · exact absurd (e'.symm ▸ h1) (lt_irrefl _)
    · subst e
      rcases (hmem c).mp (Or.inr (Or.inr rfl)) with e' | e' | e'
      · subst e'
        linarith
      · subst e'
        linarith
      · exact absurd (e'.symm ▸ h2) (lt_irrefl _)
    · exact e
  subst hcc
  refine ⟨rfl, ?_, ?_⟩
  · rcases (hmem a').mpr (Or.inl rfl) with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd (e ▸ h1') (lt_irrefl _)
  · rcases (hmem b').mpr (Or.inr (Or.inl rfl)) with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd (e ▸ h2') (lt_irrefl _)

/-- **At most two ordered triples have the event `E` at `u`** (`arch_probability.md`
Section 5.8, which gives the factor `1/2` of (8.18)): over the ordered quadruples
`t = (u, a, b, c)` of different points. -/
theorem card_strictE_le_two (d : Fin n → Fin n → ℝ) (u : Fin n) :
    (Finset.univ.filter fun t : Fin (3 + 1) ↪ Fin n =>
      strictE d (t 0) (t 1) (t 2) (t 3) ∧ t 0 = u).card ≤ 2 := by
  set A := Finset.univ.filter fun t : Fin (3 + 1) ↪ Fin n =>
    strictE d (t 0) (t 1) (t 2) (t 3) ∧ t 0 = u with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · rw [h0, Finset.card_empty]
    omega
  have hne : ∀ t : Fin (3 + 1) ↪ Fin n, ∀ i j : Fin (3 + 1), i ≠ j → t i ≠ t j :=
    fun t i j hij e => hij (t.injective e)
  -- every member of `A` has the third point of `t₀` and the two nearer points of `t₀`
  have hkey : ∀ t ∈ A, t 3 = t₀ 3 ∧ (t 1 = t₀ 1 ∨ t 1 = t₀ 2) ∧ (t 2 = t₀ 1 ∨ t 2 = t₀ 2) := by
    intro t ht
    rw [hA, Finset.mem_filter] at ht ht₀
    obtain ⟨-, hE, hu⟩ := ht
    obtain ⟨-, hE₀, hu₀⟩ := ht₀
    rw [← hu₀] at hu
    rw [hu] at hE
    exact strictE_unique (hne t₀ 1 0 (by decide)) (hne t₀ 2 0 (by decide))
      (hne t₀ 3 0 (by decide)) (hne t₀ 1 2 (by decide)) hE₀
      (by rw [← hu]; exact hne t 1 0 (by decide)) (by rw [← hu]; exact hne t 2 0 (by decide))
      (by rw [← hu]; exact hne t 3 0 (by decide)) (hne t 1 2 (by decide)) hE
  have hsub : ∀ t ∈ A, (fun t : Fin (3 + 1) ↪ Fin n => t 1) t ∈ ({t₀ 1, t₀ 2} : Finset (Fin n)) :=
    fun t ht => by
      rcases (hkey t ht).2.1 with e | e <;> simp [e]
  have hinj : Set.InjOn (fun t : Fin (3 + 1) ↪ Fin n => t 1) A := by
    intro t ht t' ht' h1
    simp only at h1
    have ht0 : t 0 = t' 0 := by
      rw [Finset.mem_coe, hA, Finset.mem_filter] at ht ht'
      rw [ht.2.2, ht'.2.2]
    obtain ⟨h3, ha, hb⟩ := hkey t ht
    obtain ⟨h3', ha', hb'⟩ := hkey t' ht'
    have h2 : t 2 = t' 2 := by
      have n12 := hne t 1 2 (by decide)
      have n12' := hne t' 1 2 (by decide)
      have n0 := hne t₀ 1 2 (by decide)
      rcases ha with ea | ea <;> rcases hb with eb | eb <;> rcases hb' with eb' | eb'
      all_goals first
        | exact eb.trans eb'.symm
        | (exfalso; exact n12 (ea.trans eb.symm))
        | (exfalso; exact n12' (h1.symm.trans (ea.trans eb'.symm)))
    refine Function.Embedding.ext fun i => ?_
    match i with
    | 0 => exact ht0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3.trans h3'.symm
  calc A.card ≤ ({t₀ 1, t₀ 2} : Finset (Fin n)).card := Finset.card_le_card_of_injOn _ hsub hinj
    _ ≤ 2 := Finset.card_le_two

/-- The event `E` of the relabelled matrix is the event `E` of the images. -/
theorem strictE_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (u a b c : Fin n) :
    strictE (fun i j => d (σ i) (σ j)) u a b c ↔ strictE d (σ u) (σ a) (σ b) (σ c) := by
  unfold strictE
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h j hu ha hb hc => ?_,
    fun h j hu ha hb hc => ?_⟩)
  · have := h (σ.symm j) (fun e => hu (by rw [← e, Equiv.apply_symm_apply]))
      (fun e => ha (by rw [← e, Equiv.apply_symm_apply]))
      (fun e => hb (by rw [← e, Equiv.apply_symm_apply]))
      (fun e => hc (by rw [← e, Equiv.apply_symm_apply]))
    simpa only [Equiv.apply_symm_apply] using this
  · exact h (σ j) (fun e => hu (σ.injective e)) (fun e => ha (σ.injective e))
      (fun e => hb (σ.injective e)) (fun e => hc (σ.injective e))

/-- The event `E` is measurable in the distance matrix. -/
theorem measurableSet_strictE (u a b c : Fin n) :
    MeasurableSet {d : Fin n → Fin n → ℝ | strictE d u a b c} := by
  refine measurableSet_setOfPred.2 ?_
  have hlt : ∀ p q : Fin n, Measurable fun d : Fin n → Fin n → ℝ => d u p < d u q :=
    fun p q => measurableSet_setOfPred.1 <|
      measurableSet_lt (WP_P2a.measurable_entry u p) (WP_P2a.measurable_entry u q)
  exact (hlt a c).and <| (hlt b c).and <| Measurable.forall fun j =>
    Measurable.imp measurable_const <| Measurable.imp measurable_const <|
      Measurable.imp measurable_const <| Measurable.imp measurable_const (hlt c j)

/-- **Pathwise bound of the degree terms by the event `E`** (`arch_probability.md` Section 5.8):
over the ordered quadruples `t = (u, a, b, c)` of different points, the degree terms on `E(a, b, c)`
at `u`, written with `degTermOn` and the set `{a, b, c}`, sum to at most twice `degSum`, because at
most two ordered triples have the event at each point (`card_strictE_le_two`). -/
theorem sum_strictE_le_degSum (hn : 4 ≤ n) (κ c : ℝ) (d : Fin n → Fin n → ℝ) :
    ∑ t : Fin (3 + 1) ↪ Fin n, (if strictE d (t 0) (t 1) (t 2) (t 3) then
        degTermOn (wPair κ c d) (t 0) {t 1, t 2, t 3} else 0) ≤ 2 * degSum κ c d := by
  have hne : ∀ t : Fin (3 + 1) ↪ Fin n, ∀ i j : Fin (3 + 1), i ≠ j → t i ≠ t j :=
    fun t i j hij e => hij (t.injective e)
  have h := WP_P2b.sum_ite_le_mul_sum (fun t : Fin (3 + 1) ↪ Fin n =>
      strictE d (t 0) (t 1) (t 2) (t 3)) (fun t => t 0) Finset.univ
    (fun t => degTermOn (wPair κ c d) (t 0) {t 1, t 2, t 3})
    (fun u => (sampleNear d).degTerm (wPair κ c d) u)
    (fun u _ => NearData.degTerm_nonneg _ u)
    (fun t ht => ⟨Finset.mem_univ _, (degTerm_eq_of_strictE (wPair κ c d)
      (hne t 1 0 (by decide)) (hne t 2 0 (by decide)) (hne t 3 0 (by decide))
      (hne t 1 2 (by decide)) ht).symm⟩)
    2 fun u _ => card_strictE_le_two d u
  unfold degSum
  rw [nearFull_eq_univ hn]
  exact_mod_cast h

end

end TSPConstant
