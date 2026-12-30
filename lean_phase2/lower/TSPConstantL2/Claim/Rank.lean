/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Degree.Basic
import TSPConstantL2.Claim.Term

/-!
# Ranks without ties at one point, and the claim under relabelling (stage S4, label C4)

The claim `C(u)` of Definition 5.1 uses the ranks of `sampleNear`, whose ties are broken by the
index, so it is not invariant under a relabelling of a sample with ties. The functional of the
claim term (`Claim/Basic.lean`) therefore carries the condition `QNT d t` on the quadruple `t`
(`u = t 0` and its three nearest points): seen from a point of the quadruple, no other point has
the distance of another point of the quadruple. On this condition the ranks of the points of the
quadruple, seen from the points of the quadruple, are the numbers of strictly nearer points
(`rank_eq_of_noTie`), and the claim of `t 0` is invariant under relabelling
(`claimTerm_comp_perm`). `measurable_claimTerm` gives the measurability in the distance matrix.

Rank facts used by the cell bound (`Claim/Level.lean`): `notMem_n3_of_third_lt`,
`mem_n2_of_lt_third`, `mem_n3_of_le_third`, `notMem_n2_of_third_le`, `lt_third_of_mem_n2`,
`le_of_mem_n2`.
-/

open Finset

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace ClaimS4

variable {n : ℕ}

/-! ### No ties at one point -/

/-- No point other than `a` and `q` lies at the distance of `q` from `a`. -/
def NoTieAt (d : Fin n → Fin n → ℝ) (a q : Fin n) : Prop :=
  ∀ r, r ≠ a → r ≠ q → d a r ≠ d a q

/-- The condition of the claim functional at the quadruple `t`: seen from a point of the
quadruple, no other point lies at the distance of another point of the quadruple. -/
def QNT (d : Fin n → Fin n → ℝ) (t : Tuple 3 n) : Prop :=
  ∀ i j : Fin 4, i ≠ j → NoTieAt d (t i) (t j)

theorem before_iff_of_noTie {d : Fin n → Fin n → ℝ} {a q r : Fin n} (h : NoTieAt d a q)
    (hra : r ≠ a) : Before d a r q ↔ d a r < d a q := by
  by_cases hrq : r = q
  · subst hrq
    simp [Before]
  · constructor
    · rintro (h1 | ⟨h1, -⟩)
      · exact h1
      · exact absurd h1 (h r hra hrq)
    · exact Or.inl

/-- Without ties at `q`, the rank of `q` seen from `a` is the number of strictly nearer points. -/
theorem rank_eq_of_noTie {d : Fin n → Fin n → ℝ} {a q : Fin n} (h : NoTieAt d a q) :
    rank d a q = ((univ.erase a).filter fun r => d a r < d a q).card := by
  unfold rank
  congr 1
  exact Finset.filter_congr fun r hr => before_iff_of_noTie h (Finset.ne_of_mem_erase hr)

theorem noTieAt_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {a q : Fin n} :
    NoTieAt (fun a b => d (σ a) (σ b)) a q ↔ NoTieAt d (σ a) (σ q) := by
  constructor
  · intro h r hra hrq
    have h1 : σ.symm r ≠ a := fun e => hra (by rw [← e, Equiv.apply_symm_apply])
    have h2 : σ.symm r ≠ q := fun e => hrq (by rw [← e, Equiv.apply_symm_apply])
    have := h (σ.symm r) h1 h2
    simpa using this
  · intro h r hra hrq
    exact h (σ r) (fun e => hra (σ.injective e)) (fun e => hrq (σ.injective e))

/-- Without ties at `σ q` seen from `σ a`, the rank of `q` in the relabelled matrix is the rank of
`σ q`. -/
theorem rank_comp_perm_of_noTie {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) {a q : Fin n}
    (h : NoTieAt d (σ a) (σ q)) :
    rank (fun a b => d (σ a) (σ b)) a q = rank d (σ a) (σ q) := by
  rw [rank_eq_of_noTie ((noTieAt_comp_perm σ).mpr h), rank_eq_of_noTie h]
  refine Finset.card_equiv σ fun r => ?_
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

theorem mem_nearest_comp_perm_of_noTie {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    {a q : Fin n} (h : NoTieAt d (σ a) (σ q)) (k : ℕ) :
    q ∈ nearest (fun a b => d (σ a) (σ b)) k a ↔ σ q ∈ nearest d k (σ a) := by
  rw [mem_nearest, mem_nearest, rank_comp_perm_of_noTie σ h]
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-! ### Rank facts from the third distance -/

theorem exists_mem_n3_notMem_n2 (hn : 4 ≤ n) (d : Fin n → Fin n → ℝ) (x : Fin n) :
    ∃ q ∈ nearest d 3 x, q ∉ nearest d 2 x := by
  have h3 := card_nearest d (k := 3) (by omega) x
  have h2 := card_nearest d (k := 2) (by omega) x
  by_contra hcon
  push Not at hcon
  have := Finset.card_le_card (show nearest d 3 x ⊆ nearest d 2 x from hcon)
  omega

/-- `d x p > d₃(x)` puts `p` outside the three nearest points. -/
theorem notMem_n3_of_third_lt {d : Fin n → Fin n → ℝ} {x p : Fin n} (h : third d x < d x p) :
    p ∉ nearest d 3 x := fun hp => absurd (le_third hp) (not_le.mpr h)

/-- Without ties at `p`, `d x p < d₃(x)` puts `p` among the two nearest points. -/
theorem mem_n2_of_lt_third (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {x p : Fin n} (hpx : p ≠ x)
    (ht : NoTieAt d x p) (h : d x p < third d x) : p ∈ nearest d 2 x := by
  rw [mem_nearest, rank_eq_of_noTie ht]
  refine ⟨hpx, ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : insert p ((univ.erase x).filter fun r => d x r < d x p) ⊆
      (univ.erase x).filter fun r => d x r ≤ d x p := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpx, Finset.mem_univ _⟩, le_rfl⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨h1, h2.le⟩
  have hnot : p ∉ (univ.erase x).filter fun r => d x r < d x p := by
    simp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  have h3 := (third_le_iff hn d x (d x p)).mpr (by omega)
  linarith

/-- Without ties at `p`, `d x p ≤ d₃(x)` puts `p` among the three nearest points. -/
theorem mem_n3_of_le_third (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {x p : Fin n} (hpx : p ≠ x)
    (ht : NoTieAt d x p) (h : d x p ≤ third d x) : p ∈ nearest d 3 x := by
  by_contra hp
  have hne : (nearest d 3 x).Nonempty :=
    Finset.card_pos.mp (by rw [card_nearest d (k := 3) (by omega) x]; norm_num)
  have hlt : third d x < d x p := by
    unfold third
    simp only [hne, ↓reduceDIte]
    refine (Finset.sup'_lt_iff hne).mpr fun q hq => ?_
    have hb := before_of_mem_nearest hq hp hpx
    have hqx : q ≠ x := (mem_nearest.mp hq).1
    exact (before_iff_of_noTie ht hqx).mp hb
  linarith

/-- Without ties at `p`, `d₃(x) ≤ d x p` puts `p` outside the two nearest points. -/
theorem notMem_n2_of_third_le (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {x p : Fin n}
    (ht : NoTieAt d x p) (h : third d x ≤ d x p) : p ∉ nearest d 2 x := by
  intro hp
  obtain ⟨q, hq3, hq2⟩ := exists_mem_n3_notMem_n2 hn d x
  have hqx : q ≠ x := (mem_nearest.mp hq3).1
  have hqp : q ≠ p := fun e => hq2 (e ▸ hp)
  have hb := before_of_mem_nearest hp hq2 hqx
  have h1 : d x p ≤ d x q := by
    rcases hb with hb | ⟨hb, -⟩
    · exact hb.le
    · exact hb.le
  have h2 := le_third hq3
  exact ht q hqx hqp (le_antisymm (h2.trans h) h1)

/-- Without ties at the two nearest points `p ≠ p'`, both are strictly nearer than `d₃(x)`. -/
theorem lt_third_of_mem_n2 (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {x p : Fin n}
    (ht : NoTieAt d x p) (hp : p ∈ nearest d 2 x) : d x p < third d x := by
  obtain ⟨q, hq3, hq2⟩ := exists_mem_n3_notMem_n2 hn d x
  have hqx : q ≠ x := (mem_nearest.mp hq3).1
  have hqp : q ≠ p := fun e => hq2 (e ▸ hp)
  have hb := before_of_mem_nearest hp hq2 hqx
  have h1 : d x p < d x q := by
    rcases hb with hb | ⟨hb, -⟩
    · exact hb
    · exact absurd hb.symm (ht q hqx hqp)
  exact h1.trans_le (le_third hq3)

/-- A point among the two nearest points is at most as far as a point outside them. -/
theorem le_of_mem_n2 {d : Fin n → Fin n → ℝ} {x p q : Fin n} (hp : p ∈ nearest d 2 x)
    (hq : q ∉ nearest d 2 x) (hqx : q ≠ x) : d x p ≤ d x q := by
  rcases before_of_mem_nearest hp hq hqx with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

/-! ### Transport of the claim -/

theorem minOn_congr {α : Type*} {s : Finset α} {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) :
    TSPConstant.minOn s f = TSPConstant.minOn s g := by
  unfold TSPConstant.minOn
  split_ifs with hs
  · exact le_antisymm ((Finset.le_inf'_iff hs g).mpr fun a ha =>
      (Finset.inf'_le f ha).trans_eq (h a ha))
      ((Finset.le_inf'_iff hs f).mpr fun a ha => (Finset.inf'_le g ha).trans_eq (h a ha).symm)
  · rfl

theorem maxOn_congr {α : Type*} {s : Finset α} {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) :
    TSPConstant.maxOn s f = TSPConstant.maxOn s g := by
  unfold TSPConstant.maxOn
  split_ifs with hs
  · exact le_antisymm ((Finset.sup'_le_iff hs f).mpr fun a ha =>
      (h a ha).trans_le (Finset.le_sup' g ha))
      ((Finset.sup'_le_iff hs g).mpr fun a ha => (h a ha).symm.trans_le (Finset.le_sup' f ha))
  · rfl

theorem maxOn_map {α β : Type*} (s : Finset α) (e : α ↪ β) (f : β → ℝ) :
    TSPConstant.maxOn (s.map e) f = TSPConstant.maxOn s (f ∘ e) := by
  unfold TSPConstant.maxOn
  by_cases hs : s.Nonempty
  · have hs' : (s.map e).Nonempty := Finset.map_nonempty.mpr hs
    simp only [hs, hs', ↓reduceDIte]
    exact Finset.sup'_map f hs'
  · have hs' : ¬ (s.map e).Nonempty := fun h => hs (Finset.map_nonempty.mp h)
    simp only [hs, hs', ↓reduceDIte]

/-- A vertex `a` of a three-point set `S` is closed in `S` exactly when the other two points
are among its two nearest points. -/
theorem isClosedIn_iff (N : NearData n) {a : Fin n} {S : Finset (Fin n)} (ha : a ∈ S)
    (hS : S.card = 3) (h2 : (N.n2 a).card = 2) :
    N.IsClosedIn a S ↔ ∀ q ∈ S, q ≠ a → q ∈ N.n2 a := by
  constructor
  · intro h q hq hqa
    have hq' : q ∈ insert a (N.n2 a) := h ▸ hq
    rcases Finset.mem_insert.mp hq' with e | e
    · exact absurd e hqa
    · exact e
  · intro h
    have hsub : S.erase a ⊆ N.n2 a := fun q hq =>
      h q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    have hcard : (N.n2 a).card ≤ (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha, hS, h2]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    change S = insert a (N.n2 a)
    rw [← heq, Finset.insert_erase ha]

/-- **Transport of the claim** along a bijection `σ` that respects the two and three nearest
points of the points of a set `Q` containing `u` and its three nearest points. -/
theorem claimTerm_transport {N N' : NearData n} (σ : Equiv.Perm (Fin n))
    {w w' : Fin n → Fin n → ℝ} (hw : ∀ a b, w' a b = w (σ a) (σ b)) {Q : Finset (Fin n)}
    {u : Fin n} (hu : u ∈ Q) (hQ3 : N'.n3 u ⊆ Q) (hQ3' : N.n3 (σ u) ⊆ Q.map σ.toEmbedding)
    (h2 : ∀ a ∈ Q, ∀ q ∈ Q, q ∈ N'.n2 a ↔ σ q ∈ N.n2 (σ a))
    (h3 : ∀ a ∈ Q, ∀ q ∈ Q, q ∈ N'.n3 a ↔ σ q ∈ N.n3 (σ a))
    (hc2 : ∀ a ∈ Q, (N'.n2 a).card = 2) (hc2' : ∀ a ∈ Q, (N.n2 (σ a)).card = 2) :
    N'.claimTerm w' u = N.claimTerm w (σ u) := by
  classical
  -- the three nearest points of `σ u`
  have hn3 : N.n3 (σ u) = (N'.n3 u).map σ.toEmbedding := by
    ext y
    constructor
    · intro hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (hQ3' hy)
      exact Finset.mem_map_of_mem _ ((h3 u hu q hq).mpr hy)
    · intro hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
      exact (h3 u hu q (hQ3 hq)).mp hq
  -- closedness and `𝓕⁺` on subsets of `Q`
  have hclosed : ∀ S ⊆ Q, S.card = 3 → ∀ a ∈ S,
      (N'.IsClosedIn a S ↔ N.IsClosedIn (σ a) (S.map σ.toEmbedding)) := by
    intro S hSQ hS a ha
    have haQ := hSQ ha
    rw [isClosedIn_iff N' ha hS (hc2 a haQ),
      isClosedIn_iff N (a := σ a) (Finset.mem_map_equiv.mpr (by simpa using ha))
        (by rw [Finset.card_map, hS]) (hc2' a haQ)]
    constructor
    · intro h y hy hya
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
      have hqa : q ≠ a := fun e => hya (by rw [e]; rfl)
      exact (h2 a haQ q (hSQ hq)).mp (h q hq hqa)
    · intro h q hq hqa
      have := h (σ q) (Finset.mem_map_of_mem _ hq) (fun e => hqa (σ.injective e))
      exact (h2 a haQ q (hSQ hq)).mpr this
  have hfam : ∀ S ⊆ Q, (S ∈ N'.famPlus ↔ S.map σ.toEmbedding ∈ N.famPlus) := by
    intro S hSQ
    rw [NearData.mem_famPlus, NearData.mem_famPlus, Finset.card_map]
    refine and_congr_right fun hS => ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
      exact ⟨σ a, Finset.mem_map_of_mem _ ha, σ b, Finset.mem_map_of_mem _ hb,
        fun e => hab (σ.injective e), (hclosed S hSQ hS a ha).mp hca,
        (hclosed S hSQ hS b hb).mp hcb⟩
    · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      exact ⟨a', ha', b', hb', fun e => hab (by rw [e]), (hclosed S hSQ hS a' ha').mpr hca,
        (hclosed S hSQ hS b' hb').mpr hcb⟩
  -- the claim, term by term
  unfold NearData.claimTerm
  rw [hn3, WP_P2a.minOn_map]
  refine (minOn_congr fun p hp => ?_).symm
  have hpQ := hQ3 hp
  simp only [Function.comp_apply, Equiv.coe_toEmbedding]
  -- shares
  have hsh : N.share (σ u) (σ p) = N'.share u p := by
    have e1 := h3 p hpQ u hu
    have e2 := h2 u hu p hpQ
    have e3 := h2 p hpQ u hu
    unfold NearData.share
    by_cases c1 : u ∈ N'.n3 p
    · have c1' : σ u ∈ N.n3 (σ p) := e1.mp c1
      by_cases c2 : p ∈ N'.n2 u <;> by_cases c3 : u ∈ N'.n2 p <;>
        simp [c1, c1', c2, c3, e2.mp, e3.mp, mt e2.mpr, mt e3.mpr]
    · have c1' : σ u ∉ N.n3 (σ p) := mt e1.mpr c1
      simp [c1, c1']
  -- partners
  have hpart : N.partners (σ u) (σ p) = (N'.partners u p).map σ.toEmbedding := by
    unfold NearData.partners
    rw [hn3, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun p' hp' => ?_
    have hp'Q := hQ3 hp'
    have hS : ({u, p, p'} : Finset (Fin n)) ⊆ Q := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hu
      · exact hpQ
      · exact hp'Q
    have hmap : ({σ u, σ p, σ p'} : Finset (Fin n)) =
        ({u, p, p'} : Finset (Fin n)).map σ.toEmbedding := by
      simp [Finset.map_insert, Finset.map_singleton]
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [hmap, ← hfam _ hS, ← h2 u hu p hpQ, ← h2 u hu p' hp'Q]
  have htau : N.tauC w (σ u) (σ p) = N'.tauC w' u p := by
    unfold NearData.tauC
    rw [hpart, maxOn_map]
    refine maxOn_congr fun p' _ => ?_
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, hw]
  rw [hsh, htau, hw]

/-! ### The claim of `t 0` under relabelling -/

/-- `DegE` for the relabelled matrix. -/
theorem degE_comp_perm' {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) (t : Tuple 3 n) :
    WP_T7.DegE (fun a b => d (σ a) (σ b)) t ↔ WP_T7.DegE d (t.trans σ.toEmbedding) := by
  unfold WP_T7.DegE
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h q hq => ?_, fun h q hq => ?_⟩)
  · have hq' : σ.symm q ∉ Finset.univ.map t := by
      intro hm
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
      exact hq (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, by
        change σ (t a) = q
        rw [ha, Equiv.apply_symm_apply]⟩)
    have := h _ hq'
    simpa using this
  · have hq' : σ q ∉ Finset.univ.map (t.trans σ.toEmbedding) := by
      intro hm
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
      exact hq (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, σ.injective ha⟩)
    exact h _ hq'

theorem QNT_comp_perm {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n)) (t : Tuple 3 n) :
    QNT (fun a b => d (σ a) (σ b)) t ↔ QNT d (t.trans σ.toEmbedding) := by
  unfold QNT
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  exact noTieAt_comp_perm σ

theorem four_le_of_tuple (t : Tuple 3 n) : 4 ≤ n := by
  have := Fintype.card_le_of_embedding t
  simpa using this

/-- **The claim of `t 0` is invariant under relabelling** on `DegE` and `QNT`. -/
theorem claimTerm_comp_perm (κ c : ℝ) {d : Fin n → Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    {t : Tuple 3 n} (hdeg : WP_T7.DegE (fun a b => d (σ a) (σ b)) t)
    (hqnt : QNT (fun a b => d (σ a) (σ b)) t) :
    (sampleNear fun a b => d (σ a) (σ b)).claimTerm (wPair κ c fun a b => d (σ a) (σ b)) (t 0) =
      (sampleNear d).claimTerm (wPair κ c d) (σ (t 0)) := by
  classical
  have hn := four_le_of_tuple t
  set Q := Finset.univ.map t with hQ
  have hdeg' := (degE_comp_perm' σ t).mp hdeg
  have hmem : ∀ a ∈ Q, ∀ q ∈ Q, ∀ k : ℕ,
      (q ∈ nearest (fun a b => d (σ a) (σ b)) k a ↔ σ q ∈ nearest d k (σ a)) := by
    intro a ha q hq k
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hq
    by_cases hij : i = j
    · subst hij
      constructor
      · intro h
        exact absurd h (notMem_nearest_self _ _ _)
      · intro h
        exact absurd h (notMem_nearest_self _ _ _)
    · exact mem_nearest_comp_perm_of_noTie σ ((noTieAt_comp_perm σ).mp (hqnt i j hij)) k
  refine claimTerm_transport (N := sampleNear d) (N' := sampleNear fun a b => d (σ a) (σ b)) σ
    (wPair_comp_perm κ c d σ) (Q := Q) (Finset.mem_map_of_mem _ (Finset.mem_univ 0)) ?_ ?_
    (fun a ha q hq => hmem a ha q hq 2) (fun a ha q hq => hmem a ha q hq 3)
    (fun a _ => card_nearest _ (k := 2) (by omega) a)
    (fun a _ => card_nearest _ (k := 2) (by omega) (σ a))
  · change nearest _ 3 (t 0) ⊆ Q
    rw [WP_T7.nearest_eq_of_degE hdeg]
    exact Finset.erase_subset _ _
  · change nearest d 3 (σ (t 0)) ⊆ Q.map σ.toEmbedding
    have h := WP_T7.nearest_eq_of_degE hdeg'
    change nearest d 3 (σ (t 0)) = _ at h
    rw [h, hQ, Finset.map_map]
    exact Finset.erase_subset _ _

/-! ### Measurability -/

/-- The claim depends on the nearest-point data only through `n₂` and `n₃`. -/
theorem claimTerm_congr {N N' : NearData n} (h2 : N.n2 = N'.n2) (h3 : N.n3 = N'.n3)
    (w : Fin n → Fin n → ℝ) (u : Fin n) : N.claimTerm w u = N'.claimTerm w u := by
  obtain ⟨δ, n2, n3, a1, a2, a3, a4, a5⟩ := N
  obtain ⟨δ', n2', n3', b1, b2, b3, b4, b5⟩ := N'
  simp only at h2 h3
  subst h2 h3
  rfl

/-- For fixed nearest-point data, the claim is a measurable function of the matrix through `w`. -/
theorem measurable_claimTerm_fixed (κ c : ℝ) (N : NearData n) (u : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => N.claimTerm (wPair κ c d) u := by
  have hw : ∀ a b : Fin n, Measurable fun d : Fin n → Fin n → ℝ => wPair κ c d a b :=
    fun a b => measurable_wPair κ c a b
  have htau : ∀ p, Measurable fun d : Fin n → Fin n → ℝ => N.tauC (wPair κ c d) u p := by
    intro p
    unfold NearData.tauC TSPConstant.maxOn
    by_cases hs : (N.partners u p).Nonempty
    · simp only [hs, ↓reduceDIte]
      exact WP_P2a.measurable_sup' hs fun p' _ => (hw u p).min (hw p p')
    · simp only [hs, ↓reduceDIte]
      exact measurable_const
  unfold NearData.claimTerm TSPConstant.minOn
  by_cases hs : (N.n3 u).Nonempty
  · simp only [hs, ↓reduceDIte]
    exact WP_P2a.measurable_inf' hs fun p _ =>
      ((hw u p).sub (htau p)).const_mul _
  · simp only [hs, ↓reduceDIte]
    exact measurable_const

/-- The nearest-point maps `n₂`, `n₃` of a matrix. -/
def nearPair (d : Fin n → Fin n → ℝ) : (Fin n → Finset (Fin n)) × (Fin n → Finset (Fin n)) :=
  (nearest d 2, nearest d 3)

open Classical in
/-- The claim on the fibre of `nearPair` through a representative matrix. -/
def claimFib (κ c : ℝ) (u : Fin n) (a : (Fin n → Finset (Fin n)) × (Fin n → Finset (Fin n)))
    (d : Fin n → Fin n → ℝ) : ℝ :=
  if h : ∃ d₀, nearPair d₀ = a then (sampleNear (Classical.choose h)).claimTerm (wPair κ c d) u
  else 0

/-- **The claim is a measurable function of the distance matrix.** -/
theorem measurable_claimTerm (κ c : ℝ) (u : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => (sampleNear d).claimTerm (wPair κ c d) u := by
  classical
  have hK : ∀ a : (Fin n → Finset (Fin n)) × (Fin n → Finset (Fin n)),
      MeasurableSet {d : Fin n → Fin n → ℝ | nearPair d = a} := by
    intro a
    have h : {d : Fin n → Fin n → ℝ | nearPair d = a} =
        {d : Fin n → Fin n → ℝ | (fun v => nearest d 2 v) = a.1} ∩
        {d : Fin n → Fin n → ℝ | (fun v => nearest d 3 v) = a.2} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, nearPair, Prod.ext_iff]
    rw [h]
    exact (WP_P2a.measurableSet_nearestFun_eq 2 a.1).inter
      (WP_P2a.measurableSet_nearestFun_eq 3 a.2)
  have hG : ∀ a, Measurable (claimFib κ c u a) := by
    intro a
    unfold claimFib
    by_cases h : ∃ d₀, nearPair d₀ = a
    · simp only [h, ↓reduceDIte]
      exact measurable_claimTerm_fixed κ c _ u
    · simp only [h, ↓reduceDIte]
      exact measurable_const
  have heq : (fun d : Fin n → Fin n → ℝ => (sampleNear d).claimTerm (wPair κ c d) u) =
      fun d => claimFib κ c u (nearPair d) d := by
    funext d
    have h : ∃ d₀, nearPair d₀ = nearPair d := ⟨d, rfl⟩
    unfold claimFib
    rw [dif_pos h]
    have hs : nearPair (Classical.choose h) = nearPair d := Classical.choose_spec h
    have e2 : nearest d 2 = nearest (Classical.choose h) 2 := (congrArg Prod.fst hs).symm
    have e3 : nearest d 3 = nearest (Classical.choose h) 3 := (congrArg Prod.snd hs).symm
    exact claimTerm_congr e2 e3 _ _
  rw [heq]
  exact WP_P2a.measurable_of_fibers hK hG

end ClaimS4

end

end TSPConstantL2
