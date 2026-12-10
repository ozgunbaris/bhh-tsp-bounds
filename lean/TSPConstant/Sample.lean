/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Combined

/-!
# Nearest points of a finite point set

For points `Fin n` with a distance `d`, this file orders the other points as seen from a point `x`
by distance, with ties broken by the index, and defines:

* `rank d x p`: the number of points before `p`;
* `nearest d k x`: the `k` nearest points of `x`;
* `sampleNear d`: the nearest-point data of the paper's families, with the ranks as the order
  (so no assumption on different distances is needed);
* `third d x`: the third smallest distance from `x`, with `third_le_iff`: `third d x ≤ r` holds
  exactly when at least three other points lie within distance `r` (for `n ≥ 4`);
* `sampleA d y x`: the sum of the two smallest gaps at `x`, the number `A_X(x)` of Section 8.5.

`tourLen_ge_B5_sample` is Lemma 8.48 for a finite point set with all quantities computed from the
set itself.
-/

namespace TSPConstant

open Finset Equiv

noncomputable section

variable {n : ℕ}

/-- `q` comes before `p` as seen from `x`: it is nearer to `x`, or equally near with a smaller
index. -/
def Before (d : Fin n → Fin n → ℝ) (x q p : Fin n) : Prop :=
  d x q < d x p ∨ (d x q = d x p ∧ q < p)

instance (d : Fin n → Fin n → ℝ) (x q p : Fin n) : Decidable (Before d x q p) :=
  inferInstanceAs (Decidable (d x q < d x p ∨ (d x q = d x p ∧ q < p)))

theorem before_irrefl (d : Fin n → Fin n → ℝ) (x p : Fin n) : ¬ Before d x p p := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem before_trans {d : Fin n → Fin n → ℝ} {x p q r : Fin n} (h1 : Before d x p q)
    (h2 : Before d x q r) : Before d x p r := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

theorem before_total (d : Fin n → Fin n → ℝ) (x : Fin n) {p q : Fin n} (hpq : p ≠ q) :
    Before d x p q ∨ Before d x q p := by
  rcases lt_trichotomy (d x p) (d x q) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hpq with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- The rank of `p` as seen from `x`: the number of other points before `p`. -/
def rank (d : Fin n → Fin n → ℝ) (x p : Fin n) : ℕ :=
  ((univ.erase x).filter fun q => Before d x q p).card

/-- The `k` nearest points of `x`: the other points of rank below `k`. -/
def nearest (d : Fin n → Fin n → ℝ) (k : ℕ) (x : Fin n) : Finset (Fin n) :=
  (univ.erase x).filter fun p => rank d x p < k

theorem mem_nearest {d : Fin n → Fin n → ℝ} {k : ℕ} {x p : Fin n} :
    p ∈ nearest d k x ↔ p ≠ x ∧ rank d x p < k := by
  simp only [nearest, mem_filter, mem_erase, mem_univ, and_true]

theorem notMem_nearest_self (d : Fin n → Fin n → ℝ) (k : ℕ) (x : Fin n) :
    x ∉ nearest d k x := fun h => (mem_nearest.mp h).1 rfl

theorem nearest_mono (d : Fin n → Fin n → ℝ) {k k' : ℕ} (h : k ≤ k') (x : Fin n) :
    nearest d k x ⊆ nearest d k' x := by
  intro p hp
  rw [mem_nearest] at hp ⊢
  exact ⟨hp.1, lt_of_lt_of_le hp.2 h⟩

theorem rank_lt_rank {d : Fin n → Fin n → ℝ} {x p q : Fin n} (hp : p ≠ x)
    (h : Before d x p q) : rank d x p < rank d x q := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨p, ?_, ?_⟩
  · intro r hr
    rw [mem_filter] at hr ⊢
    exact ⟨hr.1, before_trans hr.2 h⟩
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp, mem_univ p⟩, h⟩
  · intro hmem
    exact before_irrefl d x p (mem_filter.mp hmem).2

/-- Different points have different ranks. -/
theorem rank_injOn (d : Fin n → Fin n → ℝ) (x : Fin n) {p q : Fin n} (hp : p ≠ x) (hq : q ≠ x)
    (h : rank d x p = rank d x q) : p = q := by
  by_contra hpq
  rcases before_total d x hpq with h' | h'
  · exact absurd h (ne_of_lt (rank_lt_rank hp h'))
  · exact absurd h.symm (ne_of_lt (rank_lt_rank hq h'))

theorem card_nearest_le (d : Fin n → Fin n → ℝ) (k : ℕ) (x : Fin n) :
    (nearest d k x).card ≤ k := by
  have h := card_le_card_of_injOn (fun p => rank d x p) (t := range k)
    (fun p hp => by
      rw [coe_range, Set.mem_Iio]
      exact (mem_nearest.mp hp).2)
    (fun p hp q hq hpq => rank_injOn d x (mem_nearest.mp hp).1 (mem_nearest.mp hq).1 hpq)
  rwa [card_range] at h

/-- A point among the `k` nearest points comes before every other point. -/
theorem before_of_mem_nearest {d : Fin n → Fin n → ℝ} {k : ℕ} {x p z : Fin n}
    (hp : p ∈ nearest d k x) (hz : z ∉ nearest d k x) (hzx : z ≠ x) : Before d x p z := by
  have hpx := (mem_nearest.mp hp).1
  have hzk : k ≤ rank d x z := by
    by_contra h
    exact hz (mem_nearest.mpr ⟨hzx, by omega⟩)
  have hpz : p ≠ z := fun h => hz (h ▸ hp)
  rcases before_total d x hpz with h | h
  · exact h
  · have := rank_lt_rank hzx h
    have := (mem_nearest.mp hp).2
    omega

/-- The nearest-point data of a finite point set, with ties broken by the index. -/
def sampleNear (d : Fin n → Fin n → ℝ) : NearData n where
  δ x p := (rank d x p : ℝ)
  n2 := nearest d 2
  n3 := nearest d 3
  notMem_n3 x := notMem_nearest_self d 3 x
  n2_subset_n3 x := nearest_mono d (by norm_num) x
  card_n2_le x := card_nearest_le d 2 x
  lt_of_mem_n2 x p z hp hz hzx := by
    have := rank_lt_rank (mem_nearest.mp hp).1 (before_of_mem_nearest hp hz hzx)
    exact_mod_cast this
  lt_of_mem_n3 x p z hp hz hzx := by
    have := rank_lt_rank (mem_nearest.mp hp).1 (before_of_mem_nearest hp hz hzx)
    exact_mod_cast this

/-! ### The third smallest distance -/

/-- Every point comes before a point of larger rank, so there are at least `rank d x p` points
before `p`; conversely the points before `p` number exactly `rank d x p`. A point other than `x`
has rank at most `n - 2`. -/
theorem rank_lt (d : Fin n → Fin n → ℝ) {x p : Fin n} (hp : p ≠ x) : rank d x p < n - 1 := by
  have hsub : (univ.erase x).filter (fun q => Before d x q p) ⊆ (univ.erase x).erase p := by
    intro q hq
    rw [mem_filter] at hq
    refine mem_erase.mpr ⟨fun h => ?_, hq.1⟩
    rw [h] at hq
    exact before_irrefl d x p hq.2
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hp, mem_univ p⟩), card_erase_of_mem (mem_univ x),
    card_univ, Fintype.card_fin] at h1
  have : 2 ≤ n := by
    by_contra h
    have hn : n ≤ 1 := by omega
    exact hp (Fin.ext (by have := p.isLt; have := x.isLt; omega))
  unfold rank
  omega

/-- For `k ≤ n - 1`, a point has exactly `k` nearest points of rank below `k`. -/
theorem card_nearest (d : Fin n → Fin n → ℝ) {k : ℕ} (hk : k ≤ n - 1) (x : Fin n) :
    (nearest d k x).card = k := by
  -- the ranks map the other points bijectively onto `range (n - 1)`
  have hinj : Set.InjOn (fun p => rank d x p) (univ.erase x : Finset (Fin n)) :=
    fun p hp q hq hpq => rank_injOn d x (mem_erase.mp hp).1 (mem_erase.mp hq).1 hpq
  have himg : (univ.erase x).image (fun p => rank d x p) = range (n - 1) := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (rank_lt d (mem_erase.mp hp).1)
    · rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin,
        card_range]
  have hnear : (nearest d k x).image (fun p => rank d x p) = range k := by
    ext r
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (mem_nearest.mp hp).2
    · intro hr
      have : r ∈ (univ.erase x).image (fun p => rank d x p) := by
        rw [himg]
        exact mem_range.mpr (by omega)
      obtain ⟨p, hp, hpr⟩ := mem_image.mp this
      exact ⟨p, mem_nearest.mpr ⟨(mem_erase.mp hp).1, hpr ▸ hr⟩, hpr⟩
  have hinj' : Set.InjOn (fun p => rank d x p) (nearest d k x : Set (Fin n)) :=
    fun p hp q hq hpq => rank_injOn d x (mem_nearest.mp hp).1 (mem_nearest.mp hq).1 hpq
  rw [← card_image_of_injOn hinj', hnear, card_range]

/-- The third smallest distance from `x` to the other points (the largest distance to the other
points when there are fewer than three, and `0` when there is no other point). -/
noncomputable def third (d : Fin n → Fin n → ℝ) (x : Fin n) : ℝ :=
  if h : (nearest d 3 x).Nonempty then (nearest d 3 x).sup' h (d x) else 0

theorem le_third {d : Fin n → Fin n → ℝ} {x p : Fin n} (hp : p ∈ nearest d 3 x) :
    d x p ≤ third d x := by
  unfold third
  split_ifs with h
  · exact le_sup' (d x) hp
  · exact absurd ⟨p, hp⟩ h

/-- `third d x ≤ r` holds exactly when at least three other points lie within distance `r`. -/
theorem third_le_iff (hn : 4 ≤ n) (d : Fin n → Fin n → ℝ) (x : Fin n) (r : ℝ) :
    third d x ≤ r ↔ 3 ≤ ((univ.erase x).filter fun p => d x p ≤ r).card := by
  have hcard := card_nearest d (k := 3) (by omega) x
  have hne : (nearest d 3 x).Nonempty := card_pos.mp (by omega)
  constructor
  · intro h
    rw [← hcard]
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_nearest.mp hp).1, mem_univ p⟩,
      (le_third hp).trans h⟩
  · intro h
    unfold third
    split_ifs
    apply sup'_le
    intro p hp
    by_contra hpr
    push Not at hpr
    -- every point within `r` comes before `p`, so `p` has rank at least three
    have hsub : ((univ.erase x).filter fun q => d x q ≤ r) ⊆
        (univ.erase x).filter fun q => Before d x q p := by
      intro q hq
      rw [mem_filter] at hq ⊢
      exact ⟨hq.1, Or.inl (lt_of_le_of_lt hq.2 hpr)⟩
    have := card_le_card hsub
    have := (mem_nearest.mp hp).2
    unfold rank at this
    omega

/-- The number `A_X(x)` of Section 8.5: the smallest sum of the gaps of two different pairs at
`x`. -/
noncomputable def sampleA (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (x : Fin n) : ℝ :=
  minOn (univ.erase x).offDiag fun p => gap d y x p.1 + gap d y x p.2

theorem sampleA_le (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (v a b : Fin n) (ha : a ≠ v)
    (hb : b ≠ v) (hab : a ≠ b) : sampleA d y v ≤ gap d y v a + gap d y v b := by
  unfold sampleA
  exact minOn_le (a := (a, b)) (mem_offDiag.mpr ⟨mem_erase.mpr ⟨ha, mem_univ a⟩,
    mem_erase.mpr ⟨hb, mem_univ b⟩, hab⟩)

/-- **Lemma 8.48 for a finite point set**, with the nearest points, the families, the closed
groups and the numbers `A_X` computed from the set itself and ties broken by the index. -/
theorem tourLen_ge_B5_sample (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ) (hd : ∀ u v, d u v = d v u)
    (σ : Perm (Fin n)) (y : Fin n → ℝ) :
    2 * ∑ u, y u - pairSum (excess d y) + ∑ S ∈ (sampleNear d).famPlus, minExcess d y S +
      ∑ G ∈ (sampleNear d).groups, (pathMin (excess d y) G -
        ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d y S -
        ∑ x ∈ G, (sampleNear d).degTerm (excess d y) x) +
      ∑ u ∈ (sampleNear d).nearFull, (sampleNear d).degTerm (excess d y) u +
      (1 / 2) * ∑ v, sampleA d y v ≤ tourLen d σ :=
  tourLen_ge_B5 hn d hd σ y (sampleNear d) (sampleA d y) (sampleA_le d y)

end

end TSPConstant
