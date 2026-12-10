/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample.Matrix

/-!
# The `k`-th nearest distance and the gap term of a distance matrix

Helper module of `Prob/SampleExt` (package WP-P2b). The facts concern a distance matrix
`d : Fin n → Fin n → ℝ` and use no torus object, so this module imports only
`Prob/Sample/Matrix`; `Prob/SampleExt` states them for the sample matrix `Dn x`.

* `kth d k x`: the `k`-th smallest distance from `x`, the numbers `d₁`, `d₂`, `d₃` of the cells of
  the gap term (Section 8.5, paper:2036-2041); `kth d 3 = third d` (`kth_three`). It is
  value-based: `kth_le_iff` (at least `k` other points within distance `r`), so it is invariant
  under relabelling for every matrix (`kth_comp_perm`) and measurable (`measurable_kth`).
* The gap term `A(x)` (Section 8.5) is value-based as well: `gap_pot_comp_perm`,
  `sampleA_comp_perm`, `sampleA_pot_comp_perm` and `gapSum_comp_perm` hold for every matrix, with
  no assumption on ties; `sampleA_nonneg`, `gapSum_nonneg`; `measurable_gap_pot`,
  `measurable_sampleA_pot`, `measurable_gapSum`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

variable {n : ℕ}

/-! ### The `k` nearest points -/

/-- No point is among the `0` nearest points. -/
theorem nearest_zero (d : Fin n → Fin n → ℝ) (x : Fin n) : nearest d 0 x = ∅ := by
  ext p
  simp only [mem_nearest, Nat.not_lt_zero, and_false, Finset.notMem_empty]

/-- For `k ≥ n - 1` the `k` nearest points of `x` are all other points. -/
theorem nearest_eq_erase {k : ℕ} (hk : n - 1 ≤ k) (d : Fin n → Fin n → ℝ) (x : Fin n) :
    nearest d k x = Finset.univ.erase x := by
  ext p
  rw [mem_nearest, Finset.mem_erase]
  constructor
  · rintro ⟨hpx, -⟩
    exact ⟨hpx, Finset.mem_univ p⟩
  · rintro ⟨hpx, -⟩
    have := rank_lt d hpx
    exact ⟨hpx, by omega⟩

/-- The number of the `k` nearest points of `x` is `min k (n - 1)`, whatever the matrix. -/
theorem card_nearest_eq_min (d : Fin n → Fin n → ℝ) (k : ℕ) (x : Fin n) :
    (nearest d k x).card = min k (n - 1) := by
  rcases le_total k (n - 1) with hk | hk
  · rw [card_nearest d hk x, min_eq_left hk]
  · rw [nearest_eq_erase hk, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      Fintype.card_fin, min_eq_right hk]

/-! ### The `k`-th nearest distance -/

/-- The `k`-th smallest distance from `x` to the other points: `d₁`, `d₂`, `d₃` of the paper for
`k = 1, 2, 3` (Definition 2.2(a), paper:420; the cells of Section 8.5, paper:2036-2041). It is
the largest distance to the other points when there are fewer than `k` of them, and `0` when
there is no other point or `k = 0`. For `k = 3` it is `third` (`kth_three`). -/
def kth (d : Fin n → Fin n → ℝ) (k : ℕ) (x : Fin n) : ℝ :=
  if h : (nearest d k x).Nonempty then (nearest d k x).sup' h (d x) else 0

/-- `d₃` is the third smallest distance. -/
theorem kth_three (d : Fin n → Fin n → ℝ) (x : Fin n) : kth d 3 x = third d x := rfl

/-- Each of the `k` nearest points of `x` lies within `kth d k x` of `x`. -/
theorem le_kth {d : Fin n → Fin n → ℝ} {k : ℕ} {x p : Fin n} (hp : p ∈ nearest d k x) :
    d x p ≤ kth d k x := by
  unfold kth
  split_ifs with h
  · exact Finset.le_sup' (d x) hp
  · exact absurd ⟨p, hp⟩ h

/-- `kth d k x ≤ r` when the `k` nearest points of `x` exist and lie within `r` of `x`. -/
theorem kth_le_of_forall {d : Fin n → Fin n → ℝ} {k : ℕ} {x : Fin n} {r : ℝ}
    (hne : (nearest d k x).Nonempty) (h : ∀ p ∈ nearest d k x, d x p ≤ r) : kth d k x ≤ r := by
  unfold kth
  simp only [hne, ↓reduceDIte]
  exact Finset.sup'_le _ _ h

/-- `kth d k x = 0` when there is none of the `k` nearest points. -/
theorem kth_of_not_nonempty {d : Fin n → Fin n → ℝ} {k : ℕ} {x : Fin n}
    (hne : ¬ (nearest d k x).Nonempty) : kth d k x = 0 := by
  unfold kth
  simp only [hne, ↓reduceDIte]

/-- **`kth` is value-based**: for `1 ≤ k < n`, `kth d k x ≤ r` holds exactly when at least `k`
other points lie within distance `r` of `x` (the case `k = 3` is Stage 1's `third_le_iff`). -/
theorem kth_le_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (d : Fin n → Fin n → ℝ) (x : Fin n)
    (r : ℝ) : kth d k x ≤ r ↔ k ≤ ((Finset.univ.erase x).filter fun p => d x p ≤ r).card := by
  have hcard := card_nearest d (k := k) (by omega) x
  have hne : (nearest d k x).Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · intro h
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(mem_nearest.mp hp).1, Finset.mem_univ p⟩,
      (le_kth hp).trans h⟩
  · intro h
    refine kth_le_of_forall hne fun p hp => ?_
    by_contra hpr
    push Not at hpr
    -- every point within `r` comes before `p`, so `p` has rank at least `k`
    have hsub : ((Finset.univ.erase x).filter fun q => d x q ≤ r) ⊆
        (Finset.univ.erase x).filter fun q => Before d x q p := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, Or.inl (lt_of_le_of_lt hq.2 hpr)⟩
    have := Finset.card_le_card hsub
    have := (mem_nearest.mp hp).2
    unfold rank at this
    omega

/-- `kth` of a nonnegative matrix is nonnegative. -/
theorem kth_nonneg {d : Fin n → Fin n → ℝ} (hd : ∀ i j, 0 ≤ d i j) (k : ℕ) (x : Fin n) :
    0 ≤ kth d k x := by
  by_cases hne : (nearest d k x).Nonempty
  · obtain ⟨p, hp⟩ := hne
    exact (hd x p).trans (le_kth hp)
  · rw [kth_of_not_nonempty hne]

/-- `kth` is determined by the `k` nearest points and the distances to them: if an embedding `e`
maps the `k` nearest points of `i` for `d'` onto the `k` nearest points of `e i` for `d`, with the
same distances, then `kth d' k i = kth d k (e i)`. -/
theorem kth_eq_of_nearest_map {m : ℕ} {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ}
    {e : Fin m ↪ Fin n} {k : ℕ} {i : Fin m} (hnear : (nearest d' k i).map e = nearest d k (e i))
    (hd : ∀ p, d' i p = d (e i) (e p)) : kth d' k i = kth d k (e i) := by
  by_cases hne : (nearest d' k i).Nonempty
  · have hne' : (nearest d k (e i)).Nonempty := by
      obtain ⟨p, hp⟩ := hne
      exact ⟨e p, hnear ▸ Finset.mem_map_of_mem e hp⟩
    apply le_antisymm
    · exact kth_le_of_forall hne fun p hp =>
        (hd p).trans_le (le_kth (hnear ▸ Finset.mem_map_of_mem e hp))
    · refine kth_le_of_forall hne' fun q hq => ?_
      rw [← hnear] at hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      rw [← hd p]
      exact le_kth hp
  · have hne' : ¬ (nearest d k (e i)).Nonempty := by
      rintro ⟨q, hq⟩
      rw [← hnear] at hq
      obtain ⟨p, hp, -⟩ := Finset.mem_map.mp hq
      exact hne ⟨p, hp⟩
    rw [kth_of_not_nonempty hne, kth_of_not_nonempty hne']

/-- `kth` is invariant under relabelling, for every matrix and every `k` (it is value-based,
`kth_le_iff`); the case `k = 3` is `third_comp_perm`. -/
theorem kth_comp_perm (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    kth (fun a b => d (σ a) (σ b)) k i = kth d k (σ i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ¬ (nearest (fun a b => d (σ a) (σ b)) 0 i).Nonempty := by
      rw [nearest_zero]
      exact Finset.not_nonempty_empty
    have h2 : ¬ (nearest d 0 (σ i)).Nonempty := by
      rw [nearest_zero]
      exact Finset.not_nonempty_empty
    rw [kth_of_not_nonempty h1, kth_of_not_nonempty h2]
  rcases lt_or_ge k n with hkn | hkn
  · have hiff : ∀ r, kth (fun a b => d (σ a) (σ b)) k i ≤ r ↔ kth d k (σ i) ≤ r := by
      intro r
      rw [kth_le_iff hk hkn, kth_le_iff hk hkn]
      have hc : ((Finset.univ.erase i).filter fun p => d (σ i) (σ p) ≤ r).card =
          ((Finset.univ.erase (σ i)).filter fun q => d (σ i) q ≤ r).card := by
        refine Finset.card_equiv σ fun p => ?_
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
          EmbeddingLike.apply_eq_iff_eq]
      rw [hc]
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
  · refine kth_eq_of_nearest_map (e := σ.toEmbedding) ?_ fun p => rfl
    rw [nearest_eq_erase (by omega), nearest_eq_erase (by omega), Finset.map_erase,
      Finset.map_univ_equiv]

/-- `kth d k v` is a measurable function of the distance matrix (as `measurable_third`). -/
theorem measurable_kth (k : ℕ) (v : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => kth d k v := by
  have hG : ∀ P : Finset (Fin n), Measurable fun d : Fin n → Fin n → ℝ =>
      if h : P.Nonempty then P.sup' h (fun p => d v p) else 0 := by
    intro P
    by_cases h : P.Nonempty
    · simp only [h, ↓reduceDIte]
      exact WP_P2a.measurable_sup' h fun p _ => WP_P2a.measurable_entry v p
    · simp only [h, ↓reduceDIte]
      exact measurable_const
  unfold kth
  exact WP_P2a.measurable_of_fibers (K := fun d : Fin n → Fin n → ℝ => nearest d k v)
    (measurableSet_nearest_eq k v) hG

/-! ### The gap term -/

/-- The gaps of the relabelled matrix with the relabelled potentials. -/
theorem gap_comp_perm (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    gap (fun a b => d (σ a) (σ b)) (fun a => y (σ a)) i j = gap d y (σ i) (σ j) := rfl

/-- The gaps for the potentials `κ d₃ + c/2` of the relabelled matrix (Section 8.5). -/
theorem gap_pot_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    gap (fun a b => d (σ a) (σ b)) (pot κ c fun a b => d (σ a) (σ b)) i j =
      gap d (pot κ c d) (σ i) (σ j) := by
  simp only [gap, pot_comp_perm]

/-- The number `A(v)` of the relabelled matrix with the relabelled potentials. -/
theorem sampleA_comp_perm (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (v : Fin n) :
    sampleA (fun a b => d (σ a) (σ b)) (fun a => y (σ a)) v = sampleA d y (σ v) := by
  have h1 : sampleA (fun a b => d (σ a) (σ b)) (fun a => y (σ a)) v =
      minOn (Finset.univ.erase v).offDiag
        ((fun p : Fin n × Fin n => gap d y (σ v) p.1 + gap d y (σ v) p.2) ∘ (σ.prodCongr σ)) :=
    rfl
  have h2 : (Finset.univ.erase (σ v)).offDiag =
      ((Finset.univ.erase v).map σ.toEmbedding).offDiag := by
    rw [Finset.map_erase, Finset.map_univ_equiv]
    rfl
  rw [h1]
  unfold sampleA
  rw [h2, WP_P2a.offDiag_map_perm, WP_P2a.minOn_map]
  rfl

/-- **`A(v)` is invariant under relabelling, for every matrix**: the gaps are value-based
(`pot` through `third`), so no assumption on ties is needed. -/
theorem sampleA_pot_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (v : Fin n) :
    sampleA (fun a b => d (σ a) (σ b)) (pot κ c fun a b => d (σ a) (σ b)) v =
      sampleA d (pot κ c d) (σ v) := by
  have h : (pot κ c fun a b => d (σ a) (σ b)) = fun a => pot κ c d (σ a) :=
    funext fun a => pot_comp_perm κ c d σ a
  rw [h, sampleA_comp_perm]

/-- **The gap term is invariant under relabelling, for every matrix.** -/
theorem gapSum_comp_perm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    gapSum κ c (fun a b => d (σ a) (σ b)) = gapSum κ c d := by
  unfold gapSum
  simp only [sampleA_pot_comp_perm]
  exact Equiv.sum_comp σ fun v => sampleA d (pot κ c d) v

/-- `A(v) ≥ 0`. -/
theorem sampleA_nonneg (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (v : Fin n) :
    0 ≤ sampleA d y v :=
  minOn_nonneg fun p _ => add_nonneg (gap_nonneg d y v p.1) (gap_nonneg d y v p.2)

/-- The gap term is nonnegative (needed by WP-T9 for the split of `perPoint` in M3, B5). -/
theorem gapSum_nonneg (κ c : ℝ) (d : Fin n → Fin n → ℝ) : 0 ≤ gapSum κ c d :=
  Finset.sum_nonneg fun v _ => sampleA_nonneg d (pot κ c d) v

/-- A gap is a measurable function of the distance matrix. -/
theorem measurable_gap_pot (κ c : ℝ) (u v : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => gap d (pot κ c d) u v :=
  (((WP_P2a.measurable_entry u v).sub (measurable_pot κ c u)).sub
    (measurable_pot κ c v)).max measurable_const

/-- `A(v)` is a measurable function of the distance matrix. -/
theorem measurable_sampleA_pot (κ c : ℝ) (v : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => sampleA d (pot κ c d) v := by
  unfold sampleA minOn
  by_cases h : (Finset.univ.erase v).offDiag.Nonempty
  · simp only [h, ↓reduceDIte]
    exact WP_P2a.measurable_inf' h fun p _ =>
      (measurable_gap_pot κ c v p.1).add (measurable_gap_pot κ c v p.2)
  · simp only [h, ↓reduceDIte]
    exact measurable_const

/-- The gap term is a measurable function of the distance matrix. -/
theorem measurable_gapSum (κ c : ℝ) : Measurable fun d : Fin n → Fin n → ℝ => gapSum κ c d :=
  Finset.measurable_sum _ fun v _ => measurable_sampleA_pot κ c v

end

end TSPConstant
