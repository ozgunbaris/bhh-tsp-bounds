/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapFastSound.Cell
import TSPConstant.Cert.GapFastSound.Shared
import TSPConstant.Cert.GapSound.Cells

/-!
# Soundness of the fast gap check: levels and blocks

Helper module of WP-N7b (BLUEPRINT.md Section 5.6, finding 1 of the review of WP-N7): one level
of a slice equals the reference level `levelEvalF` (`levelEvalS_eq`) and bounds the terms of
(8.15) (paper:2111-2116) of its cells (`levelEvalF_lo`, `runS_lo`); a block value bounds the
level terms of the cells of the block (`blockVal_lo`, `blockLevels_bound`), because the slices of
a block partition its cells (`sum_filter_slices`); blocks over consecutive ranges of
`fastCells`, a permutation of `allCells` (`fastCells_perm`), bound the value of WP-N7's
`gapData` (`gapData_of_fastBlocks`).
-/

namespace TSPConstant

namespace WP_N7b

open TSPCheck TSPCheck.Gap TSPCheck.GapRegions TSPCheck.GapFast DirArithModel WP_N7

set_option maxRecDepth 4000

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Levels of one slice -/

/-- One level over the cells `cs` with the reference contributions `contribF`. -/
def levelEvalF (κ c : α) (g : GapGrid) (j : ℕ) (cs : List Cell) : (α × Bool) × List Cell :=
  let rs := cs.map fun x => (x, contribF κ c g x (xiNum g j))
  (loSum (rs.map fun r => r.2.1) Elem.zLo, (rs.filter fun r => r.2.2).map Prod.fst)

omit [DirArithModel α] in
theorem levelEvalS_eq (κ c : α) (g : GapGrid) (hg : gridOk g = true) (j k : ℕ) (cs : List Cell)
    (hcs : ∀ x ∈ cs, x.2.2 = k ∧ x.1 ≤ k) : levelEvalS κ c g j k cs = levelEvalF κ c g j cs := by
  unfold levelEvalS levelEvalF
  rw [sliceContribs_eq κ c g hg _ k cs hcs]

omit [DirArithModel α] in
theorem levelEvalF_snd (κ c : α) (g : GapGrid) (j : ℕ) (cs : List Cell) :
    List.Sublist (levelEvalF κ c g j cs).2 cs := by
  simp only [levelEvalF, List.filter_map, List.map_map]
  exact (List.map_id'' (fun _ => rfl) _ ▸ List.filter_sublist)

section Data

variable {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (hg : gridOk g = true)

theorem levelEvalF_lo (j : ℕ) (cs : List Cell) (hcs : ∀ x ∈ cs, x ∈ initCells α g) :
    Elem.Lo (levelEvalF κ c g j cs).1 ((cs.map fun x => termC hκ hc g hg x j).sum) := by
  have e : (levelEvalF κ c g j cs).1 =
      loSum (cs.map fun x => (contribF κ c g x (xiNum g j)).1) Elem.zLo := by
    simp [levelEvalF, List.map_map, Function.comp_def]
  rw [e]
  refine (loSum_lo (fun x => (contribF κ c g x (xiNum g j)).1) (fun x => termC hκ hc g hg x j) cs
    Elem.zLo 0 (Elem.lo_zLo le_rfl) fun x hx => ?_).mono (le_of_eq (zero_add _))
  exact contribF_lo hκ hc g hg x (hcs x hx) j

/-- The levels of one slice bound the level terms of its cells, as `WP_N7.run_loU`. -/
theorem runS_lo (k : ℕ) (U : List Cell)
    (hU : ∀ x ∈ U, x ∈ initCells α g ∧ x.2.2 = k ∧ x.1 ≤ k) (n : ℕ) :
    ∀ (j : ℕ) (cs : List Cell) (acc : α × Bool) (s : ℝ),
    List.Sublist cs U → Elem.Lo acc s →
    Elem.Lo (runS κ c g k n j cs acc) (s + ∑ t ∈ Finset.range n, levDU hκ hc g hg U (j + t)) := by
  induction n with
  | zero =>
    intro j cs acc s _ h
    simpa [runS] using h
  | succ n ih =>
    intro j cs acc s hcs h
    have hc' : ∀ x ∈ cs, x.2.2 = k ∧ x.1 ≤ k := fun x hx => (hU x (hcs.subset hx)).2
    simp only [runS]
    rw [levelEvalS_eq κ c g hg j k cs hc']
    have hS := levelEvalF_lo hκ hc g hg j cs (fun x hx => (hU x (hcs.subset hx)).1)
    have hsub : (cs.map fun x => termC hκ hc g hg x j).sum ≤
        (U.map fun x => termC hκ hc g hg x j).sum :=
      (hcs.map _).sum_le_sum fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
        exact termC_nonneg hκ hc g hg x j
    have hst : (0 : ℝ) ≤ ud g.epsExp (stepAt g.epsExp g.levels j) := ud_nonneg _ (by positivity)
    have hd : Elem.Lo (Elem.cDn (stepAt g.epsExp g.levels j : ℤ) g.epsExp : α × Bool)
        (ud g.epsExp (stepAt g.epsExp g.levels j)) := Elem.lo_cDn _ _
    have hm := (Elem.lo_mul hd hS hst (sum_termC_nonneg hκ hc g hg cs j)).mono
      (mul_le_mul_of_nonneg_left hsub hst)
    have := ih (j + 1) _ _ _ ((levelEvalF_snd κ c g j cs).trans hcs) (Elem.lo_add h hm)
    refine this.mono (le_of_eq ?_)
    rw [← sum_shift]
    simp only [levDU]
    ring

end Data

/-! ## Blocks -/

theorem loSum_lo_gen {β : Type} (f : β → α × Bool) (F : β → ℝ) :
    ∀ (xs : List β) (acc : α × Bool) (s : ℝ), Elem.Lo acc s → (∀ x ∈ xs, Elem.Lo (f x) (F x)) →
      Elem.Lo (loSum (xs.map f) acc) (s + (xs.map F).sum)
  | [], acc, s, h, _ => by simpa [loSum] using h
  | x :: xs, acc, s, h, hf => by
    simp only [List.map_cons, loSum, List.sum_cons]
    have := loSum_lo_gen f F xs _ _ (Elem.lo_add h (hf x (by simp))) fun y hy => hf y (by simp [hy])
    exact this.mono (le_of_eq (by ring))

theorem list_sum_range (F : ℕ → ℝ) :
    ∀ n, ((List.range n).map F).sum = ∑ k ∈ Finset.range n, F k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range F n,
      Finset.sum_range_succ]
    simp

theorem mem_fastCells {g : GapGrid} {x : Cell} :
    x ∈ fastCells g ↔ x.1 < g.nA ∧ x.2.1 < g.nB ∧ x.2.2 < g.nS := by
  obtain ⟨i, j, k⟩ := x
  simp only [fastCells, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk, i', hi, j', hj, rfl, rfl, rfl⟩
    exact ⟨hi, hj, hk⟩
  · rintro ⟨hi, hj, hk⟩
    exact ⟨k, hk, i, hi, j, hj, rfl, rfl, rfl⟩

theorem mem_allCells {g : GapGrid} {x : Cell} :
    x ∈ allCells g ↔ x.1 < g.nA ∧ x.2.1 < g.nB ∧ x.2.2 < g.nS := by
  obtain ⟨i, j, k⟩ := x
  simp only [allCells, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi, j', hj, k', hk, rfl, rfl, rfl⟩
    exact ⟨hi, hj, hk⟩
  · rintro ⟨hi, hj, hk⟩
    exact ⟨i, hi, j, hj, k, hk, rfl, rfl, rfl⟩

theorem fastCells_nodup (g : GapGrid) : (fastCells g).Nodup := by
  unfold fastCells
  refine List.nodup_flatMap.mpr ⟨fun k _ => List.nodup_flatMap.mpr ⟨fun i _ =>
    (List.nodup_range).map fun a b h => by simpa using h, ?_⟩, ?_⟩
  · refine (List.nodup_range).imp fun {i i'} hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨j, -, rfl⟩ ⟨j', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm
  · refine (List.nodup_range).imp fun {k k'} hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map,
      List.mem_range]
    rintro _ ⟨i, -, j, -, rfl⟩ ⟨i', -, j', -, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.2.2.symm

theorem fastCells_perm (g : GapGrid) : (fastCells g).Perm (allCells g) :=
  (List.perm_ext_iff_of_nodup (fastCells_nodup g) (allCells_nodup g)).mpr fun _ => by
    rw [mem_fastCells, mem_allCells]

omit [DirArithModel α] in
theorem mem_fastSlice {g : GapGrid} {u₀ u₁ : ℕ} {x : Cell} (hx : x ∈ fastSlice α g u₀ u₁) :
    x ∈ initCells α g ∧ x.1 ≤ x.2.2 ∧ x.2.2 < g.nS := by
  simp only [fastSlice, List.mem_filter] at hx
  have hf := mem_fastCells.mp (List.mem_of_mem_drop (List.mem_of_mem_take hx.1))
  refine ⟨List.mem_filter.mpr ⟨mem_allCells.mpr hf, hx.2⟩, ?_, hf.2.2⟩
  have hm := hx.2
  simp only [plowOk, mask, Bool.and_eq_true, decide_eq_true_eq] at hm
  have h3 := hm.1.2
  unfold edge at h3
  have hu := uC_pos g
  have : (x.1 : ℤ) < (x.2.2 + 1 : ℕ) := lt_of_mul_lt_mul_right h3 hu.le
  omega

theorem sum_filter_slices (f : Cell → ℝ) (n : ℕ) : ∀ (l : List Cell), (∀ x ∈ l, x.2.2 < n) →
    ∑ k ∈ Finset.range n, ((l.filter fun x => x.2.2 == k).map f).sum = (l.map f).sum
  | [], _ => by simp
  | x :: l, h => by
    have ih := sum_filter_slices f n l (fun y hy => h y (by simp [hy]))
    have e : ∀ k : ℕ, (((x :: l).filter fun y => y.2.2 == k).map f).sum =
        (if x.2.2 = k then f x else 0) + ((l.filter fun y => y.2.2 == k).map f).sum := by
      intro k
      by_cases hk : x.2.2 = k
      · simp [hk]
      · simp [hk]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr (h x (by simp))]

section Data

variable {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (hg : gridOk g = true)

/-- A block check value bounds the level terms of the cells of the block. -/
theorem blockVal_lo (u₀ u₁ j₀ j₁ : ℕ) :
    Elem.Lo (blockVal κ c g u₀ u₁ j₀ j₁)
      (∑ t ∈ Finset.range (j₁ - j₀), levDU hκ hc g hg (fastSlice α g u₀ u₁) (j₀ + t)) := by
  unfold blockVal
  dsimp only
  have h := loSum_lo_gen (fun k => runS κ c g k (j₁ - j₀) j₀
      ((fastSlice α g u₀ u₁).filter fun x => x.2.2 == k) Elem.zLo)
    (fun k => ∑ t ∈ Finset.range (j₁ - j₀),
      levDU hκ hc g hg ((fastSlice α g u₀ u₁).filter fun x => x.2.2 == k) (j₀ + t))
    (List.range g.nS) Elem.zLo 0 (Elem.lo_zLo le_rfl) fun k _ => by
      have := runS_lo hκ hc g hg k ((fastSlice α g u₀ u₁).filter fun x => x.2.2 == k)
        (fun x hx => by
          obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
          have hk : x.2.2 = k := by simpa using hx2
          obtain ⟨h1, h2, -⟩ := mem_fastSlice hx1
          exact ⟨h1, hk, hk ▸ h2⟩) (j₁ - j₀) j₀ _ Elem.zLo 0 (List.Sublist.refl _)
        (Elem.lo_zLo le_rfl)
      simpa using this
  refine h.mono (le_of_eq ?_)
  rw [zero_add, list_sum_range, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [levDU, ← Finset.mul_sum]
  rw [sum_filter_slices _ _ _ fun x hx => (mem_fastSlice hx).2.2]

omit [DirArithModel α] in
theorem blockLevels_ok {b : α} {u₀ u₁ j₀ j₁ : ℕ} (h : blockLevels κ c g u₀ u₁ j₀ j₁ b = true) :
    gridOk g = true ∧ j₀ ≤ j₁ ∧ j₁ ≤ nlev g ∧ (blockVal κ c g u₀ u₁ j₀ j₁).2 = true ∧
      Elem.leC b (blockVal κ c g u₀ u₁ j₀ j₁).1 = true := by
  simp only [blockLevels, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1, h.2.2⟩

/-- A passed block check bounds the level terms of its cells from below. -/
theorem blockLevels_bound {b : α} {u₀ u₁ j₀ j₁ : ℕ} (h : blockLevels κ c g u₀ u₁ j₀ j₁ b = true) :
    val b ≤ ∑ t ∈ Finset.range (j₁ - j₀), levDU hκ hc g hg (fastSlice α g u₀ u₁) (j₀ + t) := by
  obtain ⟨-, -, -, h1, h2⟩ := blockLevels_ok g h
  obtain ⟨-, hv⟩ := blockVal_lo hκ hc g hg u₀ u₁ j₀ j₁ h1
  have h3 : val b ≤ val (blockVal κ c g u₀ u₁ j₀ j₁).1 := (Elem.leC_spec h2).2.2
  linarith

end Data

theorem fast_slice_append (L : List Cell) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (L.drop a).take (b - a) ++ (L.drop b).take (c - b) = (L.drop a).take (c - a) := by
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

omit [DirArithModel α] in
theorem sum_fastSlices (g : GapGrid) (f : Cell → ℝ) (cut : ℕ → ℕ) (hmono : Monotone cut) :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, ((fastSlice α g (cut k) (cut (k + 1))).map f).sum =
      ((fastSlice α g (cut 0) (cut K)).map f).sum
  | 0 => by simp [fastSlice]
  | K + 1 => by
    rw [Finset.sum_range_succ, sum_fastSlices g f cut hmono K]
    simp only [fastSlice]
    rw [← List.sum_append, ← List.map_append, ← List.filter_append,
      fast_slice_append _ (hmono (Nat.zero_le K)) (hmono K.le_succ)]

section Data

variable {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (hg : gridOk g = true)

omit [DirArithModel α] in
/-- The cells of `fastCells` with `P̲ > 0` give the same sum as `initCells`. -/
theorem sum_fast_eq (f : Cell → ℝ) :
    (((fastCells g).filter (plowOk (α := α) g)).map f).sum = ((initCells α g).map f).sum :=
  (((fastCells_perm g).filter _).map f).sum_eq

/-- **Blocks of cells in the order of `fastCells`**: fast block checks over the consecutive cell
ranges `[cut k, cut (k + 1))`, each over the consecutive level ranges `[lcut k m, lcut k (m + 1))`,
bound the value of `WP_N7.gapData` from below. -/
theorem gapData_of_fastBlocks (K : ℕ) (cut : ℕ → ℕ) (hmono : Monotone cut) (M : ℕ → ℕ)
    (lcut : ℕ → ℕ → ℕ) (b : ℕ → ℕ → α) (hl : ∀ k < K, Monotone (lcut k))
    (hchk : ∀ k < K, ∀ m < M k,
      blockLevels κ c g (cut k) (cut (k + 1)) (lcut k m) (lcut k (m + 1)) (b k m) = true) :
    ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m) ≤
      (gapData hκ hc g hg).value := by
  rw [gapData_value]
  have step1 : ∀ k < K, ∑ m ∈ Finset.range (M k), val (b k m) ≤
      ∑ j ∈ Finset.range (nlev g),
        levDU hκ hc g hg (fastSlice α g (cut k) (cut (k + 1))) j := by
    intro k hk
    rcases Nat.eq_zero_or_pos (M k) with hM | hM
    · rw [hM, Finset.sum_range_zero]
      exact Finset.sum_nonneg fun j _ => levDU_nonneg hκ hc g hg _ j
    have htop : lcut k (M k) ≤ nlev g := by
      have := (blockLevels_ok g (hchk k hk (M k - 1) (by omega))).2.2.1
      rwa [Nat.sub_add_cancel hM] at this
    calc ∑ m ∈ Finset.range (M k), val (b k m)
        ≤ ∑ m ∈ Finset.range (M k), ∑ t ∈ Finset.range (lcut k (m + 1) - lcut k m),
            levDU hκ hc g hg (fastSlice α g (cut k) (cut (k + 1))) (lcut k m + t) :=
          Finset.sum_le_sum fun m hm =>
            blockLevels_bound hκ hc g hg (hchk k hk m (Finset.mem_range.mp hm))
      _ = ∑ j ∈ Finset.Ico (lcut k 0) (lcut k (M k)),
            levDU hκ hc g hg (fastSlice α g (cut k) (cut (k + 1))) j :=
          sum_ranges _ _ (hl k hk) _
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
            fun j _ _ => levDU_nonneg hκ hc g hg _ j
          simp only [Finset.mem_Ico] at hj
          exact Finset.mem_range.mpr (by omega)
  calc ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m)
      ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (nlev g),
          levDU hκ hc g hg (fastSlice α g (cut k) (cut (k + 1))) j :=
        Finset.sum_le_sum fun k hk => step1 k (Finset.mem_range.mp hk)
    _ = ∑ j ∈ Finset.range (nlev g), ∑ k ∈ Finset.range K,
          levDU hκ hc g hg (fastSlice α g (cut k) (cut (k + 1))) j := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (nlev g), levD hκ hc g hg j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [levDU, ← Finset.mul_sum]
        rw [sum_fastSlices g _ cut hmono K]
        unfold levD
        rw [← sum_fast_eq g]
        refine mul_le_mul_of_nonneg_left
          (((((List.take_sublist _ _).trans (List.drop_sublist _ _)).filter _).map _).sum_le_sum
            fun y hy => ?_) (ud_nonneg _ (by positivity))
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
        exact termC_nonneg hκ hc g hg x j

end Data

end WP_N7b

end TSPConstant
