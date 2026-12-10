/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapSound.Family

/-!
# Soundness of the gap check: blocks of cells

Helper module of WP-N7 (BLUEPRINT.md Section 5.6, review finding 1): the check
`TSPCheck.Gap.cellLevels` runs the levels of (8.15) (paper:2111-2116) on the cells of one index
range of `allCells`. A passed block check bounds the part of the level terms that comes from its
cells (`cellLevels_bound`), and blocks over consecutive cell ranges together bound the value of
the `GapData` of Proposition 8.24 (`gapData_of_blocks`), because `GapData.value` is a sum over
the cells and every term is nonnegative.
-/

namespace TSPConstant

namespace WP_N7

open TSPCheck TSPCheck.Gap TSPCheck.GapRegions DirArithModel

set_option maxRecDepth 4000

variable {α : Type} [DirArith α] [DirArithModel α]

theorem sum_ranges (D : ℕ → ℝ) (cut : ℕ → ℕ) (hmono : Monotone cut) :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, ∑ t ∈ Finset.range (cut (k + 1) - cut k), D (cut k + t) =
      ∑ j ∈ Finset.Ico (cut 0) (cut K), D j
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, sum_ranges D cut hmono K, ← Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_consecutive _ (hmono (Nat.zero_le K)) (hmono K.le_succ)]

omit [DirArithModel α] in
theorem sliceCells_sublist (g : GapGrid) (i₀ i₁ : ℕ) :
    List.Sublist (sliceCells α g i₀ i₁) (initCells α g) :=
  ((List.take_sublist _ _).trans (List.drop_sublist _ _)).filter _

theorem slice_append (L : List Cell) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (L.drop a).take (b - a) ++ (L.drop b).take (c - b) = (L.drop a).take (c - a) := by
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

omit [DirArithModel α] in
theorem sum_slices (g : GapGrid) (f : Cell → ℝ) (cut : ℕ → ℕ) (hmono : Monotone cut) :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, ((sliceCells α g (cut k) (cut (k + 1))).map f).sum =
      ((sliceCells α g (cut 0) (cut K)).map f).sum
  | 0 => by simp [sliceCells]
  | K + 1 => by
    rw [Finset.sum_range_succ, sum_slices g f cut hmono K]
    simp only [sliceCells]
    rw [← List.sum_append, ← List.map_append, ← List.filter_append,
      slice_append _ (hmono (Nat.zero_le K)) (hmono K.le_succ)]

section Data

variable {κ c : α} (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (hg : gridOk g = true)

/-- The term of level `j` in (8.15) over the cells `U`. -/
noncomputable def levDU (U : List Cell) (j : ℕ) : ℝ :=
  ud g.epsExp (stepAt g.epsExp g.levels j) * (U.map fun x => termC hκ hc g hg x j).sum

theorem sum_termC_nonneg (U : List Cell) (j : ℕ) :
    0 ≤ (U.map fun x => termC hκ hc g hg x j).sum :=
  List.sum_nonneg fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact termC_nonneg hκ hc g hg x j

theorem levDU_nonneg (U : List Cell) (j : ℕ) : 0 ≤ levDU hκ hc g hg U j :=
  mul_nonneg (ud_nonneg _ (by positivity)) (sum_termC_nonneg hκ hc g hg U j)

theorem run_loU (U : List Cell) (hU : List.Sublist U (initCells α g)) (n : ℕ) :
    ∀ (j : ℕ) (cs : List Cell) (acc : α × Bool) (s : ℝ),
    List.Sublist cs U → Elem.Lo acc s →
    Elem.Lo (run κ c g n j cs acc) (s + ∑ t ∈ Finset.range n, levDU hκ hc g hg U (j + t)) := by
  induction n with
  | zero =>
    intro j cs acc s _ h
    simpa [run] using h
  | succ n ih =>
    intro j cs acc s hcs h
    rw [run_step]
    have hS := levelEval_lo hκ hc g hg j cs (hcs.trans hU)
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
    have := ih (j + 1) _ _ _ ((levelEval_snd (κ := κ) (c := c) g j cs).trans hcs)
      (Elem.lo_add h hm)
    refine this.mono (le_of_eq ?_)
    rw [← sum_shift]
    simp only [levDU]
    ring

omit [DirArithModel α] in
theorem cellLevels_ok {b : α} {i₀ i₁ j₀ j₁ : ℕ} (h : cellLevels κ c g i₀ i₁ j₀ j₁ b = true) :
    gridOk g = true ∧ j₀ ≤ j₁ ∧ j₁ ≤ nlev g ∧ (cellLevelsVal κ c g i₀ i₁ j₀ j₁).2 = true ∧
      Elem.leC b (cellLevelsVal κ c g i₀ i₁ j₀ j₁).1 = true := by
  simp only [cellLevels, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1, h.2.2⟩

/-- A passed block check bounds the level terms of its cells from below. -/
theorem cellLevels_bound {b : α} {i₀ i₁ j₀ j₁ : ℕ}
    (h : cellLevels κ c g i₀ i₁ j₀ j₁ b = true) :
    val b ≤ ∑ t ∈ Finset.range (j₁ - j₀), levDU hκ hc g hg (sliceCells α g i₀ i₁) (j₀ + t) := by
  obtain ⟨-, -, -, h1, h2⟩ := cellLevels_ok g h
  have hr := run_loU hκ hc g hg _ (sliceCells_sublist g i₀ i₁) (j₁ - j₀) j₀ _ Elem.zLo 0
    (List.Sublist.refl _) (Elem.lo_zLo le_rfl)
  obtain ⟨-, hv⟩ := hr h1
  have h3 : val b ≤ val (cellLevelsVal κ c g i₀ i₁ j₀ j₁).1 := (Elem.leC_spec h2).2.2
  change val b ≤ val (run κ c g (j₁ - j₀) j₀ (sliceCells α g i₀ i₁) Elem.zLo).1 at h3
  linarith

/-- **Blocks of cells**: block checks over the consecutive cell ranges `[cut k, cut (k + 1))`,
each over the consecutive level ranges `[lcut k m, lcut k (m + 1))`, bound the value of
`gapData` from below. -/
theorem gapData_of_blocks (K : ℕ) (cut : ℕ → ℕ) (hmono : Monotone cut) (M : ℕ → ℕ)
    (lcut : ℕ → ℕ → ℕ) (b : ℕ → ℕ → α) (hl : ∀ k < K, Monotone (lcut k))
    (hchk : ∀ k < K, ∀ m < M k,
      cellLevels κ c g (cut k) (cut (k + 1)) (lcut k m) (lcut k (m + 1)) (b k m) = true) :
    ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m) ≤
      (gapData hκ hc g hg).value := by
  rw [gapData_value]
  have step1 : ∀ k < K, ∑ m ∈ Finset.range (M k), val (b k m) ≤
      ∑ j ∈ Finset.range (nlev g),
        levDU hκ hc g hg (sliceCells α g (cut k) (cut (k + 1))) j := by
    intro k hk
    rcases Nat.eq_zero_or_pos (M k) with hM | hM
    · rw [hM, Finset.sum_range_zero]
      exact Finset.sum_nonneg fun j _ => levDU_nonneg hκ hc g hg _ j
    have htop : lcut k (M k) ≤ nlev g := by
      have := (cellLevels_ok g (hchk k hk (M k - 1) (by omega))).2.2.1
      rwa [Nat.sub_add_cancel hM] at this
    calc ∑ m ∈ Finset.range (M k), val (b k m)
        ≤ ∑ m ∈ Finset.range (M k), ∑ t ∈ Finset.range (lcut k (m + 1) - lcut k m),
            levDU hκ hc g hg (sliceCells α g (cut k) (cut (k + 1))) (lcut k m + t) :=
          Finset.sum_le_sum fun m hm =>
            cellLevels_bound hκ hc g hg (hchk k hk m (Finset.mem_range.mp hm))
      _ = ∑ j ∈ Finset.Ico (lcut k 0) (lcut k (M k)),
            levDU hκ hc g hg (sliceCells α g (cut k) (cut (k + 1))) j :=
          sum_ranges _ _ (hl k hk) _
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
            fun j _ _ => levDU_nonneg hκ hc g hg _ j
          simp only [Finset.mem_Ico] at hj
          exact Finset.mem_range.mpr (by omega)
  calc ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m)
      ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (nlev g),
          levDU hκ hc g hg (sliceCells α g (cut k) (cut (k + 1))) j :=
        Finset.sum_le_sum fun k hk => step1 k (Finset.mem_range.mp hk)
    _ = ∑ j ∈ Finset.range (nlev g), ∑ k ∈ Finset.range K,
          levDU hκ hc g hg (sliceCells α g (cut k) (cut (k + 1))) j := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (nlev g), levD hκ hc g hg j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [levDU, ← Finset.mul_sum]
        rw [sum_slices g _ cut hmono K]
        unfold levD
        refine mul_le_mul_of_nonneg_left
          (((sliceCells_sublist g _ _).map _).sum_le_sum fun y hy => ?_)
          (ud_nonneg _ (by positivity))
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
        exact termC_nonneg hκ hc g hg x j

end Data

end WP_N7

end TSPConstant
