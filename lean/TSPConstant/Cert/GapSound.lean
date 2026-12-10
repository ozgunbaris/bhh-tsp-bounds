/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.Gap
import TSPConstant.Cert.GapSound.Cells

/-!
# Soundness of the check of the gap term

Frozen statement (BLUEPRINT.md Section 5.6), owned by WP-N7: Proposition 8.24 (`prop:gapcells`,
paper:2075-2108) with the sum (8.15) and the exact thresholds of paper:2120-2121. Checked level
ranges give one `GapData` whose value is at least the sum of the bounds; every level of `GapData`
contributes a nonnegative amount, so the ranges need not cover all levels.

The proof: `WP_N7.gapData` collects all levels of the grid and the cells of `initCells` with the
checker's data of Proposition 8.24 (`TSPConstant/Cert/GapSound/Cell.lean`); its value is the sum
of the level terms `levD j` (`gapData_value`); a passed check of the levels `j₀ ≤ j < j₁` bounds
`∑_{j₀ ≤ j < j₁} levD j` from below (`levels_bound`), and the ranges of a monotone `cut` are
disjoint parts of `[0, nlev)`.

Not frozen (review finding 1): `GapData_of_cellLevels` and `GapData_of_cells` combine block checks
`TSPCheck.Gap.cellLevels` over consecutive cell ranges into the same conclusion, so that a run of
(8.15) splits into independent shards by cells (`TSPConstant/Cert/GapSound/Cells.lean`).
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- Proposition 8.24 with (8.15): checked level ranges give the data of (8.15) whose value is at
least the sum of the bounds. -/
theorem GapData_of_levels {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.Gap.levels κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ A : GapData kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ A.value := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    refine ⟨⟨0, Fin.elim0, fun j => j.elim0, fun a => a.elim0, [], List.Pairwise.nil⟩, ?_⟩
    simp [GapData.value]
  obtain ⟨hg, -, -, -, -⟩ := WP_N7.levels_ok g (hchk 0 hK)
  refine ⟨WP_N7.gapData hκ hc g hg, ?_⟩
  rw [WP_N7.gapData_value]
  have hcut : cut K ≤ Gap.nlev g := by
    have := (WP_N7.levels_ok g (hchk (K - 1) (by omega))).2.2.1
    rwa [Nat.sub_add_cancel hK] at this
  calc ∑ k ∈ Finset.range K, val (b k)
      ≤ ∑ k ∈ Finset.range K, ∑ t ∈ Finset.range (cut (k + 1) - cut k),
          WP_N7.levD hκ hc g hg (cut k + t) :=
        Finset.sum_le_sum fun k hk =>
          WP_N7.levels_bound hκ hc g hg (hchk k (Finset.mem_range.mp hk))
    _ = ∑ j ∈ Finset.Ico (cut 0) (cut K), WP_N7.levD hκ hc g hg j :=
        WP_N7.sum_ranges _ cut hmono K
    _ ≤ ∑ j ∈ Finset.range (Gap.nlev g), WP_N7.levD hκ hc g hg j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
          fun j _ _ => WP_N7.levD_nonneg hκ hc g hg j
        simp only [Finset.mem_Ico] at hj
        exact Finset.mem_range.mpr (by omega)

/-- Proposition 8.24 with (8.15), by blocks of cells (not frozen): block checks over the
consecutive cell ranges `[cut k, cut (k + 1))` of `allCells g`, each over consecutive level
ranges `[lcut k m, lcut k (m + 1))`, give the data of (8.15) whose value is at least the sum of
the bounds. -/
theorem GapData_of_cellLevels {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ)
    (hmono : Monotone cut) (M : ℕ → ℕ) (lcut : ℕ → ℕ → ℕ) (b : ℕ → ℕ → α)
    (hl : ∀ k < K, Monotone (lcut k))
    (hchk : ∀ k < K, ∀ m < M k, TSPCheck.Gap.cellLevels κ c g (cut k) (cut (k + 1))
      (lcut k m) (lcut k (m + 1)) (b k m) = true) :
    ∃ A : GapData kappa0 c0,
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m) ≤ A.value := by
  by_cases hg : Gap.gridOk g = true
  · exact ⟨_, WP_N7.gapData_of_blocks hκ hc g hg K cut hmono M lcut b hl hchk⟩
  · refine ⟨⟨0, Fin.elim0, fun j => j.elim0, fun a => a.elim0, [], List.Pairwise.nil⟩, ?_⟩
    have h0 : ∀ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m) = 0 := fun k hk =>
      Finset.sum_eq_zero fun m hm => absurd (WP_N7.cellLevels_ok g
        (hchk k (Finset.mem_range.mp hk) m (Finset.mem_range.mp hm))).1 hg
    rw [Finset.sum_congr rfl h0]
    simp [GapData.value]

/-- Proposition 8.24 with (8.15), by blocks of cells over all levels (not frozen): checks of all
levels on the consecutive cell ranges `[cut k, cut (k + 1))` give the data of (8.15). -/
theorem GapData_of_cells {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K,
      TSPCheck.Gap.cellLevels κ c g (cut k) (cut (k + 1)) 0 (Gap.nlev g) (b k) = true) :
    ∃ A : GapData kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ A.value := by
  obtain ⟨A, hA⟩ := GapData_of_cellLevels hκ hc g K cut hmono (fun _ => 1)
    (fun _ m => m * Gap.nlev g) (fun k _ => b k)
    (fun _ _ _ _ h => Nat.mul_le_mul_right _ h)
    (fun k hk m hm => by
      obtain rfl : m = 0 := by omega
      simpa using hchk k hk)
  exact ⟨A, by simpa using hA⟩

end TSPConstant
