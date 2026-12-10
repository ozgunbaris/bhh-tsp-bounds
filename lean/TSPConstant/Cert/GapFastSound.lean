/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.GapFast
import TSPConstant.Cert.GapFastSound.Block

/-!
# Soundness of the fast check of the gap term

Owned by WP-N7b (finding 1 of the review of WP-N7), not frozen: Proposition 8.24
(`prop:gapcells`, paper:2075-2108) with the sum (8.15) (paper:2111-2121) for the fast block check
`TSPCheck.GapFast.blockLevels`. Fast block checks over consecutive ranges of `fastCells` give one
`GapData kappa0 c0` whose value is at least the sum of the bounds, the conclusion of the frozen
`TSPConstant.GapData_of_levels`.

The proof (`TSPConstant/Cert/GapFastSound/`): the reference functions `GapFast.binIvF`,
`nbarIvF`, `contribF` enclose the values of the same data of Proposition 8.24 as WP-N7's
`Gap.binIv`, `nbarIv` (`Cell.lean`, with the factored sum of Lemma 8.23 in `Poly.lean`); the shared
computation of a slice equals the reference computation cell by cell (`Shared.lean`,
`sliceContribs_eq`); a passed block check therefore bounds the level terms of WP-N7's
`gapData` from its cells, and blocks over consecutive ranges of `fastCells`, a permutation of
`allCells`, bound its value (`Block.lean`).

The `Float` forms `GapData_of_fastBlocksFloat`, `GapData_of_fastBlockLevelsFloat` are in
`TSPConstant/Cert/GapFastSound/Float.lean`.
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- **Proposition 8.24 with (8.15), fast block checks with level ranges** (not frozen): block
checks over the consecutive ranges `[cut k, cut (k + 1))` of `GapFast.fastCells g`, each over
consecutive level ranges `[lcut k m, lcut k (m + 1))`, give the data of (8.15) whose value is at
least the sum of the bounds. -/
theorem GapData_of_fastBlockLevels {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ)
    (hmono : Monotone cut) (M : ℕ → ℕ) (lcut : ℕ → ℕ → ℕ) (b : ℕ → ℕ → α)
    (hl : ∀ k < K, Monotone (lcut k))
    (hchk : ∀ k < K, ∀ m < M k, TSPCheck.GapFast.blockLevels κ c g (cut k) (cut (k + 1))
      (lcut k m) (lcut k (m + 1)) (b k m) = true) :
    ∃ A : GapData kappa0 c0,
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m) ≤ A.value := by
  by_cases hg : Gap.gridOk g = true
  · exact ⟨_, WP_N7b.gapData_of_fastBlocks hκ hc g hg K cut hmono M lcut b hl hchk⟩
  · refine ⟨⟨0, Fin.elim0, fun j => j.elim0, fun a => a.elim0, [], List.Pairwise.nil⟩, ?_⟩
    have h0 : ∀ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), val (b k m) = 0 := fun k hk =>
      Finset.sum_eq_zero fun m hm => absurd (WP_N7b.blockLevels_ok g
        (hchk k (Finset.mem_range.mp hk) m (Finset.mem_range.mp hm))).1 hg
    rw [Finset.sum_congr rfl h0]
    simp [GapData.value]

/-- **Proposition 8.24 with (8.15), fast block checks over all levels** (not frozen): checks of
all levels on the consecutive ranges `[cut k, cut (k + 1))` of `GapFast.fastCells g` give the
data of (8.15). The shard form for WP-N10c. -/
theorem GapData_of_fastBlocks {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K,
      TSPCheck.GapFast.blockLevels κ c g (cut k) (cut (k + 1)) 0 (Gap.nlev g) (b k) = true) :
    ∃ A : GapData kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ A.value := by
  obtain ⟨A, hA⟩ := GapData_of_fastBlockLevels hκ hc g K cut hmono (fun _ => 1)
    (fun _ m => m * Gap.nlev g) (fun k _ => b k)
    (fun _ _ _ _ h => Nat.mul_le_mul_right _ h)
    (fun k hk m hm => by
      obtain rfl : m = 0 := by omega
      simpa using hchk k hk)
  exact ⟨A, by simpa using hA⟩

end TSPConstant
