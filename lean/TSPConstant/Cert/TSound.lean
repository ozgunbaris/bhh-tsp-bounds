/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.T
import TSPConstant.Cert.TSound.Level
import TSPConstant.Cert.TSound.Strip
import TSPConstant.Cert.TSound.Cell
import TSPConstant.Cert.TSound.Family

/-!
# Soundness of the check of `T`

Frozen statement (BLUEPRINT.md Section 5.6, BC:142), owned by WP-N5: Proposition 6.7
(`prop:Tcells`, paper:961-1000). Checked level ranges give one family of admissible cells; gaps
between the ranges are allowed, because omitted cells only lower the bound (paper:1024).

The proof, for every model `DirArithModel` of the arithmetic, follows the proof of the
proposition (paper:986-999):

1. The level edges are the exact numbers `ζ_m = ∑_{j<m} w1 · ratio^j` of the grid
   (`WP_N5.edgeR`), which the checker bounds from `g` and `m` alone (`WP_N5.levelAt_ok`, module
   `Cert/TSound/Level`); the level cells `(ζ_{l-1}, ζ_l]` of different levels are disjoint.
2. For a used square and level, the numbers of the checker are admissible data of
   Definition 6.4 at every point of the cell, with value at least the computed `Ψ`
   (`WP_N5.cellPsi_sound`, module `Cert/TSound/Cell`): the sides, angles and the square in `D`
   come from WP-N3b's `TriCell.cell_sound`, the union bounds from `Union3.union3Hi_triV`, the ring
   bounds of Lemma 6.6 from `Ring.stripRingLo_triV`, the values of `I` from WP-N2a's
   `ip5Lo_sound` and `ip5Hi_sound`, and the strips of Lemma 6.1 from `WP_N5.stripLoop_sound`
   (module `Cert/TSound/Strip`).
3. The cells of all ranges form one family `C : TCells kappa0 c0` (`WP_N5.allCells`, module
   `Cert/TSound/Family`), and each passed check bounds its part of `C.value` from below
   (`WP_N5.range_sound`).
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- Proposition 6.7: checked level ranges give a valid cell family whose value is at least the
sum of the bounds. -/
theorem TCells_of_ranges {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : TGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.T.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : TCells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  refine ⟨⟨WP_N5.allCells hκ hc (WP_N5.stepOf g) g K cut,
    WP_N5.allCells_pairwise hκ hc _ g K hmono⟩, ?_⟩
  have hb : ∀ k ∈ Finset.range K, val (b k) ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (cut (k + 1) - cut k),
        WP_N5.levelR κ c (WP_N5.stepOf g) g (cut k + t) :=
    fun k hk => WP_N5.range_sound hκ g _ _ _ (hchk k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [← Finset.mul_sum, TCells.value, WP_N5.allCells_value]

end TSPConstant
