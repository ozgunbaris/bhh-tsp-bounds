/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.T3
import TSPConstant.Cert.T3Sound.Family

/-!
# Soundness of the check of `T₃`

Frozen statement (BLUEPRINT.md Section 5.6), owned by WP-N6: Proposition 8.18 (`prop:cells3`,
paper:1846-1947) with Lemmas 8.16 (`lem:ringshift`) and 8.17 (`lem:freeexact`).

The proof, for every model `DirArithModel`, follows the proof of the proposition
(paper:1905-1947): at every point of a used cell the bins of each open vertex are data satisfying
the hypotheses of Proposition 8.15 (`WP_N6.kPsi3_sound`, module `Cert/T3Sound/Loops`), with the
free areas of choice (A) of (vii) (Lemma 8.10 and Lemma 8.16(b), modules `Geom/FreeArea` and
`Cert/T3Sound/Bins`); the cells of all ranges form one family `C : T3Cells kappa0 c0`
(`WP_N6.allCells3`), and each passed check bounds its part of `C.value` from below
(`WP_N6.range_sound3`). Choice (B) (Lemma 8.17) is not used by the checker.
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- Proposition 8.18: checked level ranges give a valid cell family whose value is at least the
sum of the bounds. -/
theorem T3Cells_of_ranges {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.T3.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T3Cells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  refine ⟨⟨WP_N6.allCells3 hκ hc (WP_N6.stepOf3 g) g K cut,
    WP_N6.allCells_pairwise3 hκ hc _ g K hmono⟩, ?_⟩
  have hb : ∀ k ∈ Finset.range K, val (b k) ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (cut (k + 1) - cut k),
        WP_N6.levelR3 κ c (WP_N6.stepOf3 g) g (cut k + t) :=
    fun k hk => WP_N6.range_sound3 hκ g _ _ _ (hchk k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [← Finset.mul_sum, T3Cells.value, WP_N6.allCells_value3]

end TSPConstant
