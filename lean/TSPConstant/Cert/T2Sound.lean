/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.T2
import TSPConstant.Cert.T2Sound.Family

/-!
# Soundness of the check of `T₂`

Frozen statement (BLUEPRINT.md Section 5.6), owned by WP-N6: Proposition 8.12 (`prop:cells2`,
paper:1488-1531) with Lemmas 8.10 (`lem:free`) and 8.11 (`lem:ringin`).

The proof, for every model `DirArithModel` of the arithmetic, follows the proof of the
proposition (paper:1515-1531): the level cells `(ζ_{l-1}, ζ_l]` with the exact edges `l · width`
are disjoint (`WP_N6.edge2`, `WP_N6.levelAt_ok`); at every point of a used cell the numbers of
each open vertex satisfy the hypotheses of Proposition 8.9 (`WP_N6.kPsi_sound`, module
`Cert/T2Sound/Family`, from the facts of `Cert/T2Sound/Vertex` and `Geom/FreeArea`); the cells of
all ranges form one family `C : T2Cells kappa0 c0` (`WP_N6.allCells`), and each passed check
bounds its part of `C.value` from below (`WP_N6.range_sound`). The checker takes the ring term of
Lemma 8.11 as `0`, which the hypotheses of Proposition 8.9 allow.
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- Proposition 8.12: checked level ranges give a valid cell family whose value is at least the
sum of the bounds. -/
theorem T2Cells_of_ranges {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.T2.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T2Cells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  refine ⟨⟨WP_N6.allCells hκ hc (WP_N6.stepOf g) g K cut,
    WP_N6.allCells_pairwise hκ hc _ g K hmono⟩, ?_⟩
  have hb : ∀ k ∈ Finset.range K, val (b k) ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (cut (k + 1) - cut k),
        WP_N6.levelR κ c (WP_N6.stepOf g) g (cut k + t) :=
    fun k hk => WP_N6.range_sound hκ g _ _ _ (hchk k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [← Finset.mul_sum, T2Cells.value, WP_N6.allCells_value]

end TSPConstant
