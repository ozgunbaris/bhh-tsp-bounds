/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPConstant.Geom.MCell
import TSPCheck.Lower.Mbar
import TSPConstant.Cert.MbarSound.Range

/-!
# Soundness of the check of `M̄`

Frozen statement (BLUEPRINT.md Section 5.6), owned by WP-N8: Proposition 8.32 (`prop:Mcells`,
paper:2310-2383) with Lemma 8.31 (`lem:Mgrad`) and Lemma A.1 (`lem:power`), for the cells of
`Limit/Degree`. The check takes one pair of squares per symmetry class with the size of its class
(paper:2338, :2391); `MCell.exists_swap` and `MCell.exists_reflect` (`Geom/MCell`) give the cells of
the other members of a class. The proof is `WP_N8b.mcells_of_ranges` of the helper module
`TSPConstant/Cert/MbarSound/Range.lean` (written by WP-N8b).
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- Proposition 8.32: checked ranges of first squares give a valid cell family whose value is at
least the sum of the bounds. -/
theorem MCells_of_ranges {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : MbarGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.Mbar.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value :=
  WP_N8b.mcells_of_ranges hκ hc g K cut b hmono hchk

end TSPConstant
