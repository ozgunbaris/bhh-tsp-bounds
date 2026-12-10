/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Cert.MbarSound
import TSPCheck.Lower.Mbar.Fast

/-!
# Soundness of the `Float` check of `M̄`

Helper module of WP-N8 (written by WP-N8b). With `WP_N11b.instFast_eq`, the `Float` check
`Mbar.rangeFast` (`TSPCheck/Lower/Mbar/Fast.lean`) is `Mbar.range kappa0Fast c0Fast` with WP-N11's
instance `instDirArithFloat` (`rangeFast_eq`), so checked `Float` shards give the conclusion of
Proposition 8.32 (`MCells_of_ranges`) at `α := Float`: `WP_N8b.MCells_of_rangesFast`.
-/

namespace TSPConstant

open TSPCheck WP_N11

namespace WP_N8b

/-- The `Float` check is `Mbar.range` at `κ₀`, `c₀` with WP-N11's instance. -/
theorem rangeFast_eq (g : MbarGrid) (k₀ k₁ : ℕ) (b : Float) :
    Mbar.rangeFast g k₀ k₁ b = Mbar.range FloatDir.kappa0Fast FloatDir.c0Fast g k₀ k₁ b := by
  unfold Mbar.rangeFast
  rw [WP_N11b.instFast_eq]

/-- The bound of the `Float` check is `Mbar.rangeVal` at `κ₀`, `c₀` with WP-N11's instance. -/
theorem rangeValFast_eq (g : MbarGrid) (k₀ k₁ : ℕ) :
    Mbar.rangeValFast g k₀ k₁ =
      Mbar.rangeVal FloatDir.kappa0Fast FloatDir.c0Fast (Mbar.cfgOf g) k₀ k₁ := by
  unfold Mbar.rangeValFast
  rw [WP_N11b.instFast_eq]

/-- **Proposition 8.32 from `Float` shards**: checked ranges of first squares of `Mbar.rangeFast`
give a valid cell family whose value is at least the sum of the bounds, as in
`MCells_of_ranges`. -/
theorem MCells_of_rangesFast (g : MbarGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.Mbar.rangeFast g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  MCells_of_ranges (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hmono
    fun k hk => by rw [← rangeFast_eq]; exact hchk k hk

end WP_N8b

end TSPConstant
