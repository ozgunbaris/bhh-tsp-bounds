/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Memo
import TSPCheckL2.Claim.Fast

/-!
# Soundness of the claim check on `Float`

`ClaimCells_of_rangesQuickFloat`: checked ranges of first squares of
`TSPCheckL2.Claim.rangeQuickFloat` (mode `1`, Mfc.5t, all bins) give a family of disjoint cells of
Proposition 5.12 whose value is at least the sum of the bounds, the statement of
`lean_lower2/PLAN.md` Section 3.4 (built as phase-1 `MCells_of_rangesQuickCut`). The checker runs
the loops with the memo of the intersection areas, whose values are those of the reference loops
(`rangeValM_eq`, indexed by `Float.toBits`, injective by phase-1 `toBits_inj`), with WP-N11's
instance `FloatDir.instFast`, which is the model instance `instDirArithFloat` (phase-1
`WP_N11b.instFast_eq`), at `κ₀`, `c₀` (`val_kappa0Fast`, `val_c0Fast`) and with the operations
`opsQuick` (phase-1 `opsQuick_ok`).
-/

open TSPCheck TSPCheck.Mbar TSPCheckL2.Claim
open TSPConstant TSPConstant.WP_N8b TSPConstant.WP_N8c TSPConstant.WP_N11

namespace TSPConstantL2

namespace ClaimCert

/-- The bound of the `Float` check is the reference `rangeValC` at `κ₀`, `c₀` with WP-N11's
instance. -/
theorem rangeValQuickFloat_eq (g : MbarGrid) (mode bMin k₀ k₁ : ℕ) :
    rangeValQuickFloat g mode bMin k₀ k₁ =
      @rangeValC Float instDirArithFloat FloatDir.kappa0Fast FloatDir.c0Fast (cfgOf g)
        TSPCheck.WP_N8c.opsQuick mode bMin k₀ k₁ := by
  unfold rangeValQuickFloat
  rw [WP_N11b.instFast_eq, rangeValM_eq toBits_inj]

/-- The memo loops and the reference loops give the same bound on `Float`. -/
theorem rangeValQuickFloat_eq_ref (g : MbarGrid) (mode bMin k₀ k₁ : ℕ) :
    rangeValQuickFloat g mode bMin k₀ k₁ = rangeValQuickFloatRef g mode bMin k₀ k₁ :=
  @rangeValM_eq Float FloatDir.instFast Float.toBits toBits_inj _ _ _ _ _ _ _ _

/-- **Proposition 5.12 from `Float` shards of the claim check**: checked ranges of first squares
of `rangeQuickFloat g` give a valid family of claim cells whose value is at least the sum of the
bounds. -/
theorem ClaimCells_of_rangesQuickFloat (g : MbarGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, rangeQuickFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : ClaimCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  claimCells_of_rangesC (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g opsQuick_ok 1
    K cut b hmono fun k hk => by
      have h := hchk k hk
      unfold rangeQuickFloat at h
      rw [rangeValQuickFloat_eq, WP_N11b.instFast_eq] at h
      simpa only [Bool.and_eq_true] using h

end ClaimCert

end TSPConstantL2
