/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Cert.MbarQuickSound.Range
import TSPConstant.Cert.MbarQuickSound.MonoGamma
import TSPCheck.Lower.MbarQuick

/-!
# Soundness of the quick `Float` check of `M̄`

Owned by WP-N8c. The quick check `Mbar.rangeQuickCut g bMin k₀ k₁ b`
(`TSPCheck/Lower/MbarQuick.lean`) adds, for each pair of squares, level and bin, the value of the
reference cell of WP-N8b's `Mbar.range` (`cellQ_eq`, with the status `radiiV_fst`), skipping some
cells, and keeps the order of the sums. Checked ranges of first squares therefore give a family of
admissible disjoint cells of Proposition 8.32 (`prop:Mcells`, paper:2310-2383) whose value is at
least the sum of the bounds: `MCells_of_rangesQuickCut` and `MCells_of_rangesQuick` have the
conclusion of WP-N8b's `MCells_of_rangesFast` and of the frozen `MCells_of_ranges` at
`α := Float`.
-/

namespace TSPConstant

open TSPCheck WP_N11

namespace WP_N8c

/-- The bit pattern of a double determines the double. -/
theorem toBits_inj : ∀ a b : Float, a.toBits = b.toBits → a = b := by
  intro a b h
  cases a with
  | ofModel ma =>
    cases b with
    | ofModel mb =>
      cases ma
      cases mb
      simp only [Float.toBits] at h
      subst h
      rfl

/-- The intersection areas of the quick check are WP-N8b's `Union4.interIv` with WP-N11's
instance. -/
theorem interQuick_eq (ds : List (Union4.Dk Float)) :
    TSPCheck.WP_N8c.interQuick ds = Union4.interIv ds := by
  unfold TSPCheck.WP_N8c.interQuick
  rw [← interIvQ_eq_F, @interIvQ_eq Float FloatDir.instFast ds, WP_N11b.instFast_eq]

/-- The operations of the quick check are WP-N8b's areas and WP-N2b's bins with WP-N11's
instance. -/
theorem opsQuick_ok : OpsOK TSPCheck.WP_N8c.opsQuick := by
  refine ⟨interQuick_eq, fun u d dh => ?_, fun u d dh => ?_⟩
  · change TSPCheck.WP_N8c.gLoQuick u d dh = _
    rw [gLoQuick_eq, WP_N11b.instFast_eq]
  · change TSPCheck.WP_N8c.gHiQuick u d dh = _
    rw [gHiQuick_eq, WP_N11b.instFast_eq]

/-- The quick `Float` check is `rangeQ` at `κ₀`, `c₀` with WP-N11's instance. -/
theorem rangeQuickCut_eq (g : MbarGrid) (bMin k₀ k₁ : ℕ) (b : Float) :
    Mbar.rangeQuickCut g bMin k₀ k₁ b =
      rangeQ FloatDir.kappa0Fast FloatDir.c0Fast g Float.toBits TSPCheck.WP_N8c.opsQuick bMin k₀ k₁
        b := by
  unfold Mbar.rangeQuickCut Mbar.rangeValQuickCut rangeQ
  rw [WP_N11b.instFast_eq]

/-- The bound of the quick `Float` check is `rangeValQ` at `κ₀`, `c₀` with WP-N11's
instance. -/
theorem rangeValQuickCut_eq (g : MbarGrid) (bMin k₀ k₁ : ℕ) :
    Mbar.rangeValQuickCut g bMin k₀ k₁ =
      TSPCheck.WP_N8c.rangeValQ FloatDir.kappa0Fast FloatDir.c0Fast (Mbar.cfgOf g) Float.toBits
        TSPCheck.WP_N8c.opsQuick bMin k₀ k₁ := by
  unfold Mbar.rangeValQuickCut
  rw [WP_N11b.instFast_eq]

/-- **Proposition 8.32 from quick `Float` shards with a lower bin cut**: checked ranges of first
squares of `Mbar.rangeQuickCut g bMin` give a valid cell family whose value is at least the sum
of the bounds, as in `MCells_of_ranges`. -/
theorem MCells_of_rangesQuickCut (g : MbarGrid) (bMin K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, Mbar.rangeQuickCut g bMin (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  mcells_of_rangesQ (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hmono
    toBits_inj opsQuick_ok bMin fun k hk => by rw [← rangeQuickCut_eq]; exact hchk k hk

/-- **Proposition 8.32 from quick `Float` shards**: checked ranges of first squares of
`Mbar.rangeQuick` give a valid cell family whose value is at least the sum of the bounds, the
conclusion of `MCells_of_rangesFast` and `MCells_of_ranges`. -/
theorem MCells_of_rangesQuick (g : MbarGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, Mbar.rangeQuick g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  MCells_of_rangesQuickCut g 1 K cut b hmono hchk

end WP_N8c

end TSPConstant
