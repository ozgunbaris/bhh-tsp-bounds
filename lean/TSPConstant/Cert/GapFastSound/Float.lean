/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapFastSound
import TSPConstant.Num.FloatModel.Fast
import TSPCheck.Lower.GapFast.Float

/-!
# Soundness of the fast check of the gap term in `Float`

Helper module of WP-N7b, not frozen: Proposition 8.24 (`prop:gapcells`, paper:2075-2108) with the
sum (8.15) for the shards of `TSPCheck.GapFast.blockLevelsFloat`, the fast block check in `Float`
with the instance `FloatDir.instFast` of WP-N11b. The instance equals `instDirArithFloat`
(`WP_N11b.instFast_eq`), whose model is WP-N11's `instDirArithModelFloat` with the value
`WP_N11.fval`; the doubles `GapFast.kappa0F`, `GapFast.c0F` are `κ₀` and `c₀` (`val_kappa0F`,
`val_c0F`, the proofs of WP-N11's `val_kappa0Float`, `val_c0Float`). The trust assumption is that
of the `Float` model: compiled code computes as Lean's `Float.Model` (FEASIBILITY.md Section 2).
-/

namespace TSPConstant

namespace WP_N7b

open TSPCheck WP_N11

/-- The double `GapFast.kappa0F` is `κ₀`. -/
theorem val_kappa0F : fval GapFast.kappa0F = kappa0 := by
  rw [GapFast.kappa0F, fval_ofBits _ (by simp), bval_pos _ (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num [kappa0]

/-- The double `GapFast.c0F` is `c₀`. -/
theorem val_c0F : fval GapFast.c0F = c0 := by
  rw [GapFast.c0F, fval_ofBits _ (by simp), bval_neg _ (by simp) (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num [c0]

end WP_N7b

open TSPCheck

/-- **Proposition 8.24 with (8.15), fast `Float` block checks with level ranges** (not
frozen). -/
theorem GapData_of_fastBlockLevelsFloat (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ)
    (hmono : Monotone cut) (M : ℕ → ℕ) (lcut : ℕ → ℕ → ℕ) (b : ℕ → ℕ → Float)
    (hl : ∀ k < K, Monotone (lcut k))
    (hchk : ∀ k < K, ∀ m < M k, TSPCheck.GapFast.blockLevelsFloat g (cut k) (cut (k + 1))
      (lcut k m) (lcut k (m + 1)) (b k m) = true) :
    ∃ A : GapData kappa0 c0,
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), WP_N11.fval (b k m) ≤ A.value :=
  GapData_of_fastBlockLevels (α := Float) WP_N7b.val_kappa0F WP_N7b.val_c0F g K cut
    hmono M lcut b hl fun k hk m hm => by
      have h := hchk k hk m hm
      unfold TSPCheck.GapFast.blockLevelsFloat at h
      rwa [WP_N11b.instFast_eq] at h

/-- **Proposition 8.24 with (8.15), fast `Float` block checks over all levels** (not frozen):
the `Float` shard form for WP-N10c. -/
theorem GapData_of_fastBlocksFloat (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K,
      TSPCheck.GapFast.blockLevelsFloat g (cut k) (cut (k + 1)) 0 (Gap.nlev g) (b k) = true) :
    ∃ A : GapData kappa0 c0, ∑ k ∈ Finset.range K, WP_N11.fval (b k) ≤ A.value :=
  GapData_of_fastBlocks (α := Float) WP_N7b.val_kappa0F WP_N7b.val_c0F g K cut b hmono
    fun k hk => by
      have h := hchk k hk
      unfold TSPCheck.GapFast.blockLevelsFloat at h
      rwa [WP_N11b.instFast_eq] at h

end TSPConstant
