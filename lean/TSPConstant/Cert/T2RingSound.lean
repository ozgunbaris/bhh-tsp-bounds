/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.T2Ring
import TSPConstant.Cert.T2RingSound.Family

/-!
# Soundness of the check of `T₂` with the ring term

Package WP-N12a: Proposition 8.12 (`prop:cells2`, paper:1510-1555) with item (vii), the ring term
of Proposition 8.9 bounded by Lemma 8.11 (`lem:ringin`, `TSPConstant/Geom/RingIn.lean`).

* `T2Cells_of_rangesRing`: for every model `DirArithModel`, checked level ranges of
  `TSPCheck.T2Ring.range` give one family `C : T2Cells kappa0 c0` of pairwise disjoint admissible
  cells whose value is at least the sum of the bounds; the conclusion of WP-N6's frozen
  `T2Cells_of_ranges`.
* `T2Cells_of_rangesRingFloat`: the same for the `Float` shards of `T2Ring.rangeFloat`
  (`TSPCheck/Lower/T2Ring.lean`, WP-N11b's instance `FloatDir.instFast`, equal to WP-N11's
  `instDirArithFloat` by `WP_N11b.instFast_eq`); the conclusion of WP-N11's
  `T2Cells_of_rangesFloat`, so that a shard generator can use either check.

The proof follows the proof of the proposition (paper:1540-1555): at every point of a used cell
the numbers of each open vertex satisfy the hypotheses of Proposition 8.9 with the ring term
(`WP_N12a.kPsi_sound`, from `WP_N12a.stripLoop_sound` and `WP_N12a.ringInK_sound`), the cells of
all ranges form one family (`WP_N12a.allCells`), and each passed check bounds its part of
`C.value` from below (`WP_N12a.range_sound`).
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- **Proposition 8.12 with the ring term** (item (vii)): checked level ranges of
`T2Ring.range` give a valid cell family whose value is at least the sum of the bounds. -/
theorem T2Cells_of_rangesRing {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.T2Ring.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T2Cells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  refine ⟨⟨WP_N12a.allCells hκ hc (WP_N6.stepOf g) g K cut,
    WP_N12a.allCells_pairwise hκ hc _ g K hmono⟩, ?_⟩
  have hb : ∀ k ∈ Finset.range K, val (b k) ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (cut (k + 1) - cut k),
        WP_N12a.levelR κ c (WP_N6.stepOf g) g (cut k + t) :=
    fun k hk => WP_N12a.range_sound hκ g _ _ _ (hchk k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [← Finset.mul_sum, T2Cells.value, WP_N12a.allCells_value]

/-- The `Float` check with the ring term is `T2Ring.range` at `κ₀`, `c₀` with WP-N11's instance
`instDirArithFloat`. -/
theorem T2Ring_rangeFloat_eq (g : T2Grid) (l₀ l₁ : ℕ) (b : Float) :
    T2Ring.rangeFloat g l₀ l₁ b =
      T2Ring.range FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ b := by
  unfold T2Ring.rangeFloat
  rw [WP_N11b.instFast_eq]

/-- The bound of the `Float` check with the ring term is `T2Ring.rangeVal` at `κ₀`, `c₀` with
WP-N11's instance. -/
theorem T2Ring_rangeValFloat_eq (g : T2Grid) (l₀ l₁ : ℕ) :
    T2Ring.rangeValFloat g l₀ l₁ = T2Ring.rangeVal FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ := by
  unfold T2Ring.rangeValFloat
  rw [WP_N11b.instFast_eq]

/-- **Proposition 8.12 with the ring term for the `Float` shards**: the conclusion of WP-N11's
`T2Cells_of_rangesFloat` for checked level ranges of `T2Ring.rangeFloat`. -/
theorem T2Cells_of_rangesRingFloat (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T2Ring.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T2Cells kappa0 c0, ∑ k ∈ Finset.range K, WP_N11.fval (b k) ≤ C.value :=
  T2Cells_of_rangesRing (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hmono
    fun k hk => by rw [← T2Ring_rangeFloat_eq]; exact hchk k hk

end TSPConstant
