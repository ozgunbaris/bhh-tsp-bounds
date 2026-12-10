/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Limit.Bounds
import TSPCheck.Lower.T3B
import TSPConstant.Cert.T3BSound.Blocks

/-!
# Soundness of the check of `T₃` with choice (B)

Owned by WP-N12b: Proposition 8.18 (`prop:cells3`, paper:1868-1965) for the check
`TSPCheck.T3B.range`, which takes the free areas of (vii) by choice (B) (Lemma 8.17,
`lem:freeexact`, with the lower bounds of three-disk unions of Lemma A.2, `lem:union`) where it is
certified and by choice (A) otherwise, as the paper's program does (paper:1975-1977).

The proof is WP-N6's proof of `TSPConstant.T3Cells_of_ranges` (`TSPConstant/Cert/T3Sound.lean`)
with the free areas of `T3B.lrK` (`WP_N12b.lrKB_sound`, module `Cert/T3BSound/Free`, from
`WP_N12b.freeexact_a`, `WP_N12b.freeexact_b` of `TSPConstant/Geom/FreeExact.lean` and
`WP_N12b.sdiff2C_sound` of `TSPConstant/Geom/Union3Lo.lean`). The conclusions are those of
`T3Cells_of_ranges` and of WP-N11's `T3Cells_of_rangesFloat`, so that a generator of shards can use
`T3B.rangeFloat` in place of `T3.rangeFloat`.

* `T3Cells_of_rangesB`: the generic form, for every model `DirArithModel`;
* `T3B_rangeFloat_eq`: `T3B.rangeFloat` is `T3B.range` at WP-N11's instance and `κ₀`, `c₀`;
* `T3Cells_of_rangesFloatB`: the form for the `Float` shards;
* `T3Cells_of_blocksB`, `T3Cells_of_blocksFloatB`: the same for the checks `T3B.block` and
  `T3B.blockFloat` of blocks of square rows (row `t mod 2^hExp` of the level `t / 2^hExp`), whose
  shards can be smaller than a level.
-/

namespace TSPConstant

open TSPCheck DirArithModel

/-- **Proposition 8.18 with choice (B) of (vii)**: checked level ranges of `T3B.range` give a
valid cell family whose value is at least the sum of the bounds. -/
theorem T3Cells_of_rangesB {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.T3B.range κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T3Cells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  refine ⟨⟨WP_N12b.allCells3B hκ hc (WP_N6.stepOf3 g) g K cut,
    WP_N12b.allCells_pairwise3B hκ hc _ g K hmono⟩, ?_⟩
  have hb : ∀ k ∈ Finset.range K, val (b k) ≤ 4 * Real.pi * kappa0 *
      ∑ t ∈ Finset.range (cut (k + 1) - cut k),
        WP_N12b.levelR3B κ c (WP_N6.stepOf3 g) g (cut k + t) :=
    fun k hk => WP_N12b.range_sound3B hκ g _ _ _ (hchk k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [← Finset.mul_sum, T3Cells.value, WP_N12b.allCells_value3B]

/-- The `Float` check of a shard is `T3B.range` at WP-N11's instance and `κ₀`, `c₀`. -/
theorem T3B_rangeFloat_eq (g : T3Grid) (l₀ l₁ : ℕ) (b : Float) :
    T3B.rangeFloat g l₀ l₁ b = T3B.range FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ b := by
  unfold T3B.rangeFloat
  rw [WP_N11b.instFast_eq]

/-- The bound of the `Float` check is `T3B.rangeVal` at WP-N11's instance and `κ₀`, `c₀`. -/
theorem T3B_rangeValFloat_eq (g : T3Grid) (l₀ l₁ : ℕ) :
    T3B.rangeValFloat g l₀ l₁ = T3B.rangeVal FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ := by
  unfold T3B.rangeValFloat
  rw [WP_N11b.instFast_eq]

/-- **Proposition 8.18 with choice (B) for the `Float` shards**: the conclusion of WP-N11's
`T3Cells_of_rangesFloat` for the check `T3B.rangeFloat`. -/
theorem T3Cells_of_rangesFloatB (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T3B.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T3Cells kappa0 c0, ∑ k ∈ Finset.range K, WP_N11.fval (b k) ≤ C.value :=
  T3Cells_of_rangesB (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hmono
    fun k hk => by rw [← T3B_rangeFloat_eq]; exact hchk k hk

/-- **Proposition 8.18 with choice (B) of (vii), by blocks of square rows**: checked blocks
`[cut k, cut (k + 1))` of the rows `t` (row `t mod 2^hExp` of the level `t / 2^hExp`) give a valid
cell family whose value is at least the sum of the bounds. -/
theorem T3Cells_of_blocksB {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.T3B.block κ c g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T3Cells kappa0 c0, ∑ k ∈ Finset.range K, val (b k) ≤ C.value := by
  refine ⟨⟨WP_N12b.allBlockCells3B hκ hc (WP_N6.stepOf3 g) g K cut,
    WP_N12b.allBlockCells_pairwise3B hκ hc _ g K hmono⟩, ?_⟩
  have hb : ∀ k ∈ Finset.range K, val (b k) ≤ 4 * Real.pi * kappa0 *
      ∑ u ∈ Finset.range (cut (k + 1) - cut k),
        WP_N12b.rowR3B κ c (WP_N6.stepOf3 g) g ((cut k + u) / 2 ^ g.hExp)
          ((cut k + u) % 2 ^ g.hExp) :=
    fun k hk => WP_N12b.block_sound3B hκ g _ _ _ (hchk k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [← Finset.mul_sum, T3Cells.value, WP_N12b.allBlockCells_value3B]

/-- The `Float` check of a block is `T3B.block` at WP-N11's instance and `κ₀`, `c₀`. -/
theorem T3B_blockFloat_eq (g : T3Grid) (t₀ t₁ : ℕ) (b : Float) :
    T3B.blockFloat g t₀ t₁ b = T3B.block FloatDir.kappa0Fast FloatDir.c0Fast g t₀ t₁ b := by
  unfold T3B.blockFloat
  rw [WP_N11b.instFast_eq]

/-- The bound of the `Float` check of a block is `T3B.blockVal` at WP-N11's instance. -/
theorem T3B_blockValFloat_eq (g : T3Grid) (t₀ t₁ : ℕ) :
    T3B.blockValFloat g t₀ t₁ = T3B.blockVal FloatDir.kappa0Fast FloatDir.c0Fast g t₀ t₁ := by
  unfold T3B.blockValFloat
  rw [WP_N11b.instFast_eq]

/-- **Proposition 8.18 with choice (B) for the `Float` shards by blocks of rows**: the conclusion
of WP-N11's `T3Cells_of_rangesFloat` for the check `T3B.blockFloat`. -/
theorem T3Cells_of_blocksFloatB (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T3B.blockFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T3Cells kappa0 c0, ∑ k ∈ Finset.range K, WP_N11.fval (b k) ≤ C.value :=
  T3Cells_of_blocksB (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hmono
    fun k hk => by rw [← T3B_blockFloat_eq]; exact hchk k hk

end TSPConstant
