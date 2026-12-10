/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel
import TSPConstant.Cert.JSound
import TSPCheck.Arith.FloatDir.Lower
import TSPConstant.Cert.TSound
import TSPConstant.Cert.T2Sound
import TSPConstant.Cert.T3Sound
import TSPConstant.Cert.GapSound
import TSPConstant.Cert.MbarSound
import TSPConstant.Cert.WSound

/-!
# Soundness of the monomorphic `Float` checks of the lower bound

Helper module of package WP-N11: the doubles `kappa0Float` and `c0Float` have the real values
`kappa0` and `c0` of Proposition 7.1, so the `Float` check `TSPCheck.J.rowsFloat` of
Proposition 5.3 bounds `J_def kappa0 c0` through `J_def_le_of_rows` of WP-N4
(`TSPConstant/Cert/JSound.lean`) at the model `instDirArithModelFloat`; the `Float` checks of
T, T2, T3, Gap, Mbar and W are sound through the generic theorems of `TSPConstant/Cert/*`.
-/

namespace TSPConstant
namespace WP_N11
open TSPCheck

/-- The double `kappa0Float` is `κ₀`. -/
theorem val_kappa0Float : fval kappa0Float = kappa0 := by
  rw [kappa0Float, fval_ofBits _ (by simp), bval_pos _ (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num [kappa0]

/-- The double `c0Float` is `c₀`. -/
theorem val_c0Float : fval c0Float = c0 := by
  rw [c0Float, fval_ofBits _ (by simp), bval_neg _ (by simp) (by simp)]
  simp only [mag, UInt64.reduceToNat]
  norm_num [c0]

end WP_N11

open TSPCheck WP_N11 in
/-- Proposition 5.3 with Lemma 5.2 for the `Float` shards: checked row ranges that cover all
rows bound `J`. -/
theorem J_def_le_of_rowsFloat (g : JGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hM : 0 < g.M) (h0 : cut 0 = 0) (hK : cut K = g.M) (hmono : Monotone cut)
    (hchk : ∀ k < K, J.rowsFloat g (cut k) (cut (k + 1)) (b k) = true) :
    J_def kappa0 c0 ≤ ∑ k ∈ Finset.range K, fval (b k) + 1 / 10 ^ 20 :=
  J_def_le_of_rows (α := Float) val_kappa0Float val_c0Float g K cut b hM h0 hK hmono hchk

open TSPCheck WP_N11

/-- Proposition 6.7 for the `Float` shards: checked level ranges give a valid cell family whose
value is at least the sum of the bounds. -/
theorem TCells_of_rangesFloat (g : TGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : TCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  TCells_of_ranges (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

/-- Proposition 8.12 for the `Float` shards. -/
theorem T2Cells_of_rangesFloat (g : T2Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T2.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T2Cells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  T2Cells_of_ranges (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

/-- Proposition 8.18 for the `Float` shards. -/
theorem T3Cells_of_rangesFloat (g : T3Grid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T3.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : T3Cells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  T3Cells_of_ranges (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

/-- Proposition 8.24 with (8.15) for the `Float` shards by level ranges. -/
theorem GapData_of_levelsFloat (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, Gap.levelsFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ A : GapData kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ A.value :=
  GapData_of_levels (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

/-- Proposition 8.24 with (8.15) for the `Float` shards by blocks of cells and levels. -/
theorem GapData_of_cellLevelsFloat (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ)
    (hmono : Monotone cut) (M : ℕ → ℕ) (lcut : ℕ → ℕ → ℕ) (b : ℕ → ℕ → Float)
    (hl : ∀ k < K, Monotone (lcut k))
    (hchk : ∀ k < K, ∀ m < M k, Gap.cellLevelsFloat g (cut k) (cut (k + 1))
      (lcut k m) (lcut k (m + 1)) (b k m) = true) :
    ∃ A : GapData kappa0 c0,
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range (M k), fval (b k m) ≤ A.value :=
  GapData_of_cellLevels (α := Float) val_kappa0Float val_c0Float g K cut hmono M lcut b hl hchk

/-- Proposition 8.24 with (8.15) for the `Float` shards by blocks of cells over all levels. -/
theorem GapData_of_cellsFloat (g : GapGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K,
      Gap.cellLevelsFloat g (cut k) (cut (k + 1)) 0 (Gap.nlev g) (b k) = true) :
    ∃ A : GapData kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ A.value :=
  GapData_of_cells (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

/-- Proposition 8.32 for the `Float` shards. -/
theorem MCells_of_rangesFloat (g : MbarGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, Mbar.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : MCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  MCells_of_ranges (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

/-- The W bound of Section 8.6 for the `Float` shards. -/
theorem W_def_ge_of_rangesFloat (g : WGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, W.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∑ k ∈ Finset.range K, fval (b k) ≤ W_def kappa0 c0 :=
  W_def_ge_of_ranges (α := Float) val_kappa0Float val_c0Float g K cut b hmono hchk

end TSPConstant
