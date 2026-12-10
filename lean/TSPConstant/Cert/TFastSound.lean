/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Cert.TSound
import TSPCheck.Lower.TFast

/-!
# Soundness of the fast `Float` check of `T`

Package WP-N11b. Every function of `TSPCheck/Lower/TFast/Code.lean` equals the function of WP-N2a
or WP-N5 that it restructures, for every instance of `DirArith`, so
`WP_N11b.rangeT κ c = T.range κ c` (`WP_N11b.rangeT_eq`). With `WP_N11b.instFast_eq`, the fast
check `T.rangeFast` (`TSPCheck/Lower/TFast.lean`) is `T.range kappa0Fast c0Fast` with WP-N11's
instance `instDirArithFloat` on every input (`T_rangeFast_eq`), so checked level ranges give a
family of admissible cells of Proposition 6.7 (paper:961-1000) whose value is at least the sum of
the bounds: `TCells_of_rangesFast` has the conclusion of `TCells_of_ranges` (WP-N5) at
`α := Float`. The module does not import WP-N11's `TSPCheck/Arith/FloatDir/Lower.lean`.
-/

namespace TSPConstant
namespace WP_N11b

open TSPCheck TSPCheck.WP_N11b TSPCheck.Elem DirArith

variable {α : Type} [DirArith α]

theorem erfSmallT_eq (t s : α) : erfSmallT t s = erfSmall t s := rfl

theorem erfSumLoLoopT_eq (w : α × Bool) : ∀ (f n : ℕ) (t s : α × Bool),
    erfSumLoLoopT w f n t s = erfSumLoLoop w f n t s
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by simp only [erfSumLoLoopT, erfSumLoLoop, erfSmallT_eq, erfSumLoLoopT_eq w f]

theorem erfSumHiLoopT_eq (w w4 : α × Bool) : ∀ (f n : ℕ) (t s : α × Bool),
    erfSumHiLoopT w w4 f n t s = erfSumHiLoop w w4 f n t s
  | 0, _, _, _ => rfl
  | f + 1, n, t, s => by
    simp only [erfSumHiLoopT, erfSumHiLoop, erfSmallT_eq, erfSumHiLoopT_eq w w4 f]

theorem erfIntLoAtT_eq (p : α) : erfIntLoAtT p = erfIntLoAt p := by
  simp only [erfIntLoAtT, erfIntLoAt, erfSumLoLoopT_eq]

theorem erfIntHiAtT_eq (p : α) : erfIntHiAtT p = erfIntHiAt p := by
  simp only [erfIntHiAtT, erfIntHiAt, erfSumHiLoopT_eq]

theorem gaussTailHiT_eq (y : α × Bool) : gaussTailHiT y = gaussTailHi y := by
  simp only [gaussTailHiT, gaussTailHi, erfIntLoAtT_eq]

theorem gaussTailLoT_eq (y : α × Bool) : gaussTailLoT y = gaussTailLo y := by
  simp only [gaussTailLoT, gaussTailLo, erfIntHiAtT_eq]

theorem ip5LoT_eq (u r : α × Bool) : ip5LoT u r = ip5Lo u r := by
  simp only [ip5LoT, ip5Lo, gaussTailLoT_eq]

theorem ip5HiT_eq (u r : α × Bool) : ip5HiT u r = ip5Hi u r := by
  simp only [ip5HiT, ip5Hi, gaussTailHiT_eq]

theorem stripCT_eq (cx cy δ rbar : α) (v : Fin 3) (s bp bq dA : α) :
    stripCT cx cy δ rbar v s bp bq dA = T.stripC cx cy δ rbar v s bp bq dA := by
  simp only [stripCT, T.stripC, ip5LoT_eq, ip5HiT_eq]

theorem stripLoopT_eq (cx cy δ rbar d : α) (v : Fin 3) (V : T.Vert α) :
    ∀ (n : ℕ) (sp : α) (acc : α × Bool),
      stripLoopT cx cy δ rbar d v V n sp acc = T.stripLoop cx cy δ rbar d v V n sp acc
  | 0, _, _ => rfl
  | n + 1, sp, acc => by
    simp only [stripLoopT, T.stripLoop, stripCT_eq, stripLoopT_eq cx cy δ rbar d v V n]

theorem cellPsiT_eq (κ c d : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) :
    cellPsiT κ c d zlo zhi cd = T.cellPsi κ c d zlo zhi cd := by
  simp only [cellPsiT, T.cellPsi, stripLoopT_eq, ip5LoT_eq]

theorem cellTermT_eq (κ c d : α) (lev : T.Level α) (i j : ℕ) :
    cellTermT κ c d lev i j = T.cellTerm κ c d lev i j := by
  simp only [cellTermT, T.cellTerm, cellPsiT_eq]

theorem levelValT_eq (κ c d : α) (g : TGrid) (l : ℕ) :
    levelValT κ c d g l = T.levelVal κ c d g l := by
  simp only [levelValT, T.levelVal, cellTermT_eq]

theorem rangeValT_eq (κ c : α) (g : TGrid) (l₀ l₁ : ℕ) :
    rangeValT κ c g l₀ l₁ = T.rangeVal κ c g l₀ l₁ := by
  simp only [rangeValT, T.rangeVal, levelValT_eq]

theorem rangeT_eq (κ c : α) (g : TGrid) (l₀ l₁ : ℕ) (b : α) :
    rangeT κ c g l₀ l₁ b = T.range κ c g l₀ l₁ b := by
  simp only [rangeT, T.range, rangeValT_eq]

end WP_N11b

open TSPCheck WP_N11

/-- The fast check is WP-N5's check at `κ₀`, `c₀` with WP-N11's instance. -/
theorem T_rangeFast_eq (g : TGrid) (l₀ l₁ : ℕ) (b : Float) :
    T.rangeFast g l₀ l₁ b = T.range FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ b := by
  unfold T.rangeFast
  rw [@WP_N11b.rangeT_eq Float FloatDir.instFast, WP_N11b.instFast_eq]

/-- The bound of the fast check is WP-N5's bound at `κ₀`, `c₀` with WP-N11's instance. -/
theorem T_rangeValFast_eq (g : TGrid) (l₀ l₁ : ℕ) :
    T.rangeValFast g l₀ l₁ = T.rangeVal FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ := by
  unfold T.rangeValFast
  rw [@WP_N11b.rangeValT_eq Float FloatDir.instFast, WP_N11b.instFast_eq]

/-- **Proposition 6.7 for the fast `Float` shards**: checked level ranges give a valid cell family
whose value is at least the sum of the bounds. -/
theorem TCells_of_rangesFast (g : TGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, T.rangeFast g (cut k) (cut (k + 1)) (b k) = true) :
    ∃ C : TCells kappa0 c0, ∑ k ∈ Finset.range K, fval (b k) ≤ C.value :=
  TCells_of_ranges (α := Float) WP_N11b.val_kappa0Fast WP_N11b.val_c0Fast g K cut b hmono
    fun k hk => by rw [← T_rangeFast_eq]; exact hchk k hk

end TSPConstant
