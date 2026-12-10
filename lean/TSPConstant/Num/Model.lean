/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPCheck.Arith.DR

/-!
# The real interpretation of directed rounding

Frozen class (BLUEPRINT.md Sections 2.4 and 5.6, BC:101-127), owned by WP-N1: a model of a
`TSPCheck.DirArith` instance gives each value a real number `val` and proves that every operation
rounds in its direction for finite operands and results. The soundness theorems of
`TSPConstant/Cert/*` are stated for every model, so that a `Float` model (WP-N11) can be added
without changing them.

The class formalizes the rule of Section 7 of the paper, paragraph "Arithmetic"
(paper:1016-1027): every operation whose result enters an inequality is rounded in the direction
that keeps the inequality valid. The model `instDirArithModelFix` of
`TSPConstant/Num/FixSound.lean` proves these rounding inequalities for `Fix p`, so for checks in
`Fix p` it replaces assumptions (a) and (b) of Section 10 (paper:3951-3953), that the processor
rounds as IEEE 754 requires and that the compiler keeps the order of the operations.
-/

namespace TSPConstant

open TSPCheck

/-- Soundness of a `DirArith` instance: `val x` is the real number of a finite `x`, and every
operation rounds down (`Dn`) or up (`Up`) when its operands and its result are finite. -/
class DirArithModel (α : Type) [DirArith α] where
  val : α → ℝ
  ofDyadicDn_le : ∀ (m : Int) (k : Nat), DirArith.isFin (DirArith.ofDyadicDn (α := α) m k) = true →
    val (DirArith.ofDyadicDn m k) ≤ (m : ℝ) / 2 ^ k
  le_ofDyadicUp : ∀ (m : Int) (k : Nat), DirArith.isFin (DirArith.ofDyadicUp (α := α) m k) = true →
    (m : ℝ) / 2 ^ k ≤ val (DirArith.ofDyadicUp m k)
  val_neg : ∀ x : α, DirArith.isFin x = true →
    DirArith.isFin (DirArith.neg x) = true ∧ val (DirArith.neg x) = -val x
  addDn_le : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true →
    DirArith.isFin (DirArith.addDn x y) = true → val (DirArith.addDn x y) ≤ val x + val y
  le_addUp : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true →
    DirArith.isFin (DirArith.addUp x y) = true → val x + val y ≤ val (DirArith.addUp x y)
  mulDn_le : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true →
    DirArith.isFin (DirArith.mulDn x y) = true → val (DirArith.mulDn x y) ≤ val x * val y
  le_mulUp : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true →
    DirArith.isFin (DirArith.mulUp x y) = true → val x * val y ≤ val (DirArith.mulUp x y)
  divDn_le : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true → 0 < val y →
    DirArith.isFin (DirArith.divDn x y) = true → val (DirArith.divDn x y) ≤ val x / val y
  le_divUp : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true → 0 < val y →
    DirArith.isFin (DirArith.divUp x y) = true → val x / val y ≤ val (DirArith.divUp x y)
  sqrtDn_le : ∀ x : α, DirArith.isFin x = true → 0 ≤ val x →
    DirArith.isFin (DirArith.sqrtDn x) = true → val (DirArith.sqrtDn x) ≤ Real.sqrt (val x)
  le_sqrtUp : ∀ x : α, DirArith.isFin x = true → 0 ≤ val x →
    DirArith.isFin (DirArith.sqrtUp x) = true → Real.sqrt (val x) ≤ val (DirArith.sqrtUp x)
  le_sound : ∀ x y : α, DirArith.isFin x = true → DirArith.isFin y = true →
    DirArith.le x y = true → val x ≤ val y

end TSPConstant
