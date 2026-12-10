/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.FloatDir.Fast
import TSPCheck.Lower.JFast.Code

/-!
# A faster `Float` check of `J` (Proposition 5.3)

Package WP-N11b: `J.rowsFast` is the check `J.rows` of WP-N4 (Proposition 5.3, paper:672-702) in
`Float` at `κ₀`, `c₀` (`FloatDir.kappa0Fast`, `FloatDir.c0Fast`), in the restructured form
`WP_N11b.rowsU` of `TSPCheck/Lower/JFast/Code.lean` (loops without pairs, inlined interval
operations, a table for `cDn (2^e) 0`), with the instance `FloatDir.instFast`, whose conversions
`ofDyadicDn` and `ofDyadicUp` take a fast path for small numerators. Its values equal those of
`J.rows` at `κ₀`, `c₀` with WP-N11's instance `instDirArithFloat` on every input
(`TSPConstant.J_rowsFast_eq`), which is WP-N11's `J.rowsFloat`, and
`TSPConstant.J_def_le_of_rowsFast` (`TSPConstant/Cert/JFastSound.lean`) is the soundness theorem
for the shards. A shard imports only this module, which imports neither
`TSPCheck/Arith/FloatDir/Lower.lean` nor the other lower checkers.
-/

namespace TSPCheck

namespace J

/-- **The fast `Float` check of Proposition 5.3** on the rows `i₀ ≤ i < i₁`: `J.rows` at `κ₀`,
`c₀`, restructured (`WP_N11b.rowsU`), with the instance `FloatDir.instFast`. -/
def rowsFast (g : JGrid) (i₀ i₁ : Nat) (b : Float) : Bool :=
  @WP_N11b.rowsU Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g i₀ i₁ b

/-- The bound and flag that `rowsFast g i₀ i₁` compares with `b`. -/
def rowsValFast (g : JGrid) (i₀ i₁ : Nat) : Float × Bool :=
  @WP_N11b.rowsValU Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g i₀ i₁

/-- `J.rowsVal` at `κ₀`, `c₀` with the instance `FloatDir.instFast`, without the restructuring;
for timing comparisons. -/
def rowsValInst (g : JGrid) (i₀ i₁ : Nat) : Float × Bool :=
  @rowsVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g i₀ i₁

end J

end TSPCheck
