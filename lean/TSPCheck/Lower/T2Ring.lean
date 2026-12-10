/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.FloatDir.Fast
import TSPCheck.Lower.T2Ring.Code

/-!
# The `Float` check of `T₂` with the ring term (Proposition 8.12 (vii))

Package WP-N12a: `T2Ring.rangeFloat` is the check of Proposition 8.12 (`prop:cells2`,
paper:1510-1555) with the ring term of item (vii) (Lemma 8.11, `lem:ringin`, paper:1486-1505),
`T2Ring.range` of `TSPCheck/Lower/T2Ring/Code.lean`, in `Float` at `κ₀`, `c₀`
(`FloatDir.kappa0Fast`, `FloatDir.c0Fast`) with WP-N11b's instance `FloatDir.instFast`. Its
soundness theorem is `TSPConstant.T2Cells_of_rangesRingFloat`
(`TSPConstant/Cert/T2RingSound.lean`), whose conclusion is that of WP-N11's
`T2Cells_of_rangesFloat`. A shard imports only this module:

```lean
theorem s_k : TSPCheck.T2Ring.rangeFloat g l₀ l₁ (Float.ofBits n) = true := by native_decide
```

The other definitions are precompiled for the shard generator, regression tests and timing.
-/

namespace TSPCheck

namespace T2Ring

/-- **The `Float` check of Proposition 8.12 with the ring term** on the level cells
`l₀ ≤ l < l₁` of `g`: `T2Ring.range` at `κ₀`, `c₀` with the instance `FloatDir.instFast`. -/
def rangeFloat (g : T2Grid) (l₀ l₁ : Nat) (b : Float) : Bool :=
  @range Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ b

/-- The bound and flag that `rangeFloat g l₀ l₁` compares with `b`: a shard with this bound (or a
smaller double) passes when the flag is `true`. -/
def rangeValFloat (g : T2Grid) (l₀ l₁ : Nat) : Float × Bool :=
  @rangeVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁

/-- The sum of the level `l` (without the factor `4πκ`) of `rangeFloat`, for the shard
generator. -/
def levelValFloat (g : T2Grid) (l : Nat) : Float × Bool :=
  @levelVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast
    (@Ival.ofRat Float FloatDir.instFast g.d).hi g l

/-- The values `Ψ_{Z,l,k}` (`k = 0, 1, 2`) of `rangeFloat` for bounds `zlo`, `zhi` of the level
edges, the strip step `d`, `nR` rings and the square `(i, j)` of side `2^-hk`; for regression
tests against the paper's routine `psi2_cell_u2`. -/
def kPsiFloat (zlo zhi d : Float) (nR : Nat) (i j : Int) (hk : Nat) :
    (Float × Bool) × (Float × Bool) × (Float × Bool) :=
  let cd := @TriCell.cell Float FloatDir.instFast i j hk
  let f := fun k => @kPsi Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast d nR
    (zlo, true) (zhi, true) cd k
  (f 0, f 1, f 2)

/-- The cell value `∑_k Ψ_{Z,l,k}` of `rangeFloat` for the square `(i, j)` of side `2^-hk`; for
timing. -/
def cellPsiFloat (zlo zhi d : Float) (nR : Nat) (i j : Int) (hk : Nat) : Float × Bool :=
  @cellPsi Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast d nR (zlo, true)
    (zhi, true) (@TriCell.cell Float FloatDir.instFast i j hk)

/-- WP-N6's cell value without the ring term (`T2.cellPsi`) with the instance `FloatDir.instFast`;
for timing comparisons. -/
def cellPsiRefFast (zlo zhi d : Float) (nR : Nat) (i j : Int) (hk : Nat) : Float × Bool :=
  @T2.cellPsi Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast d nR (zlo, true)
    (zhi, true) (@TriCell.cell Float FloatDir.instFast i j hk)

end T2Ring

end TSPCheck
