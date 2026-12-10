/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Lower.Mbar.Core

/-!
# The check of `M̄` (Proposition 8.32)

Frozen grid structure and checker signatures (BLUEPRINT.md Section 5.6), owned by WP-N8. The grid
is that of the verified sum (8.23) (paper:2387-2400). The sum is sharded by ranges of first squares,
as the paper's run is (paper:2399): the first squares are the squares `Z` of side `2^-hExp` with
`μ_Z > 0` in the closed upper half-plane, numbered by the checker in a fixed order that depends on
`g` alone. A shard proves `TSPCheck.Mbar.rangeFix64 g k₀ k₁ ⟨m⟩ = true` by `native_decide`;
`TSPConstant.MCells_of_ranges` (`TSPConstant/Cert/MbarSound.lean`) turns the shards of disjoint
ranges into one cell family `C : MCells kappa0 c0` with `∑ bounds ≤ C.value`.

The signature of `Mbar.range` and the body of `Mbar.rangeFix64` are frozen. The body of
`Mbar.range` (written by WP-N8b) evaluates `Mbar.rangeVal` of the helper module
`TSPCheck/Lower/Mbar/Core.lean`, which describes the computation.
-/

namespace TSPCheck

/-- Grid of the sum (8.23): squares of side `h = 2^-hExp`, `μ_Z` from sub-squares of side
`2^-(hExp + subExp)`, `nLevels` level cells `[width (l - 1), width l]`, size bins
`D_b = -c/(2κ b ϑ)` with `ϑ = theta`, `b = 1, …, nBins` at most. The paper's grid has `hExp = 6`,
`subExp = 3`, `width = 0.005`, `nLevels = 60` and `theta = 0.005`; its bin loop stops at the first
bin without a usable cell (paper:2387-2392), which `nBins` bounds. -/
structure MbarGrid where
  hExp : Nat
  subExp : Nat
  width : Rat
  nLevels : Nat
  theta : Rat
  nBins : Nat
  deriving Repr, DecidableEq

namespace Mbar

/-- The grid `g` as the configuration of the helper module. -/
def cfgOf (g : MbarGrid) : Cfg :=
  { hExp := g.hExp, subExp := g.subExp, width := g.width, nLevels := g.nLevels, theta := g.theta,
    nBins := g.nBins }

/-- **The check of Proposition 8.32** on the first squares `k₀ ≤ k < k₁` of `g`: `true` only if the
cells with these first squares, one pair of squares per class of Proposition 8.32 taken with the
size of its class (paper:2338, :2391), all levels and all bins, form a family of admissible cells
in the sense of `TSPConstant.MCell` whose sum (8.23) is at least `b`, at the constants `κ` and `c`
and with directed rounding. Its meaning is fixed by `TSPConstant.MCells_of_ranges`. -/
def range {α : Type} [DirArith α] (κ c : α) (g : MbarGrid) (k₀ k₁ : Nat) (b : α) : Bool :=
  let v := rangeVal κ c (cfgOf g) k₀ k₁
  v.2 && Elem.leC b v.1

/-- The monomorphic check that a shard evaluates: `range` in `Fix 64` at `κ₀`, `c₀`. -/
def rangeFix64 (g : MbarGrid) (k₀ k₁ : Nat) (b : Fix 64) : Bool :=
  range kappa0Fix64 c0Fix64 g k₀ k₁ b

/-- The bound that `rangeFix64 g k₀ k₁` compares with `b`, with its flag: a shard with this bound
(or a smaller one) passes when the flag is `true`. Precompiled, for the shard generator. -/
def rangeValFix64 (g : MbarGrid) (k₀ k₁ : Nat) : Fix 64 × Bool :=
  rangeVal kappa0Fix64 c0Fix64 (cfgOf g) k₀ k₁

end Mbar

end TSPCheck
