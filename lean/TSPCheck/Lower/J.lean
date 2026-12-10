/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Geom.Lens

/-!
# The check of `J` (Proposition 5.3)

Owned by WP-N4 (BLUEPRINT.md Sections 4.2 and 5.6): the check of the cell bound of
Proposition 5.3 (`prop:Jcells`, paper:672-702) on the grid `ρ_i = 6 i / M`, `σ_j = j / K`
(paper:1052), with directed rounding over every instance of `TSPCheck.DirArith`. A shard proves
`TSPCheck.J.rowsFix64 g i₀ i₁ ⟨m⟩ = true` by `native_decide` and imports only this module;
`TSPConstant.J_def_le_of_rows` (`TSPConstant/Cert/JSound.lean`) turns the shards of row ranges
that cover all rows into `J_def kappa0 c0 ≤ ∑ bounds + 10^-20`. The grid structure, the
signature of `J.rows` and the body of `J.rowsFix64` are frozen.

Rows and columns are numbered from `0`: row `i` is `6 i / M ≤ ρ ≤ 6 (i + 1) / M` and column `j`
is `j / K ≤ σ ≤ (j + 1) / K`. For a row the code computes, with the bounds `(v, ok)` of WP-N2a
(`TSPCheck/Elem/Basic.lean`):

1. the ends `ρ⁻ ≤ 6 i / M` and `ρ⁺ ≥ 6 (i + 1) / M`, the bounds `a⁻ ≤ a(ρ⁻)` and `a⁺ ≥ a(ρ⁺)`
   of `a(ρ) = (ρ - c)/κ`, and upper bounds of the weights `2πκ (ρ_i² - ρ_{i-1}²)` and
   `2π ((ρ_i³ - ρ_{i-1}³)/3 - c (ρ_i² - ρ_{i-1}²)/2)` of the proposition;
2. for every column (`cellHi`) the corner radii `s⁻ ≤ a⁻ j / K`, `s⁺ ≥ a⁺ (j + 1) / K`,
   `t⁻ ≤ a⁻ (K - j - 1) / K`, `t⁺ ≥ a⁺ (K - j) / K`, the lower bounds `lensLo s⁻ t⁻ ρ⁺` of
   `A₁₂`, `diffLo s⁻ t⁺ ρ⁻` of `A₁` and `diffLo t⁻ s⁺ ρ⁻` of `A₂` (WP-N3a,
   `TSPCheck/Geom/Lens.lean`), the limits `n₁ = 1` only when `ρ⁺ ≤ s⁻` is confirmed and
   `n₂ = 1` only when `ρ⁺ ≤ t⁻` is confirmed (else `2`), and the upper bound `Ḡ` of the sum
   (5.1) at these numbers (`gHi`);
3. the row bound `w₁ Θ⁺ + w₂ (∑_j Ḡ_j) / K` with `Θ⁺ ≥ Θ(a⁻)` (WP-N2a's `thetaHi`).

The sum (5.1) for `n₁, n₂ ∈ {1, 2}` is `e^{-(A₁ + A₂ + A₁₂)}` times a polynomial in the three
areas with nonnegative coefficients (`polyHi`); the code takes the scaled upper bound of the
exponential (`expNegScHi`), multiplies by the rounded-up polynomial, divides by the scale `2^k`
and caps the result at `1`. The paper's program sets an indicator only when the rounded-down
`s⁻` exceeds `ρ_i` (paper:1052-1054); here `ρ⁺ ≤ s⁻` suffices, because the frozen `GJ` takes the
limit `1` exactly when `ρ ≤ s`.

The code is total and imports only core Lean. Its soundness is proved in
`TSPConstant/Cert/JSound.lean` for every model `TSPConstant.DirArithModel`.
-/

namespace TSPCheck

/-- Grid of Proposition 5.3: `M` rows `ρ_i = 6 i / M` of `ρ ∈ [0, 6]` and `K` columns
`σ_j = j / K` of `σ ∈ [0, 1]`; the paper's grid has `M = 3 · 2^17` and `K = 2^18` (paper:1052). -/
structure JGrid where
  M : Nat
  K : Nat
  deriving Repr, DecidableEq

namespace J

open DirArith Elem

section Code

variable {α : Type} [DirArith α]

/-- Upper bound of the polynomial `P` with `G = e^{-(x + y + z)} P` for the sum (5.1) with the
limits `n₁ = 1` (`one1`) or `2` and `n₂ = 1` (`one2`) or `2`, at the point of the bounds `z` of
`A₁₂`, `x` of `A₁` and `y` of `A₂`: `(1 + x)(1 + y) + z`, `(1 + x)(1 + y + y²/2) + z (1 + y)`,
`(1 + x + x²/2)(1 + y) + z (1 + x)` and
`(1 + x + x²/2)(1 + y + y²/2) + z (1 + x)(1 + y) + z²/2`. -/
def polyHi (z x y : α × Bool) (one1 one2 : Bool) : α × Bool :=
  let x1 := addHi (cUp 1 0) x
  let y1 := addHi (cUp 1 0) y
  if one1 then
    if one2 then addHi (mulHi x1 y1) z
    else
      let y2 := addHi y1 (mulHi (mulHi y y) (cUp 1 1))
      addHi (mulHi x1 y2) (mulHi z y1)
  else
    let x2 := addHi x1 (mulHi (mulHi x x) (cUp 1 1))
    if one2 then addHi (mulHi x2 y1) (mulHi z x1)
    else
      let y2 := addHi y1 (mulHi (mulHi y y) (cUp 1 1))
      addHi (addHi (mulHi x2 y2) (mulHi z (mulHi x1 y1))) (mulHi (mulHi z z) (cUp 1 1))

/-- **Upper bound of the sum (5.1)** at the point of the nonnegative lower bounds `z` of `A₁₂`,
`x` of `A₁` and `y` of `A₂` (paper:596-599), with the limits of `polyHi`: the scaled upper
bound `2^k e^{-(x + y + z)} ≤ e` times the rounded-up polynomial, divided by `2^k` and capped at
`1`. When the flags or the signs of the three bounds are not confirmed, the bound is `1`. -/
def gHi (z x y : α × Bool) (one1 one2 : Bool) : α × Bool :=
  let ok := z.2 && x.2 && y.2 && nonneg z.1 && nonneg x.1 && nonneg y.1
  let e := expNegScHi (addLo (addLo x y) z)
  let v := divHi (mulHi e.1 (polyHi z x y one1 one2)) (cDn ((2 ^ e.2 : Nat) : Int) 0)
  minHi (withFlag ok v) (cUp 1 0)

/-- **The bound `Ḡ` of the cell in column `jj`** of a row of Proposition 5.3 (paper:677-683), from
the bounds `a0 ≤ a(ρ_{i-1})`, `a1 ≥ a(ρ_i)`, `r0 ≤ ρ_{i-1}`, `r1 ≥ ρ_i` of the row and the number
`K` of columns: the corner radii, the lower bounds of the three areas and the limits as in the
module docstring. -/
def cellHi (a0 a1 r0 r1 : α × Bool) (K jj : Nat) : α × Bool :=
  let sl := mulLo a0 (divNatLo (cDn (jj : Int) 0) K)
  let sh := mulHi a1 (divNatHi (cUp ((jj + 1 : Nat) : Int) 0) K)
  let tl := mulLo a0 (divNatLo (cDn ((K - jj - 1 : Nat) : Int) 0) K)
  let th := mulHi a1 (divNatHi (cUp ((K - jj : Nat) : Int) 0) K)
  let one1 := sl.2 && r1.2 && leC r1.1 sl.1
  let one2 := tl.2 && r1.2 && leC r1.1 tl.1
  gHi (Lens.lensLo sl tl r1) (Lens.diffLo sl th r0) (Lens.diffLo tl sh r0) one1 one2

/-- **The bound of row `ii`** in Proposition 5.3, at the constants `κ` and `c`:
`2πκ (ρ_i² - ρ_{i-1}²) Θ(a(ρ_{i-1})) + 2π ((ρ_i³ - ρ_{i-1}³)/3 - c (ρ_i² - ρ_{i-1}²)/2) ·
∑_j (σ_j - σ_{j-1}) Ḡ_ij` with every number rounded upward. -/
def rowHi (κ c : α) (g : JGrid) (ii : Nat) : α × Bool :=
  let r0 := divNatLo (cDn ((6 * ii : Nat) : Int) 0) g.M
  let r1 := divNatHi (cUp ((6 * (ii + 1) : Nat) : Int) 0) g.M
  let k := chk κ
  let mc := negB (chk c)
  let a0 := divLo (addLo r0 mc) k
  let a1 := divHi (addHi r1 mc) k
  let sq := subHi (mulHi r1 r1) (mulLo r0 r0)
  let cu := subHi (mulHi r1 (mulHi r1 r1)) (mulLo r0 (mulLo r0 r0))
  let tp := mulHi (cUp 2 0) piHi
  let w1 := mulHi (mulHi tp k) sq
  let w2 := mulHi tp (addHi (divNatHi cu 3) (mulHi (mulHi mc sq) (cUp 1 1)))
  let gs := sumUp (fun jj => cellHi a0 a1 r0 r1 g.K jj) 0 g.K
  addHi (mulHi w1 (thetaHi a0)) (mulHi w2 (mulHi gs (divNatHi (cUp 1 0) g.K)))

/-- The bound of the rows `i₀ ≤ i < i₁`: the row bounds summed with upward rounding. -/
def rowsVal (κ c : α) (g : JGrid) (i₀ i₁ : Nat) : α × Bool :=
  sumUp (rowHi κ c g) i₀ (i₁ - i₀)

end Code

/-- **The check of Proposition 5.3** on the rows `i₀ ≤ i < i₁` of `g` (0-based: row `i` is
`6 i / M ≤ ρ ≤ 6 (i + 1) / M`, with all `K` columns): `true` only if the part of the sum of
Proposition 5.3 from these rows, at the constants `κ` and `c` and with directed rounding, is at
most `b`. The term `10^-20` of the part `ρ > 6` is not included. It returns `false` when
`g.M = 0` or `g.K = 0`, because a row without columns bounds nothing (REVIEW_1.md finding 7).
Its meaning is fixed by `TSPConstant.J_def_le_of_rows`. -/
def rows {α : Type} [DirArith α] (κ c : α) (g : JGrid) (i₀ i₁ : Nat) (b : α) : Bool :=
  let v := rowsVal κ c g i₀ i₁
  decide (0 < g.M) && decide (0 < g.K) && v.2 && leC v.1 b

/-- The monomorphic check that a shard evaluates: `rows` in `Fix 64` at `κ₀`, `c₀`. Defined in this
precompiled module, so that `native_decide` runs its native code. -/
def rowsFix64 (g : JGrid) (i₀ i₁ : Nat) (b : Fix 64) : Bool :=
  rows kappa0Fix64 c0Fix64 g i₀ i₁ b

/-- The bound that `rowsFix64 g i₀ i₁` compares with `b`, with its flag: a shard with this bound
(or a larger one) passes when the flag is `true`. Precompiled, for the shard generator. -/
def rowsValFix64 (g : JGrid) (i₀ i₁ : Nat) : Fix 64 × Bool :=
  rowsVal kappa0Fix64 c0Fix64 g i₀ i₁

end J

end TSPCheck
