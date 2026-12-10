/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.Classes

/-!
# Cost tables

Owned by WP-U5 (BLUEPRINT.md Sections 2.5 and 4.3): the table of the cost bound κ̄ of
Definition 9.5 (`ub:def:kappa`, paper:3230-3239),

  `κ̄(k; a_1..a_k; b, b') = Σ_{i, u, v} (∏_l ω_{a_l, i_l}) / m² ·
    √((Σ_l μ_{a_l, i_l})² + Σ_l σ²_{a_l, i_l} + (c_{b,u} - c_{b',v})² + τ_b² + τ_{b'}²)`,

as upper bounds at the scale `S`. Every square root is an integer square root rounded up,
proposed by `Float` and confirmed by two integer tests (arch_certificates.md:136); the weighted
sum is exact (`Nat`), and one division rounds it up at the end. For classes of equal width the
height part depends only on `|b - b'|`, so a row of the table holds the `N_y` values for
`δ = |b - b'| = 0, …, N_y - 1`.

* `isqrtUp n`: a natural number `r` with `n ≤ r²`.
* `kSum`: the weighted sum over the sub-class tuples of a list of gap classes, by recursion over
  the list (`TSPConstant.kappaBar` sums over all tuples `i : (l : Fin k) → Fin (nSub (gs l))`).
* `costRow cd Ng Ny m k g`: the row of the gap classes `digitsOf Ng k g` (the base-`N_g` digits
  of `g`, least significant first); `costTable`: all rows of the spans `k ≤ w`.

The table is built inside `TSPCheck.Upper.certify`, not as a closed constant (precompiled modules
evaluate closed constants at import, `bench_upper.md:115`). Soundness:
`TSPConstant/Upper/TablesSound.lean`.
-/

namespace TSPCheck.Upper

/-- `⌈√n⌉`, exact: `Nat.sqrt n` when `n` is a square, else its successor. -/
def ceilSqrt (n : Nat) : Nat :=
  if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1

/-- An integer square root rounded up, `isqrtUp n = ⌈√n⌉`. The candidate `⌊√n⌋` comes from
`Float` (through `UInt64.toFloat`, which is exact up to rounding for `n < 2^64`); two integer
tests accept it or its successor when that number is `⌈√n⌉`, and the exact `ceilSqrt n` gives the
result when the tests fail. So the value does not depend on the candidate
(`TSPConstant.WP_U5.isqrtUp_eq_ceilSqrt`), and a `native_decide` of a check that uses `isqrtUp`
does not rely on the `Float` arithmetic of the processor (review of WP-U5, finding 1). -/
def isqrtUp (n : Nat) : Nat :=
  let f := (Float.sqrt n.toUInt64.toFloat).toUInt64.toNat
  if n ≤ f * f then
    (if f = 0 ∨ (f - 1) * (f - 1) < n then f else ceilSqrt n)
  else if n ≤ (f + 1) * (f + 1) then f + 1 else ceilSqrt n

/-- `|a - b|` for natural numbers. -/
@[inline] def absDiff (a b : Nat) : Nat := if b ≤ a then a - b else b - a

/-- `acc + Σ_{v < n} rr[|x - v|]`. -/
def innerV (rr : Array Nat) (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => innerV rr x n (acc + rr.getD (absDiff x n) 0)

/-- `acc + Σ_{u < n} Σ_{v < m} rr[|δ m + u - v|]`. -/
def innerU (rr : Array Nat) (m δ : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => innerU rr m δ n (innerV rr (δ * m + n) m acc)

/-- `Σ_{u < m} Σ_{v < m} rr[|δ m + u - v|]`: the sum over the height sub-classes `u` of `b` and
`v` of `b'` for `|b - b'| = δ`, where `rr[n]` bounds the square root for the index difference `n`. -/
def innerSum (rr : Array Nat) (m δ : Nat) : Nat := innerU rr m δ m 0

/-- The square roots `isqrtUp (A + hU[n])` for `n < N`. -/
def rrOf (hU : Array Nat) (N A : Nat) : Array Nat :=
  (Array.range N).map fun n => isqrtUp (A + hU.getD n 0)

/-- `acc[δ] := acc[δ] + w · innerSum rr m δ` for `δ < n`. -/
def leafAdd (rr : Array Nat) (m w : Nat) : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | n + 1, acc => leafAdd rr m w n (acc.set! n (acc.getD n 0 + w * innerSum rr m n))

/-- The weighted sum over the sub-class tuples of the gap classes `gs`: starting from the partial
sums `mu` (means), `var` (variances) and the weight `w`, it adds to `acc[δ]`, for every tuple,
`w ∏ wN · innerSum (rrOf …) m δ`. -/
def kSum (cd : ClassData) (Ny m : Nat) : List Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | [], mu, var, w, acc => leafAdd (rrOf cd.hU (Ny * m) (mu * mu + var)) m w Ny acc
  | g :: gs, mu, var, w, acc =>
    Nat.fold (cd.nS.getD g 0) (fun i _ acc =>
      kSum cd Ny m gs (mu + (cd.mu.getD g #[]).getD i 0) (var + (cd.var.getD g #[]).getD i 0)
        (w * (cd.wN.getD g #[]).getD i 0) acc) acc

/-- The `k` digits of `g` in base `Ng`, least significant first. -/
def digitsOf (Ng : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, g => (g % Ng) :: digitsOf Ng k (g / Ng)

/-- The row of the table for the span `k` and the gap classes `digitsOf Ng k g`: entry `δ` is
`⌈kSum[δ] / (∏ wD · m²)⌉`, an upper bound of `S κ̄` for every pair of height classes with
`|b - b'| = δ`. -/
def costRow (cd : ClassData) (Ng Ny m k g : Nat) : Array Nat :=
  let ds := digitsOf Ng k g
  let acc := kSum cd Ny m ds 0 0 1 (Array.replicate Ny 0)
  let D := (ds.map fun a => cd.wD.getD a 0).foldl (· * ·) 1 * (m * m)
  acc.map fun x => ceilDivN x D

/-- All rows: `costTable cd w Ng Ny m [k][g] = costRow cd Ng Ny m k g` for `k ≤ w`, `g < Ng^k`. -/
def costTable (cd : ClassData) (w Ng Ny m : Nat) : Array (Array (Array Nat)) :=
  (Array.range (w + 1)).map fun k => (Array.range (Ng ^ k)).map fun g => costRow cd Ng Ny m k g

end TSPCheck.Upper
