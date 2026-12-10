/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Basic

/-!
# The logarithm of a rational number

Helper module of WP-N2a (BLUEPRINT.md Section 4.2): enclosures of `log (p/q)` for natural numbers
`p, q > 0`, which the upper bound needs for the class data `q_a = -log(1 - a/N_g)/h`
(`arch_certificates.md` Section 4, `TSPCheck/Upper/Tables.lean`).

The integer `k` with `p/q = 2^k · a/b` and `2/3 ≤ a/b ≤ 4/3` comes from `Nat.log2` and one
correction (`logReduce`). Then `log (p/q) = k log 2 + log (a/b)`, where `log (a/b) = L((a - b)/a)`
for `a ≥ b` and `log (a/b) = -L((b - a)/b)` for `a < b`, with `L(x) = -log(1 - x) = ∑_{i ≥ 1} x^i/i`
and `0 ≤ x ≤ 1/3`. The partial sum with the terms
`i ≤ 48` is evaluated by a Horner recursion and differs from `L(x)` by at most
`x^49 / (1 - x) ≤ 2^-77` (Mathlib's `Real.abs_log_sub_add_sum_range_le`). Finally
`log 2 = L(1/4) + L(1/3)`.

Soundness: `TSPConstant/Num/ElemSound/Log.lean`.
-/

namespace TSPCheck

namespace Elem

open DirArith

variable {α : Type} [DirArith α]

/-- Lower bounds along the Horner chain of `∑_{i<j} x^i / (i + 1)`: `logHornLo xl j b` performs
`H_i = 1/(i+1) + x H_{i+1}` for `i = j - 1, …, 0` from a lower bound `xl` of `x ≥ 0`. -/
def logHornLo (xl : α × Bool) : Nat → α × Bool → α × Bool
  | 0, b => b
  | j + 1, b => logHornLo xl j (addLo (divNatLo (cDn 1 0) (j + 1)) (mulLo xl b))

/-- Upper bounds along the same chain, from an upper bound `xh` of `x ≥ 0`. -/
def logHornHi (xh : α × Bool) : Nat → α × Bool → α × Bool
  | 0, b => b
  | j + 1, b => logHornHi xh j (addHi (divNatHi (cUp 1 0) (j + 1)) (mulHi xh b))

/-- Lower bound of `L(m/d) = -log(1 - m/d)` for `0 < d` and `3m ≤ d`. -/
def logOneSubLo (m d : Nat) : α × Bool :=
  let xl := divLo (cDn m 0) (cUp d 0)
  subLo (mulLo xl (logHornLo xl 48 zLo)) (cUp 1 77)

/-- Upper bound of `L(m/d) = -log(1 - m/d)` for `0 < d` and `3m ≤ d`. -/
def logOneSubHi (m d : Nat) : α × Bool :=
  let xh := divHi (cUp m 0) (cDn d 0)
  addHi (mulHi xh (logHornHi xh 48 zHi)) (cUp 1 77)

/-- Lower bound of `log 2 = L(1/4) + L(1/3)`. -/
def log2Lo : α × Bool := addLo (logOneSubLo 1 4) (logOneSubLo 1 3)

/-- Upper bound of `log 2 = L(1/4) + L(1/3)`. -/
def log2Hi : α × Bool := addHi (logOneSubHi 1 4) (logOneSubHi 1 3)

/-- The pair `(p 2^{max(-k,0)}, q 2^{max(k,0)})`, whose quotient is `(p/q) 2^-k`. -/
@[inline] def logScale (p q : Nat) (k : Int) : Nat × Nat := (p * 2 ^ (-k).toNat, q * 2 ^ k.toNat)

/-- The exponent `k` and the pair `(a, b) = logScale p q k`; for `p, q > 0` it satisfies
`2b ≤ 3a ≤ 4b`, which `logRatLo` and `logRatHi` test. -/
def logReduce (p q : Nat) : Int × Nat × Nat :=
  let k0 : Int := (Nat.log2 p : Int) - (Nat.log2 q : Int)
  let ab := logScale p q k0
  if 3 * ab.1 < 2 * ab.2 then (k0 - 1, logScale p q (k0 - 1))
  else if 4 * ab.2 < 3 * ab.1 then (k0 + 1, logScale p q (k0 + 1))
  else (k0, ab)

/-- `true` if the reduced pair satisfies `0 < b` and `2b ≤ 3a ≤ 4b`. -/
@[inline] def logOk (a b : Nat) : Bool := decide (0 < b) && decide (2 * b ≤ 3 * a) &&
  decide (3 * a ≤ 4 * b)

/-- **Lower bound of `log (p/q)`** for natural numbers `p, q > 0`. -/
def logRatLo (p q : Nat) : α × Bool :=
  let r := logReduce p q
  let a := r.2.1
  let b := r.2.2
  if decide (0 < p) && decide (0 < q) && logOk a b then
    let lz := if b ≤ a then logOneSubLo (a - b) a else negB (logOneSubHi (b - a) b)
    let lk := if 0 ≤ r.1 then mulLo (cDn r.1 0) log2Lo else negB (mulHi (cUp (-r.1) 0) log2Hi)
    addLo lk lz
  else (ofDyadicDn 0 0, false)

/-- **Upper bound of `log (p/q)`** for natural numbers `p, q > 0`. -/
def logRatHi (p q : Nat) : α × Bool :=
  let r := logReduce p q
  let a := r.2.1
  let b := r.2.2
  if decide (0 < p) && decide (0 < q) && logOk a b then
    let lz := if b ≤ a then logOneSubHi (a - b) a else negB (logOneSubLo (b - a) b)
    let lk := if 0 ≤ r.1 then mulHi (cUp r.1 0) log2Hi else negB (mulLo (cDn (-r.1) 0) log2Lo)
    addHi lk lz
  else (ofDyadicUp 0 0, false)

end Elem

end TSPCheck
