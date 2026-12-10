/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.FloatDir

/-!
# A faster `Float` instance of directed rounding

Helper module of package WP-N11b (finding 1 of the review of WP-N11): the instance
`FloatDir.instFast` of `TSPCheck.DirArith Float` has the same operations as `instDirArithFloat`
of WP-N11, except that `ofDyadicDn m k` and `ofDyadicUp m k` take a fast path when
`0 < |m| < 2^53` and `k ≤ 1022`. On this path the double `m / 2^k` is exact and is built from its
bit pattern with `UInt64` operations, whereas the general code of WP-N11 computes the same pattern
with `Nat` shifts and with the literals `2^52` and `2^53`, which compiled code rebuilds from
decimal strings on every call. A profile of `J.rowsFloat` and `T.rangeValFloat` in native code
(WP-N11b record, section "Profile") attributed about 55 to 60 percent of the time to these two
functions. The values are the same on every input: `TSPConstant/Num/FloatModel/Fast.lean` proves
`ofDyadicDnF = ofDyadicDn` and `ofDyadicUpF = ofDyadicUp`, hence `instFast = instDirArithFloat`,
so every soundness theorem of the `Float` checks applies to the checks at `instFast` unchanged.
-/

namespace TSPCheck

namespace FloatDir

/-- The double `n / 2^k` from its bit pattern, computed with `UInt64` shifts: the same pattern as
`dyExact n k` when `0 < n < 2^53` and `k ≤ 1022`. -/
@[inline] def dyExactF (n k : Nat) : Float :=
  let l := n.log2
  Float.ofBits ((l + 1023 - k).toUInt64 <<< 52 +
    ((n.toUInt64 <<< (52 - l).toUInt64) - 0x10000000000000))

/-- `ofDyadicDn` with a fast path for `0 < |m| < 2^53` and `k ≤ 1022`, where the double
`m / 2^k` is exact. -/
def ofDyadicDnF (m : Int) (k : Nat) : Float :=
  if 0 < m then
    if m.toNat >>> 53 == 0 && k ≤ 1022 then dyExactF m.toNat k else ofDyadicDn m k
  else if m == 0 then zero
  else if (-m).toNat >>> 53 == 0 && k ≤ 1022 then -(dyExactF (-m).toNat k)
  else ofDyadicDn m k

/-- `ofDyadicUp` with a fast path for `0 < |m| < 2^53` and `k ≤ 1022`, where the double
`m / 2^k` is exact. -/
def ofDyadicUpF (m : Int) (k : Nat) : Float :=
  if 0 < m then
    if m.toNat >>> 53 == 0 && k ≤ 1022 then dyExactF m.toNat k else ofDyadicUp m k
  else if m == 0 then zero
  else if (-m).toNat >>> 53 == 0 && k ≤ 1022 then -(dyExactF (-m).toNat k)
  else ofDyadicUp m k

/-- Directed rounding on `Float` with the fast conversions `ofDyadicDnF` and `ofDyadicUpF`; equal
to `instDirArithFloat` (`TSPConstant.WP_N11b.instFast_eq`). A definition, not an instance, so
that instance search keeps finding `instDirArithFloat`; a checker passes it explicitly. -/
@[inline, instance_reducible] def instFast : DirArith Float where
  ofDyadicDn := ofDyadicDnF
  ofDyadicUp := ofDyadicUpF
  neg := Float.neg
  addDn := addDn
  addUp := addUp
  mulDn := mulDn
  mulUp := mulUp
  divDn := divDn
  divUp := divUp
  sqrtDn := sqrtDn
  sqrtUp := sqrtUp
  le := le
  isFin := isFin

/-- `κ₀ = 607985949695017 / 2^50` as a double, exact (the double nearest 0.54, paper:1030): the
value of WP-N11's `kappa0Float`, defined here so that the fast checks do not import
`TSPCheck/Arith/FloatDir/Lower.lean`, which imports all seven lower checkers. -/
def kappa0Fast : Float := Float.ofBits 0x3FE147AE147AE148

/-- `c₀ = -5764607523034235 / 2^56` as a double, exact (the double nearest -0.08): the value of
WP-N11's `c0Float`. -/
def c0Fast : Float := Float.ofBits 0xBFB47AE147AE147B

end FloatDir

end TSPCheck
