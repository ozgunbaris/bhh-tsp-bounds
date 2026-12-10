/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.DR

/-!
# Fixed point on `Int`

The first instance of `DirArith` (BLUEPRINT.md Section 2.4, BC:38-61): `Fix p` is the number
`m / 2^p`. Addition is exact, Euclidean division by a positive divisor rounds down and
`-((-a) / d)` rounds up. The structure `Fix` is frozen; the instance belongs to WP-N1, whose
`TSPConstant/Num/FixSound.lean` proves its rounding lemmas.
-/

namespace TSPCheck

/-- Fixed point: the number `m / 2^p`. -/
structure Fix (p : Nat) where
  m : Int
  deriving Repr, DecidableEq, Inhabited

/-- Ceiling division by a positive natural number (`Int` division is Euclidean). -/
def cdivNat (a : Int) (d : Nat) : Int := -((-a) / (d : Int))

instance (p : Nat) : DirArith (Fix p) where
  ofDyadicDn m k := ⟨(m * 2 ^ p) / ((2 : Int) ^ k)⟩
  ofDyadicUp m k := ⟨cdivNat (m * 2 ^ p) (2 ^ k)⟩
  neg a := ⟨-a.m⟩
  addDn a b := ⟨a.m + b.m⟩
  addUp a b := ⟨a.m + b.m⟩
  mulDn a b := ⟨(a.m * b.m) / ((2 : Int) ^ p)⟩
  mulUp a b := ⟨cdivNat (a.m * b.m) (2 ^ p)⟩
  divDn a b := ⟨(a.m * 2 ^ p) / b.m⟩
  divUp a b := ⟨-((-(a.m * 2 ^ p)) / b.m)⟩
  sqrtDn a := ⟨Int.ofNat (Nat.sqrt (a.m.toNat * 2 ^ p))⟩
  sqrtUp a :=
    let n := a.m.toNat * 2 ^ p
    let r := Nat.sqrt n
    ⟨Int.ofNat (if r * r = n then r else r + 1)⟩
  le a b := decide (a.m ≤ b.m)
  isFin _ := true

end TSPCheck
