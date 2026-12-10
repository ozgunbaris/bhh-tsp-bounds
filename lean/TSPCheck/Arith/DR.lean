/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/

/-!
# Directed rounding

Frozen class of the checker library (BLUEPRINT.md Sections 2.4 and 5.6, BC:23-36): operations that
round down (`Dn`) or up (`Up`), an exact negation, a comparison and a finiteness test. The real
interpretation and the rounding lemmas are the class `TSPConstant.DirArithModel` of
`TSPConstant/Num/Model.lean`. The operations are those of the directed rounding of Section 7 of
the paper, paragraph "Arithmetic" (paper:1016-1027).

`TSPCheck` imports only core Lean and is compiled with `precompileModules = true`; its code is
total (no `partial`, `unsafe`, `@[implemented_by]`, `@[extern]`, `while` or `repeat`), so that the
soundness proofs can unfold it.
-/

namespace TSPCheck

/-- Operations rounded down (`Dn`) or up (`Up`); `neg` is exact. `ofDyadicDn m k` and
`ofDyadicUp m k` enclose `m / 2^k`. -/
class DirArith (α : Type) where
  ofDyadicDn : Int → Nat → α
  ofDyadicUp : Int → Nat → α
  neg : α → α
  addDn : α → α → α
  addUp : α → α → α
  mulDn : α → α → α
  mulUp : α → α → α
  divDn : α → α → α
  divUp : α → α → α
  sqrtDn : α → α
  sqrtUp : α → α
  le : α → α → Bool
  isFin : α → Bool

end TSPCheck
