/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.Fix

/-!
# Constants of the lower-bound checks

Frozen constants (BLUEPRINT.md Sections 2.4 and 5.6): `κ₀ = 607985949695017/2^50` and
`c₀ = -5764607523034235/2^56` (the doubles nearest to `0.54` and `-0.08`, paper:1030) are dyadic and
exact in `Fix 64`. The monomorphic checkers `<term>.<check>Fix64` of `TSPCheck/Lower/*` evaluate
the generic checkers at these two numbers, and the soundness theorems of `TSPConstant/Cert/*`
need `val kappa0Fix64 = kappa0` and `val c0Fix64 = c0`.

The module belongs to WP-N4, which may add shared code of the lower-bound checks here.
-/

namespace TSPCheck

/-- `κ₀ = 607985949695017 / 2^50` in `Fix 64`, exact: `607985949695017 · 2^14 / 2^64`. -/
def kappa0Fix64 : Fix 64 := ⟨607985949695017 * 2 ^ 14⟩

/-- `c₀ = -5764607523034235 / 2^56` in `Fix 64`, exact: `-5764607523034235 · 2^8 / 2^64`. -/
def c0Fix64 : Fix 64 := ⟨-5764607523034235 * 2 ^ 8⟩

end TSPCheck
