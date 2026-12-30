/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Exp

/-!
# Gap term, far and bonus tables: Poisson bounds

Lean version of `pois_up`, `dpois_lo`, `pge_lo` of `gap2/verified_proto/vp_tables.py` (with the
series refinement of `pge_lo` for `A < 1`, 25 terms as in Python), over any `DirArith` instance; soundness in
`TSPConstantL2/Gap2Cert/PoisSound.lean`. With `Q(k, A) = P(Poisson(A) + k ≤ 2)`:

* `qUp A k ≥ Q(k, A')` for every `A' ≥ A` (`e^{-A}(1 + A + A²/2)`, `e^{-A}(1 + A)`, `e^{-A}`, `0`);
* `dqLo A k ≤ dQ_k(A) = P(Poisson(A) = 2 - k)`;
* `pgeLo A k ≤ P(Poisson(A') + k ≥ 3)` for every `A' ≥ A`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- Upper bounds of `Σ_{j ≤ 2 - k} A^j/j!` (`k = 0, 1, 2`). -/
def polyHi (a : α × Bool) : Nat → α × Bool
  | 0 => addHi (addHi (cUp 1 0) a) (mulHi (cUp 1 1) (mulHi a a))
  | 1 => addHi (cUp 1 0) a
  | _ => cUp 1 0

/-- `pois_up`. -/
def qUp (A : α) (k : Nat) : α × Bool :=
  if k < 3 then minHi (mulHi (expNegHi (chk A)) (polyHi (chk A) k)) (cUp 1 0) else zHi

/-- Lower bounds of `A^{2-k}/(2-k)!` (`k = 0, 1, 2`). -/
def monoLo (a : α × Bool) : Nat → α × Bool
  | 0 => mulLo (cDn 1 1) (mulLo a a)
  | 1 => a
  | _ => cDn 1 0

/-- `dpois_lo`. -/
def dqLo (A : α) (k : Nat) : α × Bool :=
  if k < 3 then maxLo (mulLo (expNegLo (chk A)) (monoLo (chk A) k)) zLo else zLo

/-- Lower bound of `A^m/m!` from a lower bound `a` of `A ≥ 0` (`m` steps `t ↦ t A/j`). -/
def powFacLo (a : α × Bool) : Nat → α × Bool
  | 0 => cDn 1 0
  | j + 1 => divLo (mulLo (powFacLo a j) a) (cUp ((j + 1 : Nat) : Int) 0)

/-- Lower bound of `Σ_{i<n} A^{j+i}/(j+i)!` from a lower bound `t` of `A^j/j!` (next term
`t A/(j+1)`); a term whose flag is cleared ends the sum, since the rest is `≥ 0`. -/
def serLo (a : α × Bool) : Nat → Nat → α × Bool → α × Bool
  | _, 0, _ => zLo
  | j, n + 1, t =>
    if t.2 then addLo t (serLo a (j + 1) n (divLo (mulLo t a) (cUp ((j + 1 : Nat) : Int) 0)))
    else zLo

/-- The series bound of `pge_lo`: `e^{-A} Σ_{j=m}^{m+24} A^j/j!` with `m = 3 - k`, a lower bound
of `P(Poisson(A) ≥ m)` (the dropped terms are `≥ 0`). -/
def pgeSer (A : α) (k : Nat) : α × Bool :=
  mulLo (expNegLo (chk A)) (serLo (chk A) (3 - k) 25 (powFacLo (chk A) (3 - k)))

/-- `1 - qUp A k`, at least `0`. -/
def pgeBase (A : α) (k : Nat) : α × Bool := maxLo (subLo (cDn 1 0) (qUp A k)) zLo

/-- `pge_lo`: `1 - qUp A k` (at least `0`), and for `A < 1` the larger of this and the series
bound `pgeSer` (`1 - qUp` loses all digits for small `A`); `1` for `k ≥ 3`. -/
def pgeLo (A : α) (k : Nat) : α × Bool :=
  if k < 3 then
    (if leC (ofDyadicUp 1 0) A then pgeBase A k else maxLo (pgeBase A k) (pgeSer A k))
  else cDn 1 0

end Gap2

end TSPCheckL2
