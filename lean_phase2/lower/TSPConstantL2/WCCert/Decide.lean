/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.WC.Fast

/-!
# Finite facts of the W_C checker on `Fin 4` (by `decide`)

The index functions of `TSPCheckL2.WC` (`farOf`, `share2`, `isPartner`, `rest2`, the list of the
points `p ≠ x` of `cHat`, `combos`, `tIdx`) on the four points `0 = o`, `1 = e₁`, `2 = v`, `3 = z`,
stated without Mathlib (this module imports only the checker), so that the kernel evaluations of
`decide` run without the memory of the Mathlib imports.

`farF f₂ f₃` is the farthest-point map with `f(o) = e₁`, `f(e₁) = o`, `f(v) = f₂`, `f(z) = f₃`;
`vcode`, `zcode` give the indices `fv`, `fz` of the checker.
-/

namespace TSPConstantL2.WCCert

open TSPCheckL2.WC

/-- The farthest points of `o, e₁, v, z` for `f(v) = f₂`, `f(z) = f₃`. -/
def farF (f2 f3 : Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => f2
  | ⟨_, _⟩ => f3

theorem farF_zero (f2 f3 : Fin 4) : farF f2 f3 0 = 1 := rfl
theorem farF_one (f2 f3 : Fin 4) : farF f2 f3 1 = 0 := rfl
theorem farF_two (f2 f3 : Fin 4) : farF f2 f3 2 = f2 := rfl
theorem farF_three (f2 f3 : Fin 4) : farF f2 f3 3 = f3 := rfl

/-- The index `fv` of `f(v) = f₂` (`o, e₁, z` are `0, 1, 2`). -/
def vcode (f2 : Fin 4) : Nat := if f2 = 0 then 0 else if f2 = 1 then 1 else 2

/-- The index `fz` of `f(z) = f₃` (`o, e₁, v` are `0, 1, 2`). -/
def zcode (f3 : Fin 4) : Nat := if f3 = 0 then 0 else if f3 = 1 then 1 else 2

theorem farOf_eq : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → ∀ y : Fin 4,
    farOf (vcode f2) (zcode f3) y.val = (farF f2 f3 y).val := by
  decide

theorem share2_le (fv fz a b : Nat) : share2 fv fz a b ≤ 2 := by
  unfold share2
  split <;> split <;> omega

/-- A flagged partner `p'` of `p` at `y` (with `q` the fourth point) has `f(y) ∉ {p, p'}`, or two
points `a ≠ b` other than `q` have `f(a) = f(b) = q`. -/
theorem partner_bridge : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 →
    ∀ y p p' q : Fin 4, y ≠ p → y ≠ p' → p ≠ p' →
    q ≠ y → q ≠ p → q ≠ p' → isPartner (vcode f2) (zcode f3) y.val p.val p'.val = true →
    (p ≠ farF f2 f3 y ∧ p' ≠ farF f2 f3 y) ∨
      ∃ a b : Fin 4, a ≠ q ∧ b ≠ q ∧ a ≠ b ∧ farF f2 f3 a = q ∧ farF f2 f3 b = q := by
  decide

/-- The fourth point: for distinct `y, p, p'` there is `q` with `{y, p, p', q} = Fin 4`. -/
theorem fourth : ∀ y p p' : Fin 4, y ≠ p → y ≠ p' → p ≠ p' →
    ∃ q : Fin 4, q ≠ y ∧ q ≠ p ∧ q ≠ p' ∧ ∀ t : Fin 4, t ≠ q → t = y ∨ t = p ∨ t = p' := by
  decide

theorem rest2_spec : ∀ y p : Fin 4, y ≠ p → ∃ r1 r2 : Fin 4,
    rest2 y.val p.val = (r1.val, r2.val) ∧ r1 ≠ y ∧ r1 ≠ p ∧ r2 ≠ y ∧ r2 ≠ p ∧ r1 ≠ r2 := by
  decide

/-- The three points `p ≠ y` of `cHat`. -/
theorem cps_spec : ∀ y : Fin 4, ∃ p0 p1 p2 : Fin 4,
    ([0, 1, 2, 3].filter fun t => t != y.val).headD 0 = p0.val ∧
    ([0, 1, 2, 3].filter fun t => t != y.val).getD 1 0 = p1.val ∧
    ([0, 1, 2, 3].filter fun t => t != y.val).getD 2 0 = p2.val ∧
    p0 ≠ y ∧ p1 ≠ y ∧ p2 ≠ y := by
  decide

theorem tIdx_lt (fv fz : Nat) : tIdx fv fz < 4 := by
  unfold tIdx; split <;> split <;> omega

theorem mem_combos : ∀ f2 f3 : Fin 4, f2 ≠ 2 → f3 ≠ 3 → (vcode f2, zcode f3) ∈ combos := by
  decide

theorem pid_lt : ∀ i j : Fin 4, pid i.val j.val < 6 := by
  decide

end TSPConstantL2.WCCert
