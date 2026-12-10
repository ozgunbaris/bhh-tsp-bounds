/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Ring

/-!
# Free areas

Owned by WP-N6 (BLUEPRINT.md Section 4.2): the ring sums of Lemma 8.10 (`lem:free`,
paper:1449-1462) and Lemma 8.16(b) (`lem:ringshift`, paper:1782-1806), with directed rounding over
every instance of `TSPCheck.DirArith`.

`ringLoop` cuts the ring `start < |q - v| ≤ cap` into `n` rings with the edges
`start + m · step` (rounded down, the last edge is `cap`) and adds, for each ring
`prev < |q - v| ≤ nxt`, WP-N3b's ring bound `Ring.stripRingLo prev nxt x1 x2 l1 l2 om`, that is
`½ (nxt² - prev²) θ` with `θ` a lower bound of `2π - Ω(ψ̄(prev; ℓ₁, x₁), ψ̄(prev; ℓ₂, x₂), ω̄)`,
when it is confirmed positive. A ring whose edges are not confirmed increasing, or whose inner radius is
not confirmed positive (the convention `ψ(0; ℓ, b) = π` of Lemma 8.10), adds nothing.

* `freeLo x1 x2 l1 l2 om cap n` is the bound of Lemma 8.10 for the disk `B(v, cap)` outside
  `B(v₁, x₁) ∪ B(v₂, x₂)`: `n` rings from `ρ₀ = max (x₁ - λ̄₁, x₂ - λ̄₂, 0)` to `cap`. Any `ρ₀`
  gives a valid bound; this choice loses no area (paper:1525-1526).
* `shiftLo x1 x2 l1 l2 om lo hi n` is the bound of Lemma 8.16(b): `n` rings from `lo` to `hi`;
  the soundness theorem bounds the area of every shifted ring `lo + σ < |q - v| ≤ hi + σ`,
  `σ ≥ 0`, outside the two disks.

The code is total and imports only core Lean; its soundness is in `TSPConstant/Geom/FreeArea.lean`.
-/

namespace TSPCheck

namespace FreeArea

open DirArith

variable {α : Type} [DirArith α]

/-- The larger of two machine numbers. -/
@[inline] def maxM (x y : α) : α := if Elem.leC x y then y else x

/-- The `(m + 1)`-th edge `start + (m + 1) · step`, rounded down and at most `cap`; the last edge
(`n = 0` rings after it) is `cap`. -/
@[inline] def nextEdge (start step cap : α) (n m : Nat) : α :=
  let t := Elem.addLo (Elem.chk start)
    (Elem.mulLo (Elem.cDn ((m + 1 : Nat) : Int) 0) (Elem.chk step))
  if n = 0 then cap else if t.2 && Elem.leC t.1 cap then t.1 else cap

/-- `acc + r` rounded down when `r` is confirmed positive, else `acc`. -/
@[inline] def addPos (acc r : α × Bool) : α × Bool :=
  if r.2 && Elem.pos r.1 then Elem.addLo acc r else acc

/-- **The ring loop**: `n` more rings from the inner edge `prev`, the next ring ending at
`nextEdge start step cap n m`; the confirmed positive ring bounds are added to `acc` with
downward rounding. -/
def ringLoop (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (start step cap : α) :
    Nat → Nat → α → α × Bool → α × Bool
  | 0, _, _, acc => acc
  | n + 1, m, prev, acc =>
    let nxt := nextEdge start step cap n m
    if Elem.leC prev nxt && Elem.leC nxt cap then
      ringLoop x1 x2 l1 l2 om start step cap n (m + 1) nxt
        (addPos acc (Ring.stripRingLo prev nxt x1 x2 l1 l2 om))
    else ringLoop x1 x2 l1 l2 om start step cap n (m + 1) prev acc

/-- `n` rings of equal width from `lo` to `hi`. -/
@[inline] def ringsLo (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (lo hi : α) (n : Nat) :
    α × Bool :=
  if Elem.leC hi lo then Elem.zLo
  else
    let step := (Elem.divLo (Elem.subLo (Elem.chk hi) (Elem.chk lo)) (Elem.cUp n 0)).1
    ringLoop x1 x2 l1 l2 om lo step hi n 0 lo Elem.zLo

/-- **Lemma 8.10 (free area)**: a lower bound of the area of `B(v, cap)` outside
`B(v₁, x₁) ∪ B(v₂, x₂)` from enclosures `l1`, `l2` of `|v₁ - v|`, `|v₂ - v|` and an upper bound
`om` of the angle at `v`, with `n` rings from `max (x₁ - λ̄₁, x₂ - λ̄₂, 0)` to `cap`. -/
def freeLo (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (cap : α) (n : Nat) : α × Bool :=
  let a1 := (Elem.subLo (Elem.chk x1) (l1.hi, l1.ok)).1
  let a2 := (Elem.subLo (Elem.chk x2) (l2.hi, l2.ok)).1
  ringsLo x1 x2 l1 l2 om (maxM (maxM a1 a2) (ofDyadicDn 0 0)) cap n

/-- **Lemma 8.16(b) (shifted ring)**: a lower bound of the area of every ring
`lo + σ < |q - v| ≤ hi + σ` (`σ ≥ 0`) outside `B(v₁, x₁) ∪ B(v₂, x₂)`, with `n` rings. -/
def shiftLo (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (lo hi : α) (n : Nat) : α × Bool :=
  ringsLo x1 x2 l1 l2 om lo hi n

end FreeArea

end TSPCheck
