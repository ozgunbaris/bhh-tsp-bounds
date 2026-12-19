/-
Phase-2 checker for stored tables (U2), module 1 of 4: the layout of the stored table.
Split from `lean_plan/proto/U2Proto.lean` (task B5 prototype, 7 December 2026) in task S0
(8 December 2026): the definitions are copied verbatim. Core Lean only; imports the phase-1
checker `TSPCheck.Upper.Spur` unchanged.

A stored table `Vst` (lumped and/or reflected, layout `Layout`) stands for the full table
  `Vfull(f, c) = rd32 Vst (lpos lay (digits c) f)`.
Frozen (FROZEN.md), because the soundness proofs speak about them: `Layout`, `Layout.rel`,
`Layout.size`, `rflY`, `lposGo`, `lpos`, `storedAt`. `mkLayout` and the relevance fixpoint
compute a layout from the automaton tables; no proof needs them, because any layout defines
some full table.
-/
import TSPCheck.Upper.Spur

namespace TSPCheck2.Upper

open TSPCheck.Upper

/-! ## Layout of the stored table -/

/-- `hrel[f (w + 1) + k]`: the height of window position `k` is relevant for `f`; the gaps
`g_k`, `k < jstar f`, are relevant; `base[f]` is the first entry of the block of `f`. -/
structure Layout where
  w : Nat
  F : Nat
  Ng : Nat
  Ny : Nat
  refl : Bool
  jstar : Array Nat
  hrel : Array Bool
  base : Array Nat

@[inline] def Layout.rel (lay : Layout) (f k : Nat) : Bool := lay.hrel.getD (f * (lay.w + 1) + k) false

@[inline] def Layout.size (lay : Layout) : Nat := lay.base.getD lay.F 0

@[inline] def rflY (Ny : Nat) (flip : Bool) (y : Nat) : Nat := if flip then Ny - 1 - y else y

/-- Horner loop over the positions `k, …, 1` below `jstar`: gap `g_k`, then height `y_k` if relevant
(digits `dg`: `y_k` at `2 (k - 1)`, `g_k` at `2 k - 1`, as `decodeList c rad`). -/
def lposGo (lay : Layout) (dg : Array Nat) (f : Nat) (flip : Bool) : Nat → Nat → Nat
  | 0, idx => idx
  | k + 1, idx =>
    let idx := idx * lay.Ng + dg.getD (2 * k + 1) 0
    let idx := if lay.rel f (k + 1) then idx * lay.Ny + rflY lay.Ny flip (dg.getD (2 * k) 0) else idx
    lposGo lay dg f flip k idx

/-- The stored position of the state `(c, f)`; reflection when `refl` and `y_jstar ≥ Ny / 2`. -/
def lpos (lay : Layout) (dg : Array Nat) (f : Nat) : Nat :=
  let j := lay.jstar.getD f 1
  let y := dg.getD (2 * (j - 1)) 0
  let flip := lay.refl && decide (lay.Ny ≤ 2 * y)
  lay.base.getD f 0 + lposGo lay dg f flip (j - 1) (rflY lay.Ny flip y)

/-- `(c, f)` is a stored state: every irrelevant digit is 0 and, with reflection, `y_jstar < Ny/2`. -/
def storedAt (lay : Layout) (dg : Array Nat) (f : Nat) : Bool :=
  let j := lay.jstar.getD f 1
  (List.range lay.w).all (fun k0 => lay.rel f (k0 + 1) || dg.getD (2 * k0) 0 == 0) &&
  (List.range (lay.w - 1)).all (fun k0 => decide (k0 + 1 < j) || dg.getD (2 * k0 + 1) 0 == 0) &&
  (!lay.refl || decide (2 * dg.getD (2 * (j - 1)) 0 < lay.Ny))

/-! ## Relevant digits from the automaton tables (least fixpoint; no proof needs it) -/

def heads (A : AutTables) (f : Nat) : List Nat :=
  match A.spur f with
  | some t => [f, t]
  | none => [f]

def choiceList (A : AutTables) (f : Nat) : List Nat :=
  List.range' (A.chPtr.getD f 0) (A.chPtr.getD (f + 1) 0 - A.chPtr.getD f 0)

/-- Heights read directly at `f`: position 1, the spur row (positions 1, 2 for `d = 2`, `E = 1`)
and the ends of the edges of the choices of `f` and of its spur target. -/
def directRel (A : AutTables) (f k : Nat) : Bool :=
  k == 1 || ((A.spur f).isSome && k == 2) ||
    (heads A f).any fun g => (choiceList A g).any fun q =>
      (pairsOf A q).any fun p => p.1 == k || p.2 == k

def relStep (A : AutTables) (h : Array Bool) : Array Bool :=
  let w := A.w
  (Array.range (A.nF * (w + 1))).map fun idx =>
    let f := idx / (w + 1)
    let k := idx % (w + 1)
    h.getD idx false || (decide (1 ≤ k) && (directRel A f k ||
      (decide (k + 1 ≤ w) && (heads A f).any fun g => (choiceList A g).any fun q =>
        h.getD (A.chNext.getD q 0 * (w + 1) + k + 1) false)))

def relFix (A : AutTables) (lump : Bool) : Array Bool :=
  if lump then Nat.repeat (relStep A) (A.w + 2) (Array.replicate (A.nF * (A.w + 1)) false)
  else (Array.range (A.nF * (A.w + 1))).map fun idx => decide (1 ≤ idx % (A.w + 1))

def mkLayout (A : AutTables) (Ng Ny : Nat) (lump refl : Bool) : Layout :=
  let w := A.w
  let h := relFix A lump
  let rel := fun f k => h.getD (f * (w + 1) + k) false
  let jstar := (Array.range A.nF).map fun f =>
    (List.range w).foldl (fun j k0 => if rel f (k0 + 1) then k0 + 1 else j) 1
  let size := fun f =>
    let j := jstar.getD f 1
    let nh := ((List.range w).filter fun k0 => rel f (k0 + 1)).length
    (if refl then Ny / 2 else Ny) * Ny ^ (nh - 1) * Ng ^ (j - 1)
  let base := (List.range (A.nF + 1)).toArray.map fun f => ((List.range f).map size).sum
  { w, F := A.nF, Ng, Ny, refl, jstar, hrel := h, base }

/-- The number of lumped states (both reflection halves). -/
def lumpedCount (lay : Layout) : Nat :=
  if lay.refl then 2 * lay.size else lay.size

end TSPCheck2.Upper
