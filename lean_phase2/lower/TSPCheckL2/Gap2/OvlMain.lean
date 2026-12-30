/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlBox
import TSPCheckL2.Gap2.MainCell

/-!
# The main areas of an overlap box in Lean (`main_box` of `ovl_verified.py`)

`mainBoxL` computes the `MainBox` data of a box `[r₃^lo, r₃^hi] × [s^lo, s^hi] × [φ^lo, φ^hi]`
from the main-cell geometry (`MainCell.geomJets`, namespace `TSPCheckL2.Gap2.MainCell`): the
hull of the value rows of `a₂, a₃, U, π₀₀, π₁₀, π₀₁, π₁₁` of the order-1 box jets with the
mean-value form (`geom_box_jets`) over `nsplit³` sub-boxes, clamped to `[0, ∞)` and `[0, 1]`, and
the statuses of `o ∈ B₂`, `o ∈ B₃`, `p₃ ∈ B₂`, `p₂ ∈ B₃` from `MainCell.memRanges`.
`corrBoxM` is `corrBox` with these data, so it takes no Python input.

The sub-box edges are `lo + k · ((hi - lo)/n)` rounded down (Python rounds to nearest), so the
values differ from Python's in the last bits; the edges are checked to increase, and the first and
last edges are the box ends, so the sub-boxes cover the box.

The main-cell jets are sound only on boxes with `0 ≤ s`, `s ≤ r₃` and `0 ≤ φ ≤ π`, so `mainGate`
also requires `s^lo ≥ 0`, `φ^lo ≥ 0` and `φ^hi ≤ π⁻` (17 Dec 08:24 CST); a box with `φ^hi` above
`π` rounded down gets `zLo` from `corrBoxM`.
-/

namespace TSPCheckL2

namespace Gap2

namespace Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- `geom_box_jets` at order 1: the geometry at the centre box (order 0), then the box jets with
the mean-value form around the centre values. -/
def geomBox (L : LevelC α) (B : MainCell.Box α) : MainCell.Geo α :=
  let C := (MainCell.geomJets L (MainCell.centreBox B) 0 none ⟨zeroUp, zeroUp, zeroUp⟩).centre
  MainCell.geomJets L B 1 (some C) (MainCell.hwOf B)

/-- The value rows of `a₂, a₃, U, π₀₀, π₁₀, π₀₁, π₁₁`. -/
def rows7 (X : MainCell.Geo α) : List (Ival α) :=
  [X.a2.v, X.a3.v, X.U.v, X.pi00.v, X.pi10.v, X.pi01.v, X.pi11.v]

/-- A value row with a valid flag and finite ordered ends. -/
@[inline] def rowOK (I : Ival α) : Bool := I.ok && isFin I.lo && isFin I.hi && le I.lo I.hi

/-- The edge `k` of `n` parts of `[lo, hi]`: `lo`, `lo + k ((hi - lo)/n)` rounded down, `hi`. -/
def edge (lo hi : α) (n k : Nat) : α :=
  if k = 0 then lo else if k = n then hi
  else addDn lo (mulDn (ofDyadicDn k 0) (divDn (subDn hi lo) (ofDyadicUp n 0)))

/-- The edges of `[lo, hi]` increase strictly. -/
def edgesOK (lo hi : α) (n : Nat) : Bool :=
  (List.range n).all fun k => ltC (edge lo hi n k) (edge lo hi n (k + 1))

/-- The sub-box `(i₁, i₂, i₃)` of `B`. -/
def subBox (B : MainCell.Box α) (n i1 i2 i3 : Nat) : MainCell.Box α :=
  ⟨edge B.r3lo B.r3hi n i1, edge B.r3lo B.r3hi n (i1 + 1), edge B.slo B.shi n i2,
    edge B.slo B.shi n (i2 + 1), edge B.phlo B.phhi n i3, edge B.phlo B.phhi n (i3 + 1)⟩

/-- The `n³` sub-boxes of `B` in the order of the Python loops. -/
def subBoxes (B : MainCell.Box α) (n : Nat) : List (MainCell.Box α) :=
  (List.range n).flatMap fun i1 => (List.range n).flatMap fun i2 =>
    (List.range n).map fun i3 => subBox B n i1 i2 i3

/-- One hull step of one quantity: the exact smaller lower end and larger upper end (`none` if
the comparison is not certified). -/
def hullPair (p : α × α) (I : Ival α) : Option (α × α) :=
  let a := if le p.1 I.lo then some p.1 else if le I.lo p.1 then some I.lo else none
  let b := if le I.hi p.2 then some p.2 else if le p.2 I.hi then some I.hi else none
  match a, b with
  | some a, some b => some (a, b)
  | _, _ => none

/-- The hull of the rows `Is` of one quantity (`none` for an empty list or an uncertified
comparison). -/
def hullOne : List (Ival α) → Option (α × α)
  | [] => none
  | I :: Js => Js.foldl (fun acc J => acc.bind fun p => hullPair p J) (some (I.lo, I.hi))

/-- The rows of quantity `k` over the sub-boxes. -/
def colOf (rows : List (List (Ival α))) (k : Nat) : List (Ival α) :=
  rows.map fun r => r.getD k (Ival.point zeroDn)

/-- `x` if `x > 0` is certified, else `0` (`lo if lo > 0.0 else 0.0`). -/
@[inline] def clampP (x : α) : α := if pos x then x else zeroDn

/-- `x` if `x < 1` is certified, else `1` rounded up (`hi if hi < 1.0 else 1.0`). -/
@[inline] def clampU (x : α) : α := if ltC x (ofDyadicDn 1 0) then x else ofDyadicUp 1 0

/-- The checks of `main_box` before the geometry: exact zero constants and valid `π` bounds,
`w₂ > 0`, `w₃ > 0`, `r₂ > 0` on the box, strictly increasing sub-box edges (so every sub-box has
positive widths), and the box inside the domain of the main-cell jets: `s^lo ≥ 0`, `φ^lo ≥ 0`
and `φ^hi ≤ π⁻` (`π` rounded down). Python's `main_box` has no test of the last three; they hold
for every box with `0 ≤ s`, `0 ≤ φ ≤ π⁻`. -/
def mainGate (L : LevelC α) (B : MainCell.Box α) (n : Nat) : Bool :=
  let w2 := MainCell.w2Range L B
  let w3 := MainCell.w3Range L B
  isNonneg (zeroDn : α) && isNonpos (zeroUp : α) && (piLo (α := α)).2 && (piHi (α := α)).2 &&
    w2.ok && pos w2.lo && w3.ok && pos w3.lo && pos (subDn B.r3lo B.shi) && 0 < n &&
    edgesOK B.r3lo B.r3hi n && edgesOK B.slo B.shi n && edgesOK B.phlo B.phhi n &&
    isNonneg B.slo && isNonneg B.phlo && leC B.phhi piL

/-- **`main_box`** in Lean (`none` where Python returns `False`). -/
def mainBoxL (L : LevelC α) (r3lo r3hi slo shi phlo phhi : α) (n : Nat) : Option (MainBox α) :=
  let B : MainCell.Box α := ⟨r3lo, r3hi, slo, shi, phlo, phhi⟩
  if !(mainGate L B n) then none
  else
  let rows := (subBoxes B n).map fun b => rows7 (geomBox L b)
  if !(rows.all fun r => r.all rowOK) then none
  else
  let H := (List.range 7).map fun k => hullOne (colOf rows k)
  if !(H.all Option.isSome) then none
  else
  let g (k : Nat) : α × α := (H.getD k none).getD (zeroDn, zeroUp)
  let f := MainCell.memRanges L B
  if !((List.finRange 4).all fun k => isFin (f k).lo && isFin (f k).hi) then none
  else
  some ⟨clampP (g 0).1, (g 0).2, clampP (g 1).1, (g 1).2, clampP (g 2).1, (g 2).2,
    ⟨chk (clampP (g 3).1), chk (clampP (g 4).1), chk (clampP (g 5).1), chk (clampP (g 6).1)⟩,
    ⟨chk (clampU (g 3).2), chk (clampU (g 4).2), chk (clampU (g 5).2), chk (clampU (g 6).2)⟩,
    MainCell.status (f 0), MainCell.status (f 1), MainCell.status (f 2), MainCell.status (f 3)⟩

/-- **`corr_box` without Python input**: `corrBox` with the main areas of `mainBoxL` (`nsplit³`
sub-boxes); the value `zLo` with flag `1` where `mainBoxL` fails. -/
def corrBoxM (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (ugrid : Array α)
    (nth nsub nsplit : Nat) (ang : Array α) (CS : Array (Ival α × Ival α)) : BoxOut α :=
  match mainBoxL Lv.L r3lo r3hi slo shi phlo phhi nsplit with
  | none => ⟨zLo, 0, 0, 0, 0, 1⟩
  | some MA => corrBox Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA

end Ovl

end Gap2

end TSPCheckL2
