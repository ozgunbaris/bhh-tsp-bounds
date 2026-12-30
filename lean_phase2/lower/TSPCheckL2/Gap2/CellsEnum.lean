/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.CellsGeom

/-!
# G12 (v), part 3: enumeration of the aligned cells of a column

Lean version of `column_edges`, `_fl_phistar`, `_pieces` and `column_cells` of
`gap2/verified_proto/vp_cells.py`. The numbers of rows and pieces are decided in `Float` (level
`tF`, `κ = 0.54`, `c = -0.08` as in Python); every value written into a `CellP` is an `α` value
(edges `i/ndiv` rounded down, `r₃*` from `rStar`, `kπ/n` as intervals, `π` as `(piLo, piHi)`), so
neighbouring cells share their faces exactly. No soundness depends on the decisions:
`checkStructure` certifies every claim of a cell before its bounds are used.
-/

namespace TSPCheckL2

namespace Gap2

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem
open TSPCheckL2.Gap2.MainCell

variable {α : Type} [DirArith α]

/-- An edge: its interval, the star flag and its `Float` value (for decisions only). -/
abbrev Edge (α : Type) := (α × α) × Bool × Float

/-- `j/n` as an `α` value (rounded down; `0` as `zeroDn`, since a quotient `0/n` rounded down may be `-0`). -/
@[inline] def gridV (j n : Nat) : α := if j = 0 then zeroDn else divDn (ofIntDn j) (ofIntDn n)

/-- `⌈x⌉` of a nonnegative float as a natural number. -/
@[inline] def ceilN (x : Float) : Nat := if x ≤ 0 then 0 else x.ceil.toUInt64.toNat

/-- Python's `round` (half to even) of a nonnegative float, as a natural number. -/
def roundEven (x : Float) : Nat :=
  let f := x.floor
  let d := x - f
  let r := if d < 0.5 then f else if d > 0.5 then f + 1 else
    if (f / 2).floor * 2 == f then f else f + 1
  if r ≤ 0 then 0 else r.toUInt64.toNat

/-- **`column_edges`**: `i/ndiv` for `i ≤ ⌊rmax ndiv⌋` with `r₃*` inserted for `t < -c`; edges
within `10⁻⁶` of `r₃*` are dropped. -/
def columnEdges (L : LevelC α) (tF : Float) (ndiv : Nat) (rmaxF : Float) : Array (Edge α) :=
  let imax := (rmaxF * ndiv.toFloat + 1e-9).floor.toUInt64.toNat
  let rsF := (0.08 - tF) / (2.0 * 0.54 - 1.0)
  let rs := rStar L
  let hasS := tF < 0.08 && 0 < rsF && rsF < imax.toFloat / ndiv.toFloat
  let star : Edge α := ((rs.lo, rs.hi), true, rsF)
  let r := (List.range (imax + 1)).foldl (fun (acc : Array (Edge α) × Bool) i =>
    let eF := i.toFloat / ndiv.toFloat
    if hasS && rsF - 1e-6 ≤ eF && eF ≤ rsF + 1e-6 then acc else
    let acc := if !acc.2 && rsF < eF then (acc.1.push star, true) else acc
    let e : α := gridV i ndiv
    (acc.1.push ((e, e), false, eF), acc.2)) (#[], !hasS)
  if r.2 then r.1 else r.1.push star

/-- `_fl_phistar`: floating-point `φ_k*` (for the number of pieces only). -/
def flPhiStar (two : Bool) (r3 s tF : Float) : Float :=
  let r2 := r3 - s
  let w := if two then (r2 + 0.08 - tF) / 0.54 - r3 else (r3 + 0.08 - tF) / 0.54 - r3
  if r2 ≤ 0 then 0 else
  let cc := (r2 * r2 + r3 * r3 - w * w) / (2.0 * r2 * r3)
  if 1 ≤ cc then 0 else if cc ≤ -1 then 3.141592653589793 else Float.acos cc

/-- The `π` face. -/
def piFace : Face α := .const (piLo : α × Bool).1 (piHi : α × Bool).1

/-- **`_pieces`**: the `φ` pieces of the `(r₃, s)` cell `base` (faces of `r₃` and `s` set). -/
def pieces (L : LevelC α) (tF r3cF scF hphi : Float) (base : CellP α) : Array (CellP α) :=
  let K := cellConsts L base
  let st := curveStates L K
  let r2c := if r3cF - scF < 1e-9 then 1e-9 else r3cF - scF
  let pI : Ival α := piI
  if st.1 < 0 || st.2 < 0 then
    let nph := max 4 (ceilN (3.141592653589793 * r2c / hphi))
    let p32 : Int := if st.1 = 0 then 0 else if st.1 = 2 then 1 else -1
    let p23 : Int := if st.2 = 0 then 0 else if st.2 = 2 then 1 else -1
    let kpi (k : Nat) : Ival α := (pI.mul (Ival.ofNat k)).div (Ival.ofNat nph)
    (List.range nph).toArray.map fun ip =>
      let lo : Face α := if ip = 0 then .const zeroDn zeroDn else .const (kpi ip).lo (kpi ip).hi
      let hi : Face α := if ip + 1 = nph then piFace else .const (kpi (ip + 1)).lo (kpi (ip + 1)).hi
      { base with
          tlo := lo,
          thi := hi,
          fln := 0,
          fld := 1,
          fhn := 1,
          fhd := 1,
          aligned := false,
          st2 := st.1,
          st3 := st.2,
          p32 := p32,
          p23 := p23,
          piece := ip }
  else
    -- faces 0, φ₂* (st₂ = 1), φ₃* (st₃ = 1), π, with their floating-point angles
    let fs : List (Face α × Float) :=
      [(.const zeroDn zeroDn, 0)] ++
      (if st.1 = 1 then [(.c2, flPhiStar true r3cF scF tF)] else []) ++
      (if st.2 = 1 then [(.c3, flPhiStar false r3cF scF tF)] else []) ++
      [(piFace, 3.141592653589793)]
    let pairs := fs.zip fs.tail
    let r := pairs.foldl (fun (acc : Array (CellP α) × Nat) (pr : (Face α × Float) × (Face α × Float)) =>
      let isC2 := match pr.2.1 with | .c2 => true | _ => false
      let isC3 := match pr.2.1 with | .c3 => true | _ => false
      let npc := max 1 (ceilN ((if pr.2.2 - pr.1.2 > 0 then pr.2.2 - pr.1.2 else 0) * r2c / hphi))
      let p32 : Int := if st.1 = 0 then 0 else if st.1 = 2 then 1 else if isC2 then 1 else 0
      let p23 : Int := if st.2 = 0 then 0 else if st.2 = 2 then 1 else if isC2 || isC3 then 1 else 0
      (List.range npc).foldl (fun (acc : Array (CellP α) × Nat) k =>
        (acc.1.push { base with
            tlo := pr.1.1,
            thi := pr.2.1,
            fln := k,
            fld := npc,
            fhn := k + 1,
            fhd := npc,
            aligned := true,
            st2 := st.1,
            st3 := st.2,
            p32 := p32,
            p23 := p23,
            piece := acc.2 }, acc.2 + 1)) acc) (#[], 0)
    r.1

/-- **`column_cells`**: the aligned cells of column `i` (`r₃ ∈ [E i, E (i+1)]`) at level `t`: rows of
`(r₃, s)` cells up to the support edge and their `φ` pieces. -/
def columnCells (L : LevelC α) (tF : Float) (E : Array (Edge α)) (i ndiv : Nat) (hphi : Float) :
    Array (CellP α) :=
  let dflt : Edge α := ((zeroDn, zeroDn), false, 0)
  let ea := E.getD i dflt
  let eb := E.getD (i + 1) dflt
  let raF := ea.2.2
  let rbF := eb.2.2
  let rsF := (0.08 - tF) / (2.0 * 0.54 - 1.0)
  let left := tF < 0.08 && (eb.2.1 || rbF < rsF)
  let A0 := (0.08 - tF) / (1.0 - 0.54)
  let B0 := (1.0 - 2.0 * 0.54) / (1.0 - 0.54)
  let smxa := ((1.0 - 0.54) * raF + 0.08 - tF) / (1.0 + 0.54)
  let smxb := ((1.0 - 0.54) * rbF + 0.08 - tF) / (1.0 + 0.54)
  let ma := if smxa < raF then smxa else raF
  let mb := if smxb < rbF then smxb else rbF
  let h := 1.0 / ndiv.toFloat
  let base : CellP α :=
    { r3a := ea.1, r3b := eb.1, r3aStar := ea.2.1, r3bStar := eb.2.1, sln := 0, sld := 1,
      slc := zeroDn, shn := 0, shd := 1, shc := zeroDn, tlo := .const zeroDn zeroDn, thi := piFace,
      fln := 0, fld := 1, fhn := 1, fhd := 1, aligned := false, st2 := -1, st3 := -1, o2 := 0,
      o3 := if left then 1 else 0, p32 := -1, p23 := -1, col := i, row := 0, piece := 0 }
  let r3c := 0.5 * (raF + rbF)
  let ss := A0 + B0 * r3c
  let rowCells (b : CellP α) (slF shF : Float) : Array (CellP α) :=
    pieces L tF r3c (0.5 * (slF + shF)) (hphi) b
  -- rows above the trapezoids (or all rows right of r₃*): s ∈ [d₀ + j h, d₀ + (j+1) h]
  let jmax := ceilN ((if raF > rbF then raF else rbF) * ndiv.toFloat) + 2
  if left then
    let sa := A0 + B0 * raF
    let sb := A0 + B0 * rbF
    let sc := 0.5 * (sa + sb)
    let nlow := max 1 (roundEven (sc * ndiv.toFloat))
    let r := (List.range nlow).foldl (fun (acc : Array (CellP α) × Nat × Bool) k =>
      if acc.2.2 then acc else
      if (k.toFloat / nlow.toFloat) * sa ≥ ma && (k.toFloat / nlow.toFloat) * sb ≥ mb then
        (acc.1, acc.2.1, true) else
      let b := { base with
          sln := k,
          sld := nlow,
          slc := zeroDn,
          shn := k + 1,
          shd := nlow,
          shc := zeroDn,
          o2 := 1,
          row := acc.2.1 }
      (acc.1 ++ rowCells b (k.toFloat / nlow.toFloat * ss) ((k + 1).toFloat / nlow.toFloat * ss),
        acc.2.1 + 1, false)) (#[], 0, false)
    let r2 := (List.range jmax).foldl (fun (acc : Array (CellP α) × Nat × Bool) j =>
      if acc.2.2 then acc else
      let d0 := j.toFloat * h
      if sa + d0 ≥ ma && sb + d0 ≥ mb then (acc.1, acc.2.1, true) else
      let b := { base with
          sln := 1,
          sld := 1,
          slc := gridV j ndiv,
          shn := 1,
          shd := 1,
          shc := gridV (j + 1) ndiv,
          o2 := 0,
          row := acc.2.1 }
      (acc.1 ++ rowCells b (ss + d0) (ss + d0 + h), acc.2.1 + 1, false)) (r.1, r.2.1, false)
    r2.1
  else
    let r := (List.range jmax).foldl (fun (acc : Array (CellP α) × Nat × Bool) j =>
      if acc.2.2 then acc else
      let d0 := j.toFloat * h
      if d0 ≥ mb && d0 ≥ ma then (acc.1, acc.2.1, true) else
      let b := { base with
          sln := 0,
          sld := 1,
          slc := gridV j ndiv,
          shn := 0,
          shd := 1,
          shc := gridV (j + 1) ndiv,
          o2 := 0,
          row := acc.2.1 }
      (acc.1 ++ rowCells b d0 (d0 + h), acc.2.1 + 1, false)) (#[], 0, false)
    r.1

end Cells

end Gap2

end TSPCheckL2
