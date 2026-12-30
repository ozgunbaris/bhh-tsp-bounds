/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.CellsGeom

/-!
# G12 (v), part 2: bounds of an aligned cell

Lean version of `centre_base`, `box_base`, `centre_integrands_from`, `sing_free_given`,
`sing_free_u`, `sing_free_u_split`, `_rho_bounds_u`, `_pstatus`, `box_states`, `_ubox_bounds`,
`refine_ubox`, `cell_bounds_c_ref` (with `depth_count = 1`, `refine_sing = 1`, `corner_depth = 2`,
the run's values) and `subcell_hulls` of `gap2/verified_proto/vp_cells.py`, over any `DirArith`
instance. The geometric, Poisson and integrand jets are those of `MainCell` (`geomFromBase`,
`fillTabs`, `jpartJets`, `hJets`, `l12Bounds`) applied to the base jets in `u`
(`Cells.baseJetsU`), so Lemma 3.12 is applied on the unit cube to `ρ h Jac ∘ x`.

Output of `cellBoundsC`: five rows (`MainCell.MRow`) for the cell and its four sub-cells
`k = 1 + ir + 2 js` (`u₁ ∈ [ir/2, (ir+1)/2]`, `u₂ ∈ [js/2, (js+1)/2]`, `u₃ ∈ [0, 1]`), the cell
type, the flag `badp` (structure check failed, a curve face not certified, or an empty interval:
value `0`) and the corner flag.

Departures (sound): `D⁻` is computed from the same rule as `D⁺`; the tests for empty intervals
(F5) are made where Python makes them in the base jets, the face values and the sub-cell hulls,
not after the `J` parts and the integrand jets (an empty interval there cannot come from valid
enclosures); the refinement adds the pieces in the order of a depth-first recursion.
-/

namespace TSPCheckL2

namespace Gap2

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem
open TSPCheckL2.Gap2.MainCell

variable {α : Type} [DirArith α]

/-! ## Regions of a `u`-box -/

/-- The split point of `[lo, hi]` for the regions: exactly `ofDyadicDn 1 1` (`1/2` for `Float`, as
Python's `0.5`) on the unit interval, `midIn` otherwise. (`midIn zeroDn oneUp` is `1/2 - 2⁻⁵³` for
`FloatDir.instFast`, whose directed sums round down by one ulp.) -/
def splitC (lo hi : α) : α := if isZ lo && isOne hi then ofDyadicDn 1 1 else midIn lo hi

/-- The five regions of a `u`-box (`MainCell.regions` with the split point `splitC`): the box and
its sub-boxes `k = 1 + ir + 2 js`. -/
def regionsC (B : Box α) : Fin 5 → Box α :=
  let rm := splitC B.r3lo B.r3hi
  let sm := splitC B.slo B.shi
  fun k => match k with
    | 0 => B
    | 1 => ⟨B.r3lo, rm, B.slo, sm, B.phlo, B.phhi⟩
    | 2 => ⟨rm, B.r3hi, B.slo, sm, B.phlo, B.phhi⟩
    | 3 => ⟨B.r3lo, rm, sm, B.shi, B.phlo, B.phhi⟩
    | 4 => ⟨rm, B.r3hi, sm, B.shi, B.phlo, B.phhi⟩

/-! ## Centre and box base jets -/

/-- Zero half-widths. -/
def hw0 : T3 α := ⟨zeroUp, zeroUp, zeroUp⟩

/-- **`centre_base`**: the base jets at the tiny box around the centre of `U`. -/
def centreBase (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) : BaseU α × St :=
  baseJetsU L P K (centreBox U) none hw0

/-- `p₂, d₂₃, ρ Jac` met with their mean-value forms around the centre jets `Xc`. -/
def tighten4 (X Xc : Base α) (hw : T3 α) : Base α :=
  { X with
    p2x := jTighten X.p2x Xc.p2x.v hw
    p2y := jTighten X.p2y Xc.p2y.v hw
    d23 := jTighten X.d23 Xc.d23.v hw
    rho := jTighten X.rho Xc.rho.v hw }

/-- **`box_base`**: the centre base jets and the base jets over `U` with the mean-value forms. -/
def boxBase (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) : (BaseU α × BaseU α) × St :=
  let c := centreBase L P K U
  if c.2 != St.ok then ((BaseU.dummy, BaseU.dummy), c.2) else
  let hw := hwOf U
  let b := baseJetsU L P K U (some c.1.bc) hw
  if b.2 != St.ok then ((BaseU.dummy, BaseU.dummy), b.2) else
  (({ b.1 with b := tighten4 b.1.b c.1.b hw }, c.1), St.ok)

/-! ## Centre values and box jets of the integrands (from base jets) -/

/-- **`point_eval_X`** from centre base jets. -/
def pointEvalB (b : Base α) (ks : List (Nat × Nat)) : GeoC α × List (StateC α) :=
  let X := geomFromBase 0 none hw0 b
  let T := fillTabs X
  let st := ks.map fun k =>
    let JP := jpartJets 0 X T k.1 k.2 none hw0
    let H := hJets 0 X JP none hw0
    (⟨JP.centre, fun q => (H.h q).v⟩ : StateC α)
  (X.centre, st)

/-- **`centre_integrands_from`**: the centre values of the nine integrands `ρ Jac h` per count
state, with the centre data. -/
def centreIntegrandsB (b : Base α) (ks : List (Nat × Nat)) :
    GeoC α × List (StateC α) × List (Fin 9 → Ival α) :=
  let r := pointEvalB b ks
  let rc := r.1.rho
  (r.1, r.2, r.2.map fun S => fun q => if q = 0 then rc else raise0 (rc.mul (S.h q)))

/-- **`_box_jets_X`**: the jets of the nine integrands per count state over the `u`-box. -/
def boxJetsB (b : Base α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (Nat × Nat)) (hw : T3 α) : Geo α × List (HJ α) :=
  let X := geomFromBase order (some C) hw b
  let T := fillTabs X
  let res := (ks.zip S).map fun p =>
    let JP := jpartJets order X T p.1.1 p.1.2 (some p.2.jp) hw
    hJets order X JP (some p.2.h) hw
  (X, res)

/-! ## Singular surfaces -/

/-- The coefficients `(cw₂, cw₃, cr₃, cs)` of the linear rows `6 … 12`. -/
def linRows : List (Nat × Int × Int × Int × Int) :=
  [(6, 1, 0, 0, -1), (7, 1, 0, -2, 1), (8, 0, 1, -2, 0), (9, 1, 0, -2, 2), (10, 0, -1, 0, 1),
    (11, 0, 1, -2, 1), (12, 1, 0, 0, 0)]

/-- **`sing_free_given`**: `1` if the 15 non-jump functions are certified nonzero on the image of
the `u`-box, `0` if not, `-1` for an empty interval. -/
def singFreeGiven (L : LevelC α) (K : CK α) (U : Box α) (X Xc : Base α) (hw : T3 α) : Int :=
  let S := singJets X
  let Sc := singJets Xc
  let one (f : Fin 19) : Int :=
    if (f.val = 13 || f.val = 14) && S.2.1 != Sc.2.1 then 0
    else if (f.val = 15 || f.val = 16) && S.2.2 != Sc.2.2 then 0
    else
      let F := (jTighten (S.1 f) (Sc.1 f).v hw).v
      if emptyI F then -1 else if nzI F then 1 else 0
  let r : Array Int := (List.finRange 19).toArray.map one
  if (List.range 15).any fun i => r.getD (i + 4) 0 = -1 then -1 else
  let C := corners K U
  let r := linRows.foldl (fun (r : Array Int) (q : Nat × Int × Int × Int × Int) =>
    if nzI (linCorner L C q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) then r.set! q.1 1 else r) r
  let w3p := posI X.w3.v
  let r := if r.getD 17 0 != 1 && w3p && r.getD 8 0 = 1 then r.set! 17 1 else r
  let r := if r.getD 18 0 != 1 && w3p && posI X.r2.v && r.getD 10 0 = 1 && r.getD 11 0 = 1
    then r.set! 18 1 else r
  if (List.range 15).all fun i => r.getD (i + 4) 0 = 1 then 1 else 0

/-- **`sing_free_u`**. -/
def singFreeU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) : Int :=
  let bb := boxBase L P K U
  if bb.2 = St.empty then -1 else if bb.2 != St.ok then 0 else
  singFreeGiven L K U bb.1.1.b bb.1.2.b (hwOf U)

/-- **`sing_free_u_split`** with `nsplit = 2`. -/
def singFreeSplitU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (X Xc : Base α)
    (hw : T3 α) : Int :=
  let r := singFreeGiven L K U X Xc hw
  if r != 0 then r else
  (halves U).foldl (fun acc H => if acc != 1 then acc else singFreeU L P K H) 1

/-! ## Count states -/

/-- **`_pstatus`**: `1{d₂₃ ≤ w}` over a fallback box; `-2` for an empty interval. -/
def pstatus (st : Int) (d w dc wc : Jet α) (hw : T3 α) : Int :=
  if st = 0 then 0 else if st = 2 then 1 else
  let T := jTighten (jSub d w) (dc.v.sub wc.v) hw
  if emptyI T.v then -2 else status T.v

/-- **`box_states`**: the possible count states `(k₂', k₃')`; `none` for an empty interval. -/
def boxStates (P : CellP α) (X Xc : Base α) (hw : T3 α) : Option (List (Nat × Nat)) :=
  let o2 : Nat := if P.o2 = 1 then 1 else 0
  let o3 : Nat := if P.o3 = 1 then 1 else 0
  let s32 : Int := if P.aligned then (if P.p32 = 1 then 1 else 0)
    else pstatus P.st2 X.d23 X.w2 Xc.d23 Xc.w2 hw
  let s23 : Int := if P.aligned then (if P.p23 = 1 then 1 else 0)
    else pstatus P.st3 X.d23 X.w3 Xc.d23 Xc.w3 hw
  if s32 = -2 || s23 = -2 then none else
  let ok (s : Int) (p : Nat) : Bool := !((s = 1 && p = 0) || (s = 0 && p = 1))
  some <| [0, 1].flatMap fun p32 => [0, 1].flatMap fun p23 =>
    if ok s32 p32 && ok s23 p23 && p32 ≤ p23 then [(o2 + p32, o3 + p23)] else []

/-! ## Bounds over a `u`-box -/

/-- The result of `_ubox_bounds`: rows, type, corner flag, `badp` (`0`, `1`, `2` = empty). -/
structure UOut (α : Type) where
  rows : List (MRow α)
  type : CType
  corner : Bool
  badp : Nat

/-- No bound: `D⁺` not finite. -/
def noD : (α × Bool) × (α × Bool) := ((zeroDn, false), (zeroUp, false))

/-- `D⁺` of a region when `r₂ ≤ 0` may occur: the volume times
`4π² max(r₂, 0)³ r₃ e^{-π r₃²}` times `(r₃b - r₃a) sw_max π (f_hi - f_lo)`. The Gaussian factor
uses `r3l = r₃^lo` when it is certified nonnegative and `zeroDn` otherwise
(`e^{-π r₃²} ≤ e^{-π r3l²}` for `0 ≤ r3l ≤ r₃`); the flag requires `r3l ≥ 0`, `r₃^hi ≥ 0` and a
valid `sw` interval. -/
def rhoMaxU (K : CK α) (X : Base α) (W : T3 (Ival α)) : α × Bool :=
  let q1 := X.r2.v.hi
  if X.r2.v.ok && le q1 zeroDn then (zeroUp, isNonneg (zeroUp : α)) else
  let r3l := if isNonneg X.r3.v.lo then X.r3.v.lo else zeroDn
  let m := (((Ival.point q1).npow 3).mul (Ival.point X.r3.v.hi)).mul
    (expNegIv (piI.mul (Ival.point r3l).sqr))
  let swI := linK K.sw0 K.sw1 X.r3.v
  let swh := swI.hi
  let j := ((K.h1.mul K.df).mul (Ival.point swh)).mul piI
  let m' := (fourPi2.mul m).mul j
  let V := (W.x.mul W.y).mul W.z
  let U := V.mul (Ival.point m'.hi)
  (U.hi, U.ok && m'.ok && X.r2.v.ok && X.r3.v.ok && isNonneg q1 && isNonneg r3l &&
    isNonneg X.r3.v.hi && swI.ok)

/-- Rows of value `0` (`_set_value0`) for the first `nreg` regions. -/
def zeroRowsU (D : Fin 5 → (α × Bool) × (α × Bool)) (nreg : Nat) : List (MRow α) :=
  ((List.finRange 5).filter (·.val < nreg)).map fun k => row0 (D k)

/-- **`_ubox_bounds`** for the first `nreg` regions (`1` or `5`) of the `u`-box `U`. -/
def uboxBounds (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) : UOut α :=
  let rows0 (D : Fin 5 → (α × Bool) × (α × Bool)) := zeroRowsU D nreg
  let inf : Fin 5 → (α × Bool) × (α × Bool) := fun _ => noD
  let empty : UOut α := ⟨rows0 inf, .trivial, false, 2⟩
  if !checkStructure L P K then ⟨rows0 inf, .trivial, false, 1⟩ else
  let RU := regionsC U
  let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
  let XpA : Array (BaseU α × St) := (List.finRange 5).toArray.map fun k =>
    if k.val < nreg then centreBase L P K (RU k) else (BaseU.dummy, St.uncert)
  let Xp (k : Fin 5) : BaseU α × St := XpA.getD k.val (BaseU.dummy, St.uncert)
  if ks.any fun k => (Xp k).2 = St.empty then empty else
  if (Xp 0).2 != St.ok then ⟨rows0 inf, .trivial, false, 1⟩ else
  let hw := hwOf U
  let bx := baseJetsU L P K U (some (Xp 0).1.bc) hw
  if bx.2 = St.empty then empty else
  if bx.2 != St.ok then ⟨rows0 inf, .trivial, false, 1⟩ else
  let Xc := (Xp 0).1.b
  let X := tighten4 bx.1.b Xc hw
  let W (k : Fin 5) : T3 (Ival α) := widths (RU k)
  let r2pos := posI X.r2.v
  let DA : Array ((α × Bool) × (α × Bool)) := (List.finRange 5).toArray.map fun k =>
    if k.val ≥ nreg then noD
    else if r2pos then
      (if (Xp k).2 = St.ok then l12Bounds (Xp k).1.b.rho.v X.rho (W k) true else noD)
    else ((zeroDn, true), rhoMaxU K X (W k))
  let D (k : Fin 5) : (α × Bool) × (α × Bool) := DA.getD k.val noD
  let w2 := X.w2.v
  let w3 := X.w3.v
  if !(w2.ok && w3.ok) || le w2.hi zeroDn || le w3.hi zeroDn then ⟨rows0 D, .zero, false, 0⟩ else
  let corner := le X.s.v.lo zeroDn && le X.ph.v.lo zeroDn
  if !(isPos w2.lo && isPos w3.lo) || !r2pos || corner then ⟨rows0 D, .trivial, corner, 0⟩ else
  match boxStates P X Xc hw with
  | none => empty
  | some st =>
  let ns := st.length
  if ns ≥ 3 || ns = 0 then ⟨rows0 D, .drop3, false, 0⟩ else
  let kk : List (Nat × Nat) :=
    match st with
    | [a] => [a]
    | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
    | _ => []
  let sres : Int := if ns = 1 then singFreeSplitU L P K U X Xc hw else 0
  if sres < 0 then empty else
  let order := if sres = 1 then 2 else 1
  let C0 := centreIntegrandsB Xc kk
  let J := boxJetsB X order C0.1 C0.2.1 kk hw
  let peano := order = 2 && J.1.hok
  let FcA : Array (Option (List (Fin 9 → Ival α))) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then some C0.2.2
    else if k.val < nreg && (Xp k).2 = St.ok then some (centreIntegrandsB (Xp k).1.b kk).2.2
    else none
  let FJ := J.2.map (·.f)
  let rowOf (k : Fin 5) : MRow α :=
    let Dk := D k
    let Dp := Dk.2.1
    let Wk := W k
    let bnd : Array (Array ((α × Bool) × (α × Bool))) :=
      match FcA.getD k.val none with
      | some fcs => ((fcs.zip FJ).map fun p =>
          (List.finRange 9).toArray.map fun q =>
            if q.val = 0 then noD else l12Bounds (p.1 q) (p.2 q) Wk peano).toArray
      | none => #[]
    let LB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val noD).1
    let UB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val noD).2
    let Dm := if Dk.1.2 then Dk.1.1 else zeroDn
    if ns = 1 then
      ⟨clampLo (LB 0 1), fun ab => clampLo (LB 0 ⟨2 + ab.val, by have := ab.isLt; omega⟩),
        fun v => clampV Dp (UB 0 ⟨6 + v.val, by have := v.isLt; omega⟩), Dp, Dm, Dk.2.2⟩
    else
      ⟨clampLo (LB 0 1), fun ab => if ab.val = 0 then clampLo (LB 0 2) else zeroDn,
        fun v =>
          let a := UB 1 ⟨6 + v.val, by have := v.isLt; omega⟩
          let b := UB 2 ⟨6 + v.val, by have := v.isLt; omega⟩
          clampV Dp (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)), Dp, Dm, Dk.2.2⟩
  ⟨ks.map rowOf, if ns = 1 then (if peano then .peano else .plain) else .count2, false, 0⟩

/-! ## Refinement and the cell bounds -/

/-- **`refine_ubox`** (`pdepth = 0`): the bounds of a `u`-box as one region, or, for a box with two
or more count states (while `m > 0`) or a corner box (while `c > 0`), the sum over its eight halves;
the flag records an empty interval in any box evaluated. -/
def refineU (L : LevelC α) (P : CellP α) (K : CK α) : Nat → Nat → Nat → Box α → MRow α × Bool
  | 0, _, _, U =>
    let r := uboxBounds L P K U 1
    (r.rows.headD zeroRow, r.badp = 2)
  | fuel + 1, m, c, U =>
    let r := uboxBounds L P K U 1
    let multi := (r.type = .count2 || r.type = .drop3) && 0 < m
    let corner := r.corner && 0 < c
    if multi || corner then
      (halves U).foldl (fun acc H =>
        let x := refineU L P K fuel (if multi then m - 1 else m) (if corner then c - 1 else c) H
        (addRow acc.1 x.1, acc.2 || x.2)) (zeroRow, r.badp = 2)
    else (r.rows.headD zeroRow, r.badp = 2)

/-- The result of `cell_bounds_c_ref`. -/
structure CellOut (α : Type) where
  rows : List (MRow α)
  type : CType
  corner : Bool
  badp : Bool

/-- **`cell_bounds_c_ref`** with `depth_count = 1`, `refine_sing = 1`, `corner_depth = 2`: the rows
of the cell and its four sub-cells. -/
def cellBoundsC (L : LevelC α) (P : CellP α) : CellOut α :=
  let K := cellConsts L P
  let r := uboxBounds L P K unitBox 5
  if r.badp != 0 then ⟨r.rows, r.type, r.corner, true⟩ else
  let dep0 : Option Nat :=
    if r.type = .count2 || r.type = .drop3 then some 1 else if r.type = .plain then some 0 else none
  let cdep : Nat := if r.corner then 2 else 0
  let dep : Option Nat := if r.corner then some (dep0.getD 1) else dep0
  match dep with
  | none => ⟨r.rows, r.type, r.corner, false⟩
  | some d =>
    let RU := regionsC (unitBox : Box α)
    let sub := [1, 2, 3, 4].map fun (k : Fin 5) => refineU L P K (d + cdep) d cdep (RU k)
    if sub.any (·.2) then
      ⟨zeroRowsU (fun _ => noD) 5, .trivial, r.corner, true⟩
    else
    let subR := sub.map (·.1)
    let refined := subR.foldl addRow zeroRow :: subR
    ⟨(r.rows.zip refined).map fun p => if p.2.ok then bestRow p.1 p.2 else p.1, r.type, r.corner,
      false⟩

/-! ## Hulls of the sub-cells -/

/-- **`subcell_hulls`**: outward boxes `[r₃lo, r₃hi] × [slo, shi] × [φlo, φhi]` containing the cell
and its four sub-cells; `none` if a curve face is not certified or an interval came out empty. -/
def subcellHulls (L : LevelC α) (P : CellP α) : Option (List (Box α)) :=
  let K := cellConsts L P
  let RU := regionsC (unitBox : Box α)
  let one (k : Fin 5) : Option (Box α) :=
    let R := RU k
    let c := centreBase L P K R
    if c.2 != St.ok then none else
    let hw := hwOf R
    let b := baseJetsU L P K R (some c.1.bc) hw
    if b.2 != St.ok then none else
    let PW := jSub b.1.fh b.1.fl
    let PWc := (jSub c.1.fh c.1.fl).v
    let face (u : α) : Ival α :=
      let f := fAt K u
      (jTighten (jAdd b.1.fl (jScale f PW)) ((f.mul PWc).add c.1.fl.v) hw).v
    let L0 := face R.phlo
    let L1 := face R.phhi
    if emptyI L0 || emptyI L1 then none else
    let ph := b.1.b.ph.v
    let v0 := if le ph.lo L0.lo then L0.lo else ph.lo
    let v1 := if le L1.hi ph.hi then L1.hi else ph.hi
    let plo := if isPos v0 then v0 else zeroDn
    let phi := if le v1 (piHi : α × Bool).1 then v1 else (piHi : α × Bool).1
    let r3 := b.1.b.r3.v
    let s := b.1.b.s.v
    if !(L0.ok && L1.ok && ph.ok && r3.ok && s.ok && leFin r3.lo r3.hi && leFin s.lo s.hi &&
      leFin plo phi) then none else
    some ⟨r3.lo, r3.hi, s.lo, s.hi, plo, phi⟩
  ([0, 1, 2, 3, 4] : List (Fin 5)).foldr (fun k acc =>
    match one k, acc with
    | some B, some l => some (B :: l)
    | _, _ => none) (some [])

end Cells

end Gap2

end TSPCheckL2
