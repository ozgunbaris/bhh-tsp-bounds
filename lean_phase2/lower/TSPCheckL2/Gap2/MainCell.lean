/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.MainGeom

/-!
# G12 (iv), part 3: count states, singular surfaces and the cell bounds

Lean version of `membership_ranges`, `sing_jets`, `sing_ranges`, `count_states`, `_lin_range`,
`sing_free`, `sing_free_nat`, `sing_free_split`, `region_geometry`, `_rho_only`, `_bounds_box`,
`refine_region`, `cell_bounds_ref` and `cell_bounds` of `gap2/verified_proto/vp_main.py`, over any
`DirArith` instance.

Output of `cellBounds`: five rows (`MRow`) for the cell and its four sub-cells `k = 1 + ir + 2 js`
(halves in `r₃` and `s`, the whole `φ` range), each with `M⁻`, `W_ab⁻` (`= I_X⁻`), `V_ab⁺`, `D⁺`
and `D⁻` (the lower bound of `∫ ρ` from the same rule; Python does not return it), and a flag `ok`
(`D⁺` finite). The lower columns are raised to `0` and `V⁺` is lowered to `D⁺`, as in Python.

Departures: the split points of `region_geometry`, `refine_region` and `sing_free_split` are the
midpoints rounded down (Python rounds to nearest); the tests `w₂ ≤ 0`, `r₂ ≤ 0`, … that send a cell
to the value `0` are complemented by certified tests `w₂ > 0` (`isPos`, threshold `2⁻¹²⁸`) for the
cells that get bounds; `_lin_range` decides the signs of its slopes by certified interval tests;
the refinement adds the pieces in the order of a depth-first recursion.
-/

namespace TSPCheckL2

namespace Gap2

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Membership functions and count states -/

/-- `membership_ranges`: enclosures over the cell of `r₂ - w₂`, `r₃ - w₃`, `d₂₃ - w₂`,
`d₂₃ - w₃`. -/
def memRanges (L : LevelC α) (B : Box α) : Fin 4 → Ival α :=
  let f0lo := ((Ival.point B.r3lo).sub (Ival.point B.slo)).sub (w2Pt L B.r3lo B.slo)
  let f0hi := ((Ival.point B.r3hi).sub (Ival.point B.shi)).sub (w2Pt L B.r3hi B.shi)
  let f0 := Ival.mkChk f0lo.lo f0hi.hi (f0lo.ok && f0hi.ok)
  let f1lo := (Ival.point B.r3lo).sub (w3Pt L B.r3lo)
  let f1hi := (Ival.point B.r3hi).sub (w3Pt L B.r3hi)
  let f1 := Ival.mkChk f1lo.lo f1hi.hi (f1lo.ok && f1hi.ok)
  let d := (d23sqRange B).sqrt
  let f2 := d.sub (w2Range L B)
  let f3 := d.sub (w3Range L B)
  fun k => match k with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3

/-- `_status`: `1` (sure member, `f ≤ 0`), `0` (surely not, `f > 0`), `-1` (undecided). -/
@[inline] def status (I : Ival α) : Int :=
  if I.ok && isNonpos I.hi then 1 else if posI I then 0 else -1

/-- The admissible values of a membership bit with status `st`. -/
@[inline] def bitsOf (st : Int) : List Nat :=
  if st = 1 then [1] else if st = 0 then [0] else [0, 1]

/-- **`count_states`** from the four membership enclosures: the possible `(k₂', k₃')`, in the
order of the Python loops, without repetitions. -/
def countStatesOf (f : Fin 4 → Ival α) : List (Nat × Nat) :=
  let st : Fin 4 → Int := fun k => status (f k)
  let all := (bitsOf (st 0)).flatMap fun o2 => (bitsOf (st 1)).flatMap fun o3 =>
    if o2 > o3 then [] else
    (bitsOf (st 2)).flatMap fun p32 => (bitsOf (st 3)).flatMap fun p23 =>
      if p32 > p23 then [] else [(o2 + p32, o3 + p23)]
  all.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []

/-! ## The 19 singular functions -/

/-- `j_sqrt1`: `√a` to first order. -/
def jSqrt1 (a : Jet α) : Jet α :=
  let v := a.v.sqrt
  ⟨v, T3.ofFn fun i => divZ (a.g.get i) (twoI.mul v), bad3⟩

/-- The first-order jet of `1`. -/
@[inline] def jUnit : Jet α := jConst Ival.one

/-- **`sing_jets`**: the 19 functions of `e4 cells.sing_funcs` to first order, with
`(hasX, hasY)`. -/
def singJets (X : Base α) : (Fin 19 → Jet α) × Bool × Bool :=
  let s0 := jSub X.r2 X.w2
  let s1 := jSub X.r3 X.w3
  let s2 := jSub X.d23 X.w2
  let s3 := jSub X.d23 X.w3
  let s4 := jSub X.d23 (jAdd X.w2 X.w3)
  let s5 := jSub X.d23 (jSub X.w3 X.w2)
  let s6 := jSub X.w2 X.s
  let s7 := jSub X.w2 (jAdd X.r2 X.r3)
  let s8 := jSub X.w3 (jScale twoI X.r3)
  let s9 := jSub X.w2 (jScale twoI X.r2)
  let s10 := jSub (jSub X.r3 X.r2) X.w3
  let s11 := jSub X.w3 (jAdd X.r2 X.r3)
  let s12 := X.w2
  let W2S := jMul 1 X.w2 X.w2
  let R2S := jMul 1 X.r2 X.r2
  let R3S := jMul 1 X.r3 X.r3
  let M := jScale twoI (jMul 1 X.r2 X.r3)
  -- X: cX = 1 - (w3/r3)²/2
  let q := jMul 1 X.w3 (jRecip 1 X.r3)
  let CX := jSub jUnit (jScale (Ival.ofDyadic 1 1) (jMul 1 q q))
  let CX2 := jMul 1 CX CX
  let s17 := jSub CX2 jUnit
  let hasX := ltC CX.v.hi oneDn && ltC (neg oneDn) CX.v.lo && CX.v.ok
  let sx : Jet α × Jet α :=
    if hasX then
      let SX := jSqrt1 (jSub jUnit CX2)
      let A := jSub (jAdd R2S R3S) W2S
      let E := jMul 1 X.co CX
      let G := jMul 1 X.si SX
      (jSub A (jMul 1 M (jAdd E G)), jSub A (jMul 1 M (jSub E G)))
    else (jUnit, jUnit)
  -- Y: cY = (r2² + r3² - w3²)/(2 r2 r3)
  let CY := jMul 1 (jSub (jAdd R2S R3S) (jMul 1 X.w3 X.w3)) (jRecip 1 M)
  let CY2 := jMul 1 CY CY
  let s18 := jSub CY2 jUnit
  let hasY := ltC CY.v.hi oneDn && ltC (neg oneDn) CY.v.lo && CY.v.ok
  let sy : Jet α × Jet α :=
    if hasY then
      let SY := jSqrt1 (jSub jUnit CY2)
      let E := jMul 1 X.co CY
      let G := jMul 1 X.si SY
      let TW := jScale twoI R2S
      (jSub (jMul 1 TW (jSub jUnit (jAdd E G))) W2S, jSub (jMul 1 TW (jSub jUnit (jSub E G))) W2S)
    else (jUnit, jUnit)
  let L : List (Jet α) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, sx.1, sx.2, sy.1,
    sy.2, s17, s18]
  let S : Fin 19 → Jet α := fun f => L.getD f.val jZero
  (S, hasX, hasY)

/-- **`sing_ranges`**: enclosures over the cell of the 19 functions (mean-value form around the
centre; rows 0-3 also met with `memRanges`). -/
def singRanges (L : LevelC α) (B : Box α) : Fin 19 → Ival α :=
  let Sb := singJets (baseJets L B)
  let Sc := singJets (baseJets L (centreBox B))
  let hw := hwOf B
  let G := memRanges L B
  let one (f : Fin 19) : Ival α :=
    if (f.val = 13 || f.val = 14) && Sb.2.1 != Sc.2.1 then badIv
    else if (f.val = 15 || f.val = 16) && Sb.2.2 != Sc.2.2 then badIv
    else
      let F := (jTighten (Sb.1 f) (Sc.1 f).v hw).v
      if h : f.val < 4 then
        let g := G ⟨f.val, h⟩
        if F.ok && g.ok then F.meet g else if g.ok then g else F
      else F
  let L : List (Ival α) := (List.finRange 19).map one
  fun f => L.getD f.val badIv

/-- **`count_states`** of a cell. -/
def countStates (L : LevelC α) (B : Box α) : List (Nat × Nat) :=
  let F := singRanges L B
  countStatesOf fun k => F ⟨k.val, by have := k.isLt; omega⟩

/-- **`_lin_range`**: the range of `cw₂ w₂ + cw₃ w₃ + cr₃ r₃ + cs s` over the box from the two
extreme corners. A coefficient that vanishes as an integer combination is exactly zero for every
`κ`, so either corner serves. -/
def linRange (L : LevelC α) (B : Box α) (cw2 cr3 cs cw3 : Int) : Ival α :=
  let dr3 := ((Ival.ofInt (cw2 + cw3)).mul L.k1).add (Ival.ofInt cr3)
  let ds := ((Ival.ofInt (-cw2)).mul L.ik).add (Ival.ofInt cs)
  let r3up : Option Bool := if cw2 + cw3 = 0 && cr3 = 0 then some true
    else if dr3.certNonneg then some true else if dr3.certNonpos then some false else none
  let sup : Option Bool := if cw2 = 0 && cs = 0 then some true
    else if ds.certNonneg then some true else if ds.certNonpos then some false else none
  match r3up, sup with
  | some a, some b =>
    let atC (r3 s : α) : Ival α :=
      ((((Ival.ofInt cw2).mul (w2Pt L r3 s)).add ((Ival.ofInt cw3).mul (w3Pt L r3))).add
        ((Ival.ofInt cr3).mul (Ival.point r3))).add ((Ival.ofInt cs).mul (Ival.point s))
    let lo := atC (if a then B.r3lo else B.r3hi) (if b then B.slo else B.shi)
    let hi := atC (if a then B.r3hi else B.r3lo) (if b then B.shi else B.slo)
    Ival.mkChk lo.lo hi.hi (lo.ok && hi.ok)
  | _, _ => badIv

/-- The triple-point tests of `sing_free_nat` for one sign pair: `|v| > 0` for both signs. -/
@[inline] def twoNz (a m e g : Ival α) : Bool :=
  nzI (a.sub (m.mul (e.add g))) && nzI (a.sub (m.mul (e.sub g)))

/-- **`sing_free_nat`**: the 19 functions certified nonzero by natural enclosures. -/
def singFreeNat (L : LevelC α) (B : Box α) : Bool :=
  let f := memRanges L B
  if !(nzI (f 0) && nzI (f 1) && nzI (f 2) && nzI (f 3)) then false else
  let d := (d23sqRange B).sqrt
  let w2 := w2Range L B
  let w3 := w3Range L B
  if !(nzI (d.sub (linRange L B 1 0 0 1))) then false else
  if !(nzI (d.sub ((Ival.mkChk B.slo B.shi true).mul L.ik))) then false else
  if !(nzI (linRange L B 1 0 (-1) 0) && nzI (linRange L B 1 (-2) 1 0) &&
      nzI (linRange L B 0 (-2) 0 1) && nzI (linRange L B 1 (-2) 2 0) &&
      nzI (linRange L B 0 0 1 (-1)) && nzI (linRange L B 0 (-2) 1 1) && nzI w2) then false else
  let R3 := Ival.mkChk B.r3lo B.r3hi true
  let r2 := R3.sub (Ival.mkChk B.slo B.shi true)
  let C := cosIvM B.phlo B.phhi
  let S := sinIvM B.phlo B.phhi
  let w2s := w2.sqr
  let one : Ival α := Ival.one
  -- X
  let cx := one.sub ((Ival.ofDyadic 1 1).mul (L.k1.add (divZ L.w0 R3)).sqr)
  let inX := ltC cx.hi oneDn && ltC (neg oneDn) cx.lo && cx.ok
  let outX := cx.ok && (ltC oneUp cx.lo || ltC cx.hi (neg oneUp))
  let okX :=
    if inX then
      let sx := (one.sub cx.sqr).sqrt
      let a := (r2.sqr.add R3.sqr).sub w2s
      let m := twoI.mul (r2.mul R3)
      twoNz a m (C.mul cx) (S.mul sx)
    else outX
  if !okX then false else
  -- Y
  let a := (r2.sqr.add R3.sqr).sub w3.sqr
  let cy := divZ a (twoI.mul (r2.mul R3))
  let inY := ltC cy.hi oneDn && ltC (neg oneDn) cy.lo && cy.ok
  let outY := cy.ok && (ltC oneUp cy.lo || ltC cy.hi (neg oneUp))
  if inY then
    let sy := (one.sub cy.sqr).sqrt
    let e := C.mul cy
    let g := S.mul sy
    let tw := twoI.mul r2.sqr
    nzI ((tw.mul (one.sub (e.add g))).sub w2s) && nzI ((tw.mul (one.sub (e.sub g))).sub w2s)
  else outY

/-- **`sing_free`**. -/
def singFree (L : LevelC α) (B : Box α) : Bool :=
  let F := singRanges L B
  if (List.finRange 19).all fun f => nzI (F f) then true else singFreeNat L B

/-- A split point of `[lo, hi]` (the midpoint rounded down, kept in `[lo, hi]`; the last test
certifies `lo ≤ m ≤ hi`, which the first two decide for finite `Float` values). -/
def midIn (lo hi : α) : α :=
  let m := mulDn (addDn lo hi) (ofDyadicDn 1 1)
  if le m lo then lo else if le hi m then hi else if isFin m && le lo m && le m hi then m else lo

/-- The eight halves of a box. -/
def halves (B : Box α) : List (Box α) :=
  let a := midIn B.r3lo B.r3hi
  let b := midIn B.slo B.shi
  let c := midIn B.phlo B.phhi
  [0, 1].flatMap fun i => [0, 1].flatMap fun j => [0, 1].map fun k =>
    (⟨if i = 0 then B.r3lo else a, if i = 0 then a else B.r3hi,
      if j = 0 then B.slo else b, if j = 0 then b else B.shi,
      if k = 0 then B.phlo else c, if k = 0 then c else B.phhi⟩ : Box α)

/-- **`sing_free_split`** with `nsplit = 2`. -/
def singFreeSplit (L : LevelC α) (B : Box α) : Bool :=
  singFree L B || (halves B).all (singFree L)

/-! ## Regions and the bounds of one box -/

/-- One output row: `M⁻`, `W_ab⁻` (`= I_X⁻`), `V_ab⁺` (`ab ≠ 00`), `D⁺`, `D⁻`; `ok` when `D⁺` is
finite. Index `ab`: `0 = 00`, `1 = 10`, `2 = 01`, `3 = 11` for `W`; `0 = 10`, `1 = 01`, `2 = 11`
for `V`. -/
structure MRow (α : Type) where
  M : α
  W : Fin 4 → α
  V : Fin 3 → α
  Dp : α
  Dm : α
  ok : Bool

/-- Cell types (`T_*` of Python). -/
inductive CType where
  | zero
  | trivial
  | plain
  | peano
  | count2
  | drop3
  deriving DecidableEq, Repr

/-- The five regions of a cell: the cell and its sub-cells `k = 1 + ir + 2 js`. -/
def regions (B : Box α) : Fin 5 → Box α :=
  let rm := midIn B.r3lo B.r3hi
  let sm := midIn B.slo B.shi
  fun k => match k with
    | 0 => B
    | 1 => ⟨B.r3lo, rm, B.slo, sm, B.phlo, B.phhi⟩
    | 2 => ⟨rm, B.r3hi, B.slo, sm, B.phlo, B.phhi⟩
    | 3 => ⟨B.r3lo, rm, sm, B.shi, B.phlo, B.phhi⟩
    | 4 => ⟨rm, B.r3hi, sm, B.shi, B.phlo, B.phhi⟩

/-- The width intervals of a box (lower ends raised to `0`). -/
def widths (B : Box α) : T3 (Ival α) :=
  let w (lo hi : α) : Ival α := raise0 ((Ival.point hi).sub (Ival.point lo))
  ⟨w B.r3lo B.r3hi, w B.slo B.shi, w B.phlo B.phhi⟩

/-- `D±` of a region with the rho jet of the cell (`_rho_only`; both sides of `l12_bounds`). -/
def rhoBounds (L : LevelC α) (rho : Jet α) (R : Box α) : (α × Bool) × (α × Bool) :=
  let c := (baseJets L (centreBox R)).rho.v
  l12Bounds c rho (widths R) true

/-- `D⁺` of a region when `r₂ ≤ 0` may occur: volume times the largest density on the part
`r₂ > 0`. -/
def rhoMaxD (R : Box α) : α × Bool :=
  let q0 := subUp R.r3hi R.slo
  if leFin q0 zeroDn then (zeroUp, isNonneg (zeroUp : α)) else
  let q := if isNonneg q0 then q0 else if leFin q0 zeroUp then zeroUp else q0
  let m := (((Ival.point q).npow 3).mul (Ival.point R.r3hi)).mul
    (expNegIv (piI.mul (Ival.point R.r3lo).sqr))
  let m' := fourPi2.mul m
  let w := widths R
  let V := (w.x.mul w.y).mul w.z
  let U := V.mul (Ival.point m'.hi)
  (U.hi, U.ok && m'.ok && isFin q0 && isNonneg q)

/-- The row of value `0`: lower bounds `0`, `V⁺ = D⁺`. -/
def row0 (D : (α × Bool) × (α × Bool)) : MRow α :=
  ⟨zeroDn, fun _ => zeroDn, fun _ => D.2.1, D.2.1, if D.1.2 then D.1.1 else zeroDn, D.2.2⟩

/-- The final clamps: lower columns raised to `0` (`not (v > 0)`), `V⁺` lowered to `D⁺`. -/
def clampLo (v : α × Bool) : α := if v.2 && isPos v.1 then v.1 else zeroDn

def clampV (D : α) (v : α × Bool) : α := if v.2 && le v.1 D && !(le D v.1) then v.1 else D

/-- **`_bounds_box`** for the first `nreg` regions (`1` or `5`): the rows and the cell type. -/
def boundsBox (L : LevelC α) (B : Box α) (nreg : Nat) : List (MRow α) × CType :=
  let RB := regions B
  let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
  let base := baseJets L B
  let rbA : Array ((α × Bool) × (α × Bool)) :=
    (List.finRange 5).toArray.map fun k => if k.val < nreg then rhoBounds L base.rho (RB k)
      else ((zeroDn, false), (zeroUp, false))
  let rb : Fin 5 → (α × Bool) × (α × Bool) := fun k => rbA.getD k.val ((zeroDn, false), (zeroUp, false))
  let w2 := w2Range L B
  let w3 := w3Range L B
  let r2 := (Ival.point B.r3lo).sub (Ival.point B.shi)
  let r2le0 := !(r2.ok && isPos r2.lo)
  let DkA : Array ((α × Bool) × (α × Bool)) := (List.finRange 5).toArray.map fun k =>
    if r2le0 then ((zeroDn, true), rhoMaxD (RB k)) else rb k
  let Dk : Fin 5 → (α × Bool) × (α × Bool) := fun k => DkA.getD k.val ((zeroDn, false), (zeroUp, false))
  let zeroRows := ks.map fun k => row0 (Dk k)
  if !(w2.ok && w3.ok) || le w2.hi zeroDn || le w3.hi zeroDn then (zeroRows, .zero) else
  if !(isPos w2.lo && isPos w3.lo) || r2le0 || (le B.slo zeroDn && le B.phlo zeroDn) then
    (zeroRows, .trivial) else
  let st := countStates L B
  let ns := st.length
  if ns ≥ 3 || ns = 0 then (zeroRows, .drop3) else
  let kk : List (Nat × Nat) :=
    match st with
    | [a] => [a]
    | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
    | _ => []
  let sfree := ns = 1 && singFreeSplit L B
  let order := if sfree then 2 else 1
  let C0 := centreIntegrands L B kk
  let J := boxJets L B order C0.1 C0.2.1 kk
  let peano := order = 2 && J.1.hok
  let FcA : Array (List (Fin 9 → Ival α)) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then C0.2.2 else if k.val < nreg then (centreIntegrands L (RB k) kk).2.2 else []
  let FJ := J.2.map (·.f)
  let rowOf (k : Fin 5) : MRow α :=
    let D := Dk k
    let Dp := D.2.1
    let W := widths (RB k)
    let fcs := FcA.getD k.val []
    let bnd : Array (Array ((α × Bool) × (α × Bool))) := ((fcs.zip FJ).map fun p =>
      (List.finRange 9).toArray.map fun q =>
        if q.val = 0 then ((zeroDn, false), (zeroUp, false)) else l12Bounds (p.1 q) (p.2 q) W peano).toArray
    let none2 : (α × Bool) × (α × Bool) := ((zeroDn, false), (zeroUp, false))
    let LB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val none2).1
    let UB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val none2).2
    let Dm := if D.1.2 then D.1.1 else zeroDn
    if ns = 1 then
      ⟨clampLo (LB 0 1), fun ab => clampLo (LB 0 ⟨2 + ab.val, by have := ab.isLt; omega⟩),
        fun v => clampV Dp (UB 0 ⟨6 + v.val, by have := v.isLt; omega⟩), Dp, Dm, D.2.2⟩
    else
      ⟨clampLo (LB 0 1), fun ab => if ab.val = 0 then clampLo (LB 0 2) else zeroDn,
        fun v =>
          let a := UB 1 ⟨6 + v.val, by have := v.isLt; omega⟩
          let b := UB 2 ⟨6 + v.val, by have := v.isLt; omega⟩
          clampV Dp (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)), Dp, Dm, D.2.2⟩
  let rows := ks.map rowOf
  (rows, if ns = 1 then (if peano then .peano else .plain) else .count2)

/-! ## Refinement -/

/-- The rowwise sum of two rows (lower columns rounded down, upper columns up). -/
def addRow (a b : MRow α) : MRow α :=
  ⟨addDn a.M b.M, fun i => addDn (a.W i) (b.W i), fun i => addUp (a.V i) (b.V i),
    addUp a.Dp b.Dp, addDn a.Dm b.Dm,
    a.ok && b.ok && isFin (addUp a.Dp b.Dp) && isFin (addDn a.M b.M) && isFin (addDn a.Dm b.Dm) &&
      (List.finRange 4).all (fun i => isFin (addDn (a.W i) (b.W i))) &&
      (List.finRange 3).all (fun i => isFin (addUp (a.V i) (b.V i)))⟩

/-- The zero row. -/
def zeroRow : MRow α := ⟨zeroDn, fun _ => zeroDn, fun _ => zeroUp, zeroUp, zeroDn, true⟩

/-- **`refine_region`**: the bounds of a box as one region, or, for a box with two or more count
states and `dep < maxdepth`, the sum over its eight halves. -/
def refineRegion (L : LevelC α) : Nat → Box α → MRow α
  | 0, B => ((boundsBox L B 1).1.headD zeroRow)
  | fuel + 1, B =>
    let r := boundsBox L B 1
    if r.2 = .count2 || r.2 = .drop3 then
      (halves B).foldl (fun acc H => addRow acc (refineRegion L fuel H)) zeroRow
    else r.1.headD zeroRow

/-- The better of two rows of the same region (both valid). -/
def bestRow (a b : MRow α) : MRow α :=
  let D := if b.ok && le b.Dp a.Dp then b.Dp else a.Dp
  let lo (x y : α) : α := if le y x then x else y
  let hi (x y : α) : α := if le x y then x else y
  let M := lo a.M b.M
  let W := fun i => lo (a.W i) (b.W i)
  let V := fun i => hi (a.V i) (b.V i)
  ⟨if isPos M then M else zeroDn, fun i => if isPos (W i) then W i else zeroDn,
    fun i => if le (V i) D && !(le D (V i)) then V i else D, D,
    lo a.Dm b.Dm, a.ok⟩

/-- **`cell_bounds_ref`** with `depth_count = 1`, `refine_sing = 1` (`cell_bounds`): the rows of
the cell and its four sub-cells, and the type of the unrefined cell. -/
def cellBounds (L : LevelC α) (B : Box α) : List (MRow α) × CType :=
  let r := boundsBox L B 5
  let dep : Option Nat :=
    if r.2 = .count2 || r.2 = .drop3 then some 1 else if r.2 = .plain then some 0 else none
  match dep with
  | none => r
  | some d =>
    let RB := regions B
    let sub : List (MRow α) := [1, 2, 3, 4].map fun (k : Fin 5) => refineRegion L d (RB k)
    let cellRow := sub.foldl addRow zeroRow
    let refined := cellRow :: sub
    ((r.1.zip refined).map fun p => if p.2.ok then bestRow p.1 p.2 else p.1, r.2)

end MainCell

end Gap2

end TSPCheckL2
