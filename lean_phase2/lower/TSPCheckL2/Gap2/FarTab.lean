/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.FarSweep
import TSPCheckL2.Gap2.FcMin

/-!
# Gap term, far tables of one `(r₃, s)` box (`_far_point`, `far_tables` of `vp_tables.py`)

`farPoint` computes at a grid point `u` the six `gbox` enclosures, the area bounds `aLo` at `r₃^{lo}`
and `aHi` at `r₃^{hi}`, the tests `o ∈ X` (`koSure` at `r₃^{hi}`, `koNever` at `r₃^{lo}`) and the
box lower bound of `fc`. `mkSteps` turns the `u` grid into steps `[u_a, u_b]` with their arcs
(`R`, `G` sure at `u_a` and possible at `u_b`; `B` sure at `u_b` and possible at `u_a`), the
Poisson data and the radial factors, and stops early (a last step `[u_b, u_max]` with the full
circle and `Q(0, A(u_b))`) when that remainder is below `2^{-40}`. `binTab` adds the steps for one
`φ` bin; `farTab` does this for every bin. Soundness: `TSPConstantL2/Gap2Cert/FarTabSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- A box `[r₃^{lo}, r₃^{hi}] × [s^{lo}, s^{hi}]`. -/
structure Box (α : Type) where
  r3lo : α
  r3hi : α
  slo : α
  shi : α

/-- `ρ = u + r₃`. -/
def famP (u : α) : AffIv α := ⟨Ival.point u, Ival.ofInt 1, Ival.ofInt 0⟩

/-- `r = r₃` (families about `p₃`). -/
def famQ3 : AffIv α := ⟨Ival.ofInt 0, Ival.ofInt 1, Ival.ofInt 0⟩

/-- `r = r₃ - s` (families about `p₂`). -/
def famQ2 : AffIv α := ⟨Ival.ofInt 0, Ival.ofInt 1, Ival.ofInt (-1)⟩

/-- `R = u/κ` (`R₃`). -/
def famRR3 (L : LevelC α) (u : α) : AffIv α := ⟨(Ival.point u).mul L.ik, Ival.ofInt 0, Ival.ofInt 0⟩

/-- `R = (u - c - t)/κ + (1/κ - 1) r₃` (`G₃`, `G₂`). -/
def famRG (L : LevelC α) (u : α) : AffIv α :=
  ⟨((Ival.point u).add L.ct).mul L.ik, L.k1, Ival.ofInt 0⟩

/-- `R = (-c - t)/κ + (1/κ - 1) r₃` (`B₃`). -/
def famRB3 (L : LevelC α) : AffIv α := ⟨L.w0, L.k1, Ival.ofInt 0⟩

/-- `R = u/κ + s/κ` (`R₂`). -/
def famRR2 (L : LevelC α) (u : α) : AffIv α := ⟨(Ival.point u).mul L.ik, Ival.ofInt 0, L.ik⟩

/-- `R = (-c - t)/κ + (1/κ - 1) r₃ - s/κ` (`B₂`). -/
def famRB2 (L : LevelC α) : AffIv α := ⟨L.w0, L.k1, L.ik.neg⟩

/-- The data of one grid point. -/
structure FarPt (α : Type) where
  gR3 : GboxRes α
  gG3 : GboxRes α
  gB3 : GboxRes α
  gR2 : GboxRes α
  gG2 : GboxRes α
  gB2 : GboxRes α
  alo : α × Bool
  ahi : α × Bool
  koS : Bool
  koN : Bool
  fcl : α × Bool

/-- `_far_point`. -/
def farPoint (L : LevelC α) (B : Box α) (u : α) : FarPt α :=
  { gR3 := gboxIv (famP u) famQ3 (famRR3 L u) B.r3lo B.r3hi B.slo B.shi
    gG3 := gboxIv (famP u) famQ3 (famRG L u) B.r3lo B.r3hi B.slo B.shi
    gB3 := gboxIv (famP u) famQ3 (famRB3 L) B.r3lo B.r3hi B.slo B.shi
    gR2 := gboxIv (famP u) famQ2 (famRR2 L u) B.r3lo B.r3hi B.slo B.shi
    gG2 := gboxIv (famP u) famQ2 (famRG L u) B.r3lo B.r3hi B.slo B.shi
    gB2 := gboxIv (famP u) famQ2 (famRB2 L) B.r3lo B.r3hi B.slo B.shi
    alo := aLo L u B.r3lo
    ahi := aHi L u B.r3hi
    koS := koSure L u B.r3hi
    koN := koNever L u B.r3lo
    fcl := fcMinBox L u B.r3lo B.r3hi B.slo B.shi }

/-- Sure half-width from a `gbox` result (empty if the box check failed). -/
def hwS (g : GboxRes α) : Hw α := if g.ok then haMinus g.gmax g.Rmin else .empty

/-- Possible half-width from a `gbox` result (full if the box check failed). -/
def hwP (g : GboxRes α) : Hw α := if g.ok then haPlus g.gmin else .full

/-- A lower area bound clamped at `0`: flag only if `0 ≤ val`. -/
def areaLo (p : α × Bool) : α × Bool :=
  if p.2 && isNonneg p.1 then p
  else
    let z : α := ofDyadicUp 0 0
    (z, isNonneg z && isNonpos z)

/-- The Poisson data of the step from the points at `u_a` and `u_b`. -/
def stepQ (P0 P1 : FarPt α) : StepQ α :=
  let a := areaLo P0.alo
  let b := P1.ahi
  let kom := if P0.koS then 1 else 0
  { q0 := withFlag a.2 (qUp a.1 0)
    q1 := withFlag a.2 (qUp a.1 1)
    q2 := withFlag a.2 (qUp a.1 2)
    d0 := minLo (withFlag a.2 (dqLo a.1 0)) (withFlag b.2 (dqLo b.1 0))
    d1 := minLo (withFlag a.2 (dqLo a.1 1)) (withFlag b.2 (dqLo b.1 1))
    d2 := minLo (withFlag a.2 (dqLo a.1 2)) (withFlag b.2 (dqLo b.1 2))
    kom := kom
    kop := if P1.koN then kom else 1 }

/-- One step: the bin-independent data. -/
structure StepRec (α : Type) where
  ua : α
  ub : α
  /-- `false`: the remainder step (full circle, constant `rem` for the upper sums) -/
  normal : Bool
  S : StepQ α
  X0 : ArcSets α
  E0 : List α
  hsR2 : Hw α
  hpR2 : Hw α
  hsG2 : Hw α
  hpG2 : Hw α
  hsB2 : Hw α
  hpB2 : Hw α
  /-- `(u_b - u_a)(r₃^{hi} + (u_a + u_b)/2)` rounded up -/
  fu : α × Bool
  /-- `(u_b - u_a)(r₃^{lo} + (u_a + u_b)/2) fc⁻` rounded down -/
  flc : α × Bool
  /-- the lower sums of the step are used -/
  lok : Bool
  /-- the remainder bound -/
  rem : α × Bool

/-- The empty arc sets. -/
def arcsNil : ArcSets α := ⟨[], [], [], [], [], [], [], [], [], [], [], []⟩

/-- A normal step. -/
def normalStep (B : Box α) (ua ub : α) (P0 P1 : FarPt α) : StepRec α :=
  let X0 : ArcSets α :=
    { arcsNil with
      sR3 := arc0S (hwS P0.gR3), pR3 := arc0P (hwP P1.gR3)
      sG3 := arc0S (hwS P0.gG3), pG3 := arc0P (hwP P1.gG3)
      sB3 := arc0S (hwS P1.gB3), pB3 := arc0P (hwP P0.gB3) }
  let du := subLo (chk ub) (chk ua)
  let fl := mulLo du (addLo (chk B.r3lo) (mulLo (cDn 1 1) (addLo (chk ua) (chk ub))))
  let flc := mulLo fl P0.fcl
  { ua := ua, ub := ub, normal := true, S := stepQ P0 P1, X0 := X0, E0 := ends0 X0
    hsR2 := hwS P0.gR2, hpR2 := hwP P1.gR2, hsG2 := hwS P0.gG2, hpG2 := hwP P1.gG2
    hsB2 := hwS P1.gB2, hpB2 := hwP P0.gB2
    fu := mulHi (subHi (chk ub) (chk ua))
      (addHi (chk B.r3hi) (mulHi (cUp 1 1) (addHi (chk ua) (chk ub))))
    flc := flc
    lok := P0.fcl.2 && isNonneg P0.fcl.1 && flc.2 && isNonneg flc.1
    rem := zHi }

/-- The remainder bound `2π (u_max - u_b)(r₃^{hi} + (u_b + u_max)/2) Q(0, A(u_b))`. -/
def remVal (B : Box α) (ub umax : α) (P1 : FarPt α) : α × Bool :=
  let a := areaLo P1.alo
  let tp : α × Bool := mulHi (cUp 2 0) piHi
  mulHi (mulHi (mulHi tp (subHi (chk umax) (chk ub)))
    (addHi (chk B.r3hi) (mulHi (cUp 1 1) (addHi (chk ub) (chk umax)))))
    (withFlag a.2 (qUp a.1 0))

/-- The remainder step `[u_b, u_max]`. -/
def remStep (ub umax : α) (r : α × Bool) : StepRec α :=
  { ua := ub, ub := umax, normal := false, S := ⟨zHi, zHi, zHi, zLo, zLo, zLo, 0, 0⟩,
    X0 := arcsNil, E0 := [], hsR2 := .empty, hpR2 := .full, hsG2 := .empty, hpG2 := .full,
    hsB2 := .empty, hpB2 := .full, fu := zHi, flc := zLo, lok := false, rem := r }

/-- The tolerance of the early stop, `2^{-40}`. -/
@[inline] def remTol : α := ofDyadicDn 1 40

/-- The steps of the grid `u_a :: rest` (point data `P0` at `u_a`), with the early stop. -/
def mkSteps (L : LevelC α) (B : Box α) (umax : α) : α → FarPt α → List α → List (StepRec α)
  | _, _, [] => []
  | ua, P0, ub :: rest =>
    let P1 := farPoint L B ub
    let st := normalStep B ua ub P0 P1
    match rest with
    | [] => [st]
    | _ :: _ =>
      let r := remVal B ub umax P1
      if r.2 && leFin r.1 remTol then [st, remStep ub umax r]
      else st :: mkSteps L B umax ub P1 rest

/-- The arc sets of a normal step for the bin `[φ_lo, φ_hi]`. -/
def StepRec.arcs (st : StepRec α) (phl phh : α) : ArcSets α :=
  { st.X0 with
    sR2 := arcSure phl phh st.hsR2, pR2 := arcPoss phl phh st.hpR2
    sG2 := arcSure phl phh st.hsG2, pG2 := arcPoss phl phh st.hpG2
    sB2 := arcSure phl phh st.hsB2, pB2 := arcPoss phl phh st.hpB2 }

/-- `acc + up(f r)` with a flag. -/
@[inline] def addFU (acc : α) (f : α × Bool) (r : α) : α × Bool :=
  let m := mulUp f.1 r
  let s := addUp acc m
  (s, f.2 && isFin acc && isFin f.1 && isFin r && isFin m && isFin s)

/-- `acc + dn(f r)` if `use` and `r ≥ 0` is certified. -/
@[inline] def addFL (acc : α) (f : α × Bool) (r : α) (use : Bool) : α × Bool :=
  if use && isNonneg r then
    let m := mulDn f.1 r
    let s := addDn acc m
    (s, isFin acc && isFin f.1 && isFin r && isFin m && isFin s)
  else (acc, true)

/-- Add one step to the table of the bin `[φ_lo, φ_hi]`. -/
def binStep (phl phh : α) (T : Acc8 α) (st : StepRec α) : Acc8 α :=
  if st.normal then
    let A := farSweep st.S (st.arcs phl phh) st.E0
    let r00 := addFU T.u00 st.fu A.u00
    let r10 := addFU T.u10 st.fu A.u10
    let r01 := addFU T.u01 st.fu A.u01
    let r11 := addFU T.u11 st.fu A.u11
    let s00 := addFL T.l00 st.flc A.l00 st.lok
    let s10 := addFL T.l10 st.flc A.l10 st.lok
    let s01 := addFL T.l01 st.flc A.l01 st.lok
    let s11 := addFL T.l11 st.flc A.l11 st.lok
    ⟨r00.1, r10.1, r01.1, r11.1, s00.1, s10.1, s01.1, s11.1,
      T.ok && A.ok && r00.2 && r10.2 && r01.2 && r11.2 && s00.2 && s10.2 && s01.2 && s11.2⟩
  else
    let r00 := addFU T.u00 (chk (ofDyadicUp 1 0)) st.rem.1
    let r10 := addFU T.u10 (chk (ofDyadicUp 1 0)) st.rem.1
    let r01 := addFU T.u01 (chk (ofDyadicUp 1 0)) st.rem.1
    let r11 := addFU T.u11 (chk (ofDyadicUp 1 0)) st.rem.1
    ⟨r00.1, r10.1, r01.1, r11.1, T.l00, T.l10, T.l01, T.l11,
      T.ok && st.rem.2 && r00.2 && r10.2 && r01.2 && r11.2⟩

/-- The table of one bin: all steps. -/
def binTab (phl phh : α) (steps : List (StepRec α)) : Acc8 α := steps.foldl (binStep phl phh) acc0

/-- The last grid point `u_max`. -/
def farUmax : List α → α
  | [] => ofDyadicDn 0 0
  | u0 :: rest => (u0 :: rest).getLast?.getD u0

/-- The steps of a box and grid `u₀ :: rest` (`u₀ = 0`). -/
def farSteps (L : LevelC α) (B : Box α) (grid : List α) : List (StepRec α) :=
  match grid with
  | [] => []
  | u0 :: rest => mkSteps L B (farUmax grid) u0 (farPoint L B u0) rest

/-- The tables of all bins `[e_b, e_{b+1}]` of the edge list. -/
def binTabs (steps : List (StepRec α)) : List α → List (Acc8 α)
  | phl :: phh :: rest => binTab phl phh steps :: binTabs steps (phh :: rest)
  | _ => []

/-- The box and grid checks of `far_tables`: `0 < r₃^{lo} ≤ r₃^{hi}`, `0 ≤ s^{lo} ≤ s^{hi}`,
`r₃^{lo} - s^{hi} > 0`, the grid sorted with first value `0`. -/
def boxOk (B : Box α) (grid : List α) : Bool :=
  isPos B.r3lo && leFin B.r3lo B.r3hi && isNonneg B.slo && leFin B.slo B.shi &&
    isPos (subDn B.r3lo B.shi) && isFin B.r3lo && isFin B.shi && sortedChk grid &&
    (match grid with
      | [] => false
      | u0 :: _ => isNonneg u0 && isNonpos u0)

/-- **`far_tables`**: the flag of the box and the eight values of every bin. -/
def farTab (L : LevelC α) (B : Box α) (grid edges : List α) : Bool × List (Acc8 α) :=
  (boxOk B grid, binTabs (farSteps L B grid) edges)

end Gap2

end TSPCheckL2
