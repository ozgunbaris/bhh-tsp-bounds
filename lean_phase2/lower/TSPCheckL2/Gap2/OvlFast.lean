/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlMain
import TSPCheckL2.Gap2.MainFast
import TSPCheckL2.Gap2.OvlSweepFast

/-!
# A faster `corrBoxM` with the same values

`Ovl.Fast.corrBoxMF` computes `Ovl.corrBoxM` with less repeated work, over any `DirArith` instance;
`TSPConstantL2/Gap2Cert/OvlFastEq.lean` proves `corrBoxMF … = corrBoxM …` for every instance and
every input, so `Ovl.corrBoxM_farCorr` applies to it unchanged. The changes:

* main areas (`mainBoxLF`): the order-0 and order-1 geometry of the `nsplit³` sub-boxes uses
  `MainCell.Fast.geomFromBaseF`, which computes the three-disc arrangement certificate of a box
  once (`MainFastEq.geomFromBaseF_eq`);
* angle data of the sub-pieces (`PieceG`, `SubA`): the ends `θ_a`, `θ_b`, the sub-piece ends, the
  test that they increase, the finiteness tests and the two cosine ranges of `distRange`
  (`cos` over `(a₀, a₁]` for `d₃` and over `(a₀ - φ^hi, a₁ - φ^lo]` for `d₂`) do not depend on the
  `u` step, so they are computed once per box and shared by all `u` steps (`corrBox` computed
  them again at each of the up to `ugrid.size - 1` steps);
* sweep (`sweepF`): each sector step computes only the radial set of each disc that
  `sweepSector` reads (the sure set of `B₂^in`, `B₃^in`, `P₁^in`, the possible set of the other
  four discs); `spOf` computed both;
* sweep (`sweepK` of `OvlSweepFast.lean`, used by `pieceDataF`): the eleven sums and their flags
  are loop arguments and the bounds inside a sector are passed to continuations, so no pair is
  allocated for an intermediate bound (`OvlSweepFastEq.sweepK_fun`).
-/

namespace TSPCheckL2

namespace Gap2

namespace Ovl

namespace Fast

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Main areas -/

/-- `geomBox` with `geomFromBaseF`. -/
def geomBoxF (L : LevelC α) (B : MainCell.Box α) : MainCell.Geo α :=
  let C := (MainCell.Fast.geomFromBaseF 0 none ⟨zeroUp, zeroUp, zeroUp⟩
    (MainCell.baseJets L (MainCell.centreBox B))).centre
  MainCell.Fast.geomFromBaseF 1 (some C) (MainCell.hwOf B) (MainCell.baseJets L B)

/-- **`mainBoxL`** with `geomBoxF`. -/
def mainBoxLF (L : LevelC α) (r3lo r3hi slo shi phlo phhi : α) (n : Nat) : Option (MainBox α) :=
  let B : MainCell.Box α := ⟨r3lo, r3hi, slo, shi, phlo, phhi⟩
  if !(mainGate L B n) then none
  else
  let rows := (subBoxes B n).map fun b => rows7 (geomBoxF L b)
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

/-! ## The sweep with one radial set per disc -/

/-- The sure set of a disc in the sector `q` (`(spOf rel q).sure` without the possible set). -/
@[inline] def spSure (rel : RelD α) (q : Nat) : RIv α :=
  match rel with
  | none => RIv.emp
  | some (R, BE) => sureIv (sectorB BE q R.nh).1 R.phi

/-- The possible set of a disc in the sector `q` (`(spOf rel q).poss` without the sure set). -/
@[inline] def spPoss (rel : RelD α) (q : Nat) : RIv α :=
  match rel with
  | none => RIv.emp
  | some (R, BE) => possIv (sectorB BE q R.nh).2 R.plo

/-- **`sweepStep`** computing only the radial set that `sweepSector` reads for each disc. -/
def sweepStepF (gsPos : Bool) (gs ge : α × Bool) (ang : Array α) (r0 r1 r2 r3 r4 r5 r6 : RelD α)
    (A : Acc α) (q : Nat) : Acc α :=
  let wl := lo0 (chk (subDn (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn)))
  let wu := chk (subUp (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn))
  let S : SecSets α := ⟨spSure r0 q, spPoss r1 q, spSure r2 q, spPoss r3 q, spPoss r4 q,
    spSure r5 q, spPoss r6 q⟩
  sweepSector gsPos gs ge wl wu S A

/-- **`sweep`** with `sweepStepF`. -/
def sweepF (x0 y0 : α) (gs ge : α × Bool) (D : BoxDiscs α) (ang : Array α)
    (CS : Array (Ival α × Ival α)) : SweepRes α :=
  let r0 := relOf x0 y0 CS D.b2in
  let r1 := relOf x0 y0 CS D.b2out
  let r2 := relOf x0 y0 CS D.b3in
  let r3 := relOf x0 y0 CS D.b3out
  let r4 := relOf x0 y0 CS D.oout
  let r5 := relOf x0 y0 CS D.p1in
  let r6 := relOf x0 y0 CS D.p1out
  let gsPos := gs.2 && pos gs.1
  let res := (List.range (ang.size - 1)).foldl
    (sweepStepF gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) accInit
  let sl := mulHi (chk (subUp piH piL)) (mulHi gs gs)
  let cut (v : α × Bool) : α × Bool := if gsPos then lo0 (subLo v sl) else v
  { s23 := cut res.s23, s2 := cut res.s2, s3 := cut res.s3
    fl := ⟨cut res.l00, cut res.l10, cut res.l01, cut res.l11⟩
    fu := ⟨res.u00, res.u10, res.u01, res.u11⟩ }

/-- **`pieceData`** with `sweepK` (`OvlSweepFast.lean`). -/
def pieceDataF (X : Ctx α) (U : UStep α) (tha thb : α) : Option (PieceD α) :=
  let xd := xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb
  if !(xd.2.2.1.2 && xd.2.2.2.2) then none
  else
  let Q := preOf X (sweepK xd.1 xd.2.1 xd.2.2.1 xd.2.2.2 X.D X.ang X.CS)
  if !(pos Q.s2 || pos Q.s3 || pos Q.s23 || posB Q.fl.v10 || posB Q.fl.v01 || posB Q.fl.v11) then
    none
  else some ⟨Q.fl, Q.fu, Q.s2, Q.s3, Q.s23, buildCov U.M Q.s2 Q.s3 Q.s23⟩

/-- **`pieceVal`** with `pieceDataF`. -/
def pieceValF (X : Ctx α) (U : UStep α) (subs : List (Option (Array (Int × Int × Int))))
    (aAt : Nat → α) (tha thb : α) : (α × Bool) × Bool :=
  match pieceDataF X U tha thb with
  | none => (zLo, false)
  | some P =>
    (((List.range X.nsub).foldl (subStep X U P aAt subs) (zLo, Array.replicate 64 none)).1, true)

/-! ## Angle data shared by the `u` steps -/

/-- `distRange` with the cosine range `C` of the angle interval given. -/
def distRangeC (C : Ival α) (rlo1 rhi1 rlo2 rhi2 : α) : (α × Bool) × (α × Bool) :=
  let mn := edgeMin4 rlo1 rhi1 rlo2 rhi2 C
  let finOK := isFin rlo1 && isFin rhi1 && isFin rlo2 && isFin rhi2
  let mn' := if mn.2 && chOK C && finOK then lo0 mn else zLo
  (sqrtLo mn', sqrtHi (cornerMax rlo1 rhi1 rlo2 rhi2 C))

/-- The angle data of the sub-piece `(a₀, a₁]` of a box: the finiteness tests of `subOf` and the
cosine ranges of the two `distRange` calls. -/
structure SubA (α : Type) where
  fin : Bool
  c3 : Ival α
  c2 : Ival α

/-- The angle data of the sub-piece `(a₀, a₁]`. -/
def mkSubA (X : Ctx α) (a0 a1 : α) : SubA α :=
  ⟨isFin a0 && isFin a1 && isFin (subDn a0 X.phhi) && isFin (subUp a1 X.phlo),
    cosRange a0 a1, cosRange (subDn a0 X.phhi) (subUp a1 X.phlo)⟩

/-- **`subOf`** with the angle data given. -/
def subOfF (X : Ctx α) (U : UStep α) (S : SubA α) : Option (Array (Int × Int × Int)) × Bool :=
  if !(S.fin && isNonneg U.rho0 && isFin U.rho1) then (none, false)
  else
  let d3 := distRangeC S.c3 U.rho0 U.rho1 X.r3lo X.r3hi
  if !(d3.1.2 && U.r3x.2 && ltC U.r3x.1 d3.1.1) then (none, true)
  else
  let d2 := distRangeC S.c2 U.rho0 U.rho1 X.r2lo X.r2hi
  if !(d2.1.2 && U.r2x.2 && ltC U.r2x.1 d2.1.1) then (none, true)
  else
  let sv := svOf X U d2 d3
  if (sv.filter (· < 0)).length > 6 then (none, false) else (some (statesOf sv), false)

/-- The angle data of the piece `jt`: its ends, the sub-piece step, the data of its sub-pieces and
the test that the sub-piece ends increase. -/
structure PieceG (α : Type) where
  tha : α
  thb : α
  dsub : α
  subs : List (SubA α)
  incr : Bool

/-- The angle data of the piece `jt` of a box. -/
def mkPG (X : Ctx α) (jt : Nat) : PieceG α :=
  let tha := X.thAt jt
  let thb := X.thAt (jt + 1)
  let dsub := divDn (subDn thb tha) (ofDyadicUp X.nsub 0)
  let aAt := aAtOf X.nsub tha thb dsub
  ⟨tha, thb, dsub, (List.range X.nsub).map fun sp => mkSubA X (aAt sp) (aAt (sp + 1)),
    (List.range X.nsub).all fun k => ltC (aAt k) (aAt (k + 1))⟩

/-- **`thStep`** with the angle data of the piece given. -/
def thStepF (X : Ctx α) (U : UStep α) (st : (α × Bool) × Nat × Nat × Nat) (G : PieceG α) :
    (α × Bool) × Nat × Nat × Nat :=
  let aAt := aAtOf X.nsub G.tha G.thb G.dsub
  let subsL := G.subs.map (subOfF X U)
  let subs := subsL.map (·.1)
  let nr2 := (subsL.filter (·.2)).length
  let nka := (subs.filter Option.isSome).length
  if nka = 0 || !U.Mok || !G.incr then (st.1, st.2.1, st.2.2.1 + nka, st.2.2.2 + nr2)
  else
    let pv := pieceValF X U subs aAt G.tha G.thb
    let tot' := if pv.2 && posB pv.1 then addL st.1 pv.1 else st.1
    (tot', st.2.1 + (if pv.2 then 1 else 0), st.2.2.1 + nka, st.2.2.2 + nr2)

/-- **`uStep`** with the angle data of the pieces given. -/
def uStepF (X : Ctx α) (ugrid : Array α) (pgs : List (PieceG α))
    (st : (α × Bool) × Nat × Nat × Nat × Nat × Bool) (qu : Nat) :
    (α × Bool) × Nat × Nat × Nat × Nat × Bool :=
  if st.2.2.2.2.2 then st
  else
  let ua := ugrid.getD qu zeroDn
  let ub := ugrid.getD (qu + 1) zeroDn
  let Alo := aLo X.L ua X.r3lo
  let Ahi := aHi X.L ub X.r3hi
  let A0 : α := if Alo.2 then Alo.1 else zeroDn
  let qhi := cdf2Hi A0
  if qhi.2 && ltE qhi.1 qcut then (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, true)
  else
  let U := mkU X ua ub A0 (if Ahi.2 then Ahi.1 else ofDyadicUp 1 0) Ahi.2
  let r := pgs.foldl (thStepF X U) (st.1, st.2.1, st.2.2.1, st.2.2.2.1)
  (r.1, r.2.1, r.2.2.1, r.2.2.2, st.2.2.2.2.1 + 1, false)

/-- **`corrBox`** with the angle data computed once per box. -/
def corrBoxF (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (ugrid : Array α) (nth nsub : Nat)
    (ang : Array α) (CS : Array (Ival α × Ival α)) (MA : MainBox α) : BoxOut α :=
  let bad : BoxOut α := ⟨zLo, 0, 0, 0, 0, 1⟩
  if !(gateOK Lv r3lo ugrid nth nsub ang && boxOK r3lo r3hi slo shi phlo phhi) then bad
  else
  let X := mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA
  if !(ctxOK X) then bad
  else
  let pgs := (List.range X.nth).map (mkPG X)
  let init : (α × Bool) × Nat × Nat × Nat × Nat × Bool := (zLo, 0, 0, 0, 0, false)
  let res := (List.range (ugrid.size - 1)).foldl (uStepF X ugrid pgs) init
  ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, 0⟩

/-- **`corrBoxM`** with `mainBoxLF` and `corrBoxF`; equal to `corrBoxM`
(`OvlFastEq.corrBoxMF_eq`). -/
def corrBoxMF (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (ugrid : Array α)
    (nth nsub nsplit : Nat) (ang : Array α) (CS : Array (Ival α × Ival α)) : BoxOut α :=
  match mainBoxLF Lv.L r3lo r3hi slo shi phlo phhi nsplit with
  | none => ⟨zLo, 0, 0, 0, 0, 1⟩
  | some MA => corrBoxF Lv r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA

end Fast

end Ovl

end Gap2

end TSPCheckL2
