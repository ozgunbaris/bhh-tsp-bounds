/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.MainCell

/-!
# A faster `cellBounds` with the same values

`cellBoundsF L B` computes the rows of `MainCell.cellBounds L B` with less repeated work, over any
`DirArith` instance; `TSPConstantL2/Gap2Cert/MainFastEq.lean` proves `cellBoundsF L B =
cellBounds L B` for every instance and every input, so `MainCell.cellBounds_valid` applies to it
unchanged. The changes:

* three-disc jets (`triJetF`): the arrangement certificate `Tri.arrCert B` and the certificate
  gradient `Tri.gradCertQ` of a box are computed once (`gcData`) and shared by `gradCert0`,
  `gradCert`, `valMV`, `valCert`, `hessCert`, `hessCertSym` and `triAreaGrad`; the piece
  certificates `certSplit` once for the gradient and the Hessian; in the gradient certificate the
  shift of each breakpoint is computed once for its two discs (`vsPair`, one `dirT`) and read by
  the checks and the three counts (speed round 4); the certificate of the midpoint box of `valMV`
  shares the pair data of the turned box (`valCertP`);
* sine and cosine: `sinCos2` is computed once per angle end of the cell (`TrigD`: the ends of the
  cell and of its centre box; `splitTrig`: the same for the two halves in `φ`), and passed to the
  base jets, `memRanges`, `d23sqRange`, `cosIvM`, `sinIvM` of every box with the same angle range
  (the four sub-cells, the halves of `halves`);
* `singRanges`: the base jets of the box without `ρ`, `p₂ₓ`, `p₂ᵧ` (not read by `singJets`), the
  centre values from value rows only (`singJetsV`), computed once per box for `countStates` and
  `singFree`;
* `singFreeSplit`: on the eight halves the natural test `singFreeNatT` runs first and the ranges
  of a half only when it fails (`singFreeH`; speed round 5);
* the 19 ranges of a box are computed once as a list (`singRangesL`) and read from it by
  `countStates` and `singFree` (speed round 5; before, every read of `singRangesF L B D` computed
  all ranges again);
* lens jets (`lensJetF`): the angle ranges of the box and the Hessian from them computed once for
  the gradient and the Hessian (speed round 5);
* arrangement certificates (`arrCertQP`): the six crossings, the six directions (each at its
  first use) and the three exit distances of a piece computed once instead of at every read
  (speed round 5);
* `rhoBounds`: the centre value of `ρ` from value rows only (`rhoValC`); `boxJets` reuses the base
  jets of the box.
-/

namespace TSPCheckL2

namespace Gap2

namespace MainCell

namespace Fast

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Three-disc areas with one certificate per box -/

/-- The pair data of a turned box. -/
abbrev PData (α : Type) := Tri.Pairs (Tri.PairB α) × Tri.Pairs (Tri.PairG α)

/-! ### Tables of the crossings, directions and exit distances (speed round 5)

The functions `Tri.crossX B PG`, `Tri.dirT B PG zx zy` and the exit distances of `Tri.minIdx` are
passed as functions and read many times (`zPoint`, `isBrk`, `insSorted`, `sortedOk`, `testDir`,
`minIdx`); each read computed the crossing (and for `dirT` an `atan2P`) again. Here the six
crossings are computed once, the six directions once when first read (`Thunk`), and the three exit
distances of a piece once. `MainFastEq.arrCertQT_eq` proves the result equal. -/

/-- The entry `c` of six values. -/
def sel6 {β : Type} (x0 x1 x2 x3 x4 x5 : β) (c : Fin 6) : β :=
  match c with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5

/-- The entry `c` of six values computed when first read. -/
def selT6 {β : Type} (x0 x1 x2 x3 x4 x5 : Thunk β) (c : Fin 6) : β :=
  match c with
  | 0 => x0.get | 1 => x1.get | 2 => x2.get | 3 => x3.get | 4 => x4.get | 5 => x5.get

/-- The entry `i` of three values. -/
def sel3 {β : Type} (x0 x1 x2 : β) (i : Fin 3) : β :=
  match i with
  | 0 => x0 | 1 => x1 | 2 => x2

/-- `Tri.dirT` from the crossings `X`. -/
def dirTX (X : Fin 6 → Ival α × Ival α) (zx zy : α) (c : Fin 6) : Ival α :=
  Tri.atan2P ((X c).2.sub (Tri.pt zy)) ((X c).1.sub (Tri.pt zx))

/-- `Tri.outsideOk` from the crossings `X`. -/
def outsideOkX (B : Tri.V9 (Ival α)) (X : Fin 6 → Ival α × Ival α) (c : Fin 6) : Bool :=
  let l := Tri.crThird c
  let e := ((X c).1.sub (B.cx l)).sqr.add ((X c).2.sub (B.cy l)).sqr
  let r2 := (B.rr l).sqr
  e.ok && r2.ok && Tri.ltC r2.hi e.lo

/-- `Tri.isBrk` from the crossings `X`. -/
def isBrkX (B : Tri.V9 (Ival α)) (X : Fin 6 → Ival α × Ival α) (c : Fin 6) : Bool :=
  Tri.inThird B X c || !(outsideOkX B X c)

/-- `Tri.inRangeOk` from the directions `T`. -/
def inRangeOkT (T : Fin 6 → Ival α) (c : Fin 6) : Bool :=
  let D := T c
  (Lens.piIv : Ival α).ok && D.ok && Tri.ltC (neg (Lens.piIv : Ival α).lo) D.lo &&
    Tri.ltC D.hi (Lens.piIv : Ival α).lo

/-- `Tri.testDir` from the directions `T`. -/
def testDirT (T : Fin 6 → Ival α) (brk : List (Fin 6)) (k : Nat) : Option (Ival α × Ival α) :=
  if k = 0 ∨ k = brk.length then some (Ival.ofInt (-1), Ival.zero) else
  let ca := brk.getD (k - 1) 0
  let cb := brk.getD k 0
  let ab := Tri.cosSinApprox (Tri.midOf (Ival.mkChk (T ca).hi (T cb).lo true))
  let a := ab.1
  let b := ab.2
  let Tt := Tri.atan2P (Tri.pt b) (Tri.pt a)
  if Tt.ok && Tri.ltC (T ca).hi Tt.lo && Tri.ltC Tt.hi (T cb).lo then some (Tri.qAt a b, Tri.qAt b a)
  else none

/-- `Tri.idxOf` from the directions `T`, the three exit distances computed once. -/
def idxOfT (B : Tri.V9 (Ival α)) (zx zy : α) (brk : List (Fin 6)) (T : Fin 6 → Ival α) (k : Nat) :
    Option (Fin 3) :=
  match testDirT T brk k with
  | none => none
  | some (C, S) =>
    let r0 := Tri.radIv B zx zy 0 C S
    let r1 := Tri.radIv B zx zy 1 C S
    let r2 := Tri.radIv B zx zy 2 C S
    Tri.minIdx (sel3 r0 r1 r2)

/-- `arrCertQ` with the pair data of the turned box (computed there anyway) and the tables of the
crossings, directions and exit distances. -/
def arrCertQP (B0 : Tri.V9 (Ival α)) (q : Nat) : Option (Tri.ArrData α × PData α) :=
  let B := Tri.rotQ q B0
  let PB := Tri.allPairB B
  if !(PB.p01.rel == Tri.relCross && PB.p02.rel == Tri.relCross && PB.p12.rel == Tri.relCross) then
    none else
  let PG := Tri.allPairG B PB
  let x0 := Tri.crossX B PG 0
  let x1 := Tri.crossX B PG 1
  let x2 := Tri.crossX B PG 2
  let x3 := Tri.crossX B PG 3
  let x4 := Tri.crossX B PG 4
  let x5 := Tri.crossX B PG 5
  let X := sel6 x0 x1 x2 x3 x4 x5
  let z := Tri.zPoint B X
  let zx := z.1
  let zy := z.2
  if !(Tri.insideOk B zx zy 0 && Tri.insideOk B zx zy 1 && Tri.insideOk B zx zy 2) then none else
  let T := selT6 (Thunk.mk fun _ => dirTX X zx zy 0) (Thunk.mk fun _ => dirTX X zx zy 1)
    (Thunk.mk fun _ => dirTX X zx zy 2) (Thunk.mk fun _ => dirTX X zx zy 3)
    (Thunk.mk fun _ => dirTX X zx zy 4) (Thunk.mk fun _ => dirTX X zx zy 5)
  if !((List.finRange 6).all fun c => if isBrkX B X c then inRangeOkT T c else true)
  then none
  else
  let brk := ((List.finRange 6).filter (isBrkX B X)).foldl (fun l c => Tri.insSorted T c l) []
  if !(Tri.sortedOk T brk) then none else
  let idxs := (List.range (brk.length + 1)).map (idxOfT B zx zy brk T)
  if idxs.all Option.isSome then
    some (⟨q, zx, zy, brk, idxs.map fun o => o.getD 0⟩, PB, PG)
  else none

/-- `arrCert` with the pair data. -/
def arrCertP (B : Tri.V9 (Ival α)) : Option (Tri.ArrData α × PData α) :=
  match arrCertQP B 0 with
  | some D => some D
  | none => match arrCertQP B 1 with
    | some D => some D
    | none => match arrCertQP B 2 with
      | some D => some D
      | none => arrCertQP B 3

/-- The shifts `Tri.vShift … m a` and `Tri.vShift … m b` of breakpoint `m + 1` seen from its two
discs `a = idx m`, `b = idx (m + 1)` (`(none, none)` when `a = b`), with the direction `Tri.dirT` of
the crossing computed once for both. -/
def vsPair (B : Tri.V9 (Ival α)) (PB : Tri.Pairs (Tri.PairB α)) (PG : Tri.Pairs (Tri.PairG α))
    (D : Tri.ArrData α) (m : Nat) : Option Int × Option Int :=
  let a := D.idx.getD m 0
  let b := D.idx.getD (m + 1) 0
  if a = b then (none, none) else
  let c := D.brk.getD m 0
  let T := Tri.dirT B PG D.zx D.zy c
  (Tri.liftK (Tri.vAngle PB PG a (Tri.vPartner c a) (Tri.vSign c a)) T,
    Tri.liftK (Tri.vAngle PB PG b (Tri.vPartner c b) (Tri.vSign c b)) T)

/-- `Tri.vOk` from the shift table `VS` (`VS m = vsPair … m`). -/
def vOkT (D : Tri.ArrData α) (VS : Nat → Option Int × Option Int) (m : Nat) : Bool :=
  let c := D.brk.getD m 0
  let a := D.idx.getD m 0
  let b := D.idx.getD (m + 1) 0
  a == b || (Tri.pairIs c a b && (VS m).1.isSome && (VS m).2.isSome)

/-- `Tri.cntM` from the shift table `VS`: a breakpoint with `coefI = 0` adds `0` without its shift;
otherwise `i` is one of its two discs and the shift is read from `VS`. -/
def cntMT (D : Tri.ArrData α) (VS : Nat → Option Int × Option Int) (N : Nat) (i : Fin 3) : Int :=
  Tri.isum (fun m =>
    let c := Tri.coefI D m i
    if c = 0 then 0 else
      c * (if i = D.idx.getD m 0 then (VS m).1 else (VS m).2).getD 0) N

/-- `gradCertQ` with the pair data given; the shifts of the breakpoints are computed once
(`vsPair`) and shared by the checks (`vOkT`) and the counts (`cntMT`). -/
def gradCertQP (B : Tri.V9 (Ival α)) (D : Tri.ArrData α) (P : PData α) :
    Option (Tri.V9 (Ival α)) :=
  let PB := P.1
  let PG := P.2
  let N := D.brk.length
  let I0 := D.idx.getD 0 0
  let A : Array (Option Int × Option Int) := (List.range N).toArray.map (vsPair B PB PG D)
  let VS : Nat → Option Int × Option Int := fun m => A.getD m (none, none)
  if !((List.range N).all (vOkT D VS) && I0 == D.idx.getD N 0) then none else
  some (Tri.V9.ofFn fun i comp =>
    let S := (Tri.gPart PB PG D i (Tri.nxt i) comp).add (Tri.gPart PB PG D i (Tri.prv i) comp)
    if comp = 2 then
      (B.rr i).mul (S.add (Tri.scaleI (cntMT D VS N i + if i = I0 then 1 else 0) Tri.twoPiIv))
    else S)

/-- `hessCertQ` with the pair data given. -/
def hessCertQP (B : Tri.V9 (Ival α)) (D : Tri.ArrData α) (G : Tri.V9 (Ival α)) (P : PData α) :
    Option (Tri.V9 (Tri.V9 (Ival α))) :=
  let PB := P.1
  let PG := P.2
  let N := D.brk.length
  let vds : List (List (Tri.VDer α)) :=
    (List.range N).map fun m => (List.finRange 3).map fun i => Tri.vdOf B PB PG D m i
  let vd (m : Nat) (i : Fin 3) : Tri.VDer α := (vds.getD m []).getD i.val default
  let okv := (List.range N).all fun m => (List.finRange 3).all fun i =>
    Tri.coefI D m i == 0 || (vd m i).ok
  if !okv then none else
  some (Tri.V9.ofFn fun i c => Tri.V9.ofFn fun i' c' =>
    let n : Fin 9 := ⟨3 * i'.val + c'.val, by omega⟩
    let S := (B.rr i).mul (Tri.sumIv (fun m => Tri.scaleI (Tri.coefI D m i) (Tri.hvTerm (vd m i) c n)) N)
    if i' = i && c' = 2 then S.add ((Tri.widenTiny (G.ent i c)).div (B.rr i)) else S)

/-- The arrangement certificate of a box, its gradient on the turned box and the pair data. -/
def gcDataP (B : Tri.V9 (Ival α)) : Option (Tri.ArrData α × Tri.V9 (Ival α) × PData α) :=
  match arrCertP B with
  | none => none
  | some r =>
    match gradCertQP (Tri.rotQ r.1.q B) r.1 r.2 with
    | none => none
    | some G => some (r.1, G, r.2)

/-- The certificate and gradient of `gcDataP`. -/
def dOf (d : Option (Tri.ArrData α × Tri.V9 (Ival α) × PData α)) :
    Option (Tri.ArrData α × Tri.V9 (Ival α)) :=
  d.map fun r => (r.1, r.2.1)

/-- `hessCert` from `gcDataP`. -/
def hessOfP (B : Tri.V9 (Ival α)) (d : Option (Tri.ArrData α × Tri.V9 (Ival α) × PData α)) :
    Option (Tri.V9 (Tri.V9 (Ival α))) :=
  match d with
  | none => none
  | some r => (hessCertQP (Tri.rotQ r.1.q B) r.1 r.2.1 r.2.2).map (Tri.unrotHQ r.1.q)

/-- The arrangement certificate of a box and its gradient on the turned box. -/
def gcData (B : Tri.V9 (Ival α)) : Option (Tri.ArrData α × Tri.V9 (Ival α)) :=
  match Tri.arrCert B with
  | none => none
  | some D =>
    match Tri.gradCertQ (Tri.rotQ D.q B) D with
    | none => none
    | some G => some (D, G)

/-- `gradCert0` from the shared certificate. -/
def g0Of (d : Option (Tri.ArrData α × Tri.V9 (Ival α))) : Option (Tri.V9 (Ival α)) :=
  match d with
  | none => none
  | some p => some (Tri.unrotQ p.1.q p.2)

/-- `valCert` from the shared certificate. -/
def valCertOf (B : Tri.V9 (Ival α)) (d : Option (Tri.ArrData α × Tri.V9 (Ival α))) :
    Option (Ival α) :=
  match d with
  | none => none
  | some p => some (Tri.valCertQ (Tri.rotQ p.1.q B) p.1 p.2)

/-- `hessCert` from the shared certificate. -/
def hessOf (B : Tri.V9 (Ival α)) (d : Option (Tri.ArrData α × Tri.V9 (Ival α))) :
    Option (Tri.V9 (Tri.V9 (Ival α))) :=
  match d with
  | none => none
  | some p => (Tri.hessCertQ (Tri.rotQ p.1.q B) p.1 p.2).map (Tri.unrotHQ p.1.q)

/-- The meet of a Hessian with its transpose (as `hessCertSym0`). -/
def symOf (H : Tri.V9 (Tri.V9 (Ival α))) : Tri.V9 (Tri.V9 (Ival α)) :=
  Tri.V9.ofFn fun i c => Tri.V9.ofFn fun i' c' =>
    Tri.symEnt ((H.ent i c).ent i' c') ((H.ent i' c').ent i c)

/-- `certLeaf` with one certificate. -/
def certLeafF (B : Tri.V9 (Ival α)) : Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α))) :=
  let d := gcDataP B
  match d with
  | none => none
  | some r =>
    match hessOfP B d with
    | none => none
    | some H => some (Tri.unrotQ r.1.q r.2.1, symOf H)

/-- `certSplit` with `certLeafF`. -/
def certSplitF : Nat → Tri.V9 (Ival α) → Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α)))
  | 0, _ => none
  | d + 1, B =>
    match Tri.halves B (Tri.widest B) with
    | none => none
    | some (B1, B2) =>
      let tr : Tri.V9 (Ival α) → Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α))) := fun S =>
        match certLeafF S with
        | some r => some r
        | none => certSplitF d S
      match tr B1 with
      | none => none
      | some r1 => (tr B2).map (Tri.hullGH r1)

/-- The piece certificates with `certSplitF`. -/
def splitOfF (B : Tri.V9 (Ival α)) : Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α))) :=
  if (Tri.core B).code == Tri.codeArcs then certSplitF Tri.splitDepth B else none

/-- The piece certificates (used when the certificate of the box fails). -/
def splitOf (B : Tri.V9 (Ival α)) : Option (Tri.V9 (Ival α) × Tri.V9 (Tri.V9 (Ival α))) :=
  if (Tri.core B).code == Tri.codeArcs then Tri.certSplit Tri.splitDepth B else none

/-- `Tri.valCert` with the pair data of the certificate shared (`arrCertP`, `gradCertQP`). -/
def valCertP (B0 : Tri.V9 (Ival α)) : Option (Ival α) :=
  match arrCertP B0 with
  | none => none
  | some r => (gradCertQP (Tri.rotQ r.1.q B0) r.1 r.2).map (Tri.valCertQ (Tri.rotQ r.1.q B0) r.1)

/-- `valMV` with `gradCert0 B` given. -/
def valMVF (B : Tri.V9 (Ival α)) (g0 : Option (Tri.V9 (Ival α))) : Option (Ival α) :=
  if !Tri.midsIn B then none else
  match valCertP (Tri.midBox B), g0 with
  | some V, some G => some (V.add (Tri.mvSumC B G))
  | _, _ => none

/-- `gradOf gradCert B C` with `gradCert B` given. -/
def gradOfF (gB : Option (Tri.V9 (Ival α))) (B : Tri.V9 (Ival α)) (C : Tri.Core α) :
    Tri.V9 (Ival α) :=
  if C.code == Tri.codeNone then Tri.lipLG B
  else if C.code == Tri.codeArcs then
    match gB with
    | some G => G
    | none => match Tri.univG B with
      | some G => G
      | none => Tri.lipLG B
  else C.G

/-- `areaGradPos gradCert B` with `gradCert B` given. -/
def areaGradPosF (gB : Option (Tri.V9 (Ival α))) (B : Tri.V9 (Ival α)) :
    Ival α × Tri.V9 (Ival α) × Nat :=
  let C := Tri.coreU B
  if C.code == Tri.codeEmpty then (Ival.mkChk zeroDn zeroUp true, C.G, Tri.codeEmpty) else
  let G := gradOfF gB B C
  (Tri.clampLo (Tri.mvVal Tri.gradCert B C G (Tri.baseVal B C G)) zeroDn, G, C.code)

/-- `triAreaGrad B` with `gradCert B` given. -/
def areaGradF (gB : Option (Tri.V9 (Ival α))) (B : Tri.V9 (Ival α)) :
    Ival α × Tri.V9 (Ival α) × Nat :=
  if !(Tri.boxOk B) then (Tri.badI, Tri.V9.ofFn fun _ _ => Tri.badI, Tri.codeNone)
  else if isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi then
    (Ival.mkChk zeroDn zeroUp true, Tri.zeroG, Tri.codeEmpty)
  else if isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo then areaGradPosF gB B
  else
    let r2 := Tri.areaGradPos Tri.gradCert (Tri.raiseBox B)
    let inc := Tri.inclusion B
    let hi := if r2.1.ok && le r2.1.hi inc.hi then r2.1.hi else inc.hi
    (Ival.mkChk zeroDn hi inc.ok, Tri.lipG B, Tri.codeNone)

/-- `triVG B` with the shared certificate data. -/
def triVGF (B : Tri.V9 (Ival α)) (d : Option (Tri.ArrData α × Tri.V9 (Ival α)))
    (g0 gC : Option (Tri.V9 (Ival α))) : Ival α × Tri.V9 (Ival α) × Nat :=
  match gC with
  | some G =>
    match valMVF B g0 with
    | some A => (A, G, 4)
    | none => match valCertOf B d with
      | some A => (A, G, 4)
      | none => ((areaGradF gC B).1, G, 4)
  | none =>
    let r := areaGradF gC B
    if r.2.2 == 5 then
      match Tri.univG B with
      | some G => (r.1, G, 5)
      | none => (r.1, Tri.V9.ofFn fun _ _ => badIv, 5)
    else r

/-- **`triJet`** with one certificate per box. -/
def triJetF (order : Nat) (X : Fin 9 → Jet α) : Jet α × Nat × Bool :=
  let B := v9Of X
  let dP := gcDataP B
  let d := dOf dP
  let g0 := g0Of d
  let sp := match g0 with
    | some _ => none
    | none => splitOfF B
  let gC : Option (Tri.V9 (Ival α)) := match g0 with
    | some G => some G
    | none => sp.map (·.1)
  if order < 1 then
    let vc : Ival α × Nat := match gC with
      | some _ => match valMVF B g0 with
        | some A => (A, 4)
        | none => let r := areaGradF gC B; (r.1, r.2.2)
      | none => let r := areaGradF gC B; (r.1, r.2.2)
    (jCompose order 9 X (raise0 vc.1) (fun _ => badIv) (fun _ _ => badIv), vc.2, true)
  else
  let r := triVGF B d g0 gC
  let v := raise0 r.1
  let g : Fin 9 → Ival α := fun m => r.2.1.get m
  if order < 2 then (jCompose order 9 X v g (fun _ _ => badIv), r.2.2, true) else
  let hc : Option (Tri.V9 (Tri.V9 (Ival α))) := match gC with
    | some _ => match g0 with
      | some _ => (hessOfP B dP).map symOf
      | none => sp.map (·.2)
    | none => none
  match hc with
  | some Hc => (jCompose order 9 X v g (fun m n => (Hc.get m).get n), r.2.2, true)
  | none =>
    let h := Tri.triHess B
    if h.2.2.2 then
      let H : Fin 9 → Fin 9 → Ival α := fun m n => (h.2.1.get m).get n
      (jCompose order 9 X v g H, r.2.2, true)
    else (jCompose 1 9 X v g (fun _ _ => badIv), r.2.2, false)

/-! ## Lens jets with the angle ranges computed once (speed round 5) -/

/-- `LensJ.lensGradIv` with `HZ = hessFromAngles (lensAngles dl dh al ah bl bh)` given (read only
in region `1`). -/
def lensGradZ (dl0 dh0 al ah bl bh : α) (HZ : Thunk (Option (LensJ.LHess α))) :
    Ival α × Ival α × Ival α :=
  let g := LensJ.lensGradBase dl0 dh0 al ah bl bh
  let dl := LensJ.clampLo dl0
  let dh := LensJ.clampHi dh0
  if LensJ.lensReg dl dh al ah bl bh == 1 then
    match HZ.get with
    | none => g
    | some H =>
      (g.1, LensJ.gradCorner dl dh al ah bl bh (LensJ.sgnI H.da) (LensJ.sgnI H.aa) g.2.1,
        LensJ.gradCorner dl dh bl bh al ah (LensJ.sgnI H.db) (LensJ.sgnI H.bb) g.2.2)
  else g

/-- `LensJ.lensHessIv` with `Z = lensAngles dl dh al ah bl bh` and `HZ = hessFromAngles Z` given
(read only in region `1`). -/
def lensHessZ (dl0 dh0 al ah bl bh : α) (Z : Thunk (LensJ.ZAng α))
    (HZ : Thunk (Option (LensJ.LHess α))) : Bool × LensJ.LHess α :=
  let dl := LensJ.clampLo dl0
  let dh := LensJ.clampHi dh0
  let z := Ival.zero
  let reg := LensJ.lensReg dl dh al ah bl bh
  let r : Bool × LensJ.LHess α :=
    if reg == 0 then (false, ⟨z, z, z, z, z, z⟩)
    else if reg == 2 then (false, ⟨z, z, z, LensJ.twoPi, z, z⟩)
    else if reg == 3 then (false, ⟨z, z, z, z, z, LensJ.twoPi⟩)
    else if reg == 4 then (true, ⟨z, z, z, z, z, z⟩)
    else
      match HZ.get with
      | none => (true, ⟨z, z, z, z, z, z⟩)
      | some H => (false, H)
  if LensJ.lensReg dl dh al ah bl bh == 1 && !r.1 then
    let Z := Z.get
    let H := r.2
    let Zb : LensJ.ZAng α := ⟨Z.zbl, Z.zbh, Z.zal, Z.zah, Z.zgl, Z.zgh⟩
    let aa := LensJ.aaaRefine dl dh al ah bl bh Z ((H.aa.lo, H.aa.ok), (H.aa.hi, H.aa.ok))
    let bb := LensJ.aaaRefine dl dh bl bh al ah Zb ((H.bb.lo, H.bb.ok), (H.bb.hi, H.bb.ok))
    let dd := LensJ.addRefine dl dh al ah bl bh Z ((H.dd.lo, H.dd.ok), (H.dd.hi, H.dd.ok))
    (false, ⟨LensJ.ivOf dd.1 dd.2, H.da, H.db, LensJ.ivOf aa.1 aa.2, H.ab, LensJ.ivOf bb.1 bb.2⟩)
  else r

/-- **`lensJet`** with the angle ranges `lensAngles` and `hessFromAngles` of the box computed
once for the gradient and the Hessian (before: three times and twice). -/
def lensJetF (order : Nat) (d a b : Jet α) : Jet α × Bool :=
  let v := if d.v.ok && a.v.ok && b.v.ok then
    raise0 (LensJ.lensValIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi) else badIv
  let X : Fin 3 → Jet α := fun k => match k with | 0 => d | 1 => a | 2 => b
  if order < 1 then (jCompose order 3 X v (fun _ => badIv) (fun _ _ => badIv), true) else
  if !lensPos d a b then (jCompose 1 3 X v (fun _ => badIv) (fun _ _ => badIv), false) else
  let Z : Thunk (LensJ.ZAng α) := Thunk.mk fun _ =>
    LensJ.lensAngles (LensJ.clampLo d.v.lo) (LensJ.clampHi d.v.hi) a.v.lo a.v.hi b.v.lo b.v.hi
  let HZ : Thunk (Option (LensJ.LHess α)) := Thunk.mk fun _ => LensJ.hessFromAngles Z.get
  let gr := lensGradZ d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi HZ
  let g : Fin 3 → Ival α := fun k => match k with | 0 => gr.1 | 1 => gr.2.1 | 2 => gr.2.2
  if order < 2 then (jCompose order 3 X v g (fun _ _ => badIv), true) else
  let hr := lensHessZ d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi Z HZ
  let Hm := hr.2
  let H : Fin 3 → Fin 3 → Ival α := fun k m =>
    match k, m with
    | 0, 0 => Hm.dd
    | 0, 1 => Hm.da
    | 1, 0 => Hm.da
    | 0, 2 => Hm.db
    | 2, 0 => Hm.db
    | 1, 1 => Hm.aa
    | 1, 2 => Hm.ab
    | 2, 1 => Hm.ab
    | 2, 2 => Hm.bb
  if hr.1 then (jCompose 1 3 X v g (fun _ _ => badIv), false) else (jCompose order 3 X v g H, true)

/-! ## Geometry with the shared three-disc data -/

/-- **`geom_from_base`** with `triJetF`. -/
def geomFromBaseF (order : Nat) (C : Option (GeoC α)) (hw : T3 α) (b0 : Base α) : Geo α :=
  let b : Base α := { b0 with
    p2x := tightenO b0.p2x (C.map (·.p2x)) hw
    p2y := tightenO b0.p2y (C.map (·.p2y)) hw
    d23 := tightenO b0.d23 (C.map (·.d23)) hw
    rho := tightenO b0.rho (C.map (·.rho)) hw }
  let fin (o : Jet α) (c : Option (Ival α)) : Jet α :=
    match c with
    | some cv => capLo0 (jTighten o cv hw)
    | none => o
  let l1 := lensJetF order b.r2 b.r3 b.w2
  let l2 := lensJetF order b.r3 b.r3 b.w3
  let l3 := lensJetF order b.d23 b.w2 b.w3
  let l4 := lensJetF order b.r2 b.r2 b.w2
  let l5 := lensJetF order b.r3 b.r2 b.w3
  let Z : Jet α := jZero
  let XB : Fin 9 → Jet α := fun k =>
    match k with
    | 0 => b.p2x | 1 => b.p2y | 2 => b.w2 | 3 => b.r3 | 4 => Z | 5 => b.w3 | 6 => Z | 7 => Z
    | 8 => b.r3
  let tb := triJetF order XB
  let XQ : Fin 9 → Jet α := fun k =>
    match k with
    | 0 => Z | 1 => Z | 2 => b.r2 | 3 => b.p2x | 4 => b.p2y | 5 => b.w2 | 6 => b.r3 | 7 => Z
    | 8 => b.w3
  let tq := triJetF order XQ
  let b2o := fin l1.1 (C.map (·.b2o))
  let b3o := fin l2.1 (C.map (·.b3o))
  let b23 := fin l3.1 (C.map (·.b23))
  let q2 := fin l4.1 (C.map (·.q2))
  let q3 := fin l5.1 (C.map (·.q3))
  let b23o := fin tb.1 (C.map (·.b23o))
  let q23 := fin tq.1 (C.map (·.q23))
  let U := tightenO (capLo0 (jSub b23 b23o)) (C.map (·.U)) hw
  let a2 := tightenO (capLo0 (jSub (jSub (jScale piI (jMul order b.w2 b.w2)) b2o) U))
    (C.map (·.a2)) hw
  let a3 := tightenO (capLo0 (jSub (jSub (jScale piI (jMul order b.w3 b.w3)) b3o) U))
    (C.map (·.a3)) hw
  let d1 := jScale piI (jMul 2 b.r2 b.r2)
  let R := jRecip order d1
  let fr (o : Jet α) (c : Option (Ival α)) : Jet α := cap01 (tightenO o c hw)
  let pi11 := fr (jMul order q23 R) (C.map (·.pi11))
  let pi10 := fr (jMul order (jSub q2 q23) R) (C.map (·.pi10))
  let pi01 := fr (jMul order (jSub q3 q23) R) (C.map (·.pi01))
  let pi00 := fr (jSub (jConst Ival.one) (jMul order (jSub (jAdd q2 q3) q23) R)) (C.map (·.pi00))
  let hok := l1.2 && l2.2 && l3.2 && l4.2 && l5.2 && tb.2.2 && tq.2.2
  ⟨b, b2o, b3o, b23, q2, q3, b23o, q23, U, a2, a3, d1, pi00, pi10, pi01, pi11, hok, tb.2.1, tq.2.1⟩

/-! ## Sine and cosine once per angle end -/

/-- `sinCos2` at the ends of the angle range of a box (`T`) and of its centre box (`Tc`). -/
structure TrigD (α : Type) where
  T : SC2 α
  Tc : SC2 α

/-- `sc2` at the ends of the centre of `[lo, hi]`. -/
def sc2C (lo hi : α) : SC2 α :=
  let c := centre lo hi
  sc2 c.1 c.2

/-- The trigonometric data of the angle range `[lo, hi]`. -/
def trigOf (lo hi : α) : TrigD α := ⟨sc2 lo hi, sc2C lo hi⟩

/-- The data of the two halves `[lo, c]`, `[c, hi]` (`c = midIn lo hi`) from the data `D` of
`[lo, hi]`: one new `sinCos2` at `c` and the two centre boxes. -/
def splitTrig (lo hi : α) (D : TrigD α) : TrigD α × TrigD α :=
  let c := midIn lo hi
  let Sm := sinCos2 c
  (⟨⟨D.T.lo, Sm⟩, sc2C lo c⟩, ⟨⟨Sm, D.T.hi⟩, sc2C c hi⟩)

/-- `splitTrig` of a box, computed when first needed. -/
def splitT (B : Box α) (D : TrigD α) : Thunk (TrigD α × TrigD α) :=
  Thunk.mk fun _ => splitTrig B.phlo B.phhi D

/-- **`base_jets`** with the angle data `T` given. -/
def baseJetsT (L : LevelC α) (B : Box α) (T : SC2 α) : Base α :=
  let r3 := coordJet B.r3lo B.r3hi 0
  let s := coordJet B.slo B.shi 1
  let ph := coordJet B.phlo B.phhi 2
  let r2v := (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true)
  let r2 : Jet α := ⟨r2v, ⟨Ival.one, Ival.one.neg, Ival.zero⟩, zero3⟩
  let w2 : Jet α := ⟨w2Range L B, ⟨L.k1, L.ik.neg, Ival.zero⟩, zero3⟩
  let w3 : Jet α := ⟨w3Range L B, ⟨L.k1, Ival.zero, Ival.zero⟩, zero3⟩
  let C := cosIvP B.phlo B.phhi T
  let S := sinIvP B.phlo B.phhi T
  let co : Jet α := ⟨C, ⟨Ival.zero, Ival.zero, S.neg⟩, ⟨Ival.zero, Ival.zero, C.neg⟩⟩
  let si : Jet α := ⟨S, ⟨Ival.zero, Ival.zero, C⟩, ⟨Ival.zero, Ival.zero, S.neg⟩⟩
  let p2x := jMul 2 r2 co
  let p2y := jMul 2 r2 si
  let d23 := d23Jet B T
  let E := expJet B.r3lo B.r3hi
  let T1 := jMul 2 r2 r2
  let T2 := jMul 2 T1 r2
  let T3' := jMul 2 T2 r3
  let T4 := jMul 2 T3' E
  let rho0 := jScale fourPi2 T4
  let rho : Jet α := ⟨raise0 rho0.v, rho0.g, rho0.h⟩
  ⟨r3, s, ph, r2, w2, w3, co, si, p2x, p2y, d23, rho⟩

/-! ## Singular functions -/

/-- `d23Jet B T` with `d = √(d23sqRangeP B T)` given. -/
def d23JetD (B : Box α) (T : SC2 α) (d : Ival α) : Jet α :=
  let r2v := (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true)
  let C := cosIvP B.phlo B.phhi T
  let S := sinIvP B.phlo B.phhi T
  let sg := sigRangeP B.phlo B.phhi T
  let hs := sinHalfIvP B.phlo B.phhi T
  let R3 := Ival.mkChk B.r3lo B.r3hi true
  let gd : T3 (Ival α) := ⟨d23G0 r2v R3 sg hs d, d23G1 (Ival.mkChk B.slo B.shi true) R3 sg d,
    d23G2 r2v R3 S d⟩
  let num : Fin 3 → Ival α := fun i =>
    match i with
    | 0 => (Ival.ofInt 4).mul sg
    | 1 => Ival.one
    | 2 => (r2v.mul R3).mul C
  let hd := T3.ofFn fun i => divZ ((num i).sub (gd.get i).sqr) d
  if d.ok && isPos d.lo then ⟨d, gd, hd⟩ else ⟨d, bad3, bad3⟩

/-- The base jets read by `singJets` (`ρ`, `p₂ₓ`, `p₂ᵧ`, which it does not read, are `jZero`),
with `w2Range`, `w3Range` and `√(d23sqRangeP B T)` given. -/
def baseJetsS (L : LevelC α) (B : Box α) (T : SC2 α) (w2v w3v d : Ival α) : Base α :=
  let r3 := coordJet B.r3lo B.r3hi 0
  let s := coordJet B.slo B.shi 1
  let ph := coordJet B.phlo B.phhi 2
  let r2v := (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true)
  let r2 : Jet α := ⟨r2v, ⟨Ival.one, Ival.one.neg, Ival.zero⟩, zero3⟩
  let w2 : Jet α := ⟨w2v, ⟨L.k1, L.ik.neg, Ival.zero⟩, zero3⟩
  let w3 : Jet α := ⟨w3v, ⟨L.k1, Ival.zero, Ival.zero⟩, zero3⟩
  let C := cosIvP B.phlo B.phhi T
  let S := sinIvP B.phlo B.phhi T
  let co : Jet α := ⟨C, ⟨Ival.zero, Ival.zero, S.neg⟩, ⟨Ival.zero, Ival.zero, C.neg⟩⟩
  let si : Jet α := ⟨S, ⟨Ival.zero, Ival.zero, C⟩, ⟨Ival.zero, Ival.zero, S.neg⟩⟩
  let d23 := d23JetD B T d
  ⟨r3, s, ph, r2, w2, w3, co, si, jZero, jZero, d23, jZero⟩

/-- The value rows of the base jets read by `singJets`. -/
structure BaseV (α : Type) where
  r3 : Ival α
  s : Ival α
  r2 : Ival α
  w2 : Ival α
  w3 : Ival α
  co : Ival α
  si : Ival α
  d23 : Ival α

/-- The value rows of `baseJets L B` read by `singJets`. -/
def baseV (L : LevelC α) (B : Box α) (T : SC2 α) : BaseV α :=
  ⟨Ival.mkChk B.r3lo B.r3hi true, Ival.mkChk B.slo B.shi true,
    (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true), w2Range L B, w3Range L B,
    cosIvP B.phlo B.phhi T, sinIvP B.phlo B.phhi T, (d23sqRangeP B T).sqrt⟩

/-- The value rows of `singJets` (first components) and its two flags. -/
def singJetsV (X : BaseV α) : (Fin 19 → Ival α) × Bool × Bool :=
  let s0 := X.r2.sub X.w2
  let s1 := X.r3.sub X.w3
  let s2 := X.d23.sub X.w2
  let s3 := X.d23.sub X.w3
  let s4 := X.d23.sub (X.w2.add X.w3)
  let s5 := X.d23.sub (X.w3.sub X.w2)
  let s6 := X.w2.sub X.s
  let s7 := X.w2.sub (X.r2.add X.r3)
  let s8 := X.w3.sub (twoI.mul X.r3)
  let s9 := X.w2.sub (twoI.mul X.r2)
  let s10 := (X.r3.sub X.r2).sub X.w3
  let s11 := X.w3.sub (X.r2.add X.r3)
  let s12 := X.w2
  let W2S := X.w2.mul X.w2
  let R2S := X.r2.mul X.r2
  let R3S := X.r3.mul X.r3
  let M := twoI.mul (X.r2.mul X.r3)
  let q := X.w3.mul (Ival.one.div X.r3)
  let CX := Ival.one.sub ((Ival.ofDyadic 1 1).mul (q.mul q))
  let CX2 := CX.mul CX
  let s17 := CX2.sub Ival.one
  let hasX := ltC CX.hi oneDn && ltC (neg oneDn) CX.lo && CX.ok
  let sx : Ival α × Ival α :=
    if hasX then
      let SX := (Ival.one.sub CX2).sqrt
      let A := (R2S.add R3S).sub W2S
      let E := X.co.mul CX
      let G := X.si.mul SX
      (A.sub (M.mul (E.add G)), A.sub (M.mul (E.sub G)))
    else (Ival.one, Ival.one)
  let CY := ((R2S.add R3S).sub (X.w3.mul X.w3)).mul (Ival.one.div M)
  let CY2 := CY.mul CY
  let s18 := CY2.sub Ival.one
  let hasY := ltC CY.hi oneDn && ltC (neg oneDn) CY.lo && CY.ok
  let sy : Ival α × Ival α :=
    if hasY then
      let SY := (Ival.one.sub CY2).sqrt
      let E := X.co.mul CY
      let G := X.si.mul SY
      let TW := twoI.mul R2S
      ((TW.mul (Ival.one.sub (E.add G))).sub W2S, (TW.mul (Ival.one.sub (E.sub G))).sub W2S)
    else (Ival.one, Ival.one)
  let L : List (Ival α) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, sx.1, sx.2, sy.1,
    sy.2, s17, s18]
  let S : Fin 19 → Ival α := fun f => L.getD f.val Ival.zero
  (S, hasX, hasY)

/-- `memRanges` with `w2Range`, `w3Range` and `√(d23sqRangeP B T)` given. -/
def memRangesD (L : LevelC α) (B : Box α) (w2v w3v d : Ival α) : Fin 4 → Ival α :=
  let f0lo := ((Ival.point B.r3lo).sub (Ival.point B.slo)).sub (w2Pt L B.r3lo B.slo)
  let f0hi := ((Ival.point B.r3hi).sub (Ival.point B.shi)).sub (w2Pt L B.r3hi B.shi)
  let f0 := Ival.mkChk f0lo.lo f0hi.hi (f0lo.ok && f0hi.ok)
  let f1lo := (Ival.point B.r3lo).sub (w3Pt L B.r3lo)
  let f1hi := (Ival.point B.r3hi).sub (w3Pt L B.r3hi)
  let f1 := Ival.mkChk f1lo.lo f1hi.hi (f1lo.ok && f1hi.ok)
  let f2 := d.sub w2v
  let f3 := d.sub w3v
  fun k => match k with | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3

/-- `memRanges` with the angle data `T` given. -/
def memRangesT (L : LevelC α) (B : Box α) (T : SC2 α) : Fin 4 → Ival α :=
  memRangesD L B (w2Range L B) (w3Range L B) (d23sqRangeP B T).sqrt

/-- The 19 ranges of `singRanges` with the angle data `D` given, as a list. -/
def singRangesL (L : LevelC α) (B : Box α) (D : TrigD α) : List (Ival α) :=
  let w2v := w2Range L B
  let w3v := w3Range L B
  let d := (d23sqRangeP B D.T).sqrt
  let Sb := singJets (baseJetsS L B D.T w2v w3v d)
  let Sc := singJetsV (baseV L (centreBox B) D.Tc)
  let hw := hwOf B
  let G := memRangesD L B w2v w3v d
  let one (f : Fin 19) : Ival α :=
    if (f.val = 13 || f.val = 14) && Sb.2.1 != Sc.2.1 then badIv
    else if (f.val = 15 || f.val = 16) && Sb.2.2 != Sc.2.2 then badIv
    else
      let F := (jTighten (Sb.1 f) (Sc.1 f) hw).v
      if h : f.val < 4 then
        let g := G ⟨f.val, h⟩
        if F.ok && g.ok then F.meet g else if g.ok then g else F
      else F
  (List.finRange 19).map one

/-- **`singRanges`** with the angle data `D` given. The compiled form of a definition whose value
is a function takes the argument `f` as well, so `singRangesF L B D f` computes all 19 ranges at
every call; callers that read several ranges bind `singRangesL L B D` once and read the list
(speed round 5). -/
def singRangesF (L : LevelC α) (B : Box α) (D : TrigD α) : Fin 19 → Ival α :=
  fun f => (singRangesL L B D).getD f.val badIv

/-- **`sing_free_nat`** with the angle data `T` given. -/
def singFreeNatT (L : LevelC α) (B : Box α) (T : SC2 α) : Bool :=
  let f := memRangesT L B T
  if !(nzI (f 0) && nzI (f 1) && nzI (f 2) && nzI (f 3)) then false else
  let d := (d23sqRangeP B T).sqrt
  let w2 := w2Range L B
  let w3 := w3Range L B
  if !(nzI (d.sub (linRange L B 1 0 0 1))) then false else
  if !(nzI (d.sub ((Ival.mkChk B.slo B.shi true).mul L.ik))) then false else
  if !(nzI (linRange L B 1 0 (-1) 0) && nzI (linRange L B 1 (-2) 1 0) &&
      nzI (linRange L B 0 (-2) 0 1) && nzI (linRange L B 1 (-2) 2 0) &&
      nzI (linRange L B 0 0 1 (-1)) && nzI (linRange L B 0 (-2) 1 1) && nzI w2) then false else
  let R3 := Ival.mkChk B.r3lo B.r3hi true
  let r2 := R3.sub (Ival.mkChk B.slo B.shi true)
  let C := cosIvP B.phlo B.phhi T
  let S := sinIvP B.phlo B.phhi T
  let w2s := w2.sqr
  let one : Ival α := Ival.one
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

/-- **`sing_free`** from the ranges `F = singRangesF L B D`. -/
def singFreeF (L : LevelC α) (B : Box α) (D : TrigD α) (F : Fin 19 → Ival α) : Bool :=
  if (List.finRange 19).all fun f => nzI (F f) then true else singFreeNatT L B D.T

/-- The eight halves of a box with their angle data (`S`: the data of the two halves in `φ`). -/
def halvesT (B : Box α) (S : TrigD α × TrigD α) : List (Box α × TrigD α) :=
  let a := midIn B.r3lo B.r3hi
  let b := midIn B.slo B.shi
  let c := midIn B.phlo B.phhi
  [0, 1].flatMap fun i => [0, 1].flatMap fun j => [0, 1].map fun k =>
    ((⟨if i = 0 then B.r3lo else a, if i = 0 then a else B.r3hi,
      if j = 0 then B.slo else b, if j = 0 then b else B.shi,
      if k = 0 then B.phlo else c, if k = 0 then c else B.phhi⟩ : Box α),
      if k = 0 then S.1 else S.2)

/-- All 19 ranges are certified nonzero. -/
def allNzF (F : Fin 19 → Ival α) : Bool := (List.finRange 19).all fun f => nzI (F f)

/-- `singFreeF L B D (singRangesF L B D)` with the two tests in the other order: the natural
test `singFreeNatT` (value rows only, about 30 times cheaper than the ranges) first, the ranges
only when it fails (`MainFastEq.singFreeH_eq`). -/
def singFreeH (L : LevelC α) (B : Box α) (D : TrigD α) : Bool :=
  singFreeNatT L B D.T ||
    (let FL := singRangesL L B D
     allNzF fun f => FL.getD f.val badIv)

/-- **`sing_free_split`** from the ranges `F = singRangesF L B D`; the halves with `singFreeH`. -/
def singFreeSplitF (L : LevelC α) (B : Box α) (D : TrigD α) (S : Thunk (TrigD α × TrigD α))
    (F : Fin 19 → Ival α) : Bool :=
  singFreeF L B D F || (halvesT B S.get).all fun p => singFreeH L p.1 p.2

/-! ## Centre values and box jets -/

/-- The centre value of `ρ` of a box (`(baseJets L B).rho.v`) from value rows only. -/
def rhoValC (_L : LevelC α) (B : Box α) : Ival α :=
  let r3v := Ival.mkChk B.r3lo B.r3hi true
  let r2v := r3v.sub (Ival.mkChk B.slo B.shi true)
  let R := Ival.mkChk B.r3lo B.r3hi true
  let E := expNegIv (piI.mul R.sqr)
  raise0 (fourPi2.mul ((((r2v.mul r2v).mul r2v).mul r3v).mul E))

/-- `rhoBounds` with `rhoValC`. -/
def rhoBoundsF (L : LevelC α) (rho : Jet α) (R : Box α) : (α × Bool) × (α × Bool) :=
  l12Bounds (rhoValC L (centreBox R)) rho (widths R) true

/-- The geometry of `point_eval` at the tiny box `P` (it does not depend on the count states). -/
def pointGeoF (L : LevelC α) (P : Box α) (T : SC2 α) : Geo α × Tabs α :=
  let hw : T3 α := ⟨zeroUp, zeroUp, zeroUp⟩
  let X := geomFromBaseF 0 none hw (baseJetsT L P T)
  (X, fillTabs X)

/-- **`point_eval`** from the geometry `XT = pointGeoF L P T`. -/
def pointEvalG (XT : Geo α × Tabs α) (ks : List (Nat × Nat)) : GeoC α × List (StateC α) :=
  let hw : T3 α := ⟨zeroUp, zeroUp, zeroUp⟩
  let X := XT.1
  let Tb := XT.2
  let st := ks.map fun k =>
    let JP := jpartJets 0 X Tb k.1 k.2 none hw
    let H := hJets 0 X JP none hw
    (⟨JP.centre, fun q => (H.h q).v⟩ : StateC α)
  (X.centre, st)

/-- **`centre_integrands`** from the geometry `XT` of the centre box. -/
def centreIntegrandsG (XT : Geo α × Tabs α) (ks : List (Nat × Nat)) :
    GeoC α × List (StateC α) × List (Fin 9 → Ival α) :=
  let r := pointEvalG XT ks
  let rc := r.1.rho
  let fc := r.2.map fun S => fun q =>
    if q = 0 then rc else raise0 (rc.mul (S.h q))
  (r.1, r.2, fc)

/-- The centre geometry of a box with the angle data `D`, computed when first needed. -/
def geoT (L : LevelC α) (B : Box α) (D : TrigD α) : Thunk (Geo α × Tabs α) :=
  Thunk.mk fun _ => pointGeoF L (centreBox B) D.Tc

/-- **`_box_jets`** with the base jets `base` of `B` given. -/
def boxJetsF (B : Box α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (Nat × Nat)) (base : Base α) : Geo α × List (HJ α) :=
  let hw := hwOf B
  let X := geomFromBaseF order (some C) hw base
  let T := fillTabs X
  let res := (ks.zip S).map fun p =>
    let JP := jpartJets order X T p.1.1 p.1.2 (some p.2.jp) hw
    hJets order X JP (some p.2.h) hw
  (X, res)

/-! ## The bounds of one box, refinement, cell -/

/-- **`_bounds_box`** with the angle data `D` of `B` and `S` of its halves. -/
def boundsBoxF (L : LevelC α) (B : Box α) (nreg : Nat) (D : TrigD α)
    (Sp : Thunk (TrigD α × TrigD α)) (G0 : Thunk (Geo α × Tabs α))
    (GR : Fin 5 → Thunk (Geo α × Tabs α)) : List (MRow α) × CType :=
  let RB := regions B
  let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
  let base := baseJetsT L B D.T
  let rbA : Array ((α × Bool) × (α × Bool)) :=
    (List.finRange 5).toArray.map fun k => if k.val < nreg then rhoBoundsF L base.rho (RB k)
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
  let FL := singRangesL L B D
  let F : Fin 19 → Ival α := fun f => FL.getD f.val badIv
  let st := countStatesOf fun k => F ⟨k.val, by have := k.isLt; omega⟩
  let ns := st.length
  if ns ≥ 3 || ns = 0 then (zeroRows, .drop3) else
  let kk : List (Nat × Nat) :=
    match st with
    | [a] => [a]
    | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
    | _ => []
  let sfree := ns = 1 && singFreeSplitF L B D Sp F
  let order := if sfree then 2 else 1
  let C0 := centreIntegrandsG G0.get kk
  let J := boxJetsF B order C0.1 C0.2.1 kk base
  let peano := order = 2 && J.1.hok
  let FcA : Array (List (Fin 9 → Ival α)) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then C0.2.2 else if k.val < nreg then (centreIntegrandsG (GR k).get kk).2.2 else []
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

/-- **`refine_region`** with the angle data `D` of `B`, `Sp` of its halves and the centre
geometry `G0` of `B`. -/
def refineRegionF (L : LevelC α) :
    Nat → Box α → TrigD α → Thunk (TrigD α × TrigD α) → Thunk (Geo α × Tabs α) → MRow α
  | 0, B, D, Sp, G0 => ((boundsBoxF L B 1 D Sp G0 fun k => geoT L (regions B k) D).1.headD zeroRow)
  | fuel + 1, B, D, Sp, G0 =>
    let r := boundsBoxF L B 1 D Sp G0 fun k => geoT L (regions B k) D
    if r.2 = .count2 || r.2 = .drop3 then
      (halvesT B Sp.get).foldl
        (fun acc p => addRow acc (refineRegionF L fuel p.1 p.2 (splitT p.1 p.2) (geoT L p.1 p.2)))
        zeroRow
    else r.1.headD zeroRow

/-- **`cell_bounds`** (`cellBounds`) with `sinCos2` once per angle end and the centre geometry of
each sub-cell once. -/
def cellBoundsF (L : LevelC α) (B : Box α) : List (MRow α) × CType :=
  let D := trigOf B.phlo B.phhi
  let Sp := splitT B D
  let RB := regions B
  let g0 := geoT L B D
  let g1 := geoT L (RB 1) D
  let g2 := geoT L (RB 2) D
  let g3 := geoT L (RB 3) D
  let g4 := geoT L (RB 4) D
  let GR : Fin 5 → Thunk (Geo α × Tabs α) := fun k =>
    match k with | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | 4 => g4
  let r := boundsBoxF L B 5 D Sp g0 GR
  let dep : Option Nat :=
    if r.2 = .count2 || r.2 = .drop3 then some 1 else if r.2 = .plain then some 0 else none
  match dep with
  | none => r
  | some d =>
    let sub : List (MRow α) := [1, 2, 3, 4].map fun (k : Fin 5) => refineRegionF L d (RB k) D Sp (GR k)
    let cellRow := sub.foldl addRow zeroRow
    let refined := cellRow :: sub
    ((r.1.zip refined).map fun p => if p.2.ok then bestRow p.1 p.2 else p.1, r.2)

end Fast

end MainCell

end Gap2

end TSPCheckL2
