/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.MainJet

/-!
# G12 (iv), part 2: geometric jets, `J` parts and integrands of a main cell

Lean version of `base_jets`, `lens_jet`, `tri_jet`, `geom_from_base`, `jpart_jets`, `h_jets`,
`point_eval`, `centre_integrands` and `_box_jets` of `gap2/verified_proto/vp_main.py`, over any
`DirArith` instance. The level enters through `LevelC` (`1/κ`, `1/κ - 1`, `-c - t`,
`(-c - t)/κ`, as in the far tables), so `w₂ = (r₂ - c - t)/κ - r₃`, `w₃ = (1/κ - 1) r₃ + (-c - t)/κ`.

The three-disc areas use `Tri.gradCert` and `Tri.valMV` (proved in `TriGradCert`, `TriMeanCert`)
where they return a result, and `Tri.triAreaGrad`, `Tri.triHess` otherwise.
-/

namespace TSPCheckL2

namespace Gap2

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- A box `[r₃lo, r₃hi] × [slo, shi] × [φlo, φhi]`. -/
structure Box (α : Type) where
  r3lo : α
  r3hi : α
  slo : α
  shi : α
  phlo : α
  phhi : α

/-! ## Base quantities -/

/-- `w₂ = (r₃ - s - c - t)/κ - r₃` at a point (`w2_pt`). -/
def w2Pt (L : LevelC α) (r3 s : α) : Ival α :=
  ((((Ival.point r3).sub (Ival.point s)).add L.ct).mul L.ik).sub (Ival.point r3)

/-- `w₃ = (1/κ - 1) r₃ + (-c - t)/κ` at a point (`w3_pt`). -/
def w3Pt (L : LevelC α) (r3 : α) : Ival α := (L.k1.mul (Ival.point r3)).add L.w0

/-- `w2_range`: `w₂` increases in `r₃` and decreases in `s`. -/
def w2Range (L : LevelC α) (B : Box α) : Ival α :=
  let a := w2Pt L B.r3lo B.shi
  let b := w2Pt L B.r3hi B.slo
  Ival.mkChk a.lo b.hi (a.ok && b.ok)

/-- `w3_range`. -/
def w3Range (L : LevelC α) (B : Box α) : Ival α :=
  let a := w3Pt L B.r3lo
  let b := w3Pt L B.r3hi
  Ival.mkChk a.lo b.hi (a.ok && b.ok)

/-- `sig_range`: `sin²(φ/2)` over `[lo, hi] ⊆ [0, π]`. -/
def sigRangeP (lo hi : α) (T : SC2 α) : Ival α :=
  let a := sinHalfIvP lo hi T
  let a' := if a.ok && le a.lo zeroDn then Ival.mkChk zeroDn a.hi a.ok else a
  a'.sqr

/-- `sig_range`. -/
def sigRange (lo hi : α) : Ival α := sigRangeP lo hi (sc2 lo hi)

/-- `d23sq_range`: the range of `d₂₃² = (s - 2r₃σ)² + 4r₃²σ(1 - σ)` over the box; `T` holds the
series at the two ends of the angle interval. -/
def d23sqRangeP (B : Box α) (T : SC2 α) : Ival α :=
  let sg := sigRangeP B.phlo B.phlo ⟨T.lo, T.lo⟩
  let t := (twoI.mul (Ival.point B.r3lo)).mul sg
  let u := (Ival.mkChk B.slo B.shi true).sub t
  let q := u.sqr
  let r := (Ival.point B.r3lo).sqr
  let om0 := Ival.one.sub sg
  let om := if om0.ok && le om0.lo zeroDn then Ival.mkChk zeroDn om0.hi om0.ok else om0
  let e := ((Ival.ofInt 4).mul r).mul (sg.mul om)
  let lo0 := (Ival.point q.lo).add e
  let lo := if le lo0.lo zeroDn then zeroDn else lo0.lo
  let sh := sigRangeP B.phhi B.phhi ⟨T.hi, T.hi⟩
  let hiAt (s : α) : Ival α :=
    let a0 := (Ival.point B.r3hi).sub (Ival.point s)
    let a := if a0.ok && le a0.lo zeroDn then Ival.mkChk zeroDn a0.hi a0.ok else a0
    let b := (a.mul ((Ival.ofInt 4).mul (Ival.point B.r3hi))).mul sh
    ((Ival.point s).sqr).add b
  let h0 := hiAt B.slo
  let h1 := hiAt B.shi
  let hi := maxChk h0.hi h1.hi
  Ival.mkChk lo hi.1 (q.ok && lo0.ok && h0.ok && h1.ok && hi.2 && isNonneg (zeroUp : α))

/-- `d23sq_range`. -/
def d23sqRange (B : Box α) : Ival α := d23sqRangeP B (sc2 B.phlo B.phhi)

/-- The base jets of `base_jets`. -/
structure Base (α : Type) where
  r3 : Jet α
  s : Jet α
  ph : Jet α
  r2 : Jet α
  w2 : Jet α
  w3 : Jet α
  co : Jet α
  si : Jet α
  p2x : Jet α
  p2y : Jet α
  d23 : Jet α
  rho : Jet α

/-- The jet of a coordinate (`e` the unit row). -/
@[inline] def coordJet (lo hi : α) (i : Fin 3) : Jet α :=
  ⟨Ival.mkChk lo hi true, T3.ofFn fun j => if j = i then Ival.one else Ival.zero, zero3⟩

/-- `4π²`. -/
@[inline] def fourPi2 : Ival α := ((Ival.ofInt 4).mul piI).mul piI

/-- The jet of `e^{-π r₃²}` over `[r₃lo, r₃hi]` (`r₃` only). -/
def expJet (r3lo r3hi : α) : Jet α :=
  let R := Ival.mkChk r3lo r3hi true
  let x := piI.mul R.sqr
  let e := expNegIv x
  let y := ((twoI.mul piI).mul R).mul e
  let z := ((((Ival.ofInt 4).mul piI).mul x).sub (twoI.mul piI)).mul e
  ⟨e, ⟨y.neg, Ival.zero, Ival.zero⟩, ⟨z, Ival.zero, Ival.zero⟩⟩

/-- Lower end raised to `zeroDn` where it lies below (row of a nonnegative derivative). -/
@[inline] def loCut0 (I : Ival α) : α := if I.ok && le I.lo zeroDn then zeroDn else I.lo

/-- `∂d₂₃/∂r₃ = 2σ(r₂ + r₃)/d₂₃ ∈ [0, 2 sin(φ/2)]`. -/
def d23G0 (r2v R3 sg hs d : Ival α) : Ival α :=
  let g' := divZ ((twoI.mul (r2v.add R3)).mul sg) d
  let c2h := mulUp (ofIntUp 2) hs.hi
  let ghi := if hs.ok && isFin (ofIntUp 2 : α) && isFin c2h && le c2h g'.hi then c2h else g'.hi
  Ival.mkChk (loCut0 g') ghi g'.ok

/-- `∂d₂₃/∂s = (s - 2r₃σ)/d₂₃ ∈ [-1, 1]`. -/
def d23G1 (sv R3 sg d : Ival α) : Ival α :=
  let g' := divZ (sv.sub ((twoI.mul R3).mul sg)) d
  let glo := if isFin (oneUp : α) && le g'.lo (neg oneUp) then neg oneUp else g'.lo
  let ghi := if le oneUp g'.hi then oneUp else g'.hi
  Ival.mkChk glo ghi g'.ok

/-- `∂d₂₃/∂φ = r₂r₃ sin φ/d₂₃ ∈ [0, r₂]`. -/
def d23G2 (r2v R3 S d : Ival α) : Ival α :=
  let g' := divZ ((r2v.mul R3).mul S) d
  let ghi := if r2v.ok && le r2v.hi g'.hi then r2v.hi else g'.hi
  Ival.mkChk (loCut0 g') ghi g'.ok

/-- The jet of `d₂₃ = |p₂ - p₃| = √(s² + 4r₂r₃σ)`, `σ = sin²(φ/2)`; derivative rows only where
`d₂₃ > 0` on the box is certified. -/
def d23Jet (B : Box α) (T : SC2 α) : Jet α :=
  let r2v := (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true)
  let C := cosIvP B.phlo B.phhi T
  let S := sinIvP B.phlo B.phhi T
  let d := (d23sqRangeP B T).sqrt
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

/-- **`base_jets`**. -/
def baseJets (L : LevelC α) (B : Box α) : Base α :=
  let r3 := coordJet B.r3lo B.r3hi 0
  let s := coordJet B.slo B.shi 1
  let ph := coordJet B.phlo B.phhi 2
  let r2v := (Ival.mkChk B.r3lo B.r3hi true).sub (Ival.mkChk B.slo B.shi true)
  let r2 : Jet α := ⟨r2v, ⟨Ival.one, Ival.one.neg, Ival.zero⟩, zero3⟩
  let w2 : Jet α := ⟨w2Range L B, ⟨L.k1, L.ik.neg, Ival.zero⟩, zero3⟩
  let w3 : Jet α := ⟨w3Range L B, ⟨L.k1, Ival.zero, Ival.zero⟩, zero3⟩
  let T := sc2 B.phlo B.phhi
  let C := cosIvP B.phlo B.phhi T
  let S := sinIvP B.phlo B.phhi T
  let co : Jet α := ⟨C, ⟨Ival.zero, Ival.zero, S.neg⟩, ⟨Ival.zero, Ival.zero, C.neg⟩⟩
  let si : Jet α := ⟨S, ⟨Ival.zero, Ival.zero, C⟩, ⟨Ival.zero, Ival.zero, S.neg⟩⟩
  let p2x := jMul 2 r2 co
  let p2y := jMul 2 r2 si
  let d23 := d23Jet B T
  -- rho = 4 pi^2 r3 r2^3 exp(-pi r3^2)
  let E := expJet B.r3lo B.r3hi
  let T1 := jMul 2 r2 r2
  let T2 := jMul 2 T1 r2
  let T3' := jMul 2 T2 r3
  let T4 := jMul 2 T3' E
  let rho0 := jScale fourPi2 T4
  let rho : Jet α := ⟨raise0 rho0.v, rho0.g, rho0.h⟩
  ⟨r3, s, ph, r2, w2, w3, co, si, p2x, p2y, d23, rho⟩

/-! ## Areas -/

/-- Certified positive value rows of the three lens inputs (derivative rows are used only then). -/
@[inline] def lensPos (d a b : Jet α) : Bool :=
  d.v.ok && a.v.ok && b.v.ok && isPos d.v.lo && isPos a.v.lo && isPos b.v.lo

/-- **`lens_jet`**: `lens(d; a, b)` composed with the jets of `d`, `a`, `b`; the flag is `true` if
the lens Hessian is certified (order 2). Derivative rows only for certified positive inputs;
Hessian entries are invalid where the lens is not certified smooth on the box. -/
def lensJet (order : Nat) (d a b : Jet α) : Jet α × Bool :=
  let v := if d.v.ok && a.v.ok && b.v.ok then
    raise0 (LensJ.lensValIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi) else badIv
  let X : Fin 3 → Jet α := fun k => match k with | 0 => d | 1 => a | 2 => b
  if order < 1 then (jCompose order 3 X v (fun _ => badIv) (fun _ _ => badIv), true) else
  if !lensPos d a b then (jCompose 1 3 X v (fun _ => badIv) (fun _ _ => badIv), false) else
  let gr := LensJ.lensGradIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi
  let g : Fin 3 → Ival α := fun k => match k with | 0 => gr.1 | 1 => gr.2.1 | 2 => gr.2.2
  if order < 2 then (jCompose order 3 X v g (fun _ _ => badIv), true) else
  let hr := LensJ.lensHessIv d.v.lo d.v.hi a.v.lo a.v.hi b.v.lo b.v.hi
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

/-- The nine intervals of a three-disc box from the value rows of the jets. -/
@[inline] def v9Of (X : Fin 9 → Jet α) : Tri.V9 (Ival α) :=
  ⟨(X 0).v, (X 1).v, (X 2).v, (X 3).v, (X 4).v, (X 5).v, (X 6).v, (X 7).v, (X 8).v⟩

/-- Value, gradient and code of a three-disc box: the certificate gradient and the mean-value
value of `TriGradCert`, `TriMeanCert` when they exist, `triAreaGrad` otherwise (for code 5 with the
gradient of `univG` named, which is the gradient `triAreaGrad` returns). -/
def triVG (B : Tri.V9 (Ival α)) : Ival α × Tri.V9 (Ival α) × Nat :=
  match Tri.gradCert B with
  | some G =>
    match Tri.valMV B with
    | some A => (A, G, 4)
    | none => match Tri.valCert B with
      | some A => (A, G, 4)
      | none => ((Tri.triAreaGrad B).1, G, 4)
  | none =>
    let r := Tri.triAreaGrad B
    if r.2.2 == 5 then
      match Tri.univG B with
      | some G => (r.1, G, 5)
      | none => (r.1, Tri.V9.ofFn fun _ _ => badIv, 5)
    else r

/-- **`tri_jet`**: `|D₁ ∩ D₂ ∩ D₃|` composed with the nine input jets; returns the code and
`hess_ok`. -/
def triJet (order : Nat) (X : Fin 9 → Jet α) : Jet α × Nat × Bool :=
  let B := v9Of X
  if order < 1 then
    let vc : Ival α × Nat := match Tri.gradCert B with
      | some _ => match Tri.valMV B with
        | some A => (A, 4)
        | none => Tri.triIv B
      | none => Tri.triIv B
    (jCompose order 9 X (raise0 vc.1) (fun _ => badIv) (fun _ _ => badIv), vc.2, true)
  else
  let r := triVG B
  let v := raise0 r.1
  let g : Fin 9 → Ival α := fun m => r.2.1.get m
  if order < 2 then (jCompose order 9 X v g (fun _ _ => badIv), r.2.2, true) else
  let hc : Option (Tri.V9 (Tri.V9 (Ival α))) := match Tri.gradCert B with
    | some _ => Tri.hessCertSym B
    | none => none
  match hc with
  | some Hc => (jCompose order 9 X v g (fun m n => (Hc.get m).get n), r.2.2, true)
  | none =>
    let h := Tri.triHess B
    if h.2.2.2 then
      let H : Fin 9 → Fin 9 → Ival α := fun m n => (h.2.1.get m).get n
      (jCompose order 9 X v g H, r.2.2, true)
    else (jCompose 1 9 X v g (fun _ _ => badIv), r.2.2, false)

/-- All geometric jets (`geom_from_base`): the base jets, the five lenses, the two three-disc
areas, `U`, `a₂`, `a₃`, `|D₁|` and the pattern fractions; flags `[Hessians certified, code of
B₂ ∩ B₃ ∩ O, code of D₁ ∩ B₂ ∩ B₃]`. -/
structure Geo (α : Type) where
  b : Base α
  b2o : Jet α
  b3o : Jet α
  b23 : Jet α
  q2 : Jet α
  q3 : Jet α
  b23o : Jet α
  q23 : Jet α
  U : Jet α
  a2 : Jet α
  a3 : Jet α
  d1 : Jet α
  pi00 : Jet α
  pi10 : Jet α
  pi01 : Jet α
  pi11 : Jet α
  hok : Bool
  cb : Nat
  cq : Nat

/-- The centre values of a `Geo` (value rows), for the mean-value form. -/
structure GeoC (α : Type) where
  p2x : Ival α
  p2y : Ival α
  d23 : Ival α
  rho : Ival α
  b2o : Ival α
  b3o : Ival α
  b23 : Ival α
  q2 : Ival α
  q3 : Ival α
  b23o : Ival α
  q23 : Ival α
  U : Ival α
  a2 : Ival α
  a3 : Ival α
  pi00 : Ival α
  pi10 : Ival α
  pi01 : Ival α
  pi11 : Ival α

/-- The value rows of a `Geo`. -/
def Geo.centre (X : Geo α) : GeoC α :=
  ⟨X.b.p2x.v, X.b.p2y.v, X.b.d23.v, X.b.rho.v, X.b2o.v, X.b3o.v, X.b23.v, X.q2.v, X.q3.v, X.b23o.v,
    X.q23.v, X.U.v, X.a2.v, X.a3.v, X.pi00.v, X.pi10.v, X.pi01.v, X.pi11.v⟩

/-- `j_tighten` with an optional centre value. -/
@[inline] def tightenO (o : Jet α) (c : Option (Ival α)) (hw : T3 α) : Jet α :=
  match c with
  | some cv => jTighten o cv hw
  | none => o

/-- **`geom_from_base`** (with `use_mvt = 1` when a centre is given). -/
def geomFromBase (order : Nat) (C : Option (GeoC α)) (hw : T3 α) (b0 : Base α) : Geo α :=
  let b : Base α := { b0 with
    p2x := tightenO b0.p2x (C.map (·.p2x)) hw
    p2y := tightenO b0.p2y (C.map (·.p2y)) hw
    d23 := tightenO b0.d23 (C.map (·.d23)) hw
    rho := tightenO b0.rho (C.map (·.rho)) hw }
  let fin (o : Jet α) (c : Option (Ival α)) : Jet α :=
    match c with
    | some cv => capLo0 (jTighten o cv hw)
    | none => o
  let l1 := lensJet order b.r2 b.r3 b.w2
  let l2 := lensJet order b.r3 b.r3 b.w3
  let l3 := lensJet order b.d23 b.w2 b.w3
  let l4 := lensJet order b.r2 b.r2 b.w2
  let l5 := lensJet order b.r3 b.r2 b.w3
  let Z : Jet α := jZero
  let XB : Fin 9 → Jet α := fun k =>
    match k with
    | 0 => b.p2x | 1 => b.p2y | 2 => b.w2 | 3 => b.r3 | 4 => Z | 5 => b.w3 | 6 => Z | 7 => Z
    | 8 => b.r3
  let tb := triJet order XB
  let XQ : Fin 9 → Jet α := fun k =>
    match k with
    | 0 => Z | 1 => Z | 2 => b.r2 | 3 => b.p2x | 4 => b.p2y | 5 => b.w2 | 6 => b.r3 | 7 => Z
    | 8 => b.w3
  let tq := triJet order XQ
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

/-- **`geom_jets`**. -/
def geomJets (L : LevelC α) (B : Box α) (order : Nat) (C : Option (GeoC α)) (hw : T3 α) : Geo α :=
  geomFromBase order C hw (baseJets L B)

/-! ## `J` parts and integrands -/

/-- The Poisson tables of the value box of `(a₂, a₃, U)` (`fill_tabs`). -/
structure Tabs (α : Type) where
  A : MTab α
  B : MTab α
  U : MTab α

/-- `fill_tabs`. -/
def fillTabs (X : Geo α) : Tabs α :=
  let t (I : Ival α) : MTab α := if I.ok then mTab I.lo I.hi else MTab.bad
  ⟨t X.a2.v, t X.a3.v, t X.U.v⟩

/-- The derivative orders `(iU, ia, ib)` of the gradient (`a`, `b`, `U`). -/
@[inline] def gOrd : Fin 3 → Nat × Nat × Nat
  | 0 => (0, 1, 0)
  | 1 => (0, 0, 1)
  | 2 => (1, 0, 0)

/-- The derivative orders of the Hessian entry `(k, m)`. -/
@[inline] def hOrd : Fin 3 → Fin 3 → Nat × Nat × Nat
  | 0, 0 => (0, 2, 0)
  | 1, 1 => (0, 0, 2)
  | 2, 2 => (2, 0, 0)
  | 0, 1 => (0, 1, 1)
  | 1, 0 => (0, 1, 1)
  | 0, 2 => (1, 1, 0)
  | 2, 0 => (1, 1, 0)
  | 1, 2 => (1, 0, 1)
  | 2, 1 => (1, 0, 1)

/-- The Möbius index of mass `iv` (`v₁₀`, `v₀₁`, `v₁₁`). -/
@[inline] def mIdx : Fin 3 → Bool × Bool
  | 0 => (true, false)
  | 1 => (false, true)
  | 2 => (true, true)

/-- The pattern `i` of row `ii` (`00, 10, 01, 11`). -/
@[inline] def patOf : Fin 4 → Nat × Nat
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

/-- The `J` parts of one count state: `J_i` and the masses `v₁₀, v₀₁, v₁₁` at `i`, for the four
patterns `i` (`jpart_jets`). -/
structure JPart (α : Type) where
  J : Fin 4 → Jet α
  v : Fin 4 → Fin 3 → Jet α

/-- The centre values of a `JPart`. -/
structure JPartC (α : Type) where
  J : Fin 4 → Ival α
  v : Fin 4 → Fin 3 → Ival α

/-- One `J` jet: the function with orders `F (iU, ia, ib)` composed with `(a₂, a₃, U)`. -/
def jOne (order : Nat) (X : Geo α) (F : Nat × Nat × Nat → Ival α) (c : Option (Ival α))
    (hw : T3 α) : Jet α :=
  let Y : Fin 3 → Jet α := fun k => match k with | 0 => X.a2 | 1 => X.a3 | 2 => X.U
  let val := F (0, 0, 0)
  let gv : Array (Ival α) := if order < 1 then #[] else #[F (gOrd 0), F (gOrd 1), F (gOrd 2)]
  let hv : Array (Ival α) := if order < 2 then #[] else
    #[F (hOrd 0 0), F (hOrd 0 1), F (hOrd 0 2), F (hOrd 1 0), F (hOrd 1 1), F (hOrd 1 2), F (hOrd 2 0),
      F (hOrd 2 1), F (hOrd 2 2)]
  let g : Fin 3 → Ival α := fun k => gv.getD k.val badIv
  let H : Fin 3 → Fin 3 → Ival α := fun k m => hv.getD (3 * k.val + m.val) badIv
  let o := if order < 1 then jCompose order 3 Y val (fun _ => badIv) (fun _ _ => badIv)
    else if order < 2 then jCompose order 3 Y val g (fun _ _ => badIv)
    else jCompose order 3 Y val g H
  cap01 (tightenO o c hw)

/-- **`jpart_jets`** for the counts `(k₂, k₃)`. -/
def jpartJets (order : Nat) (X : Geo α) (T : Tabs α) (k2 k3 : Nat) (C : Option (JPartC α))
    (hw : T3 α) : JPart α :=
  let row (ii : Fin 4) : Jet α × Array (Jet α) :=
    let n2 := 3 - k2 - (patOf ii).1
    let n3 := 3 - k3 - (patOf ii).2
    let J := jOne order X (fun o => ivJF T.A T.B T.U o.1 o.2.1 o.2.2 n2 n3)
      (C.map (·.J ii)) hw
    let vOne (iv : Fin 3) : Jet α :=
      jOne order X (fun o => ivvT T.A T.B T.U o.1 o.2.1 o.2.2 (mIdx iv).1 (mIdx iv).2 n2 n3)
        (C.map (·.v ii iv)) hw
    (J, #[vOne 0, vOne 1, vOne 2])
  let R : Array (Jet α × Array (Jet α)) := #[row 0, row 1, row 2, row 3]
  let dflt : Jet α × Array (Jet α) := (jZero, #[])
  ⟨fun ii => (R.getD ii.val dflt).1, fun ii iv => (R.getD ii.val dflt).2.getD iv.val jZero⟩

/-- The value rows of a `JPart`. -/
def JPart.centre (P : JPart α) : JPartC α := ⟨fun ii => (P.J ii).v, fun ii iv => (P.v ii iv).v⟩

/-- The nine `h` (`1, G, v₀₀(00), v₁₀(00), v₀₁(00), v₁₁(00), Ē v₁₀, Ē v₀₁, Ē v₁₁`) and the
integrands `ρ h` (`h_jets`). -/
structure HJ (α : Type) where
  h : Fin 9 → Jet α
  f : Fin 9 → Jet α

/-- `Σ_i π_i P_i`. -/
def pSum (order : Nat) (X : Geo α) (P : Fin 4 → Jet α) : Jet α :=
  let t0 := jMul order X.pi00 (P 0)
  let t1 := jMul order X.pi10 (P 1)
  let t2 := jMul order X.pi01 (P 2)
  let t3 := jMul order X.pi11 (P 3)
  jAdd (jAdd (jAdd (jAdd jZero t0) t1) t2) t3

/-- **`h_jets`**. -/
def hJets (order : Nat) (X : Geo α) (P : JPart α) (C : Option (Fin 9 → Ival α)) (hw : T3 α) :
    HJ α :=
  let h0 : Jet α := jConst Ival.one
  let raw (q : Fin 9) : Jet α :=
    if q.val = 1 then pSum order X P.J
    else if q.val = 2 then P.J 0
    else if q.val = 3 then P.v 0 0
    else if q.val = 4 then P.v 0 1
    else if q.val = 5 then P.v 0 2
    else if q.val = 6 then pSum order X fun ii => P.v ii 0
    else if q.val = 7 then pSum order X fun ii => P.v ii 1
    else if q.val = 8 then pSum order X fun ii => P.v ii 2
    else h0
  let hq (q : Fin 9) : Jet α :=
    if q = 0 then h0 else cap01 (tightenO (raw q) (C.map (· q)) hw)
  let Ha : Array (Jet α) := #[h0, hq 1, hq 2, hq 3, hq 4, hq 5, hq 6, hq 7, hq 8]
  let H : Fin 9 → Jet α := fun q => Ha.getD q.val h0
  let fq (q : Fin 9) : Jet α :=
    let o := jMul (if q = 0 then 2 else order) X.b.rho (H q)
    ⟨raise0 o.v, o.g, o.h⟩
  let Fa : Array (Jet α) := #[fq 0, fq 1, fq 2, fq 3, fq 4, fq 5, fq 6, fq 7, fq 8]
  let Fs : Fin 9 → Jet α := fun q => Fa.getD q.val h0
  ⟨H, Fs⟩

/-! ## Centre values and box jets -/

/-- `_centre`: an enclosure of the midpoint of `[lo, hi]` (for `lo + hi ≥ 0`; otherwise
`[lo, hi]`). -/
def centre (lo hi : α) : α × α :=
  let s0 := addDn lo hi
  let s1 := addUp lo hi
  let h0 : α := ofDyadicDn 1 1
  let h1 : α := ofDyadicUp 1 1
  let a0 := mulDn s0 h0
  let b0 := mulUp s1 h1
  if !(isNonneg s0 && isNonneg h0 && isFin s1 && isFin h1 && isFin a0 && isFin b0) then (lo, hi)
  else
  let a := if le a0 lo then lo else if le lo a0 && le a0 hi then a0 else lo
  let b := if le hi b0 then hi else if le lo b0 && le b0 hi then b0 else hi
  (a, b)

/-- The tiny box around the centre of `B`. -/
def centreBox (B : Box α) : Box α :=
  let a := centre B.r3lo B.r3hi
  let b := centre B.slo B.shi
  let c := centre B.phlo B.phhi
  ⟨a.1, a.2, b.1, b.2, c.1, c.2⟩

/-- `_halfw`: an upper bound of half the width (the width itself when a factor is not finite). -/
@[inline] def halfw (lo hi : α) : α :=
  let d := subUp hi lo
  let e : α := ofDyadicUp 1 1
  if isFin d && isFin e then mulUp d e else d

/-- The half-widths of a box. -/
@[inline] def hwOf (B : Box α) : T3 α := ⟨halfw B.r3lo B.r3hi, halfw B.slo B.shi, halfw B.phlo B.phhi⟩

/-- The centre data of one count state: `J` parts and `h` values (`Hc`). -/
structure StateC (α : Type) where
  jp : JPartC α
  h : Fin 9 → Ival α

/-- **`point_eval`**: the geometry and, for each count state, the `J` parts and the `h` values at
the tiny box `P`. -/
def pointEval (L : LevelC α) (P : Box α) (ks : List (Nat × Nat)) : GeoC α × List (StateC α) :=
  let hw : T3 α := ⟨zeroUp, zeroUp, zeroUp⟩
  let X := geomJets L P 0 none hw
  let T := fillTabs X
  let st := ks.map fun k =>
    let JP := jpartJets 0 X T k.1 k.2 none hw
    let H := hJets 0 X JP none hw
    (⟨JP.centre, fun q => (H.h q).v⟩ : StateC α)
  (X.centre, st)

/-- **`centre_integrands`**: the centre values of the nine integrands `ρ h` per count state (the
first one is `ρ`), with the centre data. -/
def centreIntegrands (L : LevelC α) (B : Box α) (ks : List (Nat × Nat)) :
    GeoC α × List (StateC α) × List (Fin 9 → Ival α) :=
  let r := pointEval L (centreBox B) ks
  let rc := r.1.rho
  let fc := r.2.map fun S => fun q =>
    if q = 0 then rc else raise0 (rc.mul (S.h q))
  (r.1, r.2, fc)

/-- **`_box_jets`**: the box jets of the nine integrands per count state, with the mean-value
form around the centre data. -/
def boxJets (L : LevelC α) (B : Box α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (Nat × Nat)) : Geo α × List (HJ α) :=
  let hw := hwOf B
  let X := geomJets L B order (some C) hw
  let T := fillTabs X
  let res := (ks.zip S).map fun p =>
    let JP := jpartJets order X T p.1.1 p.1.2 (some p.2.jp) hw
    hJets order X JP (some p.2.h) hw
  (X, res)

end MainCell

end Gap2

end TSPCheckL2
