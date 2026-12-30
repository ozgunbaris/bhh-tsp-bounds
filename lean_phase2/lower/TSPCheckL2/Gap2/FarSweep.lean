/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Gbox
import TSPCheckL2.Gap2.Pois
import TSPCheckL2.Gap2.Fc

/-!
# Gap term, far tables: the angular sweep of one `u` step and one `φ` bin

Lean version of `_push_c0`, `_push_sure_phi`, `_push_poss_phi`, `_sort_ev` and `_far_sweep` of
`gap2/verified_proto/vp_tables.py`, over any `DirArith` instance; soundness in
`TSPConstantL2/Gap2Cert/FarSweepSound.lean`.

Each of the twelve arc sets (sure and possible arcs of `R₃, G₃, B₃` about the angle `0` and of
`R₂, G₂, B₂` about `φ ∈ [φ_lo, φ_hi]`) is a list of closed angle intervals `[lo, hi]`. The
breakpoints are all interval ends and `±π_lo`, `±π_hi`, sorted by `List.mergeSort`; the checker then
tests that the list is sorted (`sortedChk`), so the soundness proof does not depend on the sort.
For a piece `(p, q)` between consecutive breakpoints, "inside a set" is `lo ≤ p` and `q ≤ hi` for one
interval of the set, and "outside a set" is `q ≤ lo` or `hi ≤ p` for every interval. These direct
comparisons replace the running counts of `_far_sweep`; with all ends among the breakpoints they give
the same classification.

Differences from `vp_tables.py` (all sound, none changes a value when all ends are breakpoints): the
wrapped interval of a sure arc about `φ` is `[a - 2π, b - 2π]` (the Python code uses
`[-π_lo, b - 2π]`); possible arcs are not widened to the full circle when `b - a ≥ 2π`; a piece in
the lower sums counts only when its constant is certified nonnegative.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Angle constants -/

/-- A lower value of `π`. -/
@[inline] def aPiL : α := (piLo : α × Bool).1

/-- An upper value of `π`. -/
@[inline] def aPiH : α := (piHi : α × Bool).1

/-- A lower value of `2π`. -/
@[inline] def aTpL : α := addDn aPiL aPiL

/-- An upper value of `2π`. -/
@[inline] def aTpH : α := addUp aPiH aPiH

/-- The constants are finite. -/
def angOk : Bool :=
  isFin (aPiL : α) && isFin (aPiH : α) && isFin (aTpL : α) && isFin (aTpH : α)

/-! ## Interval lists -/

/-- A closed interval `[lo, hi]` of angles. -/
structure AI (α : Type) where
  lo : α
  hi : α

/-- The interval `[-π_hi, π_hi]`, which contains every argument. -/
@[inline] def aiFull : AI α := ⟨neg aPiH, aPiH⟩

/-- Sure arc about the angle `0` (`_push_c0`). -/
def arc0S : Hw α → List (AI α)
  | .empty => []
  | .full => [aiFull]
  | .w a => if isFin a then [⟨neg a, a⟩] else []

/-- Possible arc about the angle `0` (`_push_c0`). -/
def arc0P : Hw α → List (AI α)
  | .empty => []
  | .full => [aiFull]
  | .w a => if isFin a then [⟨neg a, a⟩] else [aiFull]

/-- Sure arc about every `φ ∈ [φ_lo, φ_hi]` (`_push_sure_phi`): `[φ_hi - w, φ_lo + w]` and the same
shifted by `-2π`. -/
def arcSure (phl phh : α) : Hw α → List (AI α)
  | .empty => []
  | .full => [aiFull]
  | .w w =>
    let a := subUp phh w
    let b := addDn phl w
    if isFin phl && isFin phh && isFin w && isFin a && isFin b then
      let a2 := subUp a aTpL
      let b2 := subDn b aTpH
      if isFin a2 && isFin b2 && leFin (neg aPiH) b2 then [⟨a, b⟩, ⟨a2, b2⟩] else [⟨a, b⟩]
    else []

/-- Possible arc about some `φ ∈ [φ_lo, φ_hi]` (`_push_poss_phi`): `[φ_lo - w, φ_hi + w]` and the
same shifted by `-2π` (left out when it ends below `-π`). -/
def arcPoss (phl phh : α) : Hw α → List (AI α)
  | .empty => []
  | .full => [aiFull]
  | .w w =>
    let a := subDn phl w
    let b := addUp phh w
    let a2 := subDn a aTpH
    let b2 := subUp b aTpL
    if isFin phl && isFin phh && isFin w && isFin a && isFin b && isFin a2 && isFin b2 then
      if isPos (subDn (neg b2) aPiH) then [⟨a, b⟩] else [⟨a, b⟩, ⟨a2, b2⟩]
    else [aiFull]

/-- The piece `(p, q)` lies inside one interval of `L`. -/
def inside (L : List (AI α)) (p q : α) : Bool := L.any fun I => leFin I.lo p && leFin q I.hi

/-- The piece `(p, q)` meets no interval of `L`. -/
def outside (L : List (AI α)) (p q : α) : Bool := L.all fun I => leFin q I.lo || leFin I.hi p

/-- The ends of the intervals. -/
def ends (L : List (AI α)) : List α := L.flatMap fun I => [I.lo, I.hi]

/-- The list is sorted (by certified comparisons). -/
def sortedChk : List α → Bool
  | [] => true
  | [a] => isFin a
  | a :: b :: rest => leFin a b && sortedChk (b :: rest)

/-- Sort by `le`. -/
@[inline] def sortA (L : List α) : List α := L.mergeSort fun a b => le a b

/-! ## The twelve arc sets and the piece classification -/

/-- The arc sets of one step and bin. -/
structure ArcSets (α : Type) where
  sR3 : List (AI α)
  sG3 : List (AI α)
  sB3 : List (AI α)
  pR3 : List (AI α)
  pG3 : List (AI α)
  pB3 : List (AI α)
  sR2 : List (AI α)
  sG2 : List (AI α)
  sB2 : List (AI α)
  pR2 : List (AI α)
  pG2 : List (AI α)
  pB2 : List (AI α)

/-- The memberships of a piece `(p, q)`. -/
structure PInfo where
  /-- the piece may meet `(-π, π]` (`domU = false`: `q ≤ -π_hi` or `π_hi ≤ p`) -/
  domU : Bool
  /-- inside a sure arc of `R₃` or `R₂` -/
  exU : Bool
  /-- inside sure `G₃`, sure `G₂` -/
  sG3 : Bool
  sG2 : Bool
  /-- not outside possible `B₂`, possible `B₃` -/
  mB2 : Bool
  mB3 : Bool
  /-- inside `[-π_lo, π_lo]` -/
  domL : Bool
  /-- not outside possible `R₃` or possible `R₂` -/
  exL : Bool
  /-- not outside possible `G₃`, possible `G₂` -/
  pG3 : Bool
  pG2 : Bool
  /-- inside sure `B₂`, sure `B₃` -/
  sB2 : Bool
  sB3 : Bool

/-- The classification of a piece. -/
def pinfo (X : ArcSets α) (p q : α) : PInfo :=
  { domU := !(leFin q (neg aPiH) || leFin aPiH p)
    exU := inside X.sR3 p q || inside X.sR2 p q
    sG3 := inside X.sG3 p q
    sG2 := inside X.sG2 p q
    mB2 := !outside X.pB2 p q
    mB3 := !outside X.pB3 p q
    domL := leFin (neg aPiL) p && leFin q aPiL
    exL := !outside X.pR3 p q || !outside X.pR2 p q
    pG3 := !outside X.pG3 p q
    pG2 := !outside X.pG2 p q
    sB2 := inside X.sB2 p q
    sB3 := inside X.sB3 p q }

/-- The lower count of known points in `X` for class `ab`. -/
@[inline] def PInfo.klo (I : PInfo) (kom : Nat) (a b : Bool) : Nat :=
  kom + (if a then 1 else I.sG2.toNat) + (if b then 1 else I.sG3.toNat)

/-- The upper count of known points in `X` for class `ab`. -/
@[inline] def PInfo.khi (I : PInfo) (kop : Nat) (a b : Bool) : Nat :=
  kop + (if a then 1 else I.pG2.toNat) + (if b then 1 else I.pG3.toNat)

/-- The upper constant of class `ab` is used (else it is `0`). -/
@[inline] def PInfo.useU (I : PInfo) (a b : Bool) : Bool :=
  I.domU && !I.exU && (!a || I.mB2) && (!b || I.mB3)

/-- The lower constant of class `ab` is used (else it is `0`). -/
@[inline] def PInfo.useL (I : PInfo) (a b : Bool) : Bool :=
  I.domL && !I.exL && (!a || I.sB2) && (!b || I.sB3)

/-! ## Poisson constants of a step -/

/-- The Poisson data of a step: `qUp A k` (`k = 0, 1, 2`) at a lower area bound `A`, the lower
bounds of `dQ_k` over the area interval of the step, and the counts of `o`. -/
structure StepQ (α : Type) where
  q0 : α × Bool
  q1 : α × Bool
  q2 : α × Bool
  d0 : α × Bool
  d1 : α × Bool
  d2 : α × Bool
  kom : Nat
  kop : Nat

/-- `qUp A k`, `0` for `k ≥ 3`. -/
@[inline] def StepQ.qAt (S : StepQ α) : Nat → α × Bool
  | 0 => S.q0
  | 1 => S.q1
  | 2 => S.q2
  | _ => zHi

/-- Lower bound of `dQ_k` over the area interval, `0` for `k ≥ 3`. -/
@[inline] def StepQ.dAt (S : StepQ α) : Nat → α × Bool
  | 0 => S.d0
  | 1 => S.d1
  | 2 => S.d2
  | _ => zLo

/-- The smaller of two lower bounds (a lower bound of both numbers). -/
@[inline] def minLo (a b : α × Bool) : α × Bool :=
  let m := minChk a.1 b.1
  (m.1, a.2 && b.2 && m.2)

/-- `min_{k ≤ j ≤ k + n} dAt j`. -/
def StepQ.dqAux (S : StepQ α) : Nat → Nat → α × Bool
  | 0, k => S.dAt k
  | n + 1, k => minLo (S.dAt k) (S.dqAux n (k + 1))

/-- `min_{klo ≤ k ≤ khi} dAt k` (`dqm` of `far_tables`). -/
@[inline] def StepQ.dqm (S : StepQ α) (klo khi : Nat) : α × Bool :=
  if klo ≤ khi then S.dqAux (khi - klo) klo else zLo

/-! ## The sweep -/

/-- The eight running sums (upper `u_ab`, lower `l_ab`) and a flag. -/
structure Acc8 (α : Type) where
  u00 : α
  u10 : α
  u01 : α
  u11 : α
  l00 : α
  l10 : α
  l01 : α
  l11 : α
  ok : Bool

/-- The upper sum of class `ab`. -/
def Acc8.u (A : Acc8 α) : Bool → Bool → α
  | false, false => A.u00
  | true, false => A.u10
  | false, true => A.u01
  | true, true => A.u11

/-- The lower sum of class `ab`. -/
def Acc8.l (A : Acc8 α) : Bool → Bool → α
  | false, false => A.l00
  | true, false => A.l10
  | false, true => A.l01
  | true, true => A.l11

/-- `acc + up(d c)` if `use`, with a flag. -/
@[inline] def addU (acc d : α) (c : α × Bool) (use : Bool) : α × Bool :=
  if use then
    let m := mulUp d c.1
    let s := addUp acc m
    (s, c.2 && isFin acc && isFin d && isFin c.1 && isFin m && isFin s)
  else (acc, true)

/-- `acc + dn(d c)` if `use` and `c ≥ 0` is certified; the flag is `false` only if a sum is not
finite. -/
@[inline] def addL (acc d : α) (c : α × Bool) (use : Bool) : α × Bool :=
  if use && c.2 && isNonneg c.1 then
    let m := mulDn d c.1
    let s := addDn acc m
    (s, isFin acc && isFin d && isFin m && isFin s)
  else (acc, true)

/-- One piece `(p, q)`: the classification and the eight additions. -/
def pieceStep (S : StepQ α) (X : ArcSets α) (A : Acc8 α) (p q : α) : Acc8 α :=
  let I := pinfo X p q
  let du := subUp q p
  let dl := subDn q p
  let r00 := addU A.u00 du (S.qAt (I.klo S.kom false false)) (I.useU false false)
  let r10 := addU A.u10 du (S.qAt (I.klo S.kom true false)) (I.useU true false)
  let r01 := addU A.u01 du (S.qAt (I.klo S.kom false true)) (I.useU false true)
  let r11 := addU A.u11 du (S.qAt (I.klo S.kom true true)) (I.useU true true)
  let s00 := addL A.l00 dl (S.dqm (I.klo S.kom false false) (I.khi S.kop false false))
    (I.useL false false)
  let s10 := addL A.l10 dl (S.dqm (I.klo S.kom true false) (I.khi S.kop true false))
    (I.useL true false)
  let s01 := addL A.l01 dl (S.dqm (I.klo S.kom false true) (I.khi S.kop false true))
    (I.useL false true)
  let s11 := addL A.l11 dl (S.dqm (I.klo S.kom true true) (I.khi S.kop true true))
    (I.useL true true)
  ⟨r00.1, r10.1, r01.1, r11.1, s00.1, s10.1, s01.1, s11.1,
    A.ok && r00.2 && r10.2 && r01.2 && r11.2 && s00.2 && s10.2 && s01.2 && s11.2 &&
      isFin p && isFin q && isFin du && isFin dl⟩

/-- The sweep over the consecutive pairs of a breakpoint list. -/
def sweepPieces (S : StepQ α) (X : ArcSets α) : α → List α → Acc8 α → Acc8 α
  | _, [], A => A
  | p, q :: rest, A => sweepPieces S X q rest (pieceStep S X A p q)

/-- The zero accumulator. -/
@[inline] def acc0 : Acc8 α :=
  let z : α := ofDyadicDn 0 0
  let w : α := ofDyadicUp 0 0
  ⟨w, w, w, w, z, z, z, z, isFin w && isFin z⟩

/-- The breakpoints of the arcs about `0` and of the two domains, sorted. -/
def ends0 (X : ArcSets α) : List α :=
  sortA ([neg aPiH, aPiH, neg aPiL, aPiL] ++ ends X.sR3 ++ ends X.sG3 ++ ends X.sB3 ++ ends X.pR3 ++
    ends X.pG3 ++ ends X.pB3)

/-- The breakpoints of the arcs about `φ`, sorted. -/
def endsPhi (X : ArcSets α) : List α :=
  sortA (ends X.sR2 ++ ends X.sG2 ++ ends X.sB2 ++ ends X.pR2 ++ ends X.pG2 ++ ends X.pB2)

/-- The sweep over a breakpoint list `E`: the eight sums, with the flag that `E` is sorted, starts
at most at `-π_hi` and ends at least at `π_hi`, and every sum is finite. -/
def farSweepL (S : StepQ α) (X : ArcSets α) : List α → Acc8 α
  | [] => { acc0 with ok := false }
  | p :: rest =>
    let A := sweepPieces S X p rest acc0
    { A with ok := A.ok && angOk (α := α) && sortedChk (p :: rest) && leFin p (neg aPiH) &&
        leFin aPiH ((p :: rest).getLast?.getD p) }

/-! ## The sweep in the compiled form (same values as `farSweepL`)

`farSweepLF S X E` equals `farSweepL S X E` on every input and for every instance
(`TSPConstantL2/Gap2Cert/FarFastEq.lean`: `farSweepLF_eq`); the checker calls it through
`farSweep`. It does less work per piece:

* the eight sums and the flag are arguments of the loop `sweepF` in place of an `Acc8` record, and
  the eight additions are written in continuation form (`addUK`, `addLK`), so that the compiled
  code for a fixed instance keeps them unboxed and allocates no pair per addition;
* when every interval end and the constants `±π_lo`, `±π_hi` are finite (`finX`, tested once per
  sweep) and both ends of the piece are finite, the piece tests compare without the finiteness
  tests of `leFin` (`insideN`, `outsideN`), and only the tests that the sums use are made
  (`pinfoN`, which equals `(pinfo X p q).lazy`): the arc tests of the upper sums only when the
  piece meets `(-π, π]` outside the sure `R` arcs, those of the lower sums only when it lies in
  `[-π_lo, π_lo]` outside the possible `R` arcs. -/

/-- Every interval end of `L` is finite. -/
def finL : List (AI α) → Bool
  | [] => true
  | I :: L => isFin I.lo && isFin I.hi && finL L

/-- Every interval end of the twelve arc sets and the constants `±π_lo`, `±π_hi` are finite. -/
def finX (X : ArcSets α) : Bool :=
  isFin (neg (aPiH : α)) && isFin (aPiH : α) && isFin (neg (aPiL : α)) && isFin (aPiL : α) &&
    finL X.sR3 && finL X.sG3 && finL X.sB3 && finL X.pR3 && finL X.pG3 && finL X.pB3 &&
    finL X.sR2 && finL X.sG2 && finL X.sB2 && finL X.pR2 && finL X.pG2 && finL X.pB2

/-- `inside L p q` for finite `p`, `q` and finite interval ends. -/
def insideN (p q : α) : List (AI α) → Bool
  | [] => false
  | I :: L => (le I.lo p && le q I.hi) || insideN p q L

/-- `outside L p q` for finite `p`, `q` and finite interval ends. -/
def outsideN (p q : α) : List (AI α) → Bool
  | [] => true
  | I :: L => (le q I.lo || le I.hi p) && outsideN p q L

/-- The classification with the tests that the sums use: `domU` becomes `domU && !exU` and
`domL` becomes `domL && !exL` (`exU`, `exL` become `false`), the fields used only by the upper
sums are `false` unless the new `domU`, those used only by the lower sums unless the new `domL`,
and `sG2`, `sG3` unless one of them. The sums of a piece are the same as with `I`
(`TSPConstantL2.Gap2.useU_lazy` and the lemmas next to it). -/
@[inline] def PInfo.lazy (I : PInfo) : PInfo :=
  let uU := I.domU && !I.exU
  let uL := I.domL && !I.exL
  { domU := uU, exU := false, sG3 := (uU || uL) && I.sG3, sG2 := (uU || uL) && I.sG2,
    mB2 := uU && I.mB2, mB3 := uU && I.mB3, domL := uL, exL := false, pG3 := uL && I.pG3,
    pG2 := uL && I.pG2, sB2 := uL && I.sB2, sB3 := uL && I.sB3 }

/-- `(pinfo X p q).lazy` for finite `p`, `q` and `finX X` (each test is made only when needed,
because `&&` and `||` evaluate their second argument only when needed). -/
@[inline] def pinfoN (X : ArcSets α) (p q : α) : PInfo :=
  let uU := !(le q (neg aPiH) || le aPiH p) && !(insideN p q X.sR3 || insideN p q X.sR2)
  let uL := (le (neg aPiL) p && le q aPiL) && !(!outsideN p q X.pR3 || !outsideN p q X.pR2)
  { domU := uU, exU := false, sG3 := (uU || uL) && insideN p q X.sG3,
    sG2 := (uU || uL) && insideN p q X.sG2, mB2 := uU && !outsideN p q X.pB2,
    mB3 := uU && !outsideN p q X.pB3, domL := uL, exL := false,
    pG3 := uL && !outsideN p q X.pG3, pG2 := uL && !outsideN p q X.pG2,
    sB2 := uL && insideN p q X.sB2, sB3 := uL && insideN p q X.sB3 }

/-- `pinfoN X p q` when `fast` (meant to be `finX X`) and `p`, `q` are finite, else `pinfo X p q`. -/
@[inline] def pinfoF (fast : Bool) (X : ArcSets α) (p q : α) : PInfo :=
  if fast && isFin p && isFin q then pinfoN X p q else pinfo X p q

/-- `addU` in continuation form: `k` receives the value and the flag of `addU acc d c use`. -/
@[inline] def addUK {β : Type} (acc d : α) (c : α × Bool) (use : Bool) (k : α → Bool → β) : β :=
  if use then
    let m := mulUp d c.1
    let s := addUp acc m
    k s (c.2 && isFin acc && isFin d && isFin c.1 && isFin m && isFin s)
  else k acc true

/-- `addL` in continuation form: `k` receives the value and the flag of `addL acc d c use`. -/
@[inline] def addLK {β : Type} (acc d : α) (c : α × Bool) (use : Bool) (k : α → Bool → β) : β :=
  if use && c.2 && isNonneg c.1 then
    let m := mulDn d c.1
    let s := addDn acc m
    k s (isFin acc && isFin d && isFin m && isFin s)
  else k acc true

/-- `sweepPieces` with `pinfoF`, the sums and the flag as loop arguments and the additions in
continuation form. -/
def sweepF (S : StepQ α) (X : ArcSets α) (fast : Bool) :
    α → List α → α → α → α → α → α → α → α → α → Bool → Acc8 α
  | _, [], u00, u10, u01, u11, l00, l10, l01, l11, ok =>
    ⟨u00, u10, u01, u11, l00, l10, l01, l11, ok⟩
  | p, q :: rest, u00, u10, u01, u11, l00, l10, l01, l11, ok =>
    let I := pinfoF fast X p q
    let du := subUp q p
    let dl := subDn q p
    addUK u00 du (S.qAt (I.klo S.kom false false)) (I.useU false false) fun r00 f00 =>
    addUK u10 du (S.qAt (I.klo S.kom true false)) (I.useU true false) fun r10 f10 =>
    addUK u01 du (S.qAt (I.klo S.kom false true)) (I.useU false true) fun r01 f01 =>
    addUK u11 du (S.qAt (I.klo S.kom true true)) (I.useU true true) fun r11 f11 =>
    addLK l00 dl (S.dqm (I.klo S.kom false false) (I.khi S.kop false false))
      (I.useL false false) fun s00 g00 =>
    addLK l10 dl (S.dqm (I.klo S.kom true false) (I.khi S.kop true false))
      (I.useL true false) fun s10 g10 =>
    addLK l01 dl (S.dqm (I.klo S.kom false true) (I.khi S.kop false true))
      (I.useL false true) fun s01 g01 =>
    addLK l11 dl (S.dqm (I.klo S.kom true true) (I.khi S.kop true true))
      (I.useL true true) fun s11 g11 =>
    sweepF S X fast q rest r00 r10 r01 r11 s00 s10 s01 s11
      (ok && f00 && f10 && f01 && f11 && g00 && g10 && g01 && g11 &&
        isFin p && isFin q && isFin du && isFin dl)

/-- **`farSweepL` in the compiled form**: equal to `farSweepL S X E` (`farSweepLF_eq`). -/
def farSweepLF (S : StepQ α) (X : ArcSets α) : List α → Acc8 α
  | [] => { acc0 with ok := false }
  | p :: rest =>
    let z : Acc8 α := acc0
    let A := sweepF S X (finX X) p rest z.u00 z.u10 z.u01 z.u11 z.l00 z.l10 z.l01 z.l11 z.ok
    { A with ok := A.ok && angOk (α := α) && sortedChk (p :: rest) && leFin p (neg aPiH) &&
        leFin aPiH ((p :: rest).getLast?.getD p) }

/-- The angular integrals of one step and bin; `E0` is `ends0 X` (computed once per step). Equal
to `farSweepL S X (List.merge E0 (endsPhi X) le)` (`farSweepLF_eq`). -/
def farSweep (S : StepQ α) (X : ArcSets α) (E0 : List α) : Acc8 α :=
  farSweepLF S X (List.merge E0 (endsPhi X) fun a b => le a b)

end Gap2

end TSPCheckL2
