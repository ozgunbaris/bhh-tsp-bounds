/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlGeom

/-!
# Overlap tables: the table entry `Corr⁻(Z; t)` (`corr_box` of `ovl_verified.py`)

Lean version of `corr_box` of `gap2/overlap/code/ovl_verified.py` (variant A) over any `DirArith`
instance. The main areas of the box (`main_box`: enclosures of `a₂, a₃, U`, of the pattern fractions
`π_i` and the box statuses of `o ∈ B₂`, `o ∈ B₃`, `p₃ ∈ B₂`, `p₂ ∈ B₃`) are an input `MainBox`; they come
from the order-1 jets `vp_main.geom_box_jets`, which have no Lean version yet. The soundness
statement has the hypothesis that `MainBox` encloses the true values over the box.

Loop structure as in Python: `u` steps of `ugrid` (stop when the upper bound of `P(Po(A⁻) ≤ 2)` is
below `QCUT = 10^{-13}`), `nth` angle pieces from `-π⁻` to `π⁻`, each cut into `nsub` sub-pieces;
per sub-piece the `R` exclusion and the count states (at most `NSTMAX = 64`), per piece the sweep
(`sweep_v`) and the factor tables (`build_cov`), per state `c_state`, and the piece value
`area_u Σ_sub min_states c · |θ-range|`. Angles are rounded down instead of to nearest (any
increasing sequence of ends gives disjoint pieces).
-/

namespace TSPCheckL2

namespace Gap2

namespace Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- The main areas of a box (`main_box`, `MA[0:18]`): `a₂, a₃, U` ranges, `π_i` ranges
(`i = 00, 10, 01, 11`) and the statuses (`1` in, `0` out, `-1` undecided) of `o ∈ B₂`, `o ∈ B₃`,
`p₃ ∈ B₂`, `p₂ ∈ B₃`. -/
structure MainBox (α : Type) where
  a2lo : α
  a2hi : α
  a3lo : α
  a3hi : α
  Ulo : α
  Uhi : α
  pilo : Pat4 α
  pihi : Pat4 α
  sO2 : Int
  sO3 : Int
  sP3 : Int
  sP2 : Int

/-- The constants of a level: `LevelC` and an enclosure of `1 - κ`. -/
structure OvlLevel (α : Type) where
  L : LevelC α
  omk : Ival α

/-- Upper bound of `P(Po(x) ≤ 2) = e^{-x}(1 + x + x²/2)` at a point `x ≥ 0` (`pois_cdf_iv(2, x, x)`). -/
def cdf2Hi (x : α) : α × Bool :=
  if nonpos x then cUp 1 0
  else
    let t1 := chk x
    let t2 := divNatHi (mulHi t1 t1) 2
    mulHi (expNegHi (chk x)) (addHi (addHi (cUp 1 0) t1) t2)

/-- `QCUT = 10^{-13}` as the double `3961408125713217 · 2^{-95}`. -/
@[inline] def qcut : α := ofDyadicDn 3961408125713217 95

/-- `_st`: `1` if `d ≤ r` surely, `0` if `d > r` surely, `-1` otherwise. -/
@[inline] def stOf (dmin dmax rlo rhi : α × Bool) : Int :=
  if dmax.2 && rlo.2 && le dmax.1 rlo.1 then 1
  else if dmin.2 && rhi.2 && ltC rhi.1 dmin.1 then 0
  else -1

/-- A status as `1`, `0` or `-1` (any other value counts as undecided). -/
@[inline] def stC (v : Int) : Int := if v = 0 then 0 else if v = 1 then 1 else -1

/-- The bits of the statuses `sv` for the number `z`: an undecided entry takes the next binary
digit of `z` (lowest first), a decided entry its status. -/
def bitsOf : List Int → Nat → List Int
  | [], _ => []
  | v :: vs, z => if v < 0 then ((z % 2 : Nat) : Int) :: bitsOf vs (z / 2) else v :: bitsOf vs z

/-- The count state `(k₀, m₂ᵉ, m₃ᵉ)` of nine bits (`o, p₂, p₃ ∈ X`; `x ∈ B₂`, `x ∈ B₃`;
`o, p₃ ∈ B₂`; `o, p₂ ∈ B₃`). -/
def stateOfBits (b : List Int) : Int × Int × Int :=
  let g (k : Nat) : Int := b.getD k 0
  (g 0 + g 1 + g 2, 3 - g 5 - g 6 - g 3, 3 - g 7 - g 8 - g 4)

/-- The count states of the nine statuses `sv` (undecided entries take both values, in the order
of the Python enumeration). -/
def statesOf (sv : List Int) : Array (Int × Int × Int) :=
  let und := (sv.filter (· < 0)).length
  (Array.range (2 ^ und)).map fun z => stateOfBits (bitsOf sv z)

/-- The value of one box with diagnostic counts: `(value, pieces, kept sub-pieces, sub-pieces
dropped by R, u steps, flag)`. -/
structure BoxOut (α : Type) where
  val : α × Bool
  npiece : Nat
  nkept : Nat
  nsubR : Nat
  nu : Nat
  flag : Nat

/-- The `c_state` cache: entry `16 k₀ + 4 m₂ᵉ + m₃ᵉ` holds a state and its value. -/
abbrev CCache (α : Type) := Array (Option ((Int × Int × Int) × (α × Bool)))

/-- The value `f s` (`c_state` of the state `s`) through the cache. -/
def cLook (f : Int × Int × Int → α × Bool) (cache : CCache α) (s : Int × Int × Int) :
    (α × Bool) × CCache α :=
  let key := (s.1 * 16 + s.2.1 * 4 + s.2.2).toNat
  match cache.getD key none with
  | some (s', c) => if s' = s then (c, cache) else (f s, cache)
  | none =>
    let c := f s
    (c, cache.set! key (some (s, c)))

/-- One step of `cMin`. -/
def cMinStep (f : Int × Int × Int → α × Bool) (st2 : Option (α × Bool) × CCache α)
    (s : Int × Int × Int) : Option (α × Bool) × CCache α :=
  let r := cLook f st2.2 s
  (match st2.1 with
    | none => some r.1
    | some m => some (minL m r.1), r.2)

/-- The minimum of `f` over the states `sts` (`none` if `sts` is empty). -/
def cMin (f : Int × Int × Int → α × Bool) (sts : Array (Int × Int × Int)) (cache : CCache α) :
    Option (α × Bool) × CCache α :=
  sts.foldl (cMinStep f) (none, cache)

/-- The data of a box shared by all steps of `corrBox`. -/
structure Ctx (α : Type) where
  L : LevelC α
  r3lo : α
  r3hi : α
  slo : α
  shi : α
  phlo : α
  phhi : α
  nth : Nat
  nsub : Nat
  ang : Array α
  CS : Array (Ival α × Ival α)
  MA : MainBox α
  D : BoxDiscs α
  w2lo : Ival α
  w2hi : Ival α
  w3lo : Ival α
  w3hi : Ival α
  r2lo : α
  r2hi : α
  denHi : α × Bool
  denLo : α × Bool
  TM : PTab α × PTab α × PTab α
  dth : α

/-- The ends of the angle pieces: `-π⁻`, `-π⁻ + j Δθ` (rounded down), `π⁻`. -/
def Ctx.thAt (X : Ctx α) (j : Nat) : α :=
  if j = 0 then neg piL else if j = X.nth then piL
  else addDn (neg piL) (mulDn (ofDyadicDn j 0) X.dth)

/-- The data of one `u` step `[u_a, u_b]`. -/
structure UStep (α : Type) where
  ua : α
  ub : α
  M : MeanIv α
  Mok : Bool
  glo : α × Bool
  ghi : α × Bool
  sox : Int
  rho0 : α
  rho1 : α
  r3x : α × Bool
  r2x : α × Bool
  areaU : α × Bool

/-- The data of the step `[u_a, u_b]` with the area bounds `A0`, `Ahi` (`Mok`: `Ahi` certified). -/
def mkU (X : Ctx α) (ua ub A0 Ahi : α) (Mok : Bool) : UStep α :=
  let L := X.L
  let g0 := gPt L ua X.r3lo
  let g1 := gPt L ub X.r3hi
  let ikh := L.ik.hi
  { ua := ua, ub := ub
    M := ⟨A0, Ahi, X.MA.a2lo, X.MA.a2hi, X.MA.a3lo, X.MA.a3hi, X.MA.Ulo, X.MA.Uhi⟩
    Mok := Mok
    glo := (g0.lo, g0.ok)
    ghi := (g1.hi, g1.ok)
    sox := if koSure L ua X.r3hi then 1 else if koNever L ub X.r3lo then 0 else -1
    rho0 := addDn X.r3lo ua
    rho1 := addUp X.r3hi ub
    r3x := mulHi (chk ub) (chk ikh)
    r2x := mulHi (chk (addUp X.shi ub)) (chk ikh)
    areaU :=
      let e := addDn ua ub
      let m := mulDn (ofDyadicDn 1 1) e
      lo0 (mulL (lo0 (chk (subDn ub ua)))
        (if isFin e && isFin m then lo0 (chk (addDn X.r3lo m)) else zLo)) }

/-- The nine statuses of a sub-piece (`o, p₂, p₃ ∈ X`; `x ∈ B₂`, `x ∈ B₃`; `o, p₃ ∈ B₂`;
`o, p₂ ∈ B₃`) from the distance ranges `d₂ = |x - p₂|`, `d₃ = |x - p₃|`. -/
def svOf (X : Ctx α) (U : UStep α) (d2 d3 : (α × Bool) × (α × Bool)) : List Int :=
  [U.sox, stOf d2.1 d2.2 U.glo U.ghi, stOf d3.1 d3.2 U.glo U.ghi,
    stOf d2.1 d2.2 (X.w2lo.lo, X.w2lo.ok) (X.w2hi.hi, X.w2hi.ok),
    stOf d3.1 d3.2 (X.w3lo.lo, X.w3lo.ok) (X.w3hi.hi, X.w3hi.ok), stC X.MA.sO2, stC X.MA.sP3,
    stC X.MA.sO3, stC X.MA.sP2]

/-- One sub-piece `(a₀, a₁]` of the step: its count states (`none` if dropped) and whether the
`R` exclusion dropped it. A sub-piece whose angle data are not finite is dropped without count
(never for binary64). -/
def subOf (X : Ctx α) (U : UStep α) (a0 a1 : α) : Option (Array (Int × Int × Int)) × Bool :=
  if !(isFin a0 && isFin a1 && isFin (subDn a0 X.phhi) && isFin (subUp a1 X.phlo) &&
      isNonneg U.rho0 && isFin U.rho1) then (none, false)
  else
  let d3 := distRange U.rho0 U.rho1 X.r3lo X.r3hi a0 a1
  if !(d3.1.2 && U.r3x.2 && ltC U.r3x.1 d3.1.1) then (none, true)
  else
  let d2 := distRange U.rho0 U.rho1 X.r2lo X.r2hi (subDn a0 X.phhi) (subUp a1 X.phlo)
  if !(d2.1.2 && U.r2x.2 && ltC U.r2x.1 d2.1.1) then (none, true)
  else
  let sv := svOf X U d2 d3
  if (sv.filter (· < 0)).length > 6 then (none, false) else (some (statesOf sv), false)

/-- `x` if `0 ≤ x` is certified with its flag, else `zeroDn`. -/
@[inline] def v0 (p : α × Bool) : α := if p.2 && isNonneg p.1 then p.1 else zeroDn

/-- Lower bound of `P(1, i) = |…|/(π r₂²)` from a lower bound of the area. -/
@[inline] def flOf (denHi : α × Bool) (p : α × Bool) : α × Bool := lo0 (divLo p denHi)

/-- Upper bound of `P(1, i)` from an upper bound of the area (at most `1`). When the directed
division fails (a zero or subnormal area divided by `π r₂²` below about `0.2`, where
`FloatDir.divUp` finds no candidate), the area is raised to `2^-900` as in `ratHi1`. -/
@[inline] def fuOf (denLo : α × Bool) (p : α × Bool) : α × Bool :=
  if posB denLo then
    let r := divHi p denLo
    if r.2 && leC r.1 (ofDyadicDn 1 0) then r else ratHi1 p denLo
  else cUp 1 0

/-- The data of one angle piece: the pattern inputs, the shared areas and the factor tables. -/
structure PieceD (α : Type) where
  fl : Pat4 α
  fu : Pat4 α
  s2 : α
  s3 : α
  s23 : α
  C : CovTabs α

/-- The pattern inputs and shared areas of a piece from its sweep. -/
structure PreD (α : Type) where
  fl : Pat4 α
  fu : Pat4 α
  s2 : α
  s3 : α
  s23 : α

/-- The pattern inputs `P(1, i)^±` and the shared areas from the sweep `sw`. -/
def preOf (X : Ctx α) (sw : SweepRes α) : PreD α :=
  ⟨⟨flOf X.denHi sw.fl.v00, flOf X.denHi sw.fl.v10, flOf X.denHi sw.fl.v01,
      flOf X.denHi sw.fl.v11⟩,
    ⟨fuOf X.denLo sw.fu.v00, fuOf X.denLo sw.fu.v10, fuOf X.denLo sw.fu.v01,
      fuOf X.denLo sw.fu.v11⟩, v0 sw.s2, v0 sw.s3, v0 sw.s23⟩

/-- The sweep of the angle piece `[θ_a, θ_b]` (`none` if the piece is skipped). -/
def pieceData (X : Ctx α) (U : UStep α) (tha thb : α) : Option (PieceD α) :=
  let xd := xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb
  if !(xd.2.2.1.2 && xd.2.2.2.2) then none
  else
  let Q := preOf X (sweep xd.1 xd.2.1 xd.2.2.1 xd.2.2.2 X.D X.ang X.CS)
  if !(pos Q.s2 || pos Q.s3 || pos Q.s23 || posB Q.fl.v10 || posB Q.fl.v01 || posB Q.fl.v11) then
    none
  else some ⟨Q.fl, Q.fu, Q.s2, Q.s3, Q.s23, buildCov U.M Q.s2 Q.s3 Q.s23⟩

/-- `c_state` of the state `s` on a piece. -/
def cOf (X : Ctx α) (U : UStep α) (P : PieceD α) (s : Int × Int × Int) : α × Bool :=
  cState s.1 s.2.1 s.2.2 U.M P.fl P.fu X.MA.pilo X.MA.pihi P.s2 P.s3 P.s23 P.C X.TM.1 X.TM.2.1
    X.TM.2.2

/-- One sub-piece of the piece value: add `min_states c · |θ-range| · area_u`. -/
def subStep (X : Ctx α) (U : UStep α) (P : PieceD α) (aAt : Nat → α)
    (subs : List (Option (Array (Int × Int × Int)))) (st : (α × Bool) × CCache α) (sp : Nat) :
    (α × Bool) × CCache α :=
  match subs.getD sp none with
  | none => st
  | some sts =>
    let r2 := cMin (cOf X U P) sts st.2
    match r2.1 with
    | some c =>
      if posB c then
        (addL st.1 (mulL c (mulL (lo0 (chk (subDn (aAt (sp + 1)) (aAt sp)))) U.areaU)), r2.2)
      else (st.1, r2.2)
    | none => (st.1, r2.2)

/-- One angle piece `[θ_a, θ_b]` of one `u` step: the sum over the kept sub-pieces
`(aAt k, aAt (k + 1)]` (`subs k = some states`) of `min_states c · |θ-range| · area_u`, and a flag.
-/
def pieceVal (X : Ctx α) (U : UStep α) (subs : List (Option (Array (Int × Int × Int))))
    (aAt : Nat → α) (tha thb : α) : (α × Bool) × Bool :=
  match pieceData X U tha thb with
  | none => (zLo, false)
  | some P =>
    (((List.range X.nsub).foldl (subStep X U P aAt subs) (zLo, Array.replicate 64 none)).1, true)

/-- The sub-piece ends of `[θ_a, θ_b]`. -/
def aAtOf (nsub : Nat) (tha thb dsub : α) (k : Nat) : α :=
  if k = 0 then tha else if k = nsub then thb else addDn tha (mulDn (ofDyadicDn k 0) dsub)

/-- One angle piece of a `u` step in the loop of `corrBox`: `(total, pieces, kept, dropped by R)`. -/
def thStep (X : Ctx α) (U : UStep α) (st : (α × Bool) × Nat × Nat × Nat) (jt : Nat) :
    (α × Bool) × Nat × Nat × Nat :=
  let tha := X.thAt jt
  let thb := X.thAt (jt + 1)
  let dsub := divDn (subDn thb tha) (ofDyadicUp X.nsub 0)
  let aAt := aAtOf X.nsub tha thb dsub
  let subsL := (List.range X.nsub).map fun sp => subOf X U (aAt sp) (aAt (sp + 1))
  let subs := subsL.map (·.1)
  let nr2 := (subsL.filter (·.2)).length
  let nka := (subs.filter Option.isSome).length
  let incr := (List.range X.nsub).all fun k => ltC (aAt k) (aAt (k + 1))
  if nka = 0 || !U.Mok || !incr then (st.1, st.2.1, st.2.2.1 + nka, st.2.2.2 + nr2)
  else
    let pv := pieceVal X U subs aAt tha thb
    let tot' := if pv.2 && posB pv.1 then addL st.1 pv.1 else st.1
    (tot', st.2.1 + (if pv.2 then 1 else 0), st.2.2.1 + nka, st.2.2.2 + nr2)

/-- One `u` step `[ugrid q, ugrid (q + 1)]` in the loop of `corrBox`; the last entry of the state
is the stop flag (`P(Po(A⁻) ≤ 2) < QCUT`). -/
def uStep (X : Ctx α) (ugrid : Array α) (st : (α × Bool) × Nat × Nat × Nat × Nat × Bool)
    (qu : Nat) : (α × Bool) × Nat × Nat × Nat × Nat × Bool :=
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
  let r := (List.range X.nth).foldl (thStep X U) (st.1, st.2.1, st.2.2.1, st.2.2.2.1)
  (r.1, r.2.1, r.2.2.1, r.2.2.2, st.2.2.2.2.1 + 1, false)

/-- The checks of `corrBox` before the loop: exact zero constants, `1/2` rounded down `≥ 0`, a
valid sector table, `1 ≤ 1/κ ≤ 2`, the `u` grid from `u ≥ 0` increasing, `r₃^lo > 0`. -/
def gateOK (Lv : OvlLevel α) (r3lo : α) (ugrid : Array α) (nth nsub : Nat) (ang : Array α) :
    Bool :=
  let gridOK := 2 ≤ ugrid.size && isNonneg (ugrid.getD 0 zeroDn) &&
    (List.range (ugrid.size - 1)).all fun q => ltC (ugrid.getD q zeroDn) (ugrid.getD (q + 1) zeroDn)
  isNonneg (zeroDn : α) && isNonpos (zeroUp : α) && (piLo (α := α)).2 && (piHi (α := α)).2 &&
    isNonneg (ofDyadicDn 1 1 : α) && sectorOK ang && Lv.L.ik.ok && leC (ofDyadicUp 1 0) Lv.L.ik.lo &&
    leC Lv.L.ik.hi (ofDyadicDn 2 0) && gridOK && pos r3lo && 0 < nth && 0 < nsub

/-- The box checks of `corrBox`: ordered finite ends, `s ≥ 0`, `0 ≤ φ ≤ π⁺`. -/
def boxOK (r3lo r3hi slo shi phlo phhi : α) : Bool :=
  ltE r3lo r3hi && ltE slo shi && ltE phlo phhi && isNonneg slo && isNonneg phlo && leFin phhi piH

/-- The context of a box. -/
def mkCtx (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (nth nsub : Nat) (ang : Array α)
    (CS : Array (Ival α × Ival α)) (MA : MainBox α) : Ctx α :=
  let L := Lv.L
  let r2lo := subDn r3lo shi
  let r2hi := subUp r3hi slo
  { L := L, r3lo := r3lo, r3hi := r3hi, slo := slo, shi := shi, phlo := phlo, phhi := phhi
    nth := nth, nsub := nsub, ang := ang, CS := CS, MA := MA
    D := boxDiscs L r3lo r3hi slo shi phlo phhi
    w2lo := wIv L r3lo ((Ival.point r3lo).sub (Ival.point shi))
    w2hi := wIv L r3hi ((Ival.point r3hi).sub (Ival.point slo))
    w3lo := ((Lv.omk.mul (Ival.point r3lo)).add L.ct).mul L.ik
    w3hi := ((Lv.omk.mul (Ival.point r3hi)).add L.ct).mul L.ik
    r2lo := r2lo, r2hi := r2hi
    denHi := mulHi (chk piH) (mulHi (chk r2hi) (chk r2hi))
    denLo := lo0 (mulLo (chk piL) (lo0 (mulLo (chk r2lo) (chk r2lo))))
    TM := (pTab MA.a2lo MA.a2hi, pTab MA.a3lo MA.a3hi, pTab MA.Ulo MA.Uhi)
    dth := divDn (addDn piL piL) (ofDyadicUp nth 0) }

/-- The checks on the context: valid discs, `w₂ > 0`, `w₃ > 0` on the box, increasing piece
ends. -/
def ctxOK (X : Ctx α) : Bool :=
  X.D.ok && X.w2lo.ok && pos X.w2lo.lo && X.w3lo.ok && pos X.w3lo.lo && X.w2hi.ok && X.w3hi.ok &&
    (List.range X.nth).all fun j => ltC (X.thAt j) (X.thAt (j + 1))

/-- **`corr_box`**: lower bound of `∫_{r₃ < |x| ≤ r₃ + u_max, x ∉ R₂ ∪ R₃} c_x(F) dx` over the box
`Z = [r₃^lo, r₃^hi] × [s^lo, s^hi] × [φ^lo, φ^hi]` at the level `t`. -/
def corrBox (Lv : OvlLevel α) (r3lo r3hi slo shi phlo phhi : α) (ugrid : Array α) (nth nsub : Nat)
    (ang : Array α) (CS : Array (Ival α × Ival α)) (MA : MainBox α) : BoxOut α :=
  let bad : BoxOut α := ⟨zLo, 0, 0, 0, 0, 1⟩
  if !(gateOK Lv r3lo ugrid nth nsub ang && boxOK r3lo r3hi slo shi phlo phhi) then bad
  else
  let X := mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA
  if !(ctxOK X) then bad
  else
  let init : (α × Bool) × Nat × Nat × Nat × Nat × Bool := (zLo, 0, 0, 0, 0, false)
  let res := (List.range (ugrid.size - 1)).foldl (uStep X ugrid) init
  ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, 0⟩

end Ovl

end Gap2

end TSPCheckL2
