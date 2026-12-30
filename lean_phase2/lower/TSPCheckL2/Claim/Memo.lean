/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Claim.Core
import Std.Data.HashMap

/-!
# The claim checker with a memo of the intersection areas

The loops of `TSPCheckL2/Claim/Core.lean` with one change: the 27 entries of the table of a box
(the areas `P(c) = |⋂ X|` and `Q(c) = |B(o,1) ∩ ⋂ X|` of the code `c`, `WP_N8c.codeVal`) are taken
from a memo of the pair of squares when an entry with the same disks was made before, in any
box, bin or level of the pair. The memo maps the index of a code (the code and the bit patterns
of the radii of its disks, `keyC`; the centres are those of the pair) to a `Thunk` of the entry,
so an entry is computed at most once per pair and only when a box reads it. The area routines
take about 80 % of the time of the reference loops (profile of 17 December 2026,
`RECORD_S4_claimloop.md`).

Every value equals the value of the reference loops (`pairValM_eq` in
`TSPConstantL2/ClaimCert/Memo.lean`, for an injective `key`), so mode `0` still reproduces the
phase-1 quick check bit for bit and mode `1` is unchanged.
-/

namespace TSPCheckL2

namespace Claim

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c

variable {α : Type} [DirArith α]

/-- The index of a code in the memo: the code and the bit patterns of the radii of its three disks
(`0` for a site without a disk). -/
abbrev MKey := Nat × UInt64 × UInt64 × UInt64

/-- The memo of a pair of squares. -/
abbrev MemoT (α : Type) := Std.HashMap MKey (Thunk (Ival α × Ival α))

/-- The part of the site `j` of the index of the code `c`: `0` without a disk, the bits of the
lower radius (`none` when the lower disk is absent) or of the upper radius. -/
@[inline] def kj (key : α → UInt64) (R : RadV α) (c j : Nat) : Option UInt64 :=
  let t := (c / 3 ^ j) % 3
  if t == 0 then some 0
  else if t == 1 then (if R.pres j then some (key (R.rlo j)) else none)
  else some (key (R.rup j))

/-- The index of the code `c` of a box with the radii `R`; `none` for the empty code and for a code
with an absent lower disk (their entries are cheap and are not kept). -/
def keyC (key : α → UInt64) (R : RadV α) (c : Nat) : Option MKey :=
  if c == 0 then none
  else
    match kj key R c 0, kj key R c 1, kj key R c 2 with
    | some k0, some k1, some k2 => some (c, k0, k1, k2)
    | _, _, _ => none

/-- The lower disks of a box. -/
@[inline] def lowD (a1x a1y a2x a2y : α) (R : RadV α) : Nat → Dk α :=
  fun j => ⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩

/-- The upper disks of a box. -/
@[inline] def upD (a1x a1y a2x a2y : α) (R : RadV α) : Nat → Dk α :=
  fun j => ⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩

/-- The entry of the code `c` of a box: from the memo, or a new `Thunk` (kept in the memo when the
code has an index). -/
def entryM (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y : α) (R : RadV α) (c : Nat)
    (M : MemoT α) : Thunk (Ival α × Ival α) × MemoT α :=
  match keyC key R c with
  | none => (Thunk.mk fun _ => codeVal ops (lowD a1x a1y a2x a2y R) (upD a1x a1y a2x a2y R)
      R.pres c, M)
  | some k =>
    match M[k]? with
    | some t => (t, M)
    | none =>
      let t := Thunk.mk fun _ => codeVal ops (lowD a1x a1y a2x a2y R) (upD a1x a1y a2x a2y R)
        R.pres c
      (t, M.insert k t)

/-- The entries of the codes `cs` of a box, in order. -/
def tabGo (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y : α) (R : RadV α) :
    List Nat → MemoT α → List (Thunk (Ival α × Ival α)) × MemoT α
  | [], M => ([], M)
  | c :: cs, M =>
    let e := entryM ops key a1x a1y a2x a2y R c M
    let r := tabGo ops key a1x a1y a2x a2y R cs e.2
    (e.1 :: r.1, r.2)

/-- The value of a usable box (`boxVal`) with the table from the memo. -/
def boxValM (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y : α) (R : RadV α) (dlo : Ival α)
    (dhi : Option (Ival α)) (M : MemoT α) : (α × Bool) × MemoT α :=
  let r := tabGo ops key a1x a1y a2x a2y R (List.range 27) M
  (cellQ ops R dlo dhi r.1.toArray, r.2)

/-- One box of a cell (`boxStep`) with the memo. -/
def boxStepM (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y n0 n1 : α) (C : CGeo α)
    (T0 T1 T2 : Array (Thunk (SiteR α))) (dlo : Ival α) (dhi : Option (Ival α)) (val : Bool)
    (acc : (Nat × Option (α × Bool)) × MemoT α) (cs : Nat × Nat × Nat) :
    (Nat × Option (α × Bool)) × MemoT α :=
  match acc with
  | ((s0, s1), M) =>
    let r := boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2
    let st := max s0 r.1
    if r.1 == 2 && val && !(skipU n0 n1 r.2) then
      let vm := boxValM ops key a1x a1y a2x a2y r.2 dlo dhi M
      let v := vm.1
      if v.2 && Elem.pos v.1 then
        ((st, some (match s1 with
          | none => v
          | some s => Elem.addLo s v)), vm.2)
      else ((st, s1), vm.2)
    else ((st, s1), M)

/-- The status and the sum of a cell (`cellC`) with the memo. -/
def cellM (ops : Ops α) (key : α → UInt64) (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α)
    (W : LevU α) (bl : List (Nat × Nat × Nat)) (sH0 sH1 sH2 sF0 sF1 sF2 dlo : Ival α)
    (dhi : Option (Ival α)) (val : Bool) (M : MemoT α) :
    (Nat × Option (α × Bool)) × MemoT α :=
  let T0 := siteTab V C W sH0 sF0 0
  let T1 := siteTab V C W sH1 sF1 1
  let T2 := siteTab V C W sH2 sF2 2
  bl.foldl (boxStepM ops key a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val) ((0, none), M)

/-- The bins of one level (`binLoopC`) with the memo. -/
def binLoopM (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (bMin : Nat)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α) (K : PairK α) (W : LevU α)
    (bl : List (Nat × Nat × Nat)) (w z1 z2 : Ival α) :
    Nat → Nat → α × Bool → MemoT α → ((α × Bool) × Bool) × MemoT α
  | 0, _, acc, M => ((acc, false), M)
  | f + 1, b, acc, M =>
    let sh := (Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta)
    let z2s := z2.add sh
    let z1s := z1.add sh
    let sH := fun (rk : Ival α) => (z2s.add rk).sub Ival.one
    let sF := fun (rk : Ival α) => (z1s.add rk).sub Ival.one
    let dlo := binEdge κ c g.theta b
    let dhi := if b == 1 then none else some (binEdge κ c g.theta (b - 1))
    let r := cellM ops key a1x a1y a2x a2y n0 n1 V C W bl (sH K.rk0) (sH K.rk1) (sH K.rk2)
      (sF K.rk0) (sF K.rk1) (sF K.rk2) dlo dhi (!decide (b < bMin)) M
    if r.1.1 == 0 then ((acc, b == 1), r.2)
    else
      let acc' := match r.1.2 with
        | some v => if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) v)
            else acc
        | none => acc
      binLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f (b + 1) acc' r.2

/-- The levels `l, l+1, …` (`levelLoopC`) with the memo. -/
def levelLoopM (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (bMin : Nat)
    (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α) (K : PairK α)
    (bl : List (Nat × Nat × Nat)) :
    Nat → Nat → α × Bool → MemoT α → α × Bool
  | 0, _, acc, _ => acc
  | f + 1, l, acc, M =>
    let z2 := (Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)
    let z1 := (Ival.ofNat l).mul (Ival.ofRat g.width)
    let r := binLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K (levU K z1 z2) bl
      (Ival.ofRat g.width) z1 z2 g.nBins 1 acc M
    if r.1.2 then r.1.1
    else levelLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C K bl f (l + 1) r.1.1 r.2

/-- The sum of a pair of squares (`pairValC`) with a memo for the pair. -/
def pairValM (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (mode bMin : Nat) (ixa : Int)
    (iya : Nat) (ixb iyb : Int) : α × Bool :=
  let k := g.hExp + 1
  let a1x : α := ofDyadicDn (2 * ixa + 1) k
  let a1y : α := ofDyadicDn (2 * (iya : Int) + 1) k
  let a2x : α := ofDyadicDn (2 * ixb + 1) k
  let a2y : α := ofDyadicDn (2 * iyb + 1) k
  let δI : Ival α := (Ival.ofDyadic 1 (g.hExp + 1)).mul (Ival.ofNat 2).sqrt
  let δ := δI.hi
  let exact := leFin (ofDyadicUp (2 * ixa + 1) k) a1x &&
    leFin (ofDyadicUp (2 * (iya : Int) + 1) k) a1y && leFin (ofDyadicUp (2 * ixb + 1) k) a2x &&
    leFin (ofDyadicUp (2 * iyb + 1) k) a2y && leFin (ofDyadicUp 1 0) (ofDyadicDn 1 0 : α) &&
    leFin (zeroUp : α) zeroDn && δI.ok && decide (0 < g.theta) && decide (0 < g.width)
  let V := geoV (geo a1x a1y a2x a2y δ)
  let C := cgeo a1x a1y a2x a2y δ V
  let n0 := (((pt a1x).sqr.add (pt a1y).sqr).sqrt).hi
  let n1 := (((pt a2x).sqr.add (pt a2y).sqr).sqrt).hi
  if exact && V.ok && (mode == 0 || C.ok) then
    levelLoopM κ c g ops key bMin a1x a1y a2x a2y n0 n1 V C (pairK κ V C) (boxList mode C)
      g.nLevels 1 Elem.zLo (Std.HashMap.emptyWithCapacity 1024)
  else Elem.zLo

/-- The sum over the first squares `k₀ ≤ k < k₁` (`rangeSumC`) with the memo. -/
def rangeSumM (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (mode bMin : Nat)
    (k₀ k₁ : Nat) : α × Bool :=
  let sq := squares g
  let u := 2 * (g.hExp + g.subExp)
  (List.range (k₁ - k₀)).foldl (fun acc t =>
    match sq.drop (k₀ + t) with
    | [] => acc
    | (ixa, iya, ca) :: rest =>
      let one := fun (ib : Nat) (ixb : Int) (iyb : Nat) (cb : Nat) (acc : α × Bool) =>
        [false, true].foldl (fun acc sgn =>
          let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
          let v := pairValM κ c g ops key mode bMin ixa iya ixb iyb'
          let sym : Nat := if ib == 0 then 2 else 4
          let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * u)
          if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc
      let acc1 := one 0 ixa iya ca acc
      (rest.zip (List.range rest.length)).foldl (fun acc q =>
        one (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc) acc1) Elem.zLo

/-- The value: `(π κ / 2)` times the range sum, rounded down (`rangeValC`), with the memo. -/
def rangeValM (κ c : α) (g : Cfg) (ops : Ops α) (key : α → UInt64) (mode bMin : Nat)
    (k₀ k₁ : Nat) : α × Bool :=
  let s := rangeSumM κ c g ops key mode bMin k₀ k₁
  Elem.mulLo (Elem.mulLo (Elem.divNatLo Elem.piLo 2) (Elem.chk κ)) s

end Claim

end TSPCheckL2
