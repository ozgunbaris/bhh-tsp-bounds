/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.W
import TSPCheck.Arith.FloatDir.Lower

/-!
# A fast `Float` check of `W` (Proposition 8.47)

Package WP-N9b. `TSPCheck.WFast.rangeFloat g k₀ k₁ b` checks the same sum (8.32) as
`TSPCheck.W.range kappa0Float c0Float g k₀ k₁ b` (same shard unit, cells, fine cells, size
intervals and area bound), with two changes that make it fast; `TSPConstant.W_def_ge_of_rangesFast`
(`TSPConstant/Cert/WFastSound.lean`) proves it sound.

* **The reduced term `L_{F,τ}` of Lemma 8.43** (`fineLF`) is written for unboxed doubles: no
  `α × Bool` pairs and no lists. A value counts only if it is finite; addition and
  multiplication give a finite result only from finite operands, so no flag is carried, and the
  minimum `minS` of lower bounds of different numbers returns a non-finite operand if there is
  one. Every choice that does not affect soundness is made with plain (round-to-nearest)
  comparisons: the selection of each path (any selection gives a lower bound, the best one the
  largest), the pair of each degree term (any pair gives an upper bound) and the cheap tests that
  return `0` (fewer than three positive `a̲_e - ς⁺`, or a smallest plain path sum at most `M̂*`).
* **The size integral** `IpBin 7 U r_{τ-1} r_τ` is read from a table built once per shard on
  the grid `u_m = 5 + m/128` of `U` values: for the area bound `Ū_C ≤ u_m` of a cell,
  `IpBin 7 U₄ ≥ IpBin 7 u_m + (u_m - Ū_C) · IpBin 9 u_m`, because
  `e^{-r²U} ≥ e^{-r²u}(1 + r²(u - U))` for `U ≤ u`; the table holds `ipBinLo 7` and `ipBinLo 9`
  of WP-N2b at `u_m`.

The fine records (`W.fineRec`, Lemma 8.43 (i), (ii)), the area bound (`W.areaHi`, Lemma 8.44)
and the size intervals (`W.bins`) are the generic code of WP-N9 at `Float`.
-/

namespace TSPCheck

namespace WFast

open FloatDir Group4

/-! ## Flag-free bounds on doubles -/

/-- A quiet `NaN`. -/
@[inline] def nanF : Float := Float.ofBits 0x7FF8000000000000

/-- The double `1/2`. -/
@[inline] def half : Float := Float.ofBits 0x3FE0000000000000

/-- Lower bound of `x - y` from a lower bound of `x` and an upper bound of `y`. -/
@[inline] def subDn (a b : Float) : Float := addDn a (-b)

/-- Upper bound of `x - y` from an upper bound of `x` and a lower bound of `y`. -/
@[inline] def subUp (a b : Float) : Float := addUp a (-b)

/-- `max (x, 0)` from a lower bound of `x`. -/
@[inline] def posLo (a : Float) : Float := if le zero a then a else zero

/-- `max (x, 0)` from an upper bound of `x`. -/
@[inline] def posHi (a : Float) : Float := if isFin a && le a zero then zero else a

/-- The smaller of two lower bounds, or a non-finite operand. -/
@[inline] def minS (a b : Float) : Float :=
  if isFin a then (if isFin b then (if le a b then a else b) else b) else a

/-- The value of a flagged bound; `NaN` when the flag is `false`. -/
@[inline] def ent (p : Float × Bool) : Float := if p.2 then p.1 else nanF

/-- The smaller of two plain numbers. -/
@[inline] def min2 (x y : Float) : Float := if x ≤ y then x else y

/-- One of two values, chosen by plain keys. -/
@[inline] def pick2 {β : Type} (kx ky : Float) (x y : β) : β := if kx ≤ ky then x else y

/-- One of three values, chosen by plain keys. -/
@[inline] def pick3 {β : Type} (kx ky kz : Float) (x y z : β) : β :=
  if kx ≤ ky then (if kx ≤ kz then x else z) else (if ky ≤ kz then y else z)

/-! ## The fine records -/

/-- Six doubles, one per pair of the four points `o, e₁, v, z` (order `01, 02, 03, 12, 13, 23`). -/
structure F6 where
  a0 : Float
  a1 : Float
  a2 : Float
  a3 : Float
  a4 : Float
  a5 : Float

/-- The entry of a pair index. -/
@[inline] def F6.get (s : F6) : Nat → Float
  | 0 => s.a0
  | 1 => s.a1
  | 2 => s.a2
  | 3 => s.a3
  | 4 => s.a4
  | _ => s.a5

/-- A fine record for unboxed doubles: a lower bound of `ν`, the bounds `a̲_e`, `ā_e` and the
sets of triples that the candidates allow (`t0`: none, `t1`: `S₀`, `t2`: `S₁`, `t3`: both). -/
structure FRec where
  nu : Float
  lo : F6
  hi : F6
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool

/-- The unboxed form of a fine record of `W.fineRec`. -/
def ofRec (R : W.FineRec Float) : FRec :=
  let F := R.F
  { nu := ofDyadicDn R.nu 0
    lo := ⟨ent R.alo.e0, ent R.alo.e1, ent R.alo.e2, ent R.alo.e3, ent R.alo.e4, ent R.alo.e5⟩
    hi := ⟨ent R.ahi.e0, ent R.ahi.e1, ent R.ahi.e2, ent R.ahi.e3, ent R.ahi.e4, ent R.ahi.e5⟩
    t0 := F.vz && F.zv
    t1 := (F.v0 && F.zv) || (F.vz && F.z0) || (F.v0 && F.z0)
    t2 := (F.v1 && F.zv) || (F.vz && F.z1) || (F.v1 && F.z1)
    t3 := (F.v0 && F.z1) || (F.v1 && F.z0) }

/-! ## The reduced term on a fine cell and a size interval (Lemma 8.43) -/

/-- The pair `e` lies on the path `a, b, c`. -/
@[inline] def inQ (a b c e : Nat) : Bool := e == a || e == b || e == c

/-- The cost of selecting the pair `e`: its lower bound on the path, its upper bound off it. -/
@[inline] def c0 (w u : F6) (a b c e : Nat) : Float := if inQ a b c e then w.get e else u.get e

/-- The cost of selecting `e` after `e0`. -/
@[inline] def c1 (w u : F6) (a b c e0 e : Nat) : Float :=
  if inQ a b c e && e != e0 then w.get e else u.get e

/-- Rounded-down sum of the lower bounds of the path `a, b, c`. -/
@[inline] def sQ (w : F6) (a b c : Nat) : Float := addDn (addDn (w.get a) (w.get b)) (w.get c)

/-- The cheapest second selection after `e0` (plain comparison). -/
@[inline] def m1 (w u : F6) (a b c e0 : Nat) : Float :=
  pick3 (c1 w u a b c e0 1) (c1 w u a b c e0 2) (c1 w u a b c e0 5)
    (c1 w u a b c e0 1) (c1 w u a b c e0 2) (c1 w u a b c e0 5)

/-- Upper bound of the cost of the selection `e0`, then `m1`. -/
@[inline] def cTT (w u : F6) (a b c e0 : Nat) : Float := addUp (c0 w u a b c e0) (m1 w u a b c e0)

/-- Plain key of `cTT`. -/
@[inline] def kTT (w u : F6) (a b c e0 : Nat) : Float := c0 w u a b c e0 + m1 w u a b c e0

/-- Lower bound of `∑_{e ∈ Q} w_e - ∑_S w_{σ(S)}` for the path `Q = (a, b, c)`, the triples
`t` and one selection `σ` chosen by plain comparisons. -/
@[inline] def pathV (w u : F6) (t a b c : Nat) : Float :=
  let s := sQ w a b c
  match t with
  | 0 => s
  | 1 => subDn s (pick3 (c0 w u a b c 3) (c0 w u a b c 4) (c0 w u a b c 5)
      (c0 w u a b c 3) (c0 w u a b c 4) (c0 w u a b c 5))
  | 2 => subDn s (pick3 (c0 w u a b c 1) (c0 w u a b c 2) (c0 w u a b c 5)
      (c0 w u a b c 1) (c0 w u a b c 2) (c0 w u a b c 5))
  | _ => subDn s (pick3 (kTT w u a b c 3) (kTT w u a b c 4) (kTT w u a b c 5)
      (cTT w u a b c 3) (cTT w u a b c 4) (cTT w u a b c 5))

/-- Lower bound of `Δ'(G)` for the triples `t`: the minimum over the twelve paths of
`W.paths`. -/
@[inline] def dT (w u : F6) (t : Nat) : Float :=
  minS (pathV w u t 1 5 4) (minS (pathV w u t 2 5 3) (minS (pathV w u t 0 4 5)
    (minS (pathV w u t 2 4 3) (minS (pathV w u t 0 3 5) (minS (pathV w u t 1 3 4)
    (minS (pathV w u t 0 2 5) (minS (pathV w u t 4 2 1) (minS (pathV w u t 0 1 5)
    (minS (pathV w u t 3 1 2) (minS (pathV w u t 1 0 4) (pathV w u t 3 0 2)))))))))))

/-- `dT` without triples. -/
def dT0 (w u : F6) : Float := dT w u 0

/-- `dT` with `S₀`. -/
def dT1 (w u : F6) : Float := dT w u 1

/-- `dT` with `S₁`. -/
def dT2 (w u : F6) : Float := dT w u 2

/-- `dT` with `S₀` and `S₁`. -/
def dT3 (w u : F6) : Float := dT w u 3

/-- Plain sum of the lower bounds of a path. -/
@[inline] def pS (w : F6) (a b c : Nat) : Float := w.get a + w.get b + w.get c

/-- The smallest plain path sum (for the cheap test only). -/
def pPlain (w : F6) : Float :=
  min2 (pS w 1 5 4) (min2 (pS w 2 5 3) (min2 (pS w 0 4 5) (min2 (pS w 2 4 3)
    (min2 (pS w 0 3 5) (min2 (pS w 1 3 4) (min2 (pS w 0 2 5) (min2 (pS w 4 2 1)
    (min2 (pS w 0 1 5) (min2 (pS w 3 1 2) (min2 (pS w 1 0 4) (pS w 3 0 2)))))))))))

/-- Upper bound of `w_p - w_q`. -/
@[inline] def dPair (w u : F6) (p q : Nat) : Float := subUp (u.get p) (w.get q)

/-- Plain key of `dPair`. -/
@[inline] def kPair (w u : F6) (p q : Nat) : Float := u.get p - w.get q

/-- Upper bound of the degree term of a point with the six pairs `(p_i, q_i)` of `W.degPairs`:
`(w_p - w_q)₊ / 2` for the pair with the smallest plain key. -/
@[inline] def degY (w u : F6) (p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 : Nat) : Float :=
  let d := pick3 (min2 (kPair w u p0 q0) (kPair w u p1 q1))
    (min2 (kPair w u p2 q2) (kPair w u p3 q3)) (min2 (kPair w u p4 q4) (kPair w u p5 q5))
    (pick2 (kPair w u p0 q0) (kPair w u p1 q1) (dPair w u p0 q0) (dPair w u p1 q1))
    (pick2 (kPair w u p2 q2) (kPair w u p3 q3) (dPair w u p2 q2) (dPair w u p3 q3))
    (pick2 (kPair w u p4 q4) (kPair w u p5 q5) (dPair w u p4 q4) (dPair w u p5 q5))
  mulUp (posHi d) half

/-- Upper bound of the sum `M̂*` of the four degree terms. -/
def degSum (w u : F6) : Float :=
  addUp (addUp (degY w u 0 3 0 4 1 3 1 5 2 4 2 5) (degY w u 0 1 0 2 3 1 3 5 4 2 4 5))
    (addUp (degY w u 1 0 1 2 3 0 3 4 5 2 5 4) (degY w u 2 0 2 1 4 0 4 3 5 1 5 3))

/-- The number of pairs whose lower bound of `a_e` exceeds the level `sp` (plain comparisons). -/
@[inline] def posCnt (R : FRec) (sp : Float) : Nat :=
  (if R.lo.a0 ≤ sp then 0 else 1) + (if R.lo.a1 ≤ sp then 0 else 1) +
    (if R.lo.a2 ≤ sp then 0 else 1) + (if R.lo.a3 ≤ sp then 0 else 1) +
    (if R.lo.a4 ≤ sp then 0 else 1) + (if R.lo.a5 ≤ sp then 0 else 1)

/-- One step of the minimum over the present sets of triples: `a` is the minimum so far (valid
when `h`), `d` the bound of the next set, present when `bit`. -/
@[inline] def step (h : Bool) (a : Float) (bit : Bool) (d : Float) : Float :=
  if bit then (if h then minS a d else d) else a

/-- Some set of triples is present. -/
@[inline] def anyT (R : FRec) : Bool := (((false || R.t0) || R.t1) || R.t2) || R.t3

/-- The minimum of `dT` over the present sets of triples. -/
@[inline] def dAll (R : FRec) (w u : F6) : Float :=
  step (((false || R.t0) || R.t1) || R.t2)
    (step ((false || R.t0) || R.t1)
      (step (false || R.t0) (step false zero R.t0 (dT0 w u)) R.t1 (dT1 w u)) R.t2 (dT2 w u))
    R.t3 (dT3 w u)

/-- **Lemma 8.43 for unboxed doubles**: a lower bound `(Δ̲ - M̂*)₊` of `χ₄ / r` on the fine cell
of `R` for the size interval with the levels `sp ≥ -c/r` and `sm ≤ -c/r`; `0` when a cheap
test shows that the bound is at most `0`. -/
def fineLF (R : FRec) (sp sm : Float) : Float :=
  if posCnt R sp < 3 then zero
  else
    let w : F6 := ⟨posLo (subDn R.lo.a0 sp), posLo (subDn R.lo.a1 sp), posLo (subDn R.lo.a2 sp),
      posLo (subDn R.lo.a3 sp), posLo (subDn R.lo.a4 sp), posLo (subDn R.lo.a5 sp)⟩
    let u : F6 := ⟨posHi (subUp R.hi.a0 sm), posHi (subUp R.hi.a1 sm), posHi (subUp R.hi.a2 sm),
      posHi (subUp R.hi.a3 sm), posHi (subUp R.hi.a4 sm), posHi (subUp R.hi.a5 sm)⟩
    let M := degSum w u
    if pPlain w ≤ M then zero
    else if anyT R then posLo (subDn (dAll R w u) M) else zero

/-! ## The size integrals -/

/-- A size interval with its levels and the table entries `ipBinLo 7`, `ipBinLo 9` at one `U`. -/
structure BinRow where
  sp : Float
  sm : Float
  t7 : Float
  t9 : Float

/-- The row entry of a size interval at the area value `u`. -/
def mkRow (u : Float) (b : W.Bin Float) : BinRow :=
  ⟨ent b.sp, ent b.sm, ent (Gamma.ipBinLo 7 (Elem.chk u) (Elem.chk b.lo) (Elem.chk b.hi)),
    ent (Gamma.ipBinLo 9 (Elem.chk u) (Elem.chk b.lo) (Elem.chk b.hi))⟩

/-- The area value of the row `m`: `5 + m/128`. -/
def uOf (m : Nat) : Float := 5.0 + m.toFloat * 0.0078125

/-- The number of rows (area values up to `8.5`). -/
def nRows : Nat := 448

/-- The table of a shard: per area value `u_m` the rows of all size intervals. -/
def mkRows (bs : List (W.Bin Float)) : Array (Float × List BinRow) :=
  ((List.range nRows).map fun m => (uOf m, bs.map (mkRow (uOf m)))).toArray

/-- The row `(u, rows)` is usable for the area bound `U`: `U ≤ u`, both finite. -/
@[inline] def rowOk (U : Float) (r : Float × List BinRow) : Bool :=
  isFin U && isFin r.1 && le U r.1

/-- A row of the table whose area value is at least `U` (the index is proposed by plain
arithmetic and the row is tested). -/
def findRow (rows : Array (Float × List BinRow)) (U : Float) : Option (Float × List BinRow) :=
  let x := (U - 5.0) * 128.0
  let m : Nat := if x ≤ 0.0 then 0 else x.ceil.toUInt64.toNat
  match rows[m]? with
  | some r =>
    if rowOk U r then some r
    else
      match rows[m + 1]? with
      | some r' => if rowOk U r' then some r' else none
      | none => none
  | none => none

/-! ## The sum -/

/-- `∑_R ν_R L_{R,τ}` over the fine records, rounded down. -/
def recSum (sp sm : Float) : List FRec → Float
  | [] => zero
  | R :: l => addDn (mulDn R.nu (fineLF R sp sm)) (recSum sp sm l)

/-- The value of a coarse cell without the factor `|Σ C| (π/4) (n q s)⁻⁴`:
`∑_τ (∑_R ν_R L_{R,τ}) (IpBin 7 u + d · IpBin 9 u)`, rounded down, for the lower bound `d` of
`u - Ū_C`. -/
def cellBins (recs : List FRec) (d : Float) : List BinRow → Float
  | [] => zero
  | b :: l => addDn (mulDn (posLo (recSum b.sp b.sm recs)) (addDn b.t7 (mulDn d b.t9)))
      (cellBins recs d l)

/-- The value of the coarse cell `C` (`0` when it has no fine record with `ν > 0`, when the area
bound has no flag or when the table has no row above it). -/
def cellF (g : WGrid) (rows : Array (Float × List BinRow)) (C : Idx) : Float :=
  let recs := (W.fineRecs kappa0Float g C).map ofRec
  if recs.isEmpty then zero
  else
    let U := W.areaHi g.n C
    if U.2 then
      match findRow rows U.1 with
      | some r => cellBins recs (posLo (subDn r.1 U.1)) r.2
      | none => zero
    else zero

/-- Rounded-down sum `acc + ∑_{t₀ ≤ t < t₀ + k} f t` (tail recursive). -/
def sumNA (f : Nat → Float) : Nat → Float → Nat → Float
  | _, acc, 0 => acc
  | t, acc, k + 1 => sumNA f (t + 1) (addDn acc (f t)) k

/-- The contribution of the cells of `𝓡` whose first square has the index `t` (as
`W.vsquare`). -/
def vsquareF (g : WGrid) (rows : Array (Float × List BinRow)) (t : Nat) : Float :=
  let n := g.n
  let i : Int := (t / (2 * n) : Nat)
  let j : Int := ((t % (2 * n) : Nat) : Int) - n
  if decide (i < n) && W.nearLens n i j then
    sumNA (fun u =>
      let k : Int := (u / (2 * n) : Nat)
      let l : Int := ((u % (2 * n) : Nat) : Int) - n
      let C : Idx := (i, j, k, l)
      if W.nearLens n k l && W.nearPair n i j k l && isRep n C then
        mulDn (ofDyadicDn (mult n C) 0) (posLo (cellF g rows C))
      else zero) 0 zero (2 * n * n)
  else zero

/-- The bound of the first squares `k₀ ≤ t < k₁` and its flag (the grid tests of `W.range`). -/
def rangeVal (g : WGrid) (k₀ k₁ : Nat) : Float × Bool :=
  let bs := W.bins c0Float g
  let rows := mkRows bs
  let tot := sumNA (vsquareF g rows) k₀ zero (k₁ - k₀)
  let N4 := (g.n * g.q * g.s) ^ 4
  let v := Elem.divNatLo (Elem.divNatLo (Elem.mulLo Elem.piHalfLo (Elem.chk (posLo tot))) 2) N4
  (v.1, v.2 && decide (0 < g.n) && decide (0 < g.q) && decide (0 < g.s) && isFin kappa0Float &&
    isFin c0Float && Elem.pos (Ival.ofRat g.r0 : Ival Float).lo && W.binsOk bs)

/-- **The fast check of Proposition 8.47** on the first squares `k₀ ≤ t < k₁`: `true` only if the
part of the sum (8.32) from these cells is at least `b`. Its meaning is fixed by
`TSPConstant.W_def_ge_of_rangesFast`. -/
def rangeFloat (g : WGrid) (k₀ k₁ : Nat) (b : Float) : Bool :=
  let r := rangeVal g k₀ k₁
  r.2 && Elem.leC b r.1

end WFast

end TSPCheck
