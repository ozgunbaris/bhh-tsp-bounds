/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Area
import TSPCheck.Lower.MbarQuick.Gamma

/-!
# The quick check of `M̄`: cells, pairs of squares and ranges

Helper module of WP-N8c for `TSPCheck.Mbar.rangeQuick` (`TSPCheck/Lower/MbarQuick.lean`). It
computes the sum (8.23) of Proposition 8.32 (`prop:Mcells`, paper:2310-2383) with the cells of
WP-N8b's reference `TSPCheck.Mbar.rangeVal` (`TSPCheck/Lower/Mbar/Core.lean`): every cell that it
adds has the status and the value of the reference cell of the same pair of squares, level and
bin, and the cells are added in the same order. It differs from the reference in the order of the
work, not in the arithmetic:

* `geoV`, `radiiV`: the bounds of items (i)-(v) of a pair of squares and of a cell are computed
  once (the reference evaluates the function fields of `Mbar.Geo` and `Mbar.Rad` again at every
  use, the bound of Lemma 8.31 at every cell);
* `cellQ`: the pairs `(P, Q)` of the 27 codes of `Mbar.interTables` are computed on first use
  (`Thunk`), so the codes of the sign patterns that a negative count limit removes are never
  computed; the codes of the upper disks alone depend only on the level and are computed once per
  level (`levTab`); the codes of the lower disks alone depend only on the upper end of `2η + τ̄`
  and are computed once for each value of it within a pair of squares (`lowTab`, the memo of
  `binLoopQ`, keyed by the bits of that end and grouped by `l + b`);
* the areas and the size integrals are functions passed in `Ops`; the checker passes the
  monomorphic copies of `TSPCheck/Lower/MbarQuick/MonoArea.lean` and
  `TSPCheck/Lower/MbarQuick/MonoGamma.lean`, whose constants are computed once;
* `binLoopQ`: a cell whose upper disk `j` with `k̄_j ≥ 0` lies in `B(o, 1)` (`skipU`) is skipped,
  and so is a cell of a bin `b < bMin` (`bMin = 1` skips no bin).
  The paper's program returns `0` for such a cell (`cell_event` in `cert/verified_deg.py`), and the
  reference adds nothing for it in all regressions of WP-N8c; skipping a cell is sound in any case,
  because every cell contributes a nonnegative term.
-/

namespace TSPCheck

namespace WP_N8c

open DirArith Union4 Mbar

variable {α : Type} [DirArith α]

/-! ## The bounds of a pair of squares and of a cell -/

/-- The value `v j` for `j < 3` (and `v2` above). -/
@[inline] def sel3 {β : Type} (v0 v1 v2 : β) (j : Nat) : β :=
  if j == 0 then v0 else if j == 1 then v1 else v2

/-- The values of the fields of `Mbar.Geo` that the cells use. -/
structure GeoV (α : Type) where
  dl0 : α
  dl1 : α
  dl2 : α
  rh0 : α
  rh1 : α
  rh2 : α
  rl0 : α
  rl1 : α
  rl2 : α
  th0 : α
  th1 : α
  th2 : α
  ll01 : α
  ll02 : α
  ll10 : α
  ll12 : α
  ll20 : α
  ll21 : α
  lh01 : α
  lh02 : α
  lh10 : α
  lh12 : α
  lh20 : α
  lh21 : α
  ok : Bool

/-- The values of the fields of `G`. -/
def geoV (G : Geo α) : GeoV α :=
  ⟨G.dl 0, G.dl 1, G.dl 2, G.rh 0, G.rh 1, G.rh 2, G.rl 0, G.rl 1, G.rl 2, G.th 0, G.th 1, G.th 2,
    G.ll 0 1, G.ll 0 2, G.ll 1 0, G.ll 1 2, G.ll 2 0, G.ll 2 1, G.lh 0 1, G.lh 0 2, G.lh 1 0,
    G.lh 1 2, G.lh 2 0, G.lh 2 1, G.ok⟩

/-- The radii and limits of one site of a cell (the closures of `Mbar.radii` at one index `j`):
`rh`, `dl`, `th`, `rl` of the site and `ll`, `lh` of the two other sites `(j+1) % 3`,
`(j+2) % 3`. -/
structure SiteR (α : Type) where
  pres : Bool
  rlo : α
  rup : α
  kl : Int
  ku : Int
  ok : Bool

/-- The upper radius of a site (it does not depend on the bin). -/
@[inline] def rupOf (κ : α) (z2 : Ival α) (th dl : α) : α :=
  (((Ival.one.add ((pt th).div (pt κ))).sub z2).sub (pt dl)).lo

/-- The radii and limits of one site, as `Mbar.radii` computes them. -/
def siteR (κ : α) (s2 z2 : Ival α) (rh dl th rl llA llB lhA lhB : α) : SiteR α :=
  let sj := (s2.add ((pt rh).div (pt κ))).sub Ival.one
  let pres := !(isNonpos sj.hi)
  let rloI := sj.add (pt dl)
  let rlo := if pres then rloI.hi else ofDyadicDn (-1) 0
  let rupI := ((Ival.one.add ((pt th).div (pt κ))).sub z2).sub (pt dl)
  let rup := rupI.lo
  let far := fun (b r : α) => ((pt b).sub (pt r)).certPos
  let cntL : Int :=
    if pres then
      (if far rl rlo then 0 else 1) + (if far llA rlo then 0 else 1) +
        (if far llB rlo then 0 else 1)
    else 0
  let cntU : Int :=
    (if leFin rh rup then 1 else 0) + (if leFin lhA rup then 1 else 0) +
      (if leFin lhB rup then 1 else 0)
  let kl : Int := 2 - cntL
  let ku : Int := 2 - cntU
  let ok := sj.ok && rupI.ok && isPos rup &&
    (!pres || (rloI.ok && isPos rlo && leFin rlo rup)) && decide (0 ≤ kl)
  ⟨pres, rlo, rup, kl, ku, ok⟩

/-- The three sites of a cell. -/
structure RadV (α : Type) where
  s0 : SiteR α
  s1 : SiteR α
  s2 : SiteR α

namespace RadV

/-- `pres j`. -/
@[inline] def pres (R : RadV α) (j : Nat) : Bool := sel3 R.s0.pres R.s1.pres R.s2.pres j
/-- `rlo j`. -/
@[inline] def rlo (R : RadV α) (j : Nat) : α := sel3 R.s0.rlo R.s1.rlo R.s2.rlo j
/-- `rup j`. -/
@[inline] def rup (R : RadV α) (j : Nat) : α := sel3 R.s0.rup R.s1.rup R.s2.rup j
/-- `kl j`. -/
@[inline] def kl (R : RadV α) (j : Nat) : Int := sel3 R.s0.kl R.s1.kl R.s2.kl j
/-- `ku j`. -/
@[inline] def ku (R : RadV α) (j : Nat) : Int := sel3 R.s0.ku R.s1.ku R.s2.ku j

end RadV

/-- The status and the radii of a cell, as `Mbar.radii κ G s2 z2` with `V = geoV G`. -/
def radiiV (κ : α) (V : GeoV α) (s2 z2 : Ival α) : Nat × RadV α :=
  let a := siteR κ s2 z2 V.rh0 V.dl0 V.th0 V.rl0 V.ll10 V.ll20 V.lh10 V.lh20
  let b := siteR κ s2 z2 V.rh1 V.dl1 V.th1 V.rl1 V.ll21 V.ll01 V.lh21 V.lh01
  let c := siteR κ s2 z2 V.rh2 V.dl2 V.th2 V.rl2 V.ll02 V.ll12 V.lh02 V.lh12
  let R : RadV α := ⟨a, b, c⟩
  if a.ok && b.ok && c.ok then
    (if decide (a.ku ≤ a.kl) && decide (b.ku ≤ b.kl) && decide (c.ku ≤ c.kl) then 2 else 1, R)
  else (0, R)

/-! ## The codes -/

/-- The operations that the quick check takes as arguments: the area of an intersection of disks
and the lower and upper bins of the size integrals `I_7, …, I_19`. The checker passes functions
equal to `Union4.interIv`, `Gamma.ipBinSeqOptLo 7 6` and `Gamma.ipBinSeqOptHi 7 6`
(`TSPConstant.WP_N8c.OpsOK`). -/
structure Ops (α : Type) where
  inter : List (Dk α) → Ival α
  gLo : α × Bool → α × Bool → Option (α × Bool) → List (α × Bool)
  gHi : α × Bool → α × Bool → Option (α × Bool) → List (α × Bool)

/-- The entry of the code `c` of `Mbar.interTables`, with the intersection areas `ops.inter` (the
checker passes a function equal to `Union4.interIv`). -/
def codeVal (ops : Ops α) (L U : Nat → Dk α) (pres : Nat → Bool) (c : Nat) :
    Ival α × Ival α :=
  match codeDisks L U pres c with
  | none => (Ival.zero, Ival.zero)
  | some [] => (Ival.zero, Ival.zero)
  | some ds => (ops.inter ds, ops.inter (⟨zeroDn, zeroDn, ofDyadicDn 1 0⟩ :: ds))

/-- A table of the 27 codes, each entry computed on first use. -/
abbrev Tab (α : Type) := Array (Thunk (Ival α × Ival α))

/-- `true` for the codes of upper disks only (every digit `0` or `2`). -/
@[inline] def isUpCode (c : Nat) : Bool :=
  c % 3 != 1 && (c / 3) % 3 != 1 && (c / 9) % 3 != 1

/-- `true` for the codes of lower disks only (every digit `0` or `1`). -/
@[inline] def isLowCode (c : Nat) : Bool :=
  c % 3 != 2 && (c / 3) % 3 != 2 && (c / 9) % 3 != 2

/-- The table of the codes of the upper disks `U` of one level. -/
def levTab (ops : Ops α) (U : Nat → Dk α) : Tab α :=
  ((List.range 27).map fun c => Thunk.mk fun _ => codeVal ops U U (fun _ => false) c).toArray

/-- The table of the codes of the lower disks `L` (present where `pres`). -/
def lowTab (ops : Ops α) (L : Nat → Dk α) (pres : Nat → Bool) : Tab α :=
  ((List.range 27).map fun c => Thunk.mk fun _ => codeVal ops L L pres c).toArray

/-- The table of a cell: the level's entries for the codes of upper disks, the entries of `lw` for
the codes of lower disks and new entries for the others. -/
def cellTab (ops : Ops α) (lt lw : Tab α) (L U : Nat → Dk α)
    (pres : Nat → Bool) : Tab α :=
  ((List.range 27).map fun c =>
    if isUpCode c then lt.getD c (Thunk.pure (Ival.zero, Ival.zero))
    else if isLowCode c then lw.getD c (Thunk.pure (Ival.zero, Ival.zero))
    else Thunk.mk fun _ => codeVal ops L U pres c).toArray

/-- The digit weight `(1 + e_j) 3^j` of `Mbar.code`. -/
@[inline] def code1 (e j : Nat) : Nat :=
  (1 + (e >>> j) % 2) * (if j == 0 then 1 else if j == 1 then 3 else 9)

/-- `N(J) = P - Q` of the code `c` from the table. -/
@[inline] def nT (T : Tab α) (c : Nat) : Ival α :=
  let pq := (T.getD c (Thunk.pure (Ival.zero, Ival.zero))).get
  pq.1.sub pq.2

/-! ## The value of a cell -/

/-- The term of the sign pattern `e` of `Mbar.cellVal`, with the table `T` and the copies of the
size integrals. -/
def termQ (ops : Ops α) (R : RadV α) (dlo : Ival α) (dhi : Option (Ival α)) (T : Tab α)
    (e : Nat) : α × Bool :=
  let lim := fun j => if (e >>> j) % 2 == 1 then R.ku j else R.kl j
  let lower := (e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 0
  if decide (lim 0 < 0) || decide (lim 1 < 0) || decide (lim 2 < 0) then
    ((zeroDn : α), true)
  else
    let c0 := code1 e 0
    let c1 := code1 e 1
    let c2 := code1 e 2
    let n1 := nT T c0
    let n2 := nT T c1
    let n3 := nT T c2
    let n12 := nT T (c0 + c1)
    let n13 := nT T (c0 + c2)
    let n23 := nT T (c1 + c2)
    let n123 := nT T (c0 + c1 + c2)
    let al : List (Ival α) := [((n1.sub n12).sub n13).add n123, ((n2.sub n12).sub n23).add n123,
      ((n3.sub n13).sub n23).add n123, n12.sub n123, n13.sub n123, n23.sub n123, n123]
    let Uv := ((((((Lens.piIv.add n1).add n2).add n3).sub n12).sub n13).sub n23).add n123
    let bnd := fun (I : Ival α) => if lower then Elem.maxLo (I.lo, I.ok) Elem.zLo
      else (I.hi, I.ok)
    let atoms := List.zip atomMasks (al.map bnd)
    let Gs := if lower then
        ops.gLo (Uv.hi, Uv.ok) (dlo.hi, dlo.ok) (dhi.map fun D => (D.lo, D.ok))
      else ops.gHi (Uv.lo, Uv.ok) (dlo.lo, dlo.ok) (dhi.map fun D => (D.hi, D.ok))
    phiRec lower Gs atoms (lim 0) (lim 1) (lim 2) 0
      (if lower then Elem.cDn 1 0 else Elem.cUp 1 0)

/-- The value of a usable cell: `Mbar.cellVal` with the table `T`. -/
def cellQ (ops : Ops α) (R : RadV α) (dlo : Ival α) (dhi : Option (Ival α)) (T : Tab α) :
    α × Bool :=
  Elem.subLo
    (Elem.addLo (Elem.addLo (Elem.addLo (Elem.addLo Elem.zLo (termQ ops R dlo dhi T 0))
      (termQ ops R dlo dhi T 3)) (termQ ops R dlo dhi T 5)) (termQ ops R dlo dhi T 6))
    (Elem.addHi (Elem.addHi (Elem.addHi (Elem.addHi Elem.zHi (termQ ops R dlo dhi T 1))
      (termQ ops R dlo dhi T 2)) (termQ ops R dlo dhi T 4)) (termQ ops R dlo dhi T 7))

/-! ## The loops -/

/-- The test of a skipped cell: an upper disk `j < 2` with `k̄_j ≥ 0` lies in `B(o, 1)`
(`|a_j| + r̄_j ≤ 1` with upper bounds `n0`, `n1` of `|a_0|`, `|a_1|`). Any test is sound. -/
@[inline] def skipU (n0 n1 : α) (R : RadV α) : Bool :=
  (decide (0 ≤ R.s0.ku) && leFin (addUp n0 R.s0.rup) (ofDyadicDn 1 0)) ||
  (decide (0 ≤ R.s1.ku) && leFin (addUp n1 R.s1.rup) (ofDyadicDn 1 0))

/-- The memo of the tables of lower disks of a pair of squares: at the index `l + b` a list of
keys (of the upper end of `s2`) and tables. -/
abbrev Memo (α : Type) := Array (List (UInt64 × Tab α))

/-- The table of the lower disks of a cell with the key `k` at the index `m` of the memo, and the
memo with it. -/
def memoGet (ops : Ops α) (M : Memo α) (m : Nat) (k : UInt64)
    (L : Nat → Dk α) (pres : Nat → Bool) : Tab α × Memo α :=
  let es := M.getD m []
  match es.find? (fun e => e.1 == k) with
  | some e => (e.2, M)
  | none =>
    let T := lowTab ops L pres
    (T, M.setIfInBounds m ((k, T) :: es))

/-- The bins `b, b+1, …` of one level (at most `f` bins), as `Mbar.binLoop`, with the level
table `lt` of the upper disks `U` and the memo `M`. -/
def binLoopQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α) (bMin : Nat)
    (a1x a1y a2x a2y n0 n1 : α)
    (V : GeoV α) (l : Nat) (w z2 : Ival α) (lt : Tab α) (U : Nat → Dk α) :
    Nat → Nat → α × Bool → Memo α → ((α × Bool) × Bool) × Memo α
  | 0, _, acc, M => ((acc, false), M)
  | f + 1, b, acc, M =>
    let s2 := z2.add ((Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta))
    let st := radiiV κ V s2 z2
    if st.1 == 0 then ((acc, b == 1), M)
    else if st.1 == 1 then
      binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U f (b + 1) acc M
    else
      let R := st.2
      if decide (b < bMin) || skipU n0 n1 R then
        binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U f (b + 1) acc M
      else
        let dlo := binEdge κ c g.theta b
        let dhi := if b == 1 then none else some (binEdge κ c g.theta (b - 1))
        let L := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α)
        let tm := memoGet ops M (l + b) (key s2.hi) L R.pres
        let v := cellQ ops R dlo dhi (cellTab ops lt tm.1 L U R.pres)
        let acc' := if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) v)
          else acc
        binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l w z2 lt U f (b + 1) acc' tm.2

/-- The levels `l, l+1, …, nLevels`. -/
def levelLoopQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : Nat) (a1x a1y a2x a2y n0 n1 : α)
    (V : GeoV α) :
    Nat → Nat → α × Bool → Memo α → α × Bool
  | 0, _, acc, _ => acc
  | f + 1, l, acc, M =>
    let z2 := (Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)
    let r0 := rupOf κ z2 V.th0 V.dl0
    let r1 := rupOf κ z2 V.th1 V.dl1
    let r2 := rupOf κ z2 V.th2 V.dl2
    let U := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, sel3 r0 r1 r2 j⟩ : Dk α)
    let r := binLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V l (Ival.ofRat g.width) z2
      (levTab ops U) U g.nBins 1 acc M
    if r.1.2 then r.1.1
    else levelLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V f (l + 1) r.1.1 r.2

/-- The sum of a pair of squares, as `Mbar.pairVal`. -/
def pairValQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α) (bMin : Nat)
    (ixa : Int) (iya : Nat) (ixb iyb : Int) :
    α × Bool :=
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
  let n0 := (((pt a1x).sqr.add (pt a1y).sqr).sqrt).hi
  let n1 := (((pt a2x).sqr.add (pt a2y).sqr).sqrt).hi
  let M : Memo α := Array.replicate (g.nLevels + g.nBins + 2) []
  if exact && V.ok then
    levelLoopQ κ c g key ops bMin a1x a1y a2x a2y n0 n1 V g.nLevels 1 Elem.zLo M
  else Elem.zLo

/-- The sum over the first squares `k₀ ≤ k < k₁`, as `Mbar.rangeSum`. -/
def rangeSumQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : Nat) (k₀ k₁ : Nat) : α × Bool :=
  let sq := squares g
  let u := 2 * (g.hExp + g.subExp)
  (List.range (k₁ - k₀)).foldl (fun acc t =>
    match sq.drop (k₀ + t) with
    | [] => acc
    | (ixa, iya, ca) :: rest =>
      let one := fun (ib : Nat) (ixb : Int) (iyb : Nat) (cb : Nat) (acc : α × Bool) =>
        [false, true].foldl (fun acc sgn =>
          let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
          let v := pairValQ κ c g key ops bMin ixa iya ixb iyb'
          let sym : Nat := if ib == 0 then 2 else 4
          let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * u)
          if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc
      let acc1 := one 0 ixa iya ca acc
      (rest.zip (List.range rest.length)).foldl (fun acc q =>
        one (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc) acc1) Elem.zLo

/-- The value: `(π κ / 2)` times the range sum, rounded down, as `Mbar.rangeVal`. -/
def rangeValQ (κ c : α) (g : Cfg) (key : α → UInt64) (ops : Ops α)
    (bMin : Nat) (k₀ k₁ : Nat) : α × Bool :=
  let s := rangeSumQ κ c g key ops bMin k₀ k₁
  Elem.mulLo (Elem.mulLo (Elem.divNatLo Elem.piLo 2) (Elem.chk κ)) s

end WP_N8c

end TSPCheck
