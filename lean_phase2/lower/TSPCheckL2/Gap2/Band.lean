/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.MainCell
import TSPCheckL2.Gap2.FarTab
import TSPCheckL2.Gap2.Bonus
import TSPCheckL2.Gap2.Tail
import TSPCheckL2.Gap2.OvlMain
import TSPCheckL2.Gap2.CellsBox
import TSPCheckL2.Gap2.CellsEnum
import TSPCheckL2.Gap2.MainFast
import TSPCheckL2.Gap2.OvlFast
import TSPCheckL2.Gap2.CellsFast

/-!
# Gap term: the band checker (`gather_z`, `lk_verified` and the overlap term of one piece)

Lean version of the per-piece work of `gap2/verified_proto/vp_run.py` (`tables_column`,
`gather_z`, `lk_verified`, `process_cells`) with the overlap term of
`gap2/overlap/code/ovl_run.py` (`Δ_k = dn((1/2) dn(Corr⁻_k D⁻(C_k)))`), over any `DirArith`
instance. Soundness: `TSPConstantL2/Gap2Cert/BandSound.lean`.

A piece is a list of rows; a row is an `(r₃, s)` rectangle with a list of `φ` edges, and its cells
are the boxes between consecutive edges (the plain boxes of `vp_cells.plain_column_cells`). For
every cell the main-cell checker `MainCell.cellBounds` gives the rows of the four sub-cells
(`regions`, halves in `r₃` and `s`); the far, bonus and tail tables of the four `(r₃, s)` boxes of
the sub-cells are computed once per row. For a sub-cell, the table constants are the maxima of the
upper far values and the minima of the lower far and bonus values (raised to `0`) over the `φ` bins
that are not certified to lie outside the open `φ` range of the cell; `L` is `lk_verified`; the
overlap constant `Corr⁻` is the minimum of `corrBoxM` over the correction boxes of the piece
(listed once per piece, as Python lists them once per band) in the runs of the sub-cell: in each
coordinate the smallest run of correction intervals (consecutive edges, inner ends widened by
`2^-30`, as `ovl_run.box_grid`) that covers the sub-cell (`ovl_run._cover`); it is used only when
the runs are certified to cover the sub-cell. A sub-cell is valid when every check passes
and `pos - neg ≥ 0` is certified; its value is `L + Δ` rounded down. The value of the piece is the
sum, rounded down, of the positive values of the valid sub-cells.

Departures from Python, each sound: bins that only touch a sub-cell are not used (Python uses
touching bins); the first and last `r₃` edges of the correction grid are not widened (Python widens
its `r₃` groups by 4 doubles); a sub-cell gets `Δ` only when it is valid with `L > 0` and `D⁻ > 0` (Python's
selection), and the correction boxes are computed only for such sub-cells; lower table values that
are not certified `≥ 0` count as `0`. With `C.rowOvl = false` the box rows take no correction
(`Δ = 0`, the value Python computes on plain cells) and their correction boxes are not computed.
-/

namespace TSPCheckL2

namespace Gap2

namespace Band

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Level constants -/

/-- `1/κ`, `1/κ - 1`, `-c - t`, `(-c - t)/κ` from the doubles `κ`, `c`, `t`. -/
def levelOf (kF cF tF : α) : LevelC α :=
  let ik := (Ival.ofInt 1).div (Ival.point kF)
  -- `-c = t` exactly (as at `t = 128/1600`, `c = -0.08`): `ct = w₀ = 0` exactly; the rounded
  -- difference would be `[-2^-1074, 2^-1074]`, and divisions of it fail downstream
  if isFin cF && leFin (neg cF) tF && leFin tF (neg cF) then
    { ik := ik, k1 := ik.sub (Ival.ofInt 1), ct := Ival.ofInt 0, w0 := Ival.ofInt 0 }
  else
    let ct := (Ival.point cF).neg.sub (Ival.point tF)
    { ik := ik, k1 := ik.sub (Ival.ofInt 1), ct := ct, w0 := ct.div (Ival.point kF) }

/-- The level of the overlap checker (`1 - κ` added). -/
def ovlOf (kF cF tF : α) : Ovl.OvlLevel α :=
  ⟨levelOf kF cF tF, (Ival.ofInt 1).sub (Ival.point kF)⟩

/-! ## Data of a piece -/

/-- One row: the rectangle `[r₃lo, r₃hi] × [slo, shi]` and the `φ` edges of its cells. -/
structure Row (α : Type) where
  r3lo : α
  r3hi : α
  slo : α
  shi : α
  phE : List α

/-- The parameters shared by the pieces. -/
structure Cfg (α : Type) where
  /-- the `u` grid of the far tables (first value `0`) -/
  grid : List α
  /-- the `φ` bin edges of the far and bonus tables -/
  edges : List α
  /-- the `r₁` step of the bonus tables -/
  h1 : α
  /-- overlap correction on -/
  ovl : Bool
  ugrid : Array α
  nth : Nat
  nsub : Nat
  nsplit : Nat
  msec : Nat
  /-- edges of the correction grid in `r₃`, `s`, `φ` -/
  cR : List α
  cS : List α
  cP : List α
  /-- correction boxes on box rows (`pieceValR`); with `false` no correction box is listed for
  box rows, `Corr⁻` is not used there and `Δ = 0` on every sub-cell of a box row (as Python, whose
  `D⁻` of plain cells is `0`); aligned pieces are not affected. Both values are sound
  (`pieceValR_sound`). -/
  rowOvl : Bool := true

/-- The aligned columns of a piece (`vp_cells.column_cells` at level `tF`, columns `i0 ≤ i < i1` of
`column_edges` with `ndiv`, `rmax`, arc `hphi`). The decisions (numbers of rows and pieces) are made
in `Float`; the band checker certifies every claim it uses. -/
structure ASpec where
  tF : Float
  ndiv : Nat
  rmaxF : Float
  hphi : Float
  i0 : Nat
  i1 : Nat

/-- A piece: level index, the `r₃` range of its cells, the rows of box cells, and optionally aligned
columns (then the rows are not used). -/
structure Piece (α : Type) where
  j : Nat
  blo : α
  bhi : α
  rows : List (Row α)
  al : Option ASpec := none

/-! ## Small helpers -/

/-- Consecutive pairs of a list. -/
def pairs (l : List α) : List (α × α) := l.zip l.tail

/-- `true` only if `a < b` is certified. -/
@[inline] def ltB (a b : α) : Bool := isFin a && isFin b && isPos (subDn b a)

/-- `true` only if the closed range `[a, b]` misses the open range `(c, d)`: `b ≤ c` or
`d ≤ a`. -/
@[inline] def offB (a b c d : α) : Bool := leFin b c || leFin d a

/-- Four values indexed by `ab = 00, 10, 01, 11`. -/
structure Q4 (α : Type) where
  x00 : α
  x10 : α
  x01 : α
  x11 : α

def Q4.get (q : Q4 α) : Bool → Bool → α
  | false, false => q.x00
  | true, false => q.x10
  | false, true => q.x01
  | true, true => q.x11

def Q4.ofFun (f : Bool → Bool → α) : Q4 α := ⟨f false false, f true false, f false true, f true true⟩

/-- All four values satisfy `p`. -/
def Q4.all (q : Q4 α) (p : α → Bool) : Bool := p q.x00 && p q.x10 && p q.x01 && p q.x11

/-- The componentwise maximum, with the flag of `maxChk`. -/
def Q4.max (x y : Q4 α) : Q4 α × Bool :=
  let m := fun a b => maxChk (x.get a b) (y.get a b)
  (Q4.ofFun fun a b => (m a b).1,
    (m false false).2 && (m true false).2 && (m false true).2 && (m true true).2)

/-- The componentwise minimum, with the flag of `minChk`. -/
def Q4.min (x y : Q4 α) : Q4 α × Bool :=
  let m := fun a b => minChk (x.get a b) (y.get a b)
  (Q4.ofFun fun a b => (m a b).1,
    (m false false).2 && (m true false).2 && (m false true).2 && (m true true).2)

/-- A lower value raised to `0` when it is not certified `≥ 0`. -/
@[inline] def clamp0 (v : α) : α := if isNonneg v then v else zeroDn

/-! ## Tables of one `(r₃, s)` box -/

/-- The tables of one `φ` bin. -/
structure Bin (α : Type) where
  lo : α
  hi : α
  far : Acc8 α
  bon : Acc4 α

/-- The tables of one box: flags of the far and bonus tables, the tail and the bins. -/
structure Tabs (α : Type) where
  fok : Bool
  bok : Bool
  tau : α × Bool
  bins : List (Bin α)

/-- An enclosure of `u*(r) = ((2κ - 1) r + c + t)/(1 - κ) = ((2 - 1/κ) r - w₀)/(1/κ - 1)` from the
level (`vp_tables.ustar_iv`; used only to place grid points, so no soundness statement). -/
def ustarIv (L : LevelC α) (r : α) : Ival α :=
  ((((Ival.ofInt 2).sub L.ik).mul (Ival.point r)).sub L.w0).div L.k1

/-- Insertion into a sorted list, keeping one copy of equal values. -/
def insSorted (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if leFin y x then (if leFin x y then y :: ys else y :: insSorted x ys) else x :: y :: ys

/-- `vp_tables.aligned_ugrid`: the grid with `u*(r₃^lo)` rounded down and `u*(r₃^hi)` rounded up
inserted when they lie in `(0, u_max)`. The far tables are sound for every grid that passes
`boxOk` (sorted, first value `0`), so the inserted points need no proof. -/
def alignGrid (L : LevelC α) (TB : Box α) (grid : List α) : List α :=
  let um := farUmax grid
  let a := (ustarIv L TB.r3lo).lo
  let b := (ustarIv L TB.r3hi).hi
  let g1 := if isPos a && ltB a um then insSorted a grid else grid
  if isPos b && ltB b um then insSorted b g1 else g1

/-- The `u` grid of the far tables of one box. -/
def gridOf (C : Cfg α) (L : LevelC α) (TB : Box α) : List α := alignGrid L TB C.grid

/-- `far_tables`, `bonus_tables` and `tail_tau` of one box (steps computed once). -/
def tabsOf (C : Cfg α) (L : LevelC α) (TB : Box α) : Tabs α :=
  let steps := farSteps L TB (gridOf C L TB)
  let S := bSteps L TB C.h1 (subDn TB.r3lo TB.shi) 100000 (bStart L TB C.h1)
  { fok := boxOk TB (gridOf C L TB)
    bok := S.2 && boxOk TB [ofDyadicDn 0 0] && isFin (subDn TB.r3lo TB.shi)
    tau := tailTau L TB (farUmax (gridOf C L TB))
    bins := (pairs C.edges).map fun e =>
      ⟨e.1, e.2, binTab e.1 e.2 steps, S.1.foldl (bBinStep e.1 e.2) bacc0⟩ }

/-! ## `gather_z` -/

/-- The accumulated table constants: maxima `u` of the upper far values, minima `k`, `p` of the
lower far and bonus values (raised to `0`). -/
structure ZAcc (α : Type) where
  u : Q4 α
  k : Q4 α
  p : Q4 α
  ok : Bool
  seen : Bool

def zInit : ZAcc α :=
  let z : α := zeroUp
  ⟨⟨z, z, z, z⟩, ⟨z, z, z, z⟩, ⟨z, z, z, z⟩, true, false⟩

/-- One bin: skipped when it lies outside the open range `(phl, phh)`. -/
def zStep (phl phh : α) (A : ZAcc α) (b : Bin α) : ZAcc α :=
  if offB b.lo b.hi phl phh then A else
  let U := Q4.ofFun b.far.u
  let K := Q4.ofFun fun x y => clamp0 (b.far.l x y)
  let P := Q4.ofFun fun x y => clamp0 (b.bon.l x y)
  let mu := Q4.max A.u U
  let ok0 := A.ok && b.far.ok && b.bon.ok && mu.2
  if A.seen then
    let mk := Q4.min A.k K
    let mp := Q4.min A.p P
    ⟨mu.1, mk.1, mp.1, ok0 && mk.2 && mp.2, true⟩
  else
    ⟨mu.1, K, P, ok0 && K.all isFin && P.all isFin, true⟩

/-- The table constants of the `φ` range `(phl, phh)` with their flag (`gather_z`, `D2`). -/
def gather (T : Tabs α) (phl phh : α) : ZAcc α :=
  let A := T.bins.foldl (zStep phl phh) zInit
  { A with ok := A.ok && A.seen && T.fok && T.bok && T.tau.2 && isNonneg T.tau.1 &&
      A.u.all isNonneg && A.k.all isNonneg && A.p.all isNonneg &&
      leFin (A.u.get false false) oneDn }

/-! ## `lk_verified` -/

/-- `acc + Σ x y` with every product and sum rounded down, and the finiteness flag. -/
def dotDn (acc : α × Bool) (l : List (α × α)) : α × Bool :=
  l.foldl (fun (s : α × Bool) p =>
    let m := mulDn p.1 p.2
    let v := addDn s.1 m
    (v, s.2 && isFin p.1 && isFin p.2 && isFin m && isFin v)) acc

/-- `acc + Σ x y` with every product and sum rounded up, and the finiteness flag. -/
def dotUp (acc : α × Bool) (l : List (α × α)) : α × Bool :=
  l.foldl (fun (s : α × Bool) p =>
    let m := mulUp p.1 p.2
    let v := addUp s.1 m
    (v, s.2 && isFin p.1 && isFin p.2 && isFin m && isFin v)) acc

/-- `pos` of `lk_verified` (Python's order of the additions; column map of `RECORD_S2_main.md`:
`W ab ↦ W (idx ab)`, `I_X ↦ W`). -/
def posOf (Z : ZAcc α) (r : MainCell.MRow α) : α × Bool :=
  let a0 := subDn oneDn (Z.u.get false false)
  let a := if isNonneg a0 then a0 else zeroDn
  let m0 := mulDn a r.M
  dotDn (m0, isFin a && isFin r.M && isFin m0)
    [(Z.k.get false false, r.W 0), (Z.k.get true false, r.W 1), (Z.k.get false true, r.W 2),
      (Z.k.get true true, r.W 3), (Z.p.get false false, r.W 0), (Z.p.get true false, r.W 1),
      (Z.p.get false true, r.W 2), (Z.p.get true true, r.W 3)]

/-- `neg` of `lk_verified` (`V 10, 01, 11 ↦ V 0, 1, 2`, then `τ D⁺`). -/
def negOf (Z : ZAcc α) (tau : α) (r : MainCell.MRow α) : α × Bool :=
  let m0 := mulUp (Z.u.get true false) (r.V 0)
  dotUp (m0, isFin (Z.u.get true false) && isFin (r.V 0) && isFin m0)
    [(Z.u.get false true, r.V 1), (Z.u.get true true, r.V 2), (tau, r.Dp)]

/-- The first stage of a sub-cell: the region, its row, its table constants and
`d = pos - neg` rounded down; `ok` when the checks pass and `d ≥ 0`. -/
structure Pre (α : Type) where
  box : MainCell.Box α
  row : MainCell.MRow α
  Z : ZAcc α
  d : α
  ok : Bool

/-- `1/2` rounded down. -/
@[inline] def halfDn : α := ofDyadicDn 1 1

/-- The first stage of a sub-cell from its tables, region and row. -/
def preOf (T : Tabs α) (B : MainCell.Box α) (r : MainCell.MRow α) : Pre α :=
  let Z := gather T B.phlo B.phhi
  let p := posOf Z r
  let n := negOf Z T.tau.1 r
  let d := subDn p.1 n.1
  ⟨B, r, Z, d, Z.ok && r.ok && p.2 && n.2 && isFin p.1 && isFin n.1 && isNonneg r.M &&
    isFin (oneDn : α) && isNonneg d⟩

/-- `L = dn(d/2)`. -/
@[inline] def Pre.L (P : Pre α) : α := mulDn P.d halfDn

/-! ## The sub-cells of a row -/

/-- The region `k + 1` of the cell `[r₃lo, r₃hi] × [slo, shi] × [e₁, e₂]` (`MainCell.regions`). -/
def subBox (R : Row α) (k : Fin 4) (e1 e2 : α) : MainCell.Box α :=
  MainCell.regions ⟨R.r3lo, R.r3hi, R.slo, R.shi, e1, e2⟩ k.succ

/-- The `(r₃, s)` box of the tables of sub-cell `k + 1` of a row. -/
def tboxOf (R : Row α) (k : Fin 4) : Box α :=
  let B := subBox R k R.r3lo R.r3lo
  ⟨B.r3lo, B.r3hi, B.slo, B.shi⟩

/-- The cells of a row. -/
def cellsOf (R : Row α) : List (MainCell.Box α) :=
  (pairs R.phE).map fun e => ⟨R.r3lo, R.r3hi, R.slo, R.shi, e.1, e.2⟩

/-- The first stage of all sub-cells of a row, cell by cell, sub-cells `1, 2, 3, 4`. -/
def presOf (C : Cfg α) (L : LevelC α) (R : Row α) : List (Pre α) :=
  let T : Fin 4 → Tabs α := fun k => tabsOf C L (tboxOf R k)
  let TA : Array (Tabs α) := #[T 0, T 1, T 2, T 3]
  let dflt : Tabs α := ⟨false, false, (zeroDn, false), []⟩
  (pairs R.phE).flatMap fun e =>
    let rows := (MainCell.Fast.cellBoundsF L ⟨R.r3lo, R.r3hi, R.slo, R.shi, e.1, e.2⟩).1
    (List.finRange 4).map fun k =>
      preOf (TA.getD k.val dflt) (subBox R k e.1 e.2) (rows.getD (k.val + 1) MainCell.zeroRow)

/-! ## The overlap term -/

/-- A correction box with its grid indices and its `corrBoxM` value. -/
structure CBox (α : Type) where
  r3a : α
  r3b : α
  sa : α
  sb : α
  pa : α
  pb : α
  /-- the indices of its intervals in `ivsOf C.cR`, `ivsOf C.cS`, `ivsOf C.cP` -/
  kr : Nat
  ks : Nat
  kp : Nat
  /-- the `corrBoxM` value, computed when first used (compiled code caches it) -/
  cv : Thunk (α × Bool)

/-- The widening `2^-30` of the inner ends of the correction intervals (`ovl_run.OVERLAP`). -/
def cWid : α := ofDyadicUp 1 30

/-- The correction intervals of an edge list (`ovl_run.box_grid`): the consecutive pairs of edges
with their inner ends widened by `cWid` (rounded outward); the first and the last edge are kept
(`s ≥ 0`, `φ ≤ π⁻`). Consecutive intervals overlap, so a hull whose outward rounding passes an edge
by a few doubles lies in one interval. With `wid = false` the intervals are the exact pairs (box
rows, whose sub-cells lie on the edges). Soundness does not depend on these values: `runOK`
certifies every covering that is used. -/
def ivsOf (wid : Bool) (l : List α) : Array (α × α) :=
  let w : α := cWid
  let ps := (pairs l).toArray
  let n := ps.size
  if wid then
    ps.mapIdx fun k p => (if k = 0 then p.1 else subDn p.1 w, if k + 1 = n then p.2 else addUp p.2 w)
  else ps

/-- Interval `k` of an interval array. -/
@[inline] def ivAt (I : Array (α × α)) (k : Nat) : α × α := I.getD k (zeroDn, zeroDn)

/-- The run `k0 .. k1` of intervals covers `[lo, hi]`: interval `k0` starts at or below `lo`,
interval `k1` ends at or above `hi`, and consecutive intervals of the run overlap. -/
def runOK (I : Array (α × α)) (lo hi : α) (k0 k1 : Nat) : Bool :=
  decide (k0 ≤ k1) && decide (k1 < I.size) && leFin (ivAt I k0).1 lo && leFin hi (ivAt I k1).2 &&
    (List.range' k0 (k1 - k0)).all fun k => leFin (ivAt I (k + 1)).1 (ivAt I k).2

/-- The last index `k` of an increasing run of starts with `I[k].1 ≤ lo` (`0` if none). -/
def lastLe (I : Array (α × α)) (lo : α) : Nat := Id.run do
  let mut k0 := 0
  for k in [0:I.size] do
    if leFin (ivAt I k).1 lo then k0 := k else break
  return k0

/-- The first index `k ≥ k0` with `hi ≤ I[k].2` (the last index if none). -/
def firstGe (I : Array (α × α)) (hi : α) (k0 : Nat) : Nat := Id.run do
  let mut k1 := k0
  for k in [k0:I.size] do
    k1 := k
    if leFin hi (ivAt I k).2 then break
  return k1

/-- The smallest run of intervals that covers `[lo, hi]` (`ovl_run._cover`): `k0` is the last
interval that starts at or below `lo` (the starts increase), `k1` the first from `k0` on that ends at
or above `hi`; `none` when `runOK` fails. -/
def runOf (I : Array (α × α)) (lo hi : α) : Option (Nat × Nat) :=
  let k0 := lastLe I lo
  let k1 := firstGe I hi k0
  if runOK I lo hi k0 k1 then some (k0, k1) else none

/-- The index runs of the correction boxes of a region, one per coordinate. -/
abbrev Sel := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

/-- The runs of the region `B` in the three coordinates. -/
def selOf (C : Cfg α) (wid : Bool) (B : MainCell.Box α) : Option Sel :=
  match runOf (ivsOf wid C.cR) B.r3lo B.r3hi, runOf (ivsOf wid C.cS) B.slo B.shi,
      runOf (ivsOf wid C.cP) B.phlo B.phhi with
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

/-- The correction box `(i, j, p)` of the intervals `pr`, `ps`, `pq`; `tab` is the sector table.
Its value is `Ovl.Fast.corrBoxMF`, equal to `Ovl.corrBoxM` (`OvlFastEq.corrBoxMF_eq`). -/
def mkCB (C : Cfg α) (Lv : Ovl.OvlLevel α) (tab : Array α × Array (Ival α × Ival α))
    (pr ps pq : α × α) (i j p : Nat) : CBox α :=
  ⟨pr.1, pr.2, ps.1, ps.2, pq.1, pq.2, i, j, p, Thunk.mk fun _ =>
    (Ovl.Fast.corrBoxMF Lv pr.1 pr.2 ps.1 ps.2 pq.1 pq.2 C.ugrid C.nth C.nsub C.nsplit tab.1
      tab.2).val⟩

/-- The correction boxes of a piece: the products of the intervals of `ivsOf C.cR`, `ivsOf C.cS`
that meet the open rectangle of some row, times all intervals of `ivsOf C.cP`. The value of a box
is a `Thunk`: it is computed only when some sub-cell that asks for `Corr⁻` selects the box. -/
def cboxesOf (C : Cfg α) (Lv : Ovl.OvlLevel α) (wid : Bool) (rows : List (Row α)) :
    List (CBox α) :=
  let tab := Ovl.sectorTable (α := α) C.msec
  let IR := ivsOf wid C.cR
  let IS := ivsOf wid C.cS
  let IP := ivsOf wid C.cP
  (List.range IR.size).flatMap fun i =>
    ((List.range IS.size).filter fun j =>
      rows.any fun R => !offB (ivAt IR i).1 (ivAt IR i).2 R.r3lo R.r3hi &&
        !offB (ivAt IS j).1 (ivAt IS j).2 R.slo R.shi).flatMap
    fun j => (List.range IP.size).map fun p =>
      mkCB C Lv tab (ivAt IR i) (ivAt IS j) (ivAt IP p) i j p

/-- The box is not in the runs `s`. -/
def CBox.off (X : CBox α) (s : Sel) : Bool :=
  !(decide (s.1.1 ≤ X.kr) && decide (X.kr ≤ s.1.2) && decide (s.2.1.1 ≤ X.ks) &&
    decide (X.ks ≤ s.2.1.2) && decide (s.2.2.1 ≤ X.kp) && decide (X.kp ≤ s.2.2.2))

/-- `Corr⁻` of a region: the minimum of the values of the boxes in its runs, with a flag (`false`
if a needed box failed or no box was used). -/
def cStep (s : Sel) (acc : α × Bool × Bool) (X : CBox α) : α × Bool × Bool :=
  if X.off s then acc else
  if acc.2.2 then
    let m := minChk acc.1 X.cv.get.1
    (m.1, acc.2.1 && X.cv.get.2 && m.2, true)
  else (X.cv.get.1, acc.2.1 && X.cv.get.2 && isFin X.cv.get.1, true)

def corrOf (bs : List (CBox α)) (s : Sel) : α × Bool × Bool :=
  bs.foldl (cStep s) (zeroDn, true, false)

/-- `Corr⁻` of a region when `want` holds and the runs of the region exist; otherwise no
correction (flag `false`, no box value is computed). -/
def corrG (want : Bool) (C : Cfg α) (wid : Bool) (bs : List (CBox α)) (B : MainCell.Box α) :
    α × Bool × Bool :=
  if want then
    match selOf C wid B with
    | some s => corrOf bs s
    | none => (zeroDn, false, false)
  else (zeroDn, false, false)

/-- The sub-cells that ask for `Corr⁻` (Python's selection of `ovl_run.py`): overlap on, the
sub-cell valid, `L > 0` and `D⁻ > 0`. -/
@[inline] def wantC (C : Cfg α) (P : Pre α) : Bool :=
  C.ovl && P.ok && isPos P.L && isPos P.row.Dm

/-- The value of a sub-cell: `L + Δ` rounded down, with the validity bit; `Corr⁻` is taken over
the correction boxes in the runs of the box `Bc`. -/
def subValB (C : Cfg α) (wid : Bool) (bs : List (CBox α)) (Bc : MainCell.Box α) (P : Pre α) :
    α × Bool :=
  let L := P.L
  let cr := corrG (wantC C P) C wid bs Bc
  let useC := C.ovl && cr.2.1 && cr.2.2 && isNonneg cr.1 && isFin P.row.Dm &&
    isNonneg (mulDn cr.1 P.row.Dm)
  let D := if useC then mulDn (mulDn cr.1 P.row.Dm) halfDn else zeroDn
  let v := addDn L D
  (v, P.ok && isFin L && isFin D && isFin v && isFin (halfDn : α) &&
    (!useC || (isFin (mulDn cr.1 P.row.Dm) && isFin (halfDn : α))))

/-- The value of a sub-cell of a box row: `L + Δ` rounded down, with the validity bit (exact
correction intervals). -/
def subVal (C : Cfg α) (bs : List (CBox α)) (P : Pre α) : α × Bool := subValB C false bs P.box P

/-- The sum of the positive values of the valid entries, rounded down, with a flag. -/
def sStep (acc : α × Bool) (x : α × Bool) : α × Bool :=
  if x.2 && isPos x.1 then (addDn acc.1 x.1, acc.2 && isFin (addDn acc.1 x.1)) else acc

def sumPos (l : List (α × Bool)) : α × Bool := l.foldl sStep (zeroDn, isFin (zeroDn : α))

/-- The value of a row. -/
def rowVal (C : Cfg α) (L : LevelC α) (bs : List (CBox α)) (R : Row α) : α × Bool :=
  sumPos ((presOf C L R).map (subVal C bs))

/-! ## Checks of a piece and the piece value -/

/-- The checks of a row: finite ordered ends, `s ≥ 0`, `r₃ > 0`, sorted `φ` edges in `[0, π]`,
the row inside the `r₃` range `[blo, bhi]`. -/
def rowOK (blo bhi : α) (R : Row α) : Bool :=
  isPos R.r3lo && leFin R.r3lo R.r3hi && isNonneg R.slo && leFin R.slo R.shi && leFin R.shi R.r3lo &&
    sortedChk R.phE && isNonneg (R.phE.headD zeroDn) &&
    (piLo (α := α)).2 && leFin (R.phE.getLastD zeroUp) (piLo (α := α)).1 &&
    leFin blo R.r3lo && leFin R.r3hi bhi

/-- Two rows are separated in `r₃` or in `s`. -/
def rowSep (R R' : Row α) : Bool :=
  leFin R.r3hi R'.r3lo || leFin R'.r3hi R.r3lo || leFin R.shi R'.slo || leFin R'.shi R.slo

/-- All pairs of a list satisfy `p`. -/
def pairwiseB {β : Type} (p : β → β → Bool) : List β → Bool
  | [] => true
  | a :: rest => rest.all (p a) && pairwiseB p rest

/-- The global checks: exact zero constants, the bin edges cover `[0, π]`, the `φ` edges of the
correction grid cover `[0, π⁻]` (`π⁻ = (piLo).1`, the rows end at most at `π⁻`; the last edge
should be `π⁻` exactly, because `mainGate` of `corrBoxM` requires `φ^hi ≤ π⁻`). The test on the
correction edges is not needed for soundness (`runOK` covers each sub-cell). -/
def cfgOK (C : Cfg α) : Bool :=
  leFin (zeroUp : α) zeroDn && isNonpos (C.edges.headD zeroUp) && (piHi (α := α)).2 &&
    leFin (piHi (α := α)).1 (C.edges.getLastD zeroDn) &&
    isNonpos (C.cP.headD zeroUp) && (piLo (α := α)).2 &&
      leFin (piLo (α := α)).1 (C.cP.getLastD zeroDn)

/-- The sum of a list of values, rounded down, with a flag. -/
def dStep (acc : α × Bool) (x : α × Bool) : α × Bool :=
  (addDn acc.1 x.1, acc.2 && x.2 && isFin x.1 && isFin (addDn acc.1 x.1))

def sumDn (l : List (α × Bool)) : α × Bool := l.foldl dStep (zeroDn, isFin (zeroDn : α))

/-- The level `t_j` and the weight `t_j - t_{j-1}` rounded down (`t_{-1} = 0`). -/
def levelT (ts : List α) (j : Nat) : α := ts.getD j zeroDn

def weightOf (ts : List α) (j : Nat) : α :=
  if j = 0 then levelT ts 0 else subDn (levelT ts j) (levelT ts (j - 1))

/-- The levels are finite, positive and strictly increasing. -/
def levelsOK (ts : List α) : Bool :=
  isPos (ts.headD zeroDn) &&
    (List.range (ts.length - 1)).all fun i => ltB (levelT ts i) (levelT ts (i + 1))

/-- The value of a piece of box cells: the weight times the sum of the rows, rounded down, with its
flag. The correction boxes are listed only when `C.ovl` and `C.rowOvl` hold. -/
def pieceValR (C : Cfg α) (kF cF : α) (ts : List α) (P : Piece α) : α × Bool :=
  let tF := levelT ts P.j
  let L := levelOf kF cF tF
  let Lv := ovlOf kF cF tF
  let bs := if C.ovl && C.rowOvl then cboxesOf C Lv false P.rows else []
  let s := sumDn (P.rows.map (rowVal C L bs))
  let w := weightOf ts P.j
  let v := mulDn w s.1
  (v, cfgOK C && levelsOK ts && decide (P.j < ts.length) && isNonneg w && s.2 && isFin v &&
    P.rows.all (rowOK P.blo P.bhi) && pairwiseB rowSep P.rows)

/-! ## Aligned cells (`vp_cells.column_cells`)

A piece with `al = some A` takes the aligned cells of `Cells.columnCells` for the columns
`A.i0 ≤ i < A.i1` of `Cells.columnEdges`. Per cell the bounds are `Cells.cellBoundsC` and the hull
boxes `Cells.subcellHulls`; the table box of sub-cell `k + 1` of a row is the union of the
`(r₃, s)` hulls of the row (`vp_run.table_boxes`), its tables are computed once per row, and the
value of a sub-cell is `subVal` on its hull box (`vp_run.process_cells`, `gather_z` with the hull).
A column counts only when all its cells pass `cellTest`, have `badp = false`, and its rows and
`φ` pieces share their faces exactly (`colOK`); otherwise its value is `0`. Soundness:
`TSPConstantL2/Gap2Cert/BandAligned.lean`. -/

section Aligned

open TSPCheckL2.Gap2.Cells (CellP Face Edge CellOut cellBoundsC subcellHulls columnEdges
  columnCells rStar eqA isZ isOne)

/-- The flags of the aligned cells: exact `0`, `1` and `1/2` (`UnitOK`, `halfOK` of
`CellsRefineU.lean`) and `κ > 1/2` certified. -/
def alOK (kF : α) : Bool :=
  LensJ.zeroOK (α := α) && leFin (oneUp : α) oneDn &&
    (isZ (zeroDn : α) && isOne (oneUp : α) && leFin (ofDyadicUp 1 1 : α) (ofDyadicDn 1 1 : α)) &&
    ltB (ofDyadicUp 1 1 : α) kF

/-- The edge interval `p` contains the real edge (`r₃*` for a star edge, `p.1` otherwise). -/
def edgeOK (L : LevelC α) (p : α × α) (st : Bool) : Bool :=
  if st then (rStar L).ok && leFin p.1 (rStar L).lo && leFin (rStar L).hi p.2 else leFin p.1 p.2

/-- A constant face lies in `[0, π]`. -/
def faceOK : Face α → Bool
  | .const lo hi => isNonneg lo && leFin lo hi && (piLo (α := α)).2 && (piHi (α := α)).2 &&
      leFin lo (piLo (α := α)).1
  | _ => true

/-- Two faces are the same real face. -/
def faceEq : Face α → Face α → Bool
  | .const a b, .const a' b' => eqA a a' && eqA b b'
  | .c2, .c2 => true
  | .c3, .c3 => true
  | _, _ => false

/-- The tests of one cell of the column `[ea, eb]` that do not depend on its bounds. -/
def cellTest (L : LevelC α) (ea eb : Edge α) (P : CellP α) : Bool :=
  (P.r3aStar == ea.2.1) && eqA P.r3a.1 ea.1.1 && (P.r3bStar == eb.2.1) && eqA P.r3b.1 eb.1.1 &&
    edgeOK L P.r3a P.r3aStar && edgeOK L P.r3b P.r3bStar && faceOK P.tlo && faceOK P.thi

/-- Two cells of one row have the same `s` faces. -/
def sameS (P Q : CellP α) : Bool :=
  P.sln == Q.sln && P.sld == Q.sld && eqA P.slc Q.slc && P.shn == Q.shn && P.shd == Q.shd &&
    eqA P.shc Q.shc

/-- The upper `s` face of the row of `P` is the lower `s` face of the row of `Q`. -/
def rowNext (P Q : CellP α) : Bool := P.shn * Q.sld == Q.sln * P.shd && eqA P.shc Q.slc

/-- The upper `φ` face of `P` is the lower `φ` face of `Q`: the same faces and `fh = fl'`, or
`fh = 1`, `fl' = 0` and the upper face of `P` is the lower face of `Q`. -/
def phiNext (P Q : CellP α) : Bool :=
  (faceEq P.tlo Q.tlo && faceEq P.thi Q.thi && P.fhn * Q.fld == Q.fln * P.fhd) ||
    (P.fhn == P.fhd && Q.fln == 0 && faceEq P.thi Q.tlo)

/-- Every consecutive pair satisfies `p`. -/
def chainB {β : Type} (p : β → β → Bool) : List β → Bool
  | a :: b :: rest => p a b && chainB p (b :: rest)
  | _ => true

/-- Consecutive cells with the same row index, in order (no soundness depends on it). -/
def groupRows (l : List (CellP α)) : List (List (CellP α)) :=
  let r := l.foldl (fun (acc : List (List (CellP α)) × List (CellP α)) P =>
    match acc.2 with
    | [] => (acc.1, [P])
    | Q :: _ => if Q.row == P.row then (acc.1, P :: acc.2) else (acc.2.reverse :: acc.1, [P]))
    ([], [])
  (match r.2 with
    | [] => r.1
    | _ => r.2.reverse :: r.1).reverse

/-- A cell with its bounds and hull boxes. -/
structure ACell (α : Type) where
  P : CellP α
  out : CellOut α
  H : Option (List (MainCell.Box α))

/-- The bounds are `Cells.Fast.cellBoundsCF`, equal to `cellBoundsC` (`CellsFastEq.cellBoundsCF_eq`). -/
def mkACell (L : LevelC α) (P : CellP α) : ACell α :=
  ⟨P, Cells.Fast.cellBoundsCF L P, subcellHulls L P⟩

/-- The hull box of sub-cell `k + 1`. -/
def hullOf (c : ACell α) (k : Fin 4) : Option (MainCell.Box α) :=
  match c.H with
  | some H => H[k.val + 1]?
  | none => none

@[inline] def minA (a b : α) : α := if leFin a b then a else b

@[inline] def maxA (a b : α) : α := if leFin a b then b else a

/-- The table box of sub-cell `k + 1` of a row: the union of the `(r₃, s)` hull boxes of its cells,
`s^lo` raised to `0` when it is not certified `≥ 0` (`vp_run.table_boxes`; containment is tested
per sub-cell by `inTB`). -/
def tboxRow (row : List (ACell α)) (k : Fin 4) : Box α :=
  match row.filterMap fun c => hullOf c k with
  | [] => ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩
  | b :: bs =>
    let U := bs.foldl (fun (U : Box α) (B : MainCell.Box α) =>
      (⟨minA U.r3lo B.r3lo, maxA U.r3hi B.r3hi, minA U.slo B.slo, maxA U.shi B.shi⟩ : Box α))
      ⟨b.r3lo, b.r3hi, b.slo, b.shi⟩
    ⟨U.r3lo, U.r3hi, if isNonneg U.slo then U.slo else zeroDn, U.shi⟩

/-- The hull box lies in the table box (`s^lo` up to `0`), and `r₃^lo > 0`. -/
def inTB (TB : Box α) (B : MainCell.Box α) : Bool :=
  isPos TB.r3lo && leFin TB.r3lo B.r3lo && leFin B.r3hi TB.r3hi &&
    (leFin TB.slo B.slo || isNonpos TB.slo) && leFin B.shi TB.shi

/-- The correction boxes of `bs` that meet one of the `(r₃, s)` boxes `rs`. -/
def cbFilter (bs : List (CBox α)) (rs : List (Box α)) : List (CBox α) :=
  bs.filter fun X => rs.any fun R => !offB X.r3a X.r3b R.r3lo R.r3hi && !offB X.sa X.sb R.slo R.shi

/-- The hull box with `s^lo` and `φ^lo` raised to `0` when they are not certified `≥ 0` (the box
that selects the correction boxes; every configuration has `s > 0`, `φ > 0`, as in
`ovl_run.sub_ranges`). -/
def clampB (B : MainCell.Box α) : MainCell.Box α :=
  ⟨B.r3lo, B.r3hi, if isNonneg B.slo then B.slo else zeroDn, B.shi,
    if isNonneg B.phlo then B.phlo else zeroDn, B.phhi⟩

/-- The value of sub-cell `k + 1` of an aligned cell: `subValB` on its hull box with the tables `T`
of the table box `TB` and the correction boxes in the runs of `clampB` of the hull, valid only
when the hull lies in `TB`. -/
def subValA (C : Cfg α) (bs : List (CBox α)) (TB : Box α) (T : Tabs α) (c : ACell α) (k : Fin 4) :
    α × Bool :=
  match hullOf c k with
  | none => (zeroDn, false)
  | some B =>
    let v := subValB C true bs (clampB B) (preOf T B (c.out.rows.getD (k.val + 1) MainCell.zeroRow))
    (v.1, v.2 && inTB TB B)

/-- The four table boxes of a row. -/
def tboxesRow (row : List (ACell α)) : Array (Box α) :=
  #[tboxRow row 0, tboxRow row 1, tboxRow row 2, tboxRow row 3]

/-- The value of an aligned row: the tables of the four table boxes computed once, the correction
boxes restricted to those that meet a table box. -/
def rowValA (C : Cfg α) (L : LevelC α) (bs : List (CBox α)) (row : List (ACell α)) : α × Bool :=
  let TBA := tboxesRow row
  let d0 : Box α := ⟨zeroDn, zeroDn, zeroDn, zeroDn⟩
  let TA : Array (Tabs α) := #[tabsOf C L (TBA.getD 0 d0), tabsOf C L (TBA.getD 1 d0),
    tabsOf C L (TBA.getD 2 d0), tabsOf C L (TBA.getD 3 d0)]
  let bsr := cbFilter bs TBA.toList
  sumPos (row.flatMap fun c => (List.finRange 4).map fun k =>
    subValA C bsr (TBA.getD k.val d0) (TA.getD k.val ⟨false, false, (zeroDn, false), []⟩) c k)

/-- The cells of column `i` grouped into rows, with their bounds and hulls. -/
def colCells (L : LevelC α) (A : ASpec) (E : Array (Edge α)) (i : Nat) : List (List (ACell α)) :=
  (groupRows (columnCells L A.tF E i A.ndiv A.hphi).toList).map fun row => row.map (mkACell L)

/-- The tests of the cells of one column: every cell passes `cellTest` and has `badp = false`, the
cells of a row have the same `s` faces and consecutive `φ` faces, consecutive rows share their `s`
faces. -/
def colOK (L : LevelC α) (ea eb : Edge α) (G : List (List (ACell α))) : Bool :=
  G.all (fun row => match row with
    | [] => false
    | h :: _ => row.all (fun c => !c.out.badp && cellTest L ea eb c.P && sameS h.P c.P) &&
        chainB (fun a b => phiNext a.P b.P) row) &&
  chainB (fun r r' => match r, r' with
    | a :: _, b :: _ => rowNext a.P b.P
    | _, _ => false) G

/-- The edge `i` of the edge array. -/
def edgeAt (E : Array (Edge α)) (i : Nat) : Edge α := E.getD i ((zeroDn, zeroDn), false, 0)

/-- The tests of the edges of column `i`: the real edges lie in their intervals, are ordered and
lie in `[blo, bhi]`. -/
def colEdgeOK (L : LevelC α) (E : Array (Edge α)) (blo bhi : α) (i : Nat) : Bool :=
  edgeOK L (edgeAt E i).1 (edgeAt E i).2.1 && edgeOK L (edgeAt E (i + 1)).1 (edgeAt E (i + 1)).2.1 &&
    leFin (edgeAt E i).1.2 (edgeAt E (i + 1)).1.1 && leFin blo (edgeAt E i).1.1 &&
    leFin (edgeAt E (i + 1)).1.2 bhi

/-- The `(r₃, s)` box of column `i` (it lists the correction boxes of a piece). -/
def colBox (E : Array (Edge α)) (i : Nat) : Row α :=
  ⟨(edgeAt E i).1.1, (edgeAt E (i + 1)).1.2, zeroDn, (edgeAt E (i + 1)).1.2, []⟩

/-- The value of column `i`: `0` when the tests of its cells fail, otherwise the sum of its rows. -/
def colVal (C : Cfg α) (L : LevelC α) (A : ASpec) (E : Array (Edge α)) (bs : List (CBox α))
    (i : Nat) : α × Bool :=
  let G := colCells L A E i
  if colOK L (edgeAt E i) (edgeAt E (i + 1)) G then sumDn (G.map (rowValA C L bs))
  else (zeroDn, isFin (zeroDn : α))

/-- The value of a piece of aligned columns: the weight times the sum of the columns. -/
def pieceValA (C : Cfg α) (kF cF : α) (ts : List α) (P : Piece α) (A : ASpec) : α × Bool :=
  let tF := levelT ts P.j
  let L := levelOf kF cF tF
  let Lv := ovlOf kF cF tF
  let E := columnEdges L A.tF A.ndiv A.rmaxF
  let cols := List.range' A.i0 (A.i1 - A.i0)
  let bs := if C.ovl then cboxesOf C Lv true (cols.map (colBox E)) else []
  let s := sumDn (cols.map (colVal C L A E bs))
  let w := weightOf ts P.j
  let v := mulDn w s.1
  (v, cfgOK C && levelsOK ts && decide (P.j < ts.length) && isNonneg w && s.2 && isFin v &&
    alOK kF && cols.all (colEdgeOK L E P.blo P.bhi))

end Aligned

/-- **The value of a piece** with its flag: box rows (`pieceValR`) or aligned columns
(`pieceValA`). -/
def pieceVal (C : Cfg α) (kF cF : α) (ts : List α) (P : Piece α) : α × Bool :=
  match P.al with
  | none => pieceValR C kF cF ts P
  | some A => pieceValA C kF cF ts P A

/-- **Band check**: `true` only if the piece passes its checks and its value is at least `v`. -/
def bandCheck (C : Cfg α) (kF cF : α) (ts : List α) (P : Piece α) (v : α) : Bool :=
  let r := pieceVal C kF cF ts P
  r.2 && leFin v r.1

/-- The `r₃` ranges of two pieces of the same level are separated. -/
def pieceSep (P P' : Piece α) : Bool := P.j != P'.j || leFin P.bhi P'.blo || leFin P'.bhi P.blo

end Band

end Gap2

end TSPCheckL2
