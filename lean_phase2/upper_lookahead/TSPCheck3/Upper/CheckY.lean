/-
Lookahead package (task B1, 16 December 2026), checker module 3 of 5: the costs of a configuration,
the state sum over the outcomes of a revelation, the gathered next-state block and the check of every
state of the full table. Core Lean only. The soundness proofs read every definition of this file
(FROZEN.md).

Outcomes. At a state `(f, c, l)` the arrival reveals the gap class `a < Ng`, the height class `b`
of the new point inside the lookahead cell `l` (`l Nh ≤ b < (l + 1) Nh`, `Nh = Ny / nLY`), the
lookahead cell `l2 < nLY` of the next height and the fine cell `lam < r` of the leaving height inside
its class `y_w`. Each of the `K = r Ng Ny` outcomes has the probability `1 / K`. The next state is
`(f', L P + a Ny + b, l2)` as in lean2 (`L = c mod NL`).

Costs (`prepCfgY`). For the fine cell `lam`, the cost of a window edge `(i, j)`, `1 ≤ i < j ≤ w`, is
the class entry of span `j - i` when `j < w` and the fine entry at `e = (y_i + Ny - y_w) r - lam`
when `j = w`; the edge `(0, j)` of the new point reads the same tables with `(a, b)` in place of
`(g_i, y_i)`. `cw[lam][q]` and `rows[lam][j P + ab]` are the phase-1 arrays `cw` and `rows` of
`prepCfg` with these costs.

State sum. `minPair` takes one pass over the choices of a frontier state and returns the two
minima of `cost + V(next)` for the next lookahead cells `l2 = 0, 1` (the gathered block holds both
next values side by side). `termPair` applies the phase-1 spur term `spurTerm` to each of the two
minima with the spur row of `(c, a)` (phase-1 `rowsOfCfg`) and adds them (only the first when
`nLY = 1`). `stateSumY` sums `termPair` over `lam < r`, `a < Ng`, `b` in the cell `l`. The check
is `stateSumY ≤ K (V(f, c, l) + G)` at every state of the full table.
-/
import TSPCheck3.Upper.TablesY
import TSPCheck3.Upper.LayoutY

namespace TSPCheck3.Upper

open TSPCheck.Upper TSPCheck2.Upper

/-! ## Costs of a configuration -/

/-- Entry `δ` of the class row `g` of span `k`. -/
@[inline] def lookupC (D : YData) (k g δ : Nat) : Nat := ((D.tblC.getD k #[]).getD g #[]).getD δ 0

/-- Entry `e` of the fine row `g` of span `k`. -/
@[inline] def lookupF (D : YData) (k g e : Nat) : Nat := ((D.tblF.getD k #[]).getD g #[]).getD e 0

/-- The cost of the window edge with code `i (w + 1) + j`, `1 ≤ i < j ≤ w`, for the fine cell `lam`
of the leaving height: span `j - i`, gap classes `g_i, …, g_{j-1}`, heights `y_i` and `y_j` (the fine
cell `lam` of `y_w` when `j = w`). -/
def pairCostY (D : YData) (dg : Array Nat) (lam code : Nat) : Nat :=
  let w := D.S.I.w
  let i := code / (w + 1)
  let j := code % (w + 1)
  if 1 ≤ i ∧ i < j then
    let g := encFrom dg D.S.I.Ng (i - 1) (j - i)
    let yi := dg.getD (2 * (i - 1)) 0
    if j < w then lookupC D (j - i) g (absDiff yi (dg.getD (2 * (j - 1)) 0))
    else lookupF D (j - i) g ((yi + D.S.I.Ny - dg.getD (2 * (w - 1)) 0) * D.r - lam)
  else 0

/-- The cost of the edge `(0, j)` for the class pair `ab = a Ny + b` (index `j P + ab`) and the fine
cell `lam`: span `j`, gap classes `a, g_1, …, g_{j-1}`, heights `b` and `y_j` (the fine cell `lam` of
`y_w` when `j = w`). -/
def rowCostY (D : YData) (dg encJ : Array Nat) (lam idx : Nat) : Nat :=
  let I := D.S.I
  let j := idx / I.P
  let ab := idx % I.P
  if 1 ≤ j ∧ j ≤ I.w then
    let g := ab / I.Ny + I.Ng * encJ.getD j 0
    let b := ab % I.Ny
    if j < I.w then lookupC D j g (absDiff b (dg.getD (2 * (j - 1)) 0))
    else lookupF D j g ((b + I.Ny - dg.getD (2 * (I.w - 1)) 0) * D.r - lam)
  else 0

/-- The data of one configuration: for each fine cell `lam < r` the window costs `cw[lam][q]` of
the choices and the costs `rows[lam][j P + ab]` of the edges of the new point. -/
structure CfgY where
  cw : Array (Array Nat)
  rows : Array (Array Nat)

/-- The data of the configuration with digits `dg`. -/
def prepCfgY (D : YData) (dg : Array Nat) : CfgY :=
  let I := D.S.I
  let encJ := (Array.range (I.w + 1)).map fun j => encFrom dg I.Ng 0 (j - 1)
  { cw := (Array.range D.r).map fun lam =>
      let pc := (Array.range ((I.w + 1) * (I.w + 1))).map fun code => pairCostY D dg lam code
      (Array.range I.nch).map fun q => (I.winC.getD q []).foldl (fun s code => s + pc.getD code 0) 0
    rows := (Array.range D.r).map fun lam =>
      (Array.range ((I.w + 1) * I.P)).map fun idx => rowCostY D dg encJ lam idx }

/-! ## The state sum -/

/-- The two minima of `best0`, `best1` and the candidates of the choices `q, …, q + n - 1`:
`cw[q] + rows[rowB[q] + ab] + Vn[2 (vb + next(q)) + l2]` for `l2 = 0, 1`. -/
def minPairLoop (I : Inst) (cw rows Vn : Array Nat) (vb ab : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | _, 0, b0, b1 => (b0, b1)
  | q, n + 1, b0, b1 =>
    let c := cw.getD q 0 + rows.getD (I.rowB.getD q 0 + ab) 0
    let t := 2 * (vb + I.chNext.getD q 0)
    let c0 := c + Vn.getD t 0
    let c1 := c + Vn.getD (t + 1) 0
    minPairLoop I cw rows Vn vb ab (q + 1) n (if c0 < b0 then c0 else b0) (if c1 < b1 then c1 else b1)

/-- The two minima over the choices of frontier state `f` for the class pair `ab`. -/
@[inline] def minPair (I : Inst) (cw rows Vn : Array Nat) (f ab : Nat) : Nat × Nat :=
  let lo := I.chPtr.getD f 0
  let hi := I.chPtr.getD (f + 1) 0
  let vb := ab * I.F
  let c := cw.getD lo 0 + rows.getD (I.rowB.getD lo 0 + ab) 0
  let t := 2 * (vb + I.chNext.getD lo 0)
  minPairLoop I cw rows Vn vb ab (lo + 1) (hi - lo - 1) (c + Vn.getD t 0) (c + Vn.getD (t + 1) 0)

/-- The terms of the class pair `ab` at the state `f` for the next lookahead cells `l2 = 0` and
(when `nLY = 2`) `l2 = 1`, added: the phase-1 spur term of each pair of minima when `f` has a spur
target and the configuration a spur row for the gap class `ab / Ny`, else the minima. -/
@[inline] def termPair (D : YData) (cw rows rc Vn : Array Nat) (f ab : Nat) : Nat :=
  let S := D.S
  let A := minPair S.I cw rows Vn f ab
  let t := S.spur.getD f S.I.F
  let rr := rc.getD (ab / S.I.Ny) 0
  if t < S.I.F ∧ 0 < rr then
    let B := minPair S.I cw rows Vn t ab
    let base := (rr - 1) * (S.Nth + 1)
    spurTerm S.thS S.Nth S.rtR S.rtC base A.1 B.1 +
      (if D.nLY = 2 then spurTerm S.thS S.Nth S.rtR S.rtC base A.2 B.2 else 0)
  else A.1 + (if D.nLY = 2 then A.2 else 0)

/-- `acc + Σ_{b ∈ [b, b + n)} termPair (a Ny + b)`. -/
def sumBY (D : YData) (cw rows rc Vn : Array Nat) (f a : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | b, n + 1, acc => sumBY D cw rows rc Vn f a (b + 1) n (acc + termPair D cw rows rc Vn f (a * D.S.I.Ny + b))

/-- `acc + Σ_{a ∈ [a, a + n)} Σ_{b ∈ [b0, b0 + Nh)} termPair (a Ny + b)`. -/
def sumAY (D : YData) (cw rows rc Vn : Array Nat) (f b0 : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | a, n + 1, acc => sumAY D cw rows rc Vn f b0 (a + 1) n (sumBY D cw rows rc Vn f a b0 D.Nh acc)

/-- `acc + Σ_{lam ∈ [lam, lam + n)} Σ_a Σ_b termPair` with the costs of the fine cell `lam`. -/
def sumLamY (D : YData) (cf : CfgY) (rc Vn : Array Nat) (f b0 : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | lam, n + 1, acc =>
    sumLamY D cf rc Vn f b0 (lam + 1) n
      (sumAY D (cf.cw.getD lam #[]) (cf.rows.getD lam #[]) rc Vn f b0 0 D.S.I.Ng acc)

/-- The sum of the terms of the `K` outcomes at the state `(f, c, l)`: `K` times the left side of
the certificate inequality at the scale `S`. -/
def stateSumY (D : YData) (cf : CfgY) (rc Vn : Array Nat) (f l : Nat) : Nat :=
  sumLamY D cf rc Vn f (l * D.Nh) 0 D.r 0

/-! ## The gathered next-state block -/

/-- Appends the next values `Vfull(t, c', 0)` and `Vfull(t, c', 1)` for `t ∈ [t, t + n)`, where `dg`
are the digits of `c'`. -/
def gatherTY (ly : LayoutY) (Vst : ByteArray) (dg : Array Nat) :
    Nat → Nat → Array Nat → Array Nat
  | _, 0, acc => acc
  | t, n + 1, acc =>
    let p := ly.nLY * lpos ly.lay dg t
    let fl := flipAt ly.lay dg t
    gatherTY ly Vst dg (t + 1) n
      ((acc.push (rd32 Vst (p + if fl then ly.nLY - 1 - 0 else 0))).push
        (rd32 Vst (p + if fl then ly.nLY - 1 - 1 else 1)))

/-- Appends the blocks of the class pairs `ab ∈ [ab, ab + n)` of the low group `L`. -/
def gatherABY (ly : LayoutY) (Vst : ByteArray) (rad : List Nat) (L P F : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | _, 0, acc => acc
  | ab, n + 1, acc =>
    gatherABY ly Vst rad L P F (ab + 1) n (gatherTY ly Vst (decodeList (L * P + ab) rad).toArray 0 F acc)

/-- The next-state values of the low group `L` as an array of numbers (read in the hot loop
without decoding bytes): `Vn[2 (ab F + t) + l2] = Vfull(t, L P + ab, l2)` for `ab < P`, `t < F`,
`l2 < 2`. -/
def gatherNextY (I : Inst) (ly : LayoutY) (Vst : ByteArray) (L : Nat) : Array Nat :=
  gatherABY ly Vst I.rad L I.P I.F 0 I.P (Array.emptyWithCapacity (2 * (I.P * I.F)))

/-! ## The check of every state of the full table -/

/-- The inequality at the states `(f, c, l)`, `l ∈ [l, l + n)`. -/
def checkLY (D : YData) (ly : LayoutY) (cf : CfgY) (rc Vn : Array Nat) (Vst : ByteArray)
    (dg : Array Nat) (G f : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | l, n + 1 =>
    decide (stateSumY D cf rc Vn f l ≤ D.K * (rd32 Vst (lposY ly dg f l) + G)) &&
      checkLY D ly cf rc Vn Vst dg G f (l + 1) n

/-- The states `(f, c, l)` for `f ∈ [f, f + n)` and every `l < nLY`. -/
def checkFY (D : YData) (ly : LayoutY) (cf : CfgY) (rc Vn : Array Nat) (Vst : ByteArray)
    (dg : Array Nat) (G : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | f, n + 1 => checkLY D ly cf rc Vn Vst dg G f 0 D.nLY && checkFY D ly cf rc Vn Vst dg G (f + 1) n

/-- Every state of the configuration `c`; `Vn` is the gathered block of `c mod NL`. -/
def checkCfgY (D : YData) (ly : LayoutY) (Vn : Array Nat) (Vst : ByteArray) (G c : Nat) : Bool :=
  let dg := (decodeList c D.S.I.rad).toArray
  checkFY D ly (prepCfgY D dg) (rowsOfCfg D.S c) Vn Vst dg G 0 D.S.I.F

/-- The configurations `hi NL + L`, `hi ∈ [hi, hi + n)`. -/
def checkHiY (D : YData) (ly : LayoutY) (Vn : Array Nat) (Vst : ByteArray) (G L : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | hi, n + 1 => checkCfgY D ly Vn Vst G (hi * D.S.I.NL + L) && checkHiY D ly Vn Vst G L (hi + 1) n

/-- The low groups `L, …, L + n - 1`, each with its own gathered block. -/
def checkLowY (D : YData) (ly : LayoutY) (Vst : ByteArray) (G : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | L, n + 1 =>
    checkHiY D ly (gatherNextY D.S.I ly Vst L) Vst G L 0 D.S.I.P && checkLowY D ly Vst G (L + 1) n

/-- **The check of every state of the full table** in `T` tasks (chunks of low groups). -/
def checkParY (D : YData) (ly : LayoutY) (Vst : ByteArray) (G T : Nat) : Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      checkLowY D ly Vst G (chunkLo D.S.I.NL T t) (chunkHi D.S.I.NL T t - chunkLo D.S.I.NL T t)
  tasks.all Task.get

/-! ## Diagnostics: the largest residual over every state (no proof reads them) -/

/-- The largest of `mx` and the residuals `⌈(stateSumY - K V) / K⌉` of the states `(f, c, l)`,
`l ∈ [l, l + n)`. -/
def residLY (D : YData) (ly : LayoutY) (cf : CfgY) (rc Vn : Array Nat) (Vst : ByteArray)
    (dg : Array Nat) (f : Nat) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | l, n + 1, mx =>
    let s := stateSumY D cf rc Vn f l
    let pv := D.K * rd32 Vst (lposY ly dg f l)
    let r := if s ≤ pv then 0 else (s - pv + D.K - 1) / D.K
    residLY D ly cf rc Vn Vst dg f (l + 1) n (if r > mx then r else mx)

def residFY (D : YData) (ly : LayoutY) (cf : CfgY) (rc Vn : Array Nat) (Vst : ByteArray)
    (dg : Array Nat) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | f, n + 1, mx => residFY D ly cf rc Vn Vst dg (f + 1) n (residLY D ly cf rc Vn Vst dg f 0 D.nLY mx)

def residLowY (D : YData) (ly : LayoutY) (Vst : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | L, n + 1, mx =>
    let Vn := gatherNextY D.S.I ly Vst L
    let mx := (List.range D.S.I.P).foldl (fun mx hi =>
      let c := hi * D.S.I.NL + L
      let dg := (decodeList c D.S.I.rad).toArray
      residFY D ly (prepCfgY D dg) (rowsOfCfg D.S c) Vn Vst dg 0 D.S.I.F mx) mx
    residLowY D ly Vst (L + 1) n mx

/-- The largest residual over every state, in `T` tasks: the smallest `G` at which the check of
`Vst` passes. -/
def residParY (D : YData) (ly : LayoutY) (Vst : ByteArray) (T : Nat) : Nat :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      residLowY D ly Vst (chunkLo D.S.I.NL T t) (chunkHi D.S.I.NL T t - chunkLo D.S.I.NL T t) 0
  tasks.foldl (fun mx t => max mx t.get) 0

end TSPCheck3.Upper
