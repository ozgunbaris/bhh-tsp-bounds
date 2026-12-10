/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.Tables

/-!
# Value iteration with tasks

Owned by WP-U5 (BLUEPRINT.md Section 2.5): the states, the per-configuration data, the loops of
one sweep and of the check, and their split into `Task.spawn` tasks over ranges of low groups
(`bench_upper/BenchUpper/Par.lean`). All loops are total (structural recursion on a counter).

States and tables (`bench_upper.md` Section 2.1, `PROJECT/upper/spur_final/ub_engine.py`). A
configuration `(g_1, …, g_{w-1}; y_1, …, y_w)` of Definition 9.9 has the index
`c = y_1 + N_y (g_1 + N_g (y_2 + N_y (g_2 + …)))` (mixed radix, `radList`); with `P = N_g N_y` and
`N_L = N_y P^(w-2)` the configuration after the arrival of classes `(a, b)` has the index
`(c mod N_L) P + a N_y + b`. The table `V` holds the entry of the state `(c, f)` at index
`c F + f`, as 4 bytes in one `ByteArray` (`rd32`, `wr32`).

For a configuration `c` (`prepCfg`): `cw[q]` is the cost of the edges of choice `q` between window
points, and `rows[j P + a N_y + b]` the cost of the edge `(0, j)` of the new point for the class
pair `(a, b)` (`rows[ab] = 0` for the choices without such an edge). The candidate of choice `q`
is `cw[q] + rows[rowB[q] + ab] + V(next state)` (`candAt`); `minCand` takes the minimum over the
choices of a frontier state, and `stateSum` the sum over the `P` class pairs, which equals
`P` times the left side of (9.1) at the scale `S`, since every class pair has probability
`1/(N_g N_y)` (paper:3150).

Loop order as in the engine: low group `L` outside, the two dropped digits `hi` inside, so that the
block of next states of `L` is reused `P` times. A table that tasks have read is shared and never
updated in place (`bench_upper.md:128`), so a parallel sweep writes each chunk into its own buffer
and copies the chunks into a new table: up to three tables exist at once.
-/

namespace TSPCheck.Upper

/-! ## Configurations -/

/-- The digits of `n` in the mixed radix `rs`, least significant first. -/
def decodeList : Nat → List Nat → List Nat
  | n, r :: rs => (n % r) :: decodeList (n / r) rs
  | _, [] => []

/-- The radices of the configuration digits `y_1, g_1, y_2, …, g_{w-1}, y_w`. -/
def radList (Ng Ny w : Nat) : List Nat :=
  (List.range (2 * w - 1)).map fun p => if p % 2 = 0 then Ny else Ng

/-- `Σ_{l < k} g_{i+l} Ng^l` (Horner form) for the gap digits `g_{i+1} = dg[2i + 1]`
(0-based: `dg[2l + 1]` is the class of gap `l`). -/
def encFrom (dg : Array Nat) (Ng : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => dg.getD (2 * i + 1) 0 + Ng * encFrom dg Ng (i + 1) k

/-- The pairs `(i, j)` of present vertices of the edges of choice `q` (the inner list of
`AutTables.choices`). -/
def pairsOf (A : AutTables) (q : Nat) : List (Nat × Nat) :=
  let elo := A.edgePtr.getD q 0
  let ehi := A.edgePtr.getD (q + 1) 0
  (List.range' elo (ehi - elo)).map fun e => (A.edgeI.getD e 0, A.edgeJ.getD e 0)

/-- The data of an instance that the loops read. `P = N_g N_y`, `NL = N_y P^(w-2)`,
`NC = NL P` configurations; `chPtr`, `chNext` are the choice tables of the automaton; `rowB[q]`
is `j P` for the edge `(0, j)` of choice `q` (`0` if none); `winC[q]` lists the codes
`i (w + 1) + j` of its edges `(i, j)` with `i ≥ 1`; `tbl` is the cost table. -/
structure Inst where
  w : Nat
  F : Nat
  Ng : Nat
  Ny : Nat
  P : Nat
  NL : Nat
  NC : Nat
  nch : Nat
  chPtr : Array Nat
  chNext : Array Nat
  rowB : Array Nat
  winC : Array (List Nat)
  tbl : Array (Array (Array Nat))
  rad : List Nat

/-- The cost entry of span `k`, gap index `g` and height difference `δ`. -/
@[inline] def Inst.lookup (I : Inst) (k g δ : Nat) : Nat :=
  ((I.tbl.getD k #[]).getD g #[]).getD δ 0

/-- The data of one configuration: window costs of the choices, the rows of the edges `(0, j)`,
and the low group `L = c mod NL`. -/
structure Cfg where
  cw : Array Nat
  rows : Array Nat
  L : Nat

/-- The cost of the window edge with code `i (w + 1) + j`, `1 ≤ i < j ≤ w`: span `j - i`, gap
classes `g_i, …, g_{j-1}`, height classes `y_i`, `y_j`. -/
def pairCost (I : Inst) (dg : Array Nat) (code : Nat) : Nat :=
  let i := code / (I.w + 1)
  let j := code % (I.w + 1)
  if 1 ≤ i ∧ i < j then
    I.lookup (j - i) (encFrom dg I.Ng (i - 1) (j - i))
      (absDiff (dg.getD (2 * (i - 1)) 0) (dg.getD (2 * (j - 1)) 0))
  else 0

/-- The cost of the edge `(0, j)` for the class pair `ab = a N_y + b` (index `j P + ab`): span
`j`, gap classes `a, g_1, …, g_{j-1}`, height classes `b`, `y_j`. -/
def rowCost (I : Inst) (dg encJ : Array Nat) (idx : Nat) : Nat :=
  let j := idx / I.P
  let ab := idx % I.P
  if 1 ≤ j ∧ j ≤ I.w then
    I.lookup j (ab / I.Ny + I.Ng * encJ.getD j 0) (absDiff (ab % I.Ny) (dg.getD (2 * (j - 1)) 0))
  else 0

/-- The data of configuration `c`. -/
def prepCfg (I : Inst) (c : Nat) : Cfg :=
  let dg := (decodeList c I.rad).toArray
  let pc := (Array.range ((I.w + 1) * (I.w + 1))).map fun code => pairCost I dg code
  let cw := (Array.range I.nch).map fun q =>
    (I.winC.getD q []).foldl (fun s code => s + pc.getD code 0) 0
  let encJ := (Array.range (I.w + 1)).map fun j => encFrom dg I.Ng 0 (j - 1)
  let rows := (Array.range ((I.w + 1) * I.P)).map fun idx => rowCost I dg encJ idx
  { cw, rows, L := c % I.NL }

/-! ## Tables of 32-bit entries -/

/-- Entry `i` of a table of 4-byte entries (little-endian); `0` outside the table. -/
@[inline] def rd32 (V : ByteArray) (i : Nat) : Nat :=
  let j := 4 * i
  if h : j + 3 < V.size then
    (V.get j (by omega)).toNat + 256 * (V.get (j + 1) (by omega)).toNat +
      65536 * (V.get (j + 2) (by omega)).toNat + 16777216 * (V.get (j + 3) h).toNat
  else 0

/-- Write the low 32 bits of `v` as entry `i`. -/
@[inline] def wr32 (V : ByteArray) (i v : Nat) : ByteArray :=
  let j := 4 * i
  let V := V.set! j (UInt8.ofNat v)
  let V := V.set! (j + 1) (UInt8.ofNat (v / 256))
  let V := V.set! (j + 2) (UInt8.ofNat (v / 65536))
  V.set! (j + 3) (UInt8.ofNat (v / 16777216))

/-- Push `k` zero bytes. -/
def zeroBytesGo : Nat → ByteArray → ByteArray
  | 0, a => a
  | k + 1, a => zeroBytesGo k (a.push 0)

/-- `n` zero bytes in one allocation. -/
def zeroBytes (n : Nat) : ByteArray := zeroBytesGo n (ByteArray.emptyWithCapacity n)

/-! ## The hot loops -/

/-- The candidate `cost(q, ab) + V(next(q), L P + ab)` of choice `q`; `vb = (L P + ab) F`. -/
@[inline] def candAt (I : Inst) (cf : Cfg) (V : ByteArray) (vb ab q : Nat) : Nat :=
  cf.cw.getD q 0 + cf.rows.getD (I.rowB.getD q 0 + ab) 0 + rd32 V (vb + I.chNext.getD q 0)

/-- The minimum of `best` and the candidates of the choices `q, …, q + n - 1`. -/
def minLoop (I : Inst) (cf : Cfg) (V : ByteArray) (vb ab : Nat) : Nat → Nat → Nat → Nat
  | _, 0, best => best
  | q, n + 1, best =>
    let c := candAt I cf V vb ab q
    minLoop I cf V vb ab (q + 1) n (if c < best then c else best)

/-- The minimum over the choices of frontier state `f` of the candidates for the class pair
`ab`. -/
def minCand (I : Inst) (cf : Cfg) (V : ByteArray) (f ab : Nat) : Nat :=
  let lo := I.chPtr.getD f 0
  let hi := I.chPtr.getD (f + 1) 0
  let vb := (cf.L * I.P + ab) * I.F
  minLoop I cf V vb ab (lo + 1) (hi - lo - 1) (candAt I cf V vb ab lo)

/-- `acc + Σ_{ab' ∈ [ab, ab + n)} minCand f ab'`. -/
def sumAB (I : Inst) (cf : Cfg) (V : ByteArray) (f : Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | ab, n + 1, acc => sumAB I cf V f (ab + 1) n (acc + minCand I cf V f ab)

/-- The sum over the `P` class pairs of the minima of frontier state `f`. -/
def stateSum (I : Inst) (cf : Cfg) (V : ByteArray) (f : Nat) : Nat := sumAB I cf V f 0 I.P 0

/-! ## The check -/

/-- The inequality `stateSum ≤ P (V(c, f) + G)` for the frontier states `f, …, f + n - 1`. -/
def checkF (I : Inst) (cf : Cfg) (V : ByteArray) (G c : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | f, n + 1 =>
    decide (stateSum I cf V f ≤ I.P * (rd32 V (c * I.F + f) + G)) && checkF I cf V G c (f + 1) n

/-- The check of all states of configuration `c`. -/
def checkCfg (I : Inst) (V : ByteArray) (G c : Nat) : Bool := checkF I (prepCfg I c) V G c 0 I.F

/-- The check of the configurations `hi NL + L` for `hi ∈ [hi, hi + n)`. -/
def checkHi (I : Inst) (V : ByteArray) (G L : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | hi, n + 1 => checkCfg I V G (hi * I.NL + L) && checkHi I V G L (hi + 1) n

/-- The check of the low groups `L, …, L + n - 1` (all `P` values of the dropped digits). -/
def checkL (I : Inst) (V : ByteArray) (G : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | L, n + 1 => checkHi I V G L 0 I.P && checkL I V G (L + 1) n

/-- The check of the low groups `[L0, L1)`. -/
def checkSlice (I : Inst) (V : ByteArray) (G L0 L1 : Nat) : Bool := checkL I V G L0 (L1 - L0)

/-! ## Sweeps -/

/-- The new entry `⌈s / P⌉ - shift`. -/
@[inline] def newVal (s P shift : Nat) : Nat := (s + P - 1) / P - shift

/-- Write the new entries of the states `(c, f)`, `f ∈ [f, f + n)`, at `base + f` of `buf`, and
keep the smallest written value. -/
def sweepF (I : Inst) (cf : Cfg) (V : ByteArray) (shift base : Nat) :
    Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | f, n + 1, (buf, mn) =>
    let v := newVal (stateSum I cf V f) I.P shift
    sweepF I cf V shift base (f + 1) n (wr32 buf (base + f) v, if v < mn then v else mn)

/-- The configurations `hi NL + L` of the chunk `[L0, L1)`; the entry of `(hi, L, f)` goes to
`(hi (L1 - L0) + (L - L0)) F + f` of the chunk buffer. -/
def sweepHi (I : Inst) (V : ByteArray) (shift L0 L1 L : Nat) :
    Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | hi, n + 1, r =>
    sweepHi I V shift L0 L1 L (hi + 1) n
      (sweepF I (prepCfg I (hi * I.NL + L)) V shift ((hi * (L1 - L0) + (L - L0)) * I.F) 0 I.F r)

/-- The low groups `L, …, L + n - 1` of the chunk `[L0, L1)`. -/
def sweepL (I : Inst) (V : ByteArray) (shift L0 L1 : Nat) :
    Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | L, n + 1, r => sweepL I V shift L0 L1 (L + 1) n (sweepHi I V shift L0 L1 L 0 I.P r)

/-- One sweep of the chunk `[L0, L1)` into a new buffer, with the smallest new entry. -/
def sweepChunk (I : Inst) (V : ByteArray) (shift L0 L1 : Nat) : ByteArray × Nat :=
  sweepL I V shift L0 L1 L0 (L1 - L0) (zeroBytes (4 * ((L1 - L0) * I.P * I.F)), 2 ^ 40)

/-- The first low group of chunk `t` of `T`: `min (t ⌈NL / T⌉) NL`. -/
@[inline] def chunkLo (NL T t : Nat) : Nat := min (t * ((NL + T - 1) / T)) NL

/-- The end of chunk `t` of `T`: `min ((t + 1) ⌈NL / T⌉) NL`. -/
@[inline] def chunkHi (NL T t : Nat) : Nat := min ((t + 1) * ((NL + T - 1) / T)) NL

/-- Copy the `P` runs of the buffer of the chunk `[L0, L1)` into the table `W`. -/
def placeRuns (I : Inst) (L0 L1 : Nat) (buf : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | _, 0, W => W
  | hi, n + 1, W =>
    let len := (L1 - L0) * I.F * 4
    placeRuns I L0 L1 buf (hi + 1) n (buf.copySlice (hi * len) W ((hi * I.NL + L0) * I.F * 4) len)

/-- One sweep in `T` tasks; with one task the buffer of the single chunk is the new table. -/
def sweepPar (I : Inst) (V : ByteArray) (shift T : Nat) : ByteArray × Nat :=
  let T := max T 1
  if T = 1 then sweepChunk I V shift 0 I.NL else
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepChunk I V shift (chunkLo I.NL T t) (chunkHi I.NL T t)
  let res := tasks.map Task.get
  let W := ((List.range T).zip res).foldl (fun W tr =>
      placeRuns I (chunkLo I.NL T tr.1) (chunkHi I.NL T tr.1) tr.2.1 0 I.P W)
    (zeroBytes (4 * (I.NC * I.F)))
  (W, res.foldl (fun mn r => if r.2 < mn then r.2 else mn) (2 ^ 40))

/-- The check in `T` tasks, one per chunk of low groups. -/
def checkPar (I : Inst) (V : ByteArray) (G T : Nat) : Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      checkSlice I V G (chunkLo I.NL T t) (chunkHi I.NL T t)
  tasks.all Task.get

/-- `k` sweeps from the table `V`; each sweep subtracts the smallest entry of the previous one. -/
def iterGo (I : Inst) (T : Nat) : Nat → ByteArray → Nat → ByteArray
  | 0, V, _ => V
  | k + 1, V, shift =>
    let r := sweepPar I V shift T
    iterGo I T k r.1 r.2

/-- Value iteration from the zero table: `sweeps` sweeps in `T` tasks. -/
def iterate (I : Inst) (sweeps T : Nat) : ByteArray :=
  iterGo I T sweeps (zeroBytes (4 * (I.NC * I.F))) 0

/-! ## Diagnostics (not used by `certify`) -/

/-- The largest residual `⌈(stateSum - P V(c, f)) / P⌉` of the states `(c, f)`, `f ∈ [f, f + n)`. -/
def residF (I : Inst) (cf : Cfg) (V : ByteArray) (c : Nat) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | f, n + 1, mx =>
    let s := stateSum I cf V f
    let pv := I.P * rd32 V (c * I.F + f)
    let r := if s ≤ pv then 0 else (s - pv + I.P - 1) / I.P
    residF I cf V c (f + 1) n (if r > mx then r else mx)

/-- The largest residual of the configurations `c, …, c + n - 1`. -/
def residCfgs (I : Inst) (V : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | c, n + 1, mx => residCfgs I V (c + 1) n (residF I (prepCfg I c) V c 0 I.F mx)

/-- The smallest `G` for which the check of `V` passes: the largest residual over all states. -/
def residAll (I : Inst) (V : ByteArray) : Nat := residCfgs I V 0 I.NC 0

/-- The largest entry of the table among the indices `i, …, i + n - 1`. -/
def maxEntryGo (V : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | i, n + 1, mx => maxEntryGo V (i + 1) n (max mx (rd32 V i))

/-- The largest entry of the table of an instance. -/
def maxEntry (I : Inst) (V : ByteArray) : Nat := maxEntryGo V 0 (I.NC * I.F) 0

end TSPCheck.Upper
