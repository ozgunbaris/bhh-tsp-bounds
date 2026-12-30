/-
Phase-2 checker for stored tables (U2), module 3 of 4: integer value iteration on the stored
states and `certifyU2`. Split from `lean_plan/proto/U2Proto.lean` (task B5 prototype, 7 December
2026) in task S0 (8 December 2026); task L1 (8 December 2026) added the production sweeps.

* `iterateU` (task L1): the production sweeps of `lean_plan/LEAN_PLAN.md` Section 12. They visit
  the stored states directly (as the prototype `iterateF`), read the next-state values through the
  fast gather `gatherFast`, use lighter configuration data (`cfgLite`: window costs only for the
  choices that the stored states of the configuration read, rows of the new point built row by
  row of the cost table), and write the new values into one task buffer of exact length per task,
  whose runs a plan computed once per iteration places into the new table (`RunPlan`,
  `planChunk`); the chunks of low groups of the tasks carry about equal numbers of candidates
  (`sweepBounds`). The rule of the new value is the phase-1 rule `newVal`. The name `iterateU` is kept so that `certifyU2` and
  the soundness proofs that name it stay unchanged.
* The prototype loops stay as references for the tests: `iterateScan` (the prototype `iterateU`,
  which tests every state of the full table) and `iterateF` (direct sweeps with runs that grow by
  `ByteArray.push`).

No proof reads the sweeps: an error in them makes the check fail, it cannot make a false bound
pass. This file may be changed freely, except the call of the check in `certifyU2`, which is
frozen (FROZEN.md).
-/
import TSPCheck2.Upper.Check

namespace TSPCheck2.Upper

open TSPCheck.Upper

/-! ## Sweeps on the stored states (no proof needs them) -/

/-- Runs of one task: slot `f P + hi` (states with `jstar = w`) or `f P` (others) ↦ first stored
position and the 32-bit values in visit order. -/
abbrev Runs := Array (Nat × ByteArray)

@[inline] def push32 (b : ByteArray) (v : Nat) : ByteArray :=
  (((b.push (UInt8.ofNat v)).push (UInt8.ofNat (v / 256))).push (UInt8.ofNat (v / 65536))).push
    (UInt8.ofNat (v / 16777216))

/-- State: runs, smallest new value, flag "every run is contiguous". -/
def sweepFU (S : SInst) (lay : Layout) (cf : Cfg) (rc : Array Nat) (Vn : ByteArray)
    (dg : Array Nat) (hi shift : Nat) : Nat → Nat → Runs × Nat × Bool → Runs × Nat × Bool
  | _, 0, r => r
  | f, n + 1, (runs, mn, ok) =>
    if storedAt lay dg f then
      let v := newVal (stateSumS S cf rc Vn f) S.I.P shift
      let pos := lpos lay dg f
      let slot := if lay.jstar.getD f 1 == lay.w then f * S.I.P + hi else f * S.I.P
      let e := runs.getD slot (0, ByteArray.empty)
      let st := e.1
      let sz := e.2.size
      let st' := if sz == 0 then pos else st
      let okc := sz == 0 || pos == st + sz / 4
      let runs := runs.modify slot fun p => (st', push32 p.2 v)
      sweepFU S lay cf rc Vn dg hi shift (f + 1) n (runs, (if v < mn then v else mn), ok && okc)
    else sweepFU S lay cf rc Vn dg hi shift (f + 1) n (runs, mn, ok)

def sweepHiU (S : SInst) (lay : Layout) (Vn : ByteArray) (shift L : Nat) :
    Nat → Nat → Runs × Nat × Bool → Runs × Nat × Bool
  | _, 0, r => r
  | hi, n + 1, r =>
    let c := hi * S.I.NL + L
    sweepHiU S lay Vn shift L (hi + 1) n
      (sweepFU S lay { prepCfg S.I c with L := 0 } (rowsOfCfg S c) Vn (decodeList c S.I.rad).toArray hi shift
        0 S.I.F r)

def sweepLU (S : SInst) (lay : Layout) (V : ByteArray) (shift : Nat) :
    Nat → Nat → Runs × Nat × Bool → Runs × Nat × Bool
  | _, 0, r => r
  | L, n + 1, r =>
    let r := sweepHiU S lay (gatherNext S.I lay V L) shift L 0 S.I.P r
    sweepLU S lay V shift (L + 1) n r

def sweepChunkU (S : SInst) (lay : Layout) (V : ByteArray) (shift L0 L1 : Nat) : Runs × Nat × Bool :=
  sweepLU S lay V shift L0 (L1 - L0) (Array.replicate (S.I.F * S.I.P) (0, ByteArray.empty), 2 ^ 40, true)

def placeU (W : ByteArray) (runs : Runs) : ByteArray :=
  runs.foldl (fun W p => if p.2.size == 0 then W else p.2.copySlice 0 W (4 * p.1) p.2.size) W

/-- One sweep of the stored states in `T` tasks: new stored table, smallest value, contiguity flag. -/
def sweepParU (S : SInst) (lay : Layout) (V : ByteArray) (shift T : Nat) : ByteArray × Nat × Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepChunkU S lay V shift (chunkLo S.I.NL T t) (chunkHi S.I.NL T t)
  let res := tasks.map Task.get
  let W := res.foldl (fun W r => placeU W r.1) (zeroBytes (4 * lay.size))
  (W, res.foldl (fun mn r => if r.2.1 < mn then r.2.1 else mn) (2 ^ 40), res.all fun r => r.2.2)

def iterGoScan (S : SInst) (lay : Layout) (T : Nat) : Nat → ByteArray → Nat → Bool → ByteArray × Bool
  | 0, V, _, ok => (V, ok)
  | k + 1, V, shift, ok =>
    let r := sweepParU S lay V shift T
    iterGoScan S lay T k r.1 r.2.1 (ok && r.2.2)

/-- The prototype sweeps (`iterateU` of `U2Proto.lean`, renamed in task L1): every state of the
full table is tested with `storedAt`; runs grow by `ByteArray.push`. -/
def iterateScan (S : SInst) (lay : Layout) (sweeps T : Nat) : ByteArray × Bool :=
  iterGoScan S lay T sweeps (zeroBytes (4 * lay.size)) 0 true

/-! ## Fast gather for the sweeps (no proof reads it; the check keeps `gatherNext`) -/

def digitsL (I : Inst) (L : Nat) : Array Nat := (decodeList L (radList I.Ng I.Ny (I.w - 1))).toArray

/-- Prefix of the stored index of state `t` at the configuration `L P + ab`, from the digits of `L`
(positions `jstar t` down to 2), and the reflection flag; both do not depend on `ab` when
`jstar t ≥ 2`. -/
def prefixGo (lay : Layout) (dL : Array Nat) (t : Nat) (flip : Bool) : Nat → Nat → Nat
  | 0, idx => idx
  | k + 1, idx =>
    -- position k + 2 of the next configuration: gap g'_(k+2) = g_(k+1), height y'_(k+2) = y_(k+1)
    let idx := idx * lay.Ng + dL.getD (2 * k + 1) 0
    let idx := if lay.rel t (k + 2) then idx * lay.Ny + rflY lay.Ny flip (dL.getD (2 * k) 0) else idx
    prefixGo lay dL t flip k idx

def gatherFastAB (Vst : ByteArray) (Ny F t hb : Nat) (flip : Bool) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | ab, n + 1, buf =>
    let b := ab % Ny
    let a := ab / Ny
    gatherFastAB Vst Ny F t hb flip (ab + 1) n
      (wr32 buf (ab * F + t) (rd32 Vst (hb + a * Ny + rflY Ny flip b)))

def gatherFastT1 (lay : Layout) (Vst : ByteArray) (Ny F t : Nat) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | ab, n + 1, buf =>
    let b := ab % Ny
    let flip := lay.refl && decide (Ny ≤ 2 * b)
    gatherFastT1 lay Vst Ny F t (ab + 1) n
      (wr32 buf (ab * F + t) (rd32 Vst (lay.base.getD t 0 + rflY Ny flip b)))

def gatherFastGo (I : Inst) (lay : Layout) (Vst : ByteArray) (dL : Array Nat) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | t, n + 1, buf =>
    let j := lay.jstar.getD t 1
    let buf := if j ≤ 1 then gatherFastT1 lay Vst I.Ny I.F t 0 I.P buf else
      let y := dL.getD (2 * (j - 2)) 0
      let flip := lay.refl && decide (lay.Ny ≤ 2 * y)
      let idx := prefixGo lay dL t flip (j - 2) (rflY lay.Ny flip y)
      gatherFastAB Vst I.Ny I.F t (lay.base.getD t 0 + idx * I.P) flip 0 I.P buf
    gatherFastGo I lay Vst dL (t + 1) n buf

/-- Same entries as `gatherNext` (tested in U2TestF2.lean), with one prefix per next state. -/
def gatherFast (I : Inst) (lay : Layout) (Vst : ByteArray) (L : Nat) : ByteArray :=
  gatherFastGo I lay Vst (digitsL I L) 0 I.F (zeroBytes (4 * (I.P * I.F)))

/-! ## Sweeps that enumerate the stored states directly (production form of the loops) -/

/-- The frontier states stored at the low group `L`: those with `jstar < w` (only `hi = 0`) and
those with `jstar = w` (every `hi` whose `y_w` lies in the stored half). Tests digits of `L` only. -/
def activeL (lay : Layout) (dL : Array Nat) : List Nat × List Nat :=
  let dg0 := dL ++ #[0, 0]
  let fs := List.range lay.F
  (fs.filter fun f => lay.jstar.getD f 1 != lay.w && storedAt lay dg0 f,
   fs.filter fun f => lay.jstar.getD f 1 == lay.w && storedAt { lay with refl := false } dg0 f)

def sweepListU (S : SInst) (lay : Layout) (cf : Cfg) (rc : Array Nat) (Vn : ByteArray)
    (dg : Array Nat) (hi shift : Nat) : List Nat → Runs × Nat × Bool → Runs × Nat × Bool
  | [], r => r
  | f :: fs, (runs, mn, ok) =>
    let v := newVal (stateSumS S cf rc Vn f) S.I.P shift
    let pos := lpos lay dg f
    let slot := if lay.jstar.getD f 1 == lay.w then f * S.I.P + hi else f * S.I.P
    let e := runs.getD slot (0, ByteArray.empty)
    let st := e.1
    let sz := e.2.size
    let st' := if sz == 0 then pos else st
    let okc := sz == 0 || pos == st + sz / 4
    let runs := runs.modify slot fun p => (st', push32 p.2 v)
    sweepListU S lay cf rc Vn dg hi shift fs (runs, (if v < mn then v else mn), ok && okc)

def sweepHiF (S : SInst) (lay : Layout) (Vn : ByteArray) (shift L : Nat) (a0 aW : List Nat) :
    Nat → Nat → Runs × Nat × Bool → Runs × Nat × Bool
  | _, 0, r => r
  | hi, n + 1, r =>
    let yw := hi / S.I.Ng
    let act := (if hi == 0 then a0 else []) ++ (if !lay.refl || decide (2 * yw < S.I.Ny) then aW else [])
    let r := if act.isEmpty then r else
      let c := hi * S.I.NL + L
      sweepListU S lay { prepCfg S.I c with L := 0 } (rowsOfCfg S c) Vn (decodeList c S.I.rad).toArray
        hi shift act r
    sweepHiF S lay Vn shift L a0 aW (hi + 1) n r

def sweepLF (S : SInst) (lay : Layout) (V : ByteArray) (shift : Nat) :
    Nat → Nat → Runs × Nat × Bool → Runs × Nat × Bool
  | _, 0, r => r
  | L, n + 1, r =>
    let act := activeL lay (digitsL S.I L)
    let r := if act.1.isEmpty && act.2.isEmpty then r else
      sweepHiF S lay (gatherFast S.I lay V L) shift L act.1 act.2 0 S.I.P r
    sweepLF S lay V shift (L + 1) n r

def sweepParF (S : SInst) (lay : Layout) (V : ByteArray) (shift T : Nat) : ByteArray × Nat × Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepLF S lay V shift (chunkLo S.I.NL T t) (chunkHi S.I.NL T t - chunkLo S.I.NL T t)
        (Array.replicate (S.I.F * S.I.P) (0, ByteArray.empty), 2 ^ 40, true)
  let res := tasks.map Task.get
  let W := res.foldl (fun W r => placeU W r.1) (zeroBytes (4 * lay.size))
  (W, res.foldl (fun mn r => if r.2.1 < mn then r.2.1 else mn) (2 ^ 40), res.all fun r => r.2.2)

def iterGoF (S : SInst) (lay : Layout) (T : Nat) : Nat → ByteArray → Nat → Bool → ByteArray × Bool
  | 0, V, _, ok => (V, ok)
  | k + 1, V, shift, ok =>
    let r := sweepParF S lay V shift T
    iterGoF S lay T k r.1 r.2.1 (ok && r.2.2)

/-- Value iteration on the stored states, visiting only configurations with a stored state. -/
def iterateF (S : SInst) (lay : Layout) (sweeps T : Nat) : ByteArray × Bool :=
  iterGoF S lay T sweeps (zeroBytes (4 * lay.size)) 0 true

/-- Number of configurations that the direct sweep visits and number of stored states, per sweep. -/
def visitCount (S : SInst) (lay : Layout) : Nat × Nat :=
  (List.range S.I.NL).foldl (fun acc L =>
    let act := activeL lay (digitsL S.I L)
    (List.range S.I.P).foldl (fun acc hi =>
      let yw := hi / S.I.Ng
      let n := (if hi == 0 then act.1.length else 0) +
        (if !lay.refl || decide (2 * yw < S.I.Ny) then act.2.length else 0)
      (acc.1 + (if n == 0 then 0 else 1), acc.2 + n)) acc) (0, 0)

/-! ## Production sweeps (task L1): run plans, shared configuration data, exact task buffers -/

/-- The slot of the run of the stored state `(hi NL + L, f)`: `f P + hi` when `jstar f = w` (the
dropped digits are relevant for `f`), `f P` otherwise (then only `hi = 0` is stored). -/
@[inline] def slotOf (lay : Layout) (P f hi : Nat) : Nat :=
  if lay.jstar.getD f 1 == lay.w then f * P + hi else f * P

/-- The frontier states stored at the configuration `hi NL + L`, from the two lists `activeL` of
`L` (the same selection as `sweepHiF`). -/
@[inline] def actAt (lay : Layout) (Ng Ny hi : Nat) (a0 aW : List Nat) : List Nat :=
  (if hi == 0 then a0 else []) ++ (if !lay.refl || decide (2 * (hi / Ng) < Ny) then aW else [])

/-- The digits of the configuration `hi NL + L` from the digits `dL = digitsL I L` of `L`: the
dropped digits are `g_(w-1) = hi mod Ng` and `y_w = hi / Ng`. -/
@[inline] def digitsHi (Ng : Nat) (dL : Array Nat) (hi : Nat) : Array Nat :=
  (dL.push (hi % Ng)).push (hi / Ng)

/-- The runs of one task, fixed by the layout and the chunk of low groups of the task. For a slot
`s < F P`: `start[s]` is the stored position of the first state of the slot in the chunk, `len[s]`
the number of stored states of the chunk in the slot, `off[s]` the first entry of the run in the
task buffer (running sum of `len`; `total` is the sum). `ok`: the stored positions of every slot
are consecutive in the order of the visits, so the run of slot `s` is the block
`start[s], …, start[s] + len[s] - 1` of the stored table. -/
structure RunPlan where
  start : Array Nat
  len : Array Nat
  off : Array Nat
  total : Nat
  ok : Bool

/-- The plan entries of the stored states `fs` of the configuration with digits `dg`. -/
def planList (lay : Layout) (P : Nat) (dg : Array Nat) (hi : Nat) :
    List Nat → Array Nat × Array Nat × Bool → Array Nat × Array Nat × Bool
  | [], r => r
  | f :: fs, (st, ln, ok) =>
    let pos := lpos lay dg f
    let s := slotOf lay P f hi
    let n := ln.getD s 0
    let ok := ok && (n == 0 || pos == st.getD s 0 + n)
    let st := if n == 0 then st.set! s pos else st
    planList lay P dg hi fs (st, ln.set! s (n + 1), ok)

def planHi (I : Inst) (lay : Layout) (dL : Array Nat) (a0 aW : List Nat) :
    Nat → Nat → Array Nat × Array Nat × Bool → Array Nat × Array Nat × Bool
  | _, 0, r => r
  | hi, n + 1, r =>
    let act := actAt lay I.Ng I.Ny hi a0 aW
    let r := if act.isEmpty then r else planList lay I.P (digitsHi I.Ng dL hi) hi act r
    planHi I lay dL a0 aW (hi + 1) n r

def planL (I : Inst) (lay : Layout) :
    Nat → Nat → Array Nat × Array Nat × Bool → Array Nat × Array Nat × Bool
  | _, 0, r => r
  | L, n + 1, r =>
    let dL := digitsL I L
    let act := activeL lay dL
    let r := if act.1.isEmpty && act.2.isEmpty then r else planHi I lay dL act.1 act.2 0 I.P r
    planL I lay (L + 1) n r

/-- The plan of the task with the low groups `[L0, L1)`, in the visit order of the sweeps. -/
def planChunk (I : Inst) (lay : Layout) (L0 L1 : Nat) : RunPlan :=
  let r := planL I lay L0 (L1 - L0)
    (Array.replicate (I.F * I.P) 0, Array.replicate (I.F * I.P) 0, true)
  let o := r.2.1.foldl (fun (p : Array Nat × Nat) n => (p.1.push p.2, p.2 + n))
    (Array.emptyWithCapacity (I.F * I.P), 0)
  { start := r.1, len := r.2.1, off := o.1, total := o.2, ok := r.2.2 }

/-- The candidates of the sweeps at the low group `L` (count): for each stored state `f`,
`P` times the number of choices of `f`, plus `P` times the number of choices of the spur target of
`f` when the spur rows of the configuration are on (`dir(y_2) ≠ 0`, the digit `y_2` belongs to `L`);
the states with `jstar = w` are visited at every `hi` of the stored half. -/
def weightL (S : SInst) (lay : Layout) (L : Nat) : Nat :=
  let I := S.I
  let dL := digitsL I L
  let act := activeL lay dL
  let spurOn := dirN I.Ny S.ke (dL.getD 2 0) != 0
  let nq := fun f => max (I.chPtr.getD (f + 1) 0 - I.chPtr.getD f 0) 1
  let wt := fun f =>
    let t := S.spur.getD f I.F
    I.P * nq f + (if spurOn && decide (t < I.F) then I.P * nq t else 0)
  let nHi := ((List.range I.P).filter fun hi => !lay.refl || decide (2 * (hi / I.Ng) < I.Ny)).length
  act.1.foldl (fun s f => s + wt f) 0 + nHi * act.2.foldl (fun s f => s + wt f) 0

/-- Boundaries `b_k` found while the prefix sum `pre` of the weights reaches `k total / T`. -/
def pushBounds (T total pre b : Nat) : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | n + 1, acc =>
    if decide (acc.size < T) && decide (acc.size * total ≤ T * pre) then
      pushBounds T total pre b n (acc.push b)
    else acc

def boundsGo (w : Array Nat) (T total : Nat) : Nat → Nat → Nat → Array Nat → Array Nat
  | _, 0, _, acc => acc
  | L, n + 1, pre, acc =>
    let pre := pre + w.getD L 0
    boundsGo w T total (L + 1) n pre (pushBounds T total pre (L + 1) T acc)

/-- Chunks of the low groups for the `T` tasks of the sweeps, `[b_t, b_(t+1))`, with about equal
numbers of candidates (`weightL`), so that no task waits for a task with more stored states (the
lumped states are not spread evenly over the low groups; equal numbers of low groups, as in the
check, gave the first of 2 tasks 22 to 25 percent more stored entries on 2 x 4 and 3 x 4). The
weights are computed in `T` tasks. -/
def sweepBounds (S : SInst) (lay : Layout) (T : Nat) : Array Nat :=
  let T := max T 1
  let NL := S.I.NL
  let parts := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range' (chunkLo NL T t) (chunkHi NL T t - chunkLo NL T t)).foldl
        (fun (a : Array Nat) L => a.push (weightL S lay L)) #[]
  let w := parts.foldl (fun acc p => acc ++ p.get) #[]
  let total := w.foldl (· + ·) 0
  let b := boundsGo w T total 0 NL 0 #[0]
  (b.extract 0 T).push NL

/-- The tasks of the sweeps, computed once per iteration (in `T` tasks): the chunk `[L0, L1)` of
low groups of each task (`sweepBounds`) and its plan. -/
def plansOf (S : SInst) (lay : Layout) (T : Nat) : List (Nat × Nat × RunPlan) :=
  let T := max T 1
  let b := sweepBounds S lay T
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      let L0 := b.getD t 0
      let L1 := b.getD (t + 1) 0
      (L0, L1, planChunk S.I lay L0 L1)
  tasks.map Task.get

/-- Every plan has contiguous runs, the chunks cover the low groups `[0, NL)` in order, and the runs
of all tasks have as many entries as the stored table. -/
def plansOk (NL : Nat) (lay : Layout) (plans : List (Nat × Nat × RunPlan)) : Bool :=
  plans.all (·.2.2.ok) && plans.foldl (fun s p => s + p.2.2.total) 0 == lay.size &&
    (plans.foldl (fun (e : Nat × Bool) p => (p.2.1, e.2 && p.1 == e.1 && decide (p.1 ≤ p.2.1)))
      (0, true) |> fun e => e.2 && e.1 == NL)

/-- Rows of the edge `(0, j)` for the gap class `a` of the new point: entries `rows[j P + a Ny + b]`,
`b < Ny`, read from the table row `tr = tbl[j][a + Ng enc_j]` at the height differences
`|b - y_j|` (the value of `rowCost`). -/
def rowsB (tr : Array Nat) (yj : Nat) : Nat → Nat → Array Nat → Array Nat
  | _, 0, rows => rows
  | b, n + 1, rows => rowsB tr yj (b + 1) n (rows.push (tr.getD (absDiff b yj) 0))

def rowsA (I : Inst) (tj : Array (Array Nat)) (e yj : Nat) : Nat → Nat → Array Nat → Array Nat
  | _, 0, rows => rows
  | a, n + 1, rows => rowsA I tj e yj (a + 1) n (rowsB (tj.getD (a + I.Ng * e) #[]) yj 0 I.Ny rows)

def rowsJ (I : Inst) (dg : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | _, 0, rows => rows
  | j, n + 1, rows =>
    rowsJ I dg (j + 1) n
      (rowsA I (I.tbl.getD j #[]) (encFrom dg I.Ng 0 (j - 1)) (dg.getD (2 * (j - 1)) 0) 0 I.Ng rows)

def zerosPush : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => zerosPush n (a.push 0)

/-- The array `rows` of `prepCfg I c` for the digits `dg` of `c`, built row by row of the cost
table (one table lookup per entry instead of three). -/
def rowsOfDg (I : Inst) (dg : Array Nat) : Array Nat :=
  rowsJ I dg 1 I.w (zerosPush I.P (Array.emptyWithCapacity ((I.w + 1) * I.P)))

/-- Window costs `cw[q]` of the choices `q ∈ [q, q + n)` from the edge costs `pc`. -/
def cwGo (I : Inst) (pc : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | _, 0, cw => cw
  | q, n + 1, cw =>
    cwGo I pc (q + 1) n (cw.set! q ((I.winC.getD q []).foldl (fun s code => s + pc.getD code 0) 0))

/-- The window costs of the choices that `stateSumS` reads at the states `fs`: the choices of each
state and of its spur target (at least the first choice, which `minCand` reads in any case). -/
def cwFor (S : SInst) (pc : Array Nat) : List Nat → Array Nat → Array Nat
  | [], cw => cw
  | f :: fs, cw =>
    let I := S.I
    let lo := I.chPtr.getD f 0
    let cw := cwGo I pc lo (max (I.chPtr.getD (f + 1) 0 - lo) 1) cw
    let t := S.spur.getD f I.F
    let cw := if t < I.F then
      let lt := I.chPtr.getD t 0
      cwGo I pc lt (max (I.chPtr.getD (t + 1) 0 - lt) 1) cw
    else cw
    cwFor S pc fs cw

/-- **Lighter configuration data for the sweeps**: `{ prepCfg I c with L := 0 }` for the digits `dg`
of `c`, except that `cw[q]` is computed only for the choices that `stateSumS` reads at the stored
states `fs` (0 for the others), and `rows` is built by `rowsOfDg`. At every state of `fs`,
`stateSumS` therefore returns the value it has with `prepCfg`. -/
def cfgLite (S : SInst) (dg : Array Nat) (fs : List Nat) : Cfg :=
  let I := S.I
  let pc := (Array.range ((I.w + 1) * (I.w + 1))).map fun code => pairCost I dg code
  { cw := cwFor S pc fs (Array.replicate I.nch 0), rows := rowsOfDg I dg, L := 0 }

/-- The stored states `fs` of the configuration with digits `dg`: the new value `newVal` of
phase 1 goes to entry `off[s] + (pos - start[s])` of the task buffer, for the slot `s` and the
stored position `pos` of the state; the flag records that `pos` lies in the run of `s`. -/
def sweepListP (S : SInst) (lay : Layout) (pl : RunPlan) (cf : Cfg) (rc : Array Nat)
    (Vn : ByteArray) (dg : Array Nat) (hi shift : Nat) :
    List Nat → ByteArray × Nat × Bool → ByteArray × Nat × Bool
  | [], r => r
  | f :: fs, (buf, mn, ok) =>
    let v := newVal (stateSumS S cf rc Vn f) S.I.P shift
    let pos := lpos lay dg f
    let s := slotOf lay S.I.P f hi
    let st := pl.start.getD s 0
    let okc := decide (st ≤ pos) && decide (pos < st + pl.len.getD s 0)
    let buf := if okc then wr32 buf (pl.off.getD s 0 + (pos - st)) v else buf
    sweepListP S lay pl cf rc Vn dg hi shift fs (buf, (if v < mn then v else mn), ok && okc)

/-- The configurations `hi NL + L` of one low group that hold a stored state. -/
def sweepHiP (S : SInst) (lay : Layout) (pl : RunPlan) (Vn : ByteArray) (dL : Array Nat)
    (shift : Nat) (a0 aW : List Nat) : Nat → Nat → ByteArray × Nat × Bool → ByteArray × Nat × Bool
  | _, 0, r => r
  | hi, n + 1, r =>
    let act := actAt lay S.I.Ng S.I.Ny hi a0 aW
    let r := if act.isEmpty then r else
      let dg := digitsHi S.I.Ng dL hi
      let rc := (Array.range S.I.Ng).map fun a => rowOfDigits S.I.Ng S.I.Ny S.ke dg a
      sweepListP S lay pl (cfgLite S dg act) rc Vn dg hi shift act r
    sweepHiP S lay pl Vn dL shift a0 aW (hi + 1) n r

/-- The low groups `L, …, L + n - 1` of one task; the next-state values come from `gatherFast`. -/
def sweepLP (S : SInst) (lay : Layout) (pl : RunPlan) (V : ByteArray) (shift : Nat) :
    Nat → Nat → ByteArray × Nat × Bool → ByteArray × Nat × Bool
  | _, 0, r => r
  | L, n + 1, r =>
    let dL := digitsL S.I L
    let act := activeL lay dL
    let r := if act.1.isEmpty && act.2.isEmpty then r else
      sweepHiP S lay pl (gatherFast S.I lay V L) dL shift act.1 act.2 0 S.I.P r
    sweepLP S lay pl V shift (L + 1) n r

/-- Copy the runs of a task buffer into the table `W` (whole runs, `copySlice`). -/
def placeP (pl : RunPlan) (buf W : ByteArray) : ByteArray :=
  (List.range pl.len.size).foldl (fun W s =>
    let n := pl.len.getD s 0
    if n == 0 then W else buf.copySlice (4 * pl.off.getD s 0) W (4 * pl.start.getD s 0) (4 * n)) W

/-- One sweep with one task per plan: each task writes into one buffer of exactly `4 total` bytes
(no `ByteArray.push`), then the runs are copied into a new table. New table, smallest new value,
flag. -/
def sweepParP (S : SInst) (lay : Layout) (plans : List (Nat × Nat × RunPlan)) (V : ByteArray)
    (shift : Nat) : ByteArray × Nat × Bool :=
  let tasks := plans.map fun p =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepLP S lay p.2.2 V shift p.1 (p.2.1 - p.1) (zeroBytes (4 * p.2.2.total), 2 ^ 40, p.2.2.ok)
  let res := tasks.map Task.get
  let W := (plans.zip res).foldl (fun W pr => placeP pr.1.2.2 pr.2.1 W) (zeroBytes (4 * lay.size))
  (W, res.foldl (fun mn r => if r.2.1 < mn then r.2.1 else mn) (2 ^ 40), res.all fun r => r.2.2)

/-- `k` sweeps from the stored table `V` with the shift `shift`: table, shift of the next sweep
(the smallest entry of the last sweep), flag. -/
def iterGoP (S : SInst) (lay : Layout) (plans : List (Nat × Nat × RunPlan)) :
    Nat → ByteArray → Nat → Bool → ByteArray × Nat × Bool
  | 0, V, shift, ok => (V, shift, ok)
  | k + 1, V, shift, ok =>
    let r := sweepParP S lay plans V shift
    iterGoP S lay plans k r.1 r.2.1 (ok && r.2.2)

/-- **Value iteration on the stored states** (production form, task L1): `sweeps` sweeps from the
zero table in `T` tasks with the phase-1 rule `newVal`. Returns the stored table and the flag
"the plans cover the stored table and every value landed in its run". -/
def iterateU (S : SInst) (lay : Layout) (sweeps T : Nat) : ByteArray × Bool :=
  let plans := plansOf S lay T
  let r := iterGoP S lay plans sweeps (zeroBytes (4 * lay.size)) 0 (plansOk S.I.NL lay plans)
  (r.1, r.2.2)

/-- The largest residual over every state (the number of `residAllU`), in `T` tasks: the
diagnostic from which `gNum` is chosen. -/
def residParU (S : SInst) (lay : Layout) (Vst : ByteArray) (T : Nat) : Nat :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      residLU S lay Vst (chunkLo S.I.NL T t) (chunkHi S.I.NL T t - chunkLo S.I.NL T t) 0
  tasks.foldl (fun mx t => max mx t.get) 0

/-- **The phase-2 check**: value iteration on the stored states, then the check of every state of
the full table that the stored table stands for. -/
def certifyU2 (P : UInst) (lay : Layout) (sweeps tasks gNum : Nat) : Bool :=
  if setupSOk P then
    let S := setupSInst P
    checkParU S lay (iterateU S lay sweeps tasks).1 gNum tasks
  else false

end TSPCheck2.Upper
