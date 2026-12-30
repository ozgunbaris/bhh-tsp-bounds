/-
Lookahead package (task B1, 16 December 2026), checker module 4 of 5: integer value iteration on the
stored states and the check `certifyY`. Core Lean only.

The sweeps are lean2's production sweeps (`TSPCheck2/Upper/Sweep.lean`, task L1) with the state sum
of this package: the plans of the runs (`RunPlan`, `planChunk`), the task chunks balanced by the
number of candidates (`sweepBounds`), the stored states of a low group (`activeL`, `actAt`) and the
digits (`digitsL`, `digitsHi`) are lean2's functions on lean2's layout `ly.lay`, unchanged. Each
stored state of lean2's layout stands for the `nLY` stored states `(f, c, l)` of this layout, which
sit next to each other, so every run of a plan covers `nLY` times as many entries; the value of
`(f, c, l)` is phase-1 `newVal` of `stateSumY` with the divisor `K`. The next-state values come from
the gathered block `gatherNextY` of the check.

No proof reads the sweeps: an error in them gives some other table, which the check then rejects or
certifies as it is. Only the call of the check in `certifyY` is frozen (FROZEN.md).
-/
import TSPCheck3.Upper.CheckY
import TSPCheck2.Upper.Sweep

namespace TSPCheck3.Upper

open TSPCheck.Upper TSPCheck2.Upper

/-- New values of the states `(f, c, l)`, `l ∈ [l, l + n)`, written at `base + l'` (`l'` the stored
order of the lookahead cells), with the smallest new value. -/
def writeLs (D : YData) (cf : CfgY) (rc Vn : Array Nat) (f : Nat) (fl : Bool)
    (base shift : Nat) : Nat → Nat → ByteArray × Nat → ByteArray × Nat
  | _, 0, r => r
  | l, n + 1, (buf, mn) =>
    let v := newVal (stateSumY D cf rc Vn f l) D.K shift
    let pos := base + (if fl then D.nLY - 1 - l else l)
    writeLs D cf rc Vn f fl base shift (l + 1) n (wr32 buf pos v, if v < mn then v else mn)

/-- The stored states `fs` of the configuration with digits `dg`. -/
def sweepListPY (D : YData) (ly : LayoutY) (pl : RunPlan) (cf : CfgY) (rc Vn : Array Nat) (dg : Array Nat) (hi shift : Nat) :
    List Nat → ByteArray × Nat × Bool → ByteArray × Nat × Bool
  | [], r => r
  | f :: fs, (buf, mn, ok) =>
    let pos := lpos ly.lay dg f
    let s := slotOf ly.lay D.S.I.P f hi
    let st := pl.start.getD s 0
    let okc := decide (st ≤ pos) && decide (pos < st + pl.len.getD s 0)
    let r := if okc then
        writeLs D cf rc Vn f (flipAt ly.lay dg f) (D.nLY * (pl.off.getD s 0 + (pos - st))) shift
          0 D.nLY (buf, mn)
      else (buf, mn)
    sweepListPY D ly pl cf rc Vn dg hi shift fs (r.1, r.2, ok && okc)

/-- The configurations `hi NL + L` of one low group that hold a stored state. -/
def sweepHiPY (D : YData) (ly : LayoutY) (pl : RunPlan) (Vn : Array Nat) (dL : Array Nat)
    (shift : Nat) (a0 aW : List Nat) : Nat → Nat → ByteArray × Nat × Bool → ByteArray × Nat × Bool
  | _, 0, r => r
  | hi, n + 1, r =>
    let act := actAt ly.lay D.S.I.Ng D.S.I.Ny hi a0 aW
    let r := if act.isEmpty then r else
      let dg := digitsHi D.S.I.Ng dL hi
      let rc := (Array.range D.S.I.Ng).map fun a => rowOfDigits D.S.I.Ng D.S.I.Ny D.S.ke dg a
      sweepListPY D ly pl (prepCfgY D dg) rc Vn dg hi shift act r
    sweepHiPY D ly pl Vn dL shift a0 aW (hi + 1) n r

/-- The low groups `L, …, L + n - 1` of one task. -/
def sweepLPY (D : YData) (ly : LayoutY) (pl : RunPlan) (V : ByteArray) (shift : Nat) :
    Nat → Nat → ByteArray × Nat × Bool → ByteArray × Nat × Bool
  | _, 0, r => r
  | L, n + 1, r =>
    let dL := digitsL D.S.I L
    let act := activeL ly.lay dL
    let r := if act.1.isEmpty && act.2.isEmpty then r else
      sweepHiPY D ly pl (gatherNextY D.S.I ly V L) dL shift act.1 act.2 0 D.S.I.P r
    sweepLPY D ly pl V shift (L + 1) n r

/-- Copy the runs of a task buffer into the table `W` (`k` entries per stored state of lean2's
layout). -/
def placePY (k : Nat) (pl : RunPlan) (buf W : ByteArray) : ByteArray :=
  (List.range pl.len.size).foldl (fun W s =>
    let n := pl.len.getD s 0
    if n == 0 then W else
      buf.copySlice (4 * k * pl.off.getD s 0) W (4 * k * pl.start.getD s 0) (4 * k * n)) W

/-- One sweep with one task per plan: new table, smallest new value, flag. -/
def sweepParPY (D : YData) (ly : LayoutY) (plans : List (Nat × Nat × RunPlan)) (V : ByteArray)
    (shift : Nat) : ByteArray × Nat × Bool :=
  let tasks := plans.map fun p =>
    Task.spawn (prio := .dedicated) fun _ =>
      sweepLPY D ly p.2.2 V shift p.1 (p.2.1 - p.1)
        (zeroBytes (4 * (ly.nLY * p.2.2.total)), 2 ^ 40, p.2.2.ok)
  let res := tasks.map Task.get
  let W := (plans.zip res).foldl (fun W pr => placePY ly.nLY pr.1.2.2 pr.2.1 W)
    (zeroBytes (4 * ly.size))
  (W, res.foldl (fun mn r => if r.2.1 < mn then r.2.1 else mn) (2 ^ 40), res.all fun r => r.2.2)

/-- `k` sweeps from the stored table `V` with the shift `shift`. -/
def iterGoPY (D : YData) (ly : LayoutY) (plans : List (Nat × Nat × RunPlan)) :
    Nat → ByteArray → Nat → Bool → ByteArray × Nat × Bool
  | 0, V, shift, ok => (V, shift, ok)
  | k + 1, V, shift, ok =>
    let r := sweepParPY D ly plans V shift
    iterGoPY D ly plans k r.1 r.2.1 (ok && r.2.2)

/-- **Value iteration on the stored states**: `sweeps` sweeps from the zero table in `T` tasks.
Returns the stored table and the flag "the plans cover the stored table and every value landed in
its run". -/
def iterateY (D : YData) (ly : LayoutY) (sweeps T : Nat) : ByteArray × Bool :=
  let plans := plansOf D.S ly.lay T
  let r := iterGoPY D ly plans sweeps (zeroBytes (4 * ly.size)) 0 (plansOk D.S.I.NL ly.lay plans)
  (r.1, r.2.2)

/-- **The check of a revelation schedule of the S1 family**: value iteration on the stored states,
then the check of every state of the full table that the stored table stands for. -/
def certifyY (Y : YInst) (ly : LayoutY) (sweeps tasks gNum : Nat) : Bool :=
  if setupYOk Y then
    let D := setupY Y
    checkParY D ly (iterateY D ly sweeps tasks).1 gNum tasks
  else false

end TSPCheck3.Upper
