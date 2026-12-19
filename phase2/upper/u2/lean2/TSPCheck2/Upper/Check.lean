/-
Phase-2 checker for stored tables (U2), module 2 of 4: the gathered next-state block and the
check of every state of the full table. Split from `lean_plan/proto/U2Proto.lean` (task B5
prototype, 7 December 2026) in task S0 (8 December 2026): the definitions are copied verbatim.
Core Lean only.

* `checkParU` checks the phase-1 inequality at EVERY state (c, f) of the full table, c < NC, f < F.
  It reuses the phase-1 hot loop `stateSumS` unchanged: the next-state values of the low group `L`
  are gathered into a block `Vn` of `P * F` entries (index `ab * F + t`), and `stateSumS` is called
  with `{ prepCfg S.I c with L := 0 }`, so that it reads `Vn` at `(0 * P + ab) * F + t`.
  No property of the layout is needed for soundness: any layout defines some full table.
Every definition of this file is frozen (FROZEN.md).
-/
import TSPCheck2.Upper.Layout

namespace TSPCheck2.Upper

open TSPCheck.Upper

/-! ## Gathered next-state block -/

def gatherT (lay : Layout) (Vst : ByteArray) (F ab : Nat) (dg : Array Nat) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | t, n + 1, buf => gatherT lay Vst F ab dg (t + 1) n (wr32 buf (ab * F + t) (rd32 Vst (lpos lay dg t)))

def gatherAB (lay : Layout) (Vst : ByteArray) (rad : List Nat) (L P F : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | ab, n + 1, buf =>
    gatherAB lay Vst rad L P F (ab + 1) n
      (gatherT lay Vst F ab (decodeList (L * P + ab) rad).toArray 0 F buf)

/-- `Vn[ab F + t] = Vfull(t, L P + ab)`. -/
def gatherNext (I : Inst) (lay : Layout) (Vst : ByteArray) (L : Nat) : ByteArray :=
  gatherAB lay Vst I.rad L I.P I.F 0 I.P (zeroBytes (4 * (I.P * I.F)))

/-! ## The check of every state of the full table -/

def checkFU (S : SInst) (lay : Layout) (cf : Cfg) (rc : Array Nat) (Vn Vst : ByteArray)
    (dg : Array Nat) (G : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | f, n + 1 =>
    decide (stateSumS S cf rc Vn f ≤ S.I.P * (rd32 Vst (lpos lay dg f) + G)) &&
      checkFU S lay cf rc Vn Vst dg G (f + 1) n

def checkCfgU (S : SInst) (lay : Layout) (Vn Vst : ByteArray) (G c : Nat) : Bool :=
  checkFU S lay { prepCfg S.I c with L := 0 } (rowsOfCfg S c) Vn Vst
    (decodeList c S.I.rad).toArray G 0 S.I.F

def checkHiU (S : SInst) (lay : Layout) (Vn Vst : ByteArray) (G L : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | hi, n + 1 => checkCfgU S lay Vn Vst G (hi * S.I.NL + L) && checkHiU S lay Vn Vst G L (hi + 1) n

def checkLU (S : SInst) (lay : Layout) (Vst : ByteArray) (G : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | L, n + 1 =>
    checkHiU S lay (gatherNext S.I lay Vst L) Vst G L 0 S.I.P && checkLU S lay Vst G (L + 1) n

def checkParU (S : SInst) (lay : Layout) (Vst : ByteArray) (G T : Nat) : Bool :=
  let T := max T 1
  let tasks := (List.range T).map fun t =>
    Task.spawn (prio := .dedicated) fun _ =>
      checkLU S lay Vst G (chunkLo S.I.NL T t) (chunkHi S.I.NL T t - chunkLo S.I.NL T t)
  tasks.all Task.get

/-! ## Diagnostics: the largest residual over every state (phase-1 `residAllS` on `Vfull`) -/

def residFU (S : SInst) (lay : Layout) (cf : Cfg) (rc : Array Nat) (Vn Vst : ByteArray)
    (dg : Array Nat) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | f, n + 1, mx =>
    let s := stateSumS S cf rc Vn f
    let pv := S.I.P * rd32 Vst (lpos lay dg f)
    let r := if s ≤ pv then 0 else (s - pv + S.I.P - 1) / S.I.P
    residFU S lay cf rc Vn Vst dg (f + 1) n (if r > mx then r else mx)

def residLU (S : SInst) (lay : Layout) (Vst : ByteArray) : Nat → Nat → Nat → Nat
  | _, 0, mx => mx
  | L, n + 1, mx =>
    let Vn := gatherNext S.I lay Vst L
    let mx := (List.range S.I.P).foldl (fun mx hi =>
      let c := hi * S.I.NL + L
      residFU S lay { prepCfg S.I c with L := 0 } (rowsOfCfg S c) Vn Vst
        (decodeList c S.I.rad).toArray 0 S.I.F mx) mx
    residLU S lay Vst (L + 1) n mx

def residAllU (S : SInst) (lay : Layout) (Vst : ByteArray) : Nat := residLU S lay Vst 0 S.I.NL 0

end TSPCheck2.Upper
