/-
Phase-2 checker for stored tables (U2), module 4 of 4: the small test instances 2 x 4 and 3 x 4
and the test helpers (task S0, 8 December 2026). No proof reads this file.
Sources: `instSmall` is the function `inst` of `lean_plan/proto/U2Test.lean` (renamed, because
the library namespace holds it); `instH525` is copied from `proto/T6T8.lean`; `inst2x4` and
`lay2x4` from `proto/ShardSmall.lean`; `inst3x4` and `lay3x4` are the 3 x 4 instance of
`proto/U2Test34.lean` in the same form. The helpers `expandU`, `diffCount`, `storedCount`,
`layoutBijective` are copied from `proto/U2Proto.lean`, `randTable` and `sumMismatches` from
`proto/U2Test.lean`, `gatherMismatch` from `proto/U2TestF2.lean`.
Task L1 (8 December 2026) added the medium grids `inst4x6U2`, `inst5x6U2` of the cluster tests,
which take every parameter of the U2 instance `instU2` (`TSPCheck2/Upper/InstU2.lean`, written by
task L2) except the grid, the theorem `instU2_h_nearest`, and the test helpers `choicesFor` and
`cfgMismatch` of the production sweeps. Task L3 (8 December 2026) added the CI instance
`inst3x4U2`, `lay3x4U2` of the default build.
-/
import TSPCheck2.Upper.Sweep
import TSPCheck2.Upper.InstU2

namespace TSPCheck2.Upper

open TSPCheck.Upper

/-! ## Small instances (h the double nearest √5 unless stated; window 5, spurs d = 2, E = 1,
ke = 2, 256 thresholds, scale 10^8, as `inst08356`) -/

/-- `inst08356` with another grid and other sub-classes. -/
def instSmall (Ng Ny m T : Nat) : UInst := { inst08356 with Ng := Ng, Ny := Ny, m := m, T := T }

/-- The same at h² = 5.25: `h = 5159521548050053 / 2^51`, the double nearest √5.25. -/
def instH525 (Ng Ny m T : Nat) : UInst :=
  { inst08356 with hNum := 5159521548050053, hExp := 51, Ng := Ng, Ny := Ny, m := m, T := T }

/-- 2 x 4, m = 3, T = 12 (the phase-1 sub-classes), and its layout with lumping and reflection. -/
def inst2x4 : UInst := { inst08356 with Ng := 2, Ny := 4, m := 3, T := 12 }
def lay2x4 : Layout := mkLayout lateAutTables5 2 4 true true

/-- 3 x 4, m = 6, T = 16 (the sub-classes of U2), and its layout with lumping and reflection. -/
def inst3x4 : UInst := { inst08356 with Ng := 3, Ny := 4, m := 6, T := 16 }
def lay3x4 : Layout := mkLayout lateAutTables5 3 4 true true

/-! ## Medium grids of the cluster tests (task L1): `instU2` with another grid -/

/-- The strip height of `instU2`, `h = hNum / 2^hExp`, is the double nearest `√5.25`: it is a
double of `[2, 4)` (`hExp = 51` and `2^52 ≤ hNum < 2^53`, where the doubles are spaced `2^-51`)
whose distance to `√5.25 = √21 / 2` is below half of that spacing, `|2 hNum - √21 · 2^51| < 1`,
that is `(2 hNum - 1)^2 < 21 · 2^102 < (2 hNum + 1)^2`. -/
theorem instU2_h_nearest : instU2.hExp = 51 ∧ 2 ^ 52 ≤ instU2.hNum ∧ instU2.hNum < 2 ^ 53 ∧
    (2 * instU2.hNum - 1) ^ 2 < 21 * 2 ^ 102 ∧ 21 * 2 ^ 102 < (2 * instU2.hNum + 1) ^ 2 := by
  decide

/-- `instU2` with `4 × 6` classes: 316,514,304 states, 58,995,795 stored entries. -/
def inst4x6U2 : UInst := { instU2 with Ng := 4, Ny := 6 }
def lay4x6U2 : Layout := mkLayout lateAutTables5 4 6 true true

/-- `instU2` with `5 × 6` classes: 772,740,000 states, 143,657,283 stored entries. -/
def inst5x6U2 : UInst := { instU2 with Ng := 5, Ny := 6 }
def lay5x6U2 : Layout := mkLayout lateAutTables5 5 6 true true

/-- The CI instance (task L3): `instU2` with `3 × 4` classes, 13,188,096 states, 2,687,234 stored
entries; it equals `instH525 3 4 6 16` of the tests T6 and T8. Its shard is
`TSPShardsSmall2/Upper/U2Small.lean`, its L form `TSPMainSmall2/Upper.lean`. -/
def inst3x4U2 : UInst := { instU2 with Ng := 3, Ny := 4 }
def lay3x4U2 : Layout := mkLayout lateAutTables5 3 4 true true

/-! ## Test helpers -/

/-- The full table of a stored table (index `c F + f`), for comparisons on small grids. -/
def expandU (S : SInst) (lay : Layout) (Vst : ByteArray) : ByteArray :=
  (List.range S.I.NC).foldl (fun W c =>
    let dg := (decodeList c S.I.rad).toArray
    (List.range S.I.F).foldl (fun W f => wr32 W (c * S.I.F + f) (rd32 Vst (lpos lay dg f))) W)
    (zeroBytes (4 * (S.I.NC * S.I.F)))

/-- Number of differing 32-bit entries of two tables of `n` entries. -/
def diffCount (A B : ByteArray) (n : Nat) : Nat :=
  (List.range n).foldl (fun s i => if rd32 A i == rd32 B i then s else s + 1) 0

/-- Number of stored states found by enumeration (for the layout test). -/
def storedCount (S : SInst) (lay : Layout) : Nat :=
  (List.range S.I.NC).foldl (fun s c =>
    let dg := (decodeList c S.I.rad).toArray
    s + ((List.range S.I.F).filter fun f => storedAt lay dg f).length) 0

/-- The stored states hit every stored position exactly once (bijection test). -/
def layoutBijective (S : SInst) (lay : Layout) : Bool :=
  let hits := (List.range S.I.NC).foldl (fun (h : Array Nat) c =>
    let dg := (decodeList c S.I.rad).toArray
    (List.range S.I.F).foldl (fun h f =>
      if storedAt lay dg f then h.modify (lpos lay dg f) (· + 1) else h) h)
    (Array.replicate lay.size 0)
  hits.all (· == 1)

/-- A pseudo-random table of `n` entries below `bound` (linear congruential generator). -/
def randTable (n bound seed : Nat) : ByteArray :=
  ((List.range n).foldl (fun (p : ByteArray × Nat) i =>
    let x := (p.2 * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    (wr32 p.1 i ((x / 2 ^ 33) % bound), x)) (zeroBytes (4 * n), seed)).1

/-- Number of states (c, f) where the sum of the gathered evaluation differs from the phase-1
`stateSumS` on the expanded full table `Vf`. -/
def sumMismatches (S : SInst) (lay : Layout) (Vst Vf : ByteArray) : Nat :=
  (List.range S.I.NL).foldl (fun cnt L =>
    let Vn := gatherNext S.I lay Vst L
    (List.range S.I.P).foldl (fun cnt hi =>
      let c := hi * S.I.NL + L
      let cfU := { prepCfg S.I c with L := 0 }
      let cf1 := prepCfg S.I c
      let rc := rowsOfCfg S c
      (List.range S.I.F).foldl (fun cnt f =>
        if stateSumS S cfU rc Vn f == stateSumS S cf1 rc Vf f then cnt else cnt + 1) cnt) cnt) 0

def gatherMismatch (I : Inst) (lay : Layout) (V : ByteArray) : Nat :=
  (List.range I.NL).foldl (fun cnt L =>
    let A := gatherNext I lay V L
    let B := gatherFast I lay V L
    cnt + diffCount A B (I.P * I.F)) 0

/-- The choices whose window cost `cfgLite` computes for the states `fs` (as `cwFor`). -/
def choicesFor (S : SInst) (fs : List Nat) : List Nat :=
  fs.foldl (fun acc f =>
    let I := S.I
    let lo := I.chPtr.getD f 0
    let t := S.spur.getD f I.F
    let acc := List.range' lo (max (I.chPtr.getD (f + 1) 0 - lo) 1) ++ acc
    if t < I.F then
      let lt := I.chPtr.getD t 0
      List.range' lt (max (I.chPtr.getD (t + 1) 0 - lt) 1) ++ acc
    else acc) []

/-- Low group `L` (test of the production sweeps' data, every `hi`): the digits `digitsHi` against
`decodeList`, the spur rows against `rowsOfCfg`, and `cfgLite` against `{ prepCfg I c with L := 0 }`
(`rows` in full, `cw` at the choices of `choicesFor`); and, at every stored state `f` of the
configuration, `stateSumS` with `cfgLite` against `stateSumS` with `prepCfg` on the gathered block
`gatherFast … L` of the stored table `V`. Returns (configurations differing, configurations,
states differing, states, window costs compared). -/
def cfgMismatchL (S : SInst) (lay : Layout) (V : ByteArray) (L : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let I := S.I
  let dL := digitsL I L
  let act := activeL lay dL
  let Vn := gatherFast I lay V L
  (List.range I.P).foldl (fun (acc : Nat × Nat × Nat × Nat × Nat) hi =>
    let fs := actAt lay I.Ng I.Ny hi act.1 act.2
    let dg := digitsHi I.Ng dL hi
    let c := hi * I.NL + L
    let ref := { prepCfg I c with L := 0 }
    let lite := cfgLite S dg fs
    let rc := (Array.range I.Ng).map fun a => rowOfDigits I.Ng I.Ny S.ke dg a
    let qs := choicesFor S fs
    let same := lite.rows == ref.rows && lite.cw.size == ref.cw.size && lite.L == 0 &&
      qs.all (fun q => lite.cw.getD q 0 == ref.cw.getD q 0) &&
      dg == (decodeList c I.rad).toArray && rc == rowsOfCfg S c
    let bad := fs.foldl (fun n f =>
      if stateSumS S lite rc Vn f == stateSumS S ref rc Vn f then n else n + 1) 0
    (acc.1 + (if same then 0 else 1), acc.2.1 + 1, acc.2.2.1 + bad, acc.2.2.2.1 + fs.length,
      acc.2.2.2.2 + qs.length)) (0, 0, 0, 0, 0)

/-- `cfgMismatchL` summed over the low groups `L, …, L + n - 1`. -/
def cfgMismatch (S : SInst) (lay : Layout) (V : ByteArray) (L n : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (List.range' L n).foldl (fun acc L =>
    let r := cfgMismatchL S lay V L
    (acc.1 + r.1, acc.2.1 + r.2.1, acc.2.2.1 + r.2.2.1, acc.2.2.2.1 + r.2.2.2.1,
      acc.2.2.2.2 + r.2.2.2.2)) (0, 0, 0, 0, 0)

end TSPCheck2.Upper
