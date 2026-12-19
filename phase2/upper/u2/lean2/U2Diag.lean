/-
Task L3 (8 December 2026): the program `u2diag` of `lakefile.toml` (`lake build u2diag`, then
`.lake/build/bin/u2diag Ng Ny sweeps tasks residFrom`). It runs `TSPDiag2.Upper.diagRun` on
`instU2` with the grid `Ng × Ny` (every other parameter of the 6 x 10 instance: `h` the double
nearest `√5.25`, `m = 6`, `T = 16`, spurs, 256 thresholds, scale `10^8`) and the layout with
lumping and reflection, as `TSPCheck2.Upper.inst5x6U2`, `lay5x6U2` for `Ng = 5`, `Ny = 6`.
Cluster tests T10 and T11 (`L3_INTEGRATION.md`); output line by line on standard output.
-/
import TSPDiag2.Upper.Diag

open TSPCheck.Upper TSPCheck2.Upper

def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some ng, some ny, some sweeps, some tasks, some residFrom] =>
    let P : UInst := { instU2 with Ng := ng, Ny := ny }
    let lay := mkLayout lateAutTables5 ng ny true true
    TSPDiag2.Upper.diagRun P lay sweeps tasks residFrom
    return 0
  | _ =>
    IO.eprintln "usage: u2diag Ng Ny sweeps tasks residFrom"
    return 2
