/-
Task L3 (8 December 2026): the diagnostic run of the cluster tests T10 and T11 of
`lean_plan/LEAN_PLAN.md` Section 10, in the form of `tests/L1_4x6.lean`. For an instance and a layout
it runs the production sweeps of `iterateU` one at a time (`plansOf`, `iterGoP` from
`TSPCheck2/Upper/Sweep.lean`, the code that `certifyU2` runs) and prints, after every sweep, the
largest stored entry (T10: it must stay below the 32-bit limit 4,294,967,295) and, from sweep
`residFrom` on, the largest residual over every state of the full table (`residParU`, the number of
the frozen `residAllU`; T11: the residual against the number of sweeps). At the end it runs the
frozen check `checkParU` at the last residual and one unit below (true, then false). Every line
starts with `DIAG` and is flushed at once, so a cluster log keeps the lines of an interrupted run.
Core Lean; no proof reads this file. The program `u2diag` (`U2Diag.lean`) calls `diagRun`.
-/
import TSPCheck2.Upper.Inst

namespace TSPDiag2.Upper

open TSPCheck.Upper TSPCheck2.Upper

/-- Milliseconds between two readings of `IO.monoNanosNow`. -/
def ms (t0 t1 : Nat) : Nat := (t1 - t0) / 1000000

/-- Print one line and flush standard output. -/
def say (s : String) : IO Unit := do
  IO.println s!"DIAG {s}"
  (← IO.getStdout).flush

/-- The diagnostic run: `sweeps` production sweeps from the zero table in `tasks` tasks; after
every sweep the largest stored entry, from sweep `residFrom` on also the residual over every state;
then `checkParU` at the last residual `g` and at `g - 1`. -/
def diagRun (P : UInst) (lay : Layout) (sweeps tasks residFrom : Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  say s!"instance {P.Ng}x{P.Ny}, h = {P.hNum}/2^{P.hExp}, m {P.m}, T {P.T}, d {P.d}, E {P.E}, ke {P.ke}, Ntheta {P.Ntheta}, scale 10^{P.scaleExp}; setupSOk {setupSOk P}; sweeps {sweeps}, tasks {tasks}, residuals from sweep {residFrom}"
  let S := setupSInst P
  let I := S.I
  say s!"F {I.F}, NC {I.NC}, full states {I.NC * I.F}, stored entries {lay.size}, lumped states {lumpedCount lay}"
  let t1 ← IO.monoNanosNow
  let plans := plansOf S lay tasks
  let ok0 := plansOk I.NL lay plans
  let t2 ← IO.monoNanosNow
  say s!"setup and cost table {ms t0 t1} ms; plans {ms t1 t2} ms, plans ok {ok0}, entries per task {plans.map (·.2.2.total)}"
  let mut V := zeroBytes (4 * lay.size)
  let mut sh := 0
  let mut ok := ok0
  let mut g := 0
  let mut tsw := 0
  let mut tres := 0
  for k in [1:sweeps + 1] do
    let ta ← IO.monoNanosNow
    let r := iterGoP S lay plans 1 V sh ok
    V := r.1
    sh := r.2.1
    ok := r.2.2
    let mx := maxEntryGo V 0 lay.size 0
    let tb ← IO.monoNanosNow
    tsw := tsw + (tb - ta)
    if k ≥ residFrom then
      g := residParU S lay V tasks
      let tc ← IO.monoNanosNow
      tres := tres + (tc - tb)
      say s!"sweep {k}: largest entry {mx}, next shift {sh}, flag {ok}, residual {g}; sweep {ms ta tb} ms, residual {ms tb tc} ms"
    else
      say s!"sweep {k}: largest entry {mx}, next shift {sh}, flag {ok}; sweep {ms ta tb} ms"
  let td ← IO.monoNanosNow
  let c := checkParU S lay V g tasks
  let te ← IO.monoNanosNow
  let cm := checkParU S lay V (g - 1) tasks
  let tf ← IO.monoNanosNow
  say s!"checkParU at the residual {g}: {c} ({ms td te} ms); at {g - 1}: {cm} ({ms te tf} ms)"
  say s!"totals: sweeps {tsw / 1000000} ms, residuals {tres / 1000000} ms, run {ms t0 tf} ms"

end TSPDiag2.Upper
