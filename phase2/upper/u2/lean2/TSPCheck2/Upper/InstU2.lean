/-
Phase-2 checker for stored tables (U2): the 6 x 10 instance of the U2 bound (task L2,
8 December 2026). Core Lean only. `TSPConstant2.represents_U2` (`TSPConstant2/Upper/InstU2.lean`)
proves that `instU2` describes the mathematical problem `TSPConstant2.u2Problem`; the shard of the
U2 bound evaluates `certifyU2 instU2 layU2 …`.

Parameters (the Python run `run_ub.py --rule late --w 5 --h2 5.25 --Ng 6 --Ny 10 --sub 6 --tail 16
--spur --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256`, log
`../results_cluster/bhh-u2-6x10_c4a4472f_stdout.txt`): window 5 with the late-decision automaton
and the spur of the designated vertex `d = 2` (`lateAutTables5`, as `inst08356`); `h` the double
nearest `√5.25`, `5159521548050053 / 2^51 = 2.29128784747792`; `6 × 10` classes; `m = 6`
sub-classes per class and `T = 16` sub-classes of the last gap class; `E = 1` extension piece;
`k_e = 2`; the 256 thresholds `θ_j = 1/10 + j/100`, `j = 1, …, 256`; scale `10^8`.
`layU2` is the layout with lumping and reflection (no proof reads it: every layout defines some
full table, LEAN_PLAN.md Section 2).
-/
import TSPCheck2.Upper.Layout

namespace TSPCheck2.Upper

open TSPCheck.Upper

/-- The instance of the U2 bound: `inst08356` with `h` the double nearest `√5.25`, `6 × 10`
classes and the sub-classes `m = 6`, `T = 16` (20,606,400,000 states). -/
def instU2 : UInst where
  aut := lateAutTables5
  hNum := 5159521548050053
  hExp := 51
  Ng := 6
  Ny := 10
  m := 6
  T := 16
  d := 2
  E := 1
  ke := 2
  Ntheta := 256
  theta0 := 1 / 10
  thetaStep := 1 / 100
  scaleExp := 8

/-- The layout of the stored table of `instU2` with lumping and reflection. -/
def layU2 : Layout := mkLayout lateAutTables5 6 10 true true

end TSPCheck2.Upper
