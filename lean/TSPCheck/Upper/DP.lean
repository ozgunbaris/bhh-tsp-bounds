/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.Par

/-!
# Value iteration and the check of the certificate inequality

Frozen checker signature (BLUEPRINT.md Sections 2.5 and 5.6), owned by WP-U5: `certify P sweeps
tasks gNum` runs `sweeps` passes of integer value iteration from the zero table, split into
`tasks` tasks, and then checks the certificate inequality (9.3) with the bound `gNum / 10^scaleExp`
at every state (`bench_upper.md:117-128`). Its meaning is fixed by
`TSPConstant.certOp_le_of_certify`. The loops of `TSPCheck/Upper/Par.lean` are total
(structural recursion on a counter) and follow the fast loops of
`bench_upper/BenchUpper/Fast.lean` (low group outside, dropped digits inside, one bounds test per
table read; BLUEPRINT.md Section 1.2, item 2), with `Nat` indices instead of `USize` and without
reordering the choices: 6.2 to 6.9 ns per candidate on one M5 thread (`lean_work/wp/WP-U5.md`),
against 3.9 ns for the fast loops. A shard proves
`TSPCheck.Upper.certify P sweeps tasks gNum = true` by `native_decide`.

The body handles the rules without spurs (`P.ke = 0`, Theorem 9.1(a)); for `P.ke > 0` it returns
`false`. With `ke = 0` no term of (9.3) uses a spur (`TSPConstant.SpurProblem.rowOf` is `none`), so
the check is (9.1) summed over the `N_g N_y` class pairs of probability `1/(N_g N_y)`, and every
entry of the table is a natural number, so the test `V ≥ 0` of BLUEPRINT.md Section 5.7 holds by
construction. The spur rows (`TSPCheck/Upper/Spur.lean`, WP-U6) need a branch of this body for
`ke > 0`.

* `newJOf`, `setupInst`, `setupOk`, `setup`: the data of `TSPCheck/Upper/Par.lean` from an
  instance, with the tests that the soundness proof needs (`w ≥ 2`, classes and sub-classes
  present, all logarithm enclosures valid, at most one edge of the new point per choice). The
  choice tables cover the indices below the largest entry of `chPtr`.
* `certify`: the frozen function.
* `inst08544`, `inst08437`: the instances of the milestone M5a (BLUEPRINT.md Section 7.2, row
  WP-U5).
-/

namespace TSPCheck.Upper

/-- The other end `j` of the first edge `(0, j)` of a list of pairs, `0` if there is none. -/
def newJOf (ps : List (Nat × Nat)) : Nat :=
  match ps.filter (fun p => p.1 = 0) with
  | [] => 0
  | p :: _ => p.2

/-- The loop data of an instance (`TSPCheck/Upper/Par.lean`). The choice tables cover the indices
below the largest entry of `chPtr`. -/
def setupInst (P : UInst) : Inst :=
  let A := P.aut
  let w := A.w
  let Pp := P.Ng * P.Ny
  let NL := P.Ny * Pp ^ (w - 2)
  let nch := A.chPtr.foldl max 0
  let pairs := (Array.range nch).map fun q => pairsOf A q
  { w, F := A.nF, Ng := P.Ng, Ny := P.Ny, P := Pp, NL, NC := NL * Pp, nch
    chPtr := A.chPtr, chNext := A.chNext
    rowB := pairs.map fun ps => newJOf ps * Pp
    winC := pairs.map fun ps => (ps.filter (fun p => 1 ≤ p.1)).map fun p => p.1 * (w + 1) + p.2
    tbl := costTable (classData P) w P.Ng P.Ny P.m
    rad := radList P.Ng P.Ny w }

/-- The tests of the instance that the soundness proof needs: `w ≥ 2`, classes and sub-classes
present, all logarithm enclosures valid, at most one edge of the new point per choice. -/
def setupOk (P : UInst) : Bool :=
  let A := P.aut
  decide (2 ≤ A.w) && decide (0 < P.Ng) && decide (0 < P.Ny) && decide (0 < P.m) &&
    (classData P).ok &&
    (Array.range (A.chPtr.foldl max 0)).all fun q =>
      decide (((pairsOf A q).filter (fun p => p.1 = 0)).length ≤ 1)

/-- The loop data of an instance, or `none` if a test fails. -/
def setup (P : UInst) : Option Inst := if setupOk P then some (setupInst P) else none

/-- **The certificate check.** `true` only if value iteration from the zero table with `sweeps`
passes (in `tasks` tasks) yields a table `V` that satisfies (9.3) with the bound
`gNum / 10^P.scaleExp` at every state of `P`, and `V ≥ 0` when `P.ke > 0`. For `P.ke > 0` (spur
rows) the result is `false`. -/
def certify (P : UInst) (sweeps tasks gNum : Nat) : Bool :=
  if P.ke = 0 then
    match setup P with
    | some I => checkPar I (iterate I sweeps tasks) gNum tasks
    | none => false
  else false

/-! ## The instances of milestone M5a -/

/-- The CI instance (BLUEPRINT.md Section 7.2, row WP-U5; FEASIBILITY.md decision D8): window 4,
the late-decision automaton without spurs, `h` the double nearest `√5`, `4 × 6` classes, `m = 3`
and `T = 24` sub-classes, scale `10^7`; logged `0.8543848354913909`
(`PROJECT/upper/spur/logs/values.log:16`). The spur parameters are unused (`ke = 0`). -/
def inst08544 : UInst where
  aut := lateAutTables4NoSpur
  hNum := 629397181890197
  hExp := 48
  Ng := 4
  Ny := 6
  m := 3
  T := 24
  d := 2
  E := 1
  ke := 0
  Ntheta := 0
  theta0 := 1 / 10
  thetaStep := 1 / 100
  scaleExp := 7

/-- The instance of `upper_08437`: window 5, the late-decision automaton without spurs, `h` the
double nearest `√5`, `5 × 7` classes, `m = 3` and `T = 12` sub-classes, scale `10^7`; logged
`0.843691176966452` (`PROJECT/upper/cluster/results/bhh-ub-w5a_97e878d4_stdout.txt:11`). -/
def inst08437 : UInst where
  aut := lateAutTables5NoSpur
  hNum := 629397181890197
  hExp := 48
  Ng := 5
  Ny := 7
  m := 3
  T := 12
  d := 2
  E := 1
  ke := 0
  Ntheta := 0
  theta0 := 1 / 10
  thetaStep := 1 / 100
  scaleExp := 7

end TSPCheck.Upper
