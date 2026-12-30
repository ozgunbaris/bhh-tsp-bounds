/-
Lookahead package (task B1, 16 December 2026), checker module 5 of 5: the instances. Core Lean only.

* `instY`, `layY`: the 6 x 10 run `bhh-p1-6x10` of 11 and 12 December 2026 (log
  `explore3/P1_lookahead/engine_v2/results_cluster/bhh-p1-6x10_62db033a_stdout.txt`): `run_rs.py --rule late
  --w 5 --h2 5.25 --sub 6 --tail 16 --spur --spos 2 --emax 1 --ke 2 --c0 0.1 --step 0.01 --K 256 --dtype f4
  --tol 1e-8 --verify both --Ng 6 --Ny 10 --LY 2 --r 2 --subspan 24,24,12,8,6 --tailspan 48,48,24,16,16`,
  g_verified 0.8303360210786971. The base instance is lean2's `instU2` (window 5, late-decision automaton
  with the spur of `d = 2`, h the double nearest √5.25, 6 x 10 classes, m = 6, T = 16, E = 1, k_e = 2,
  256 thresholds 1/10 + j/100, scale 10^8); `--LY 2` is `nLY = 2`, `--r 2` is `r = 2`, the span pairs
  are `finerSubs`. The layout is lean2's `layU2` (lumping and reflection) with two lookahead cells.
* `inst3x4Y`, `lay3x4Y`: the CI instance, every parameter of `instY` except the grid 3 x 4 (lean2's
  `inst3x4U2`, `lay3x4U2`); the engine_v2 value of this design on 3 x 4 is 0.8480228441018608
  (`logs/run_fin_S1_3x4.out` of engine_v2).
* `inst3x4Triv`, `lay3x4Triv`: the trivial schedule on lean2's CI instance (`nLY = 1`, `r = 1`, the
  pair (6, 16) for every span), which must reproduce lean2's table and its residual 85296646.
-/
import TSPCheck3.Upper.SweepY
import TSPCheck2.Upper.Inst

namespace TSPCheck3.Upper

open TSPCheck.Upper TSPCheck2.Upper

/-- The sub-class pairs `(m_k, T_k)` of the finer cost bound, spans 1 to 5 (engine_v2
`rs_classes.FINER_SUB = (24, 24, 12, 8, 6)`, `FINER_TAIL = (48, 48, 24, 16, 16)`). -/
def finerSubs : List (Nat × Nat) := [(24, 48), (24, 48), (12, 24), (8, 16), (6, 16)]

/-- The pair (6, 16) of U2 for every span. -/
def u2Subs : List (Nat × Nat) := [(6, 16), (6, 16), (6, 16), (6, 16), (6, 16)]

/-- **The 6 x 10 instance of the lookahead bound** (schedule S1 with the finer cost bound). -/
def instY : YInst := { base := instU2, nLY := 2, r := 2, subs := finerSubs }

/-- Its layout: lean2's `layU2` with two lookahead cells. -/
def layY : LayoutY := { lay := layU2, nLY := 2 }

/-- The CI instance: `instY` on the grid 3 x 4. -/
def inst3x4Y : YInst := { base := inst3x4U2, nLY := 2, r := 2, subs := finerSubs }

/-- The layout of the CI instance. -/
def lay3x4Y : LayoutY := { lay := lay3x4U2, nLY := 2 }

/-- The pilot instance of the cluster: `instY` on the grid 4 x 6 (lean2's `inst4x6U2`, `lay4x6U2`);
the engine_v2 value of this design on 4 x 6 is 0.8370494273982471. -/
def inst4x6Y : YInst := { base := inst4x6U2, nLY := 2, r := 2, subs := finerSubs }

/-- The layout of the pilot instance. -/
def lay4x6Y : LayoutY := { lay := lay4x6U2, nLY := 2 }

/-- The trivial schedule on lean2's CI instance. -/
def inst3x4Triv : YInst := { base := inst3x4U2, nLY := 1, r := 1, subs := u2Subs }

/-- Its layout: lean2's `lay3x4U2` with one lookahead cell. -/
def lay3x4Triv : LayoutY := { lay := lay3x4U2, nLY := 1 }

end TSPCheck3.Upper
