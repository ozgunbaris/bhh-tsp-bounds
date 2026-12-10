/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.Spur

/-!
# Shard of Theorem 9.1(b)

Owned by WP-U6b (BLUEPRINT.md Sections 2.3, 2.5 and 7.2; FEASIBILITY.md Section 3 item 2): one
`native_decide` of the check with spurs for `TSPCheck.Upper.inst08356` (window 5, `6 × 8`, `h` the
double nearest `√5`, 6,752,305,152 states, logged `0.8355996`), 30 sweeps in 12 tasks (the 12
logical CPUs of the cluster node mlds-deepdish2), bound `83560000 / 10^8 = 0.8356`. Not built by
the packages: three tables of 27.0 GB each (81 GB) and about 37 CPU-hours; the orchestrator runs
it on the cluster.
-/

namespace TSPShards.Upper

/-- The check with spurs of Theorem 9.1(b) passes with the bound `0.8356`. -/
theorem certifySpur_08356 :
    TSPCheck.Upper.certifySpur TSPCheck.Upper.inst08356 30 12 83560000 = true := by
  native_decide

end TSPShards.Upper
