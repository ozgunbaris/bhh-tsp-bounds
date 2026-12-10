/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.DP

/-!
# Shard of the instance `0.8437` of milestone M5a

Owned by WP-U5 (BLUEPRINT.md Sections 2.3 and 7.2, row WP-U5; FEASIBILITY.md Section 1, row M5a):
one `native_decide` of `TSPCheck.Upper.certify` for `TSPCheck.Upper.inst08437` (window 5 without
spurs, `5 × 7` classes, `h` the double nearest `√5`, `m = 3`, `T = 12`, scale `10^7`): 32 sweeps
of integer value iteration from the zero table in 8 tasks, then the check of (9.3) at all
1,670,195,625 states with the bound `8437000 / 10^7` (logged `0.843691176966452` after 31 float
sweeps, `PROJECT/upper/cluster/results/bhh-ub-w5a_97e878d4_stdout.txt:11`).

**Not built by WP-U5.** Estimate from the scratch run of the same code on the grid `3 × 4`
(`lean_work/wp/WP-U5.md`): 6.2 ns per candidate on one M5 thread, 2.16·10^11 candidates per pass,
33 passes, about 12 CPU-hours; three tables of 6.7 GB each (input table, chunk buffers, new
table), about 20.4 GB in all. The orchestrator runs it alone (BLUEPRINT.md Section 6.1, item 5).
-/

/-- The certificate `0.8437` of milestone M5a passes. -/
theorem TSPShards.Upper.certify_08437 :
    TSPCheck.Upper.certify TSPCheck.Upper.inst08437 32 8 8437000 = true := by
  native_decide
