/-
Task L3 (8 December 2026): the shard of the cluster test T9 of `lean_plan/LEAN_PLAN.md` Section 10,
built with `/usr/bin/time -v lake build TSPDiag2.Upper.T9Shard5x6` on mlds-deepdish2 with 6 tasks
(peak memory and time of the shard form on a medium grid). The instance is `inst5x6U2` (every
parameter of the 6 x 10 instance except the grid; 772,740,000 states, 143,657,283 stored entries),
lumping and reflection, with the rule of `L1_CHECKER.md` Section 6 applied to 5 x 6: 36 sweeps (the
32 of the Python run plus 4) and the bound `83866229 / 10^8`, the Python value
`0.8386617163764767` (read: `../results_cluster/bhh-u2-test5x6_59046c4b_stdout.txt`) plus the margin
56.84 units of Option 1 of the 6 x 10 rule, rounded up. So the shard passes exactly when the Lean
residual of 5 x 6 lies at most 57 units above the Python value, the condition that Option 1 needs
at 6 x 10. Not a library module of the default build; no other module imports it.
-/
import TSPCheck2.Upper.Inst

namespace TSPDiag2.Upper

/-- T9: the U2 check of 5 x 6 passes at the Python value plus the Option 1 margin. -/
theorem certifyU2_5x6U2 :
    TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.inst5x6U2 TSPCheck2.Upper.lay5x6U2 36 6 83866229 =
      true := by
  native_decide

end TSPDiag2.Upper
