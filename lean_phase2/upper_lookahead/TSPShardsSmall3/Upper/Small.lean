import TSPCheck3.Upper.InstY

/-!
# Shard of the CI instance 3 x 4 of the lookahead check

Task B1 (16 December 2026): one `native_decide` of the check `TSPCheck3.Upper.certifyY` for the CI
instance `inst3x4Y` (every parameter of the 6 x 10 instance `instY` except the grid: h the double
nearest √5.25, 3 × 4 classes, two lookahead cells, two fine cells of the leaving height, the
sub-class pairs (24, 48), (24, 48), (12, 24), (8, 16), (6, 16) of spans 1 to 5, spurs d = 2, E = 1,
k_e = 2, 256 thresholds, scale 10^8; 26,376,192 states, 5,374,468 stored entries), 30 sweeps in 2
tasks, at the Lean residual 84802220 (test T2, `logs/T2_s1_3x4.log`; the engine_v2 value of the
same design is 0.8480228441018608), and a control one unit below, where the check fails.
-/

namespace TSPShardsSmall3.Upper

/-- The lookahead check of the CI instance passes with the bound `0.84802220`. -/
theorem certifyY_3x4 :
    TSPCheck3.Upper.certifyY TSPCheck3.Upper.inst3x4Y TSPCheck3.Upper.lay3x4Y 30 2 84802220 = true := by
  native_decide

/-- Control: one unit below the residual the check fails. -/
theorem certifyY_3x4_below :
    TSPCheck3.Upper.certifyY TSPCheck3.Upper.inst3x4Y TSPCheck3.Upper.lay3x4Y 30 2 84802219 = false := by
  native_decide

end TSPShardsSmall3.Upper
