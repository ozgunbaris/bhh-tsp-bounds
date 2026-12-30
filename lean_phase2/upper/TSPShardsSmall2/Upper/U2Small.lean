import TSPCheck2.Upper.Inst

/-!
# Shard of the CI instance 3 x 4 of the U2 check

Task L3 (8 December 2026), test T7 of `lean_plan/LEAN_PLAN.md` Section 10: one `native_decide` of
the U2 check `TSPCheck2.Upper.certifyU2` for `TSPCheck2.Upper.inst3x4U2` (every parameter of the
6 x 10 instance `instU2` except the grid: `h` the double nearest `√5.25`, `3 × 4` classes,
`m = 6`, `T = 16`, spurs `d = 2`, `E = 1`, `k_e = 2`, 256 thresholds, scale `10^8`; 13,188,096
states, 2,687,234 stored entries), lumping and reflection, 30 sweeps in 2 tasks, at the Lean
residual `85296646` (tests T6 and T8, `logs/L1_T6T8.log`), and a control one unit below, where the
check fails. Imports only the checker; the default build elaborates it (about 1.5 minutes per
theorem on the Mac, `logs/L3_ci_build.log`).
-/

namespace TSPShardsSmall2.Upper

/-- The U2 check of the CI instance passes with the bound `0.85296646`. -/
theorem certifyU2_3x4U2 :
    TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.inst3x4U2 TSPCheck2.Upper.lay3x4U2 30 2 85296646 =
      true := by
  native_decide

/-- Control: one unit below the residual the check fails. -/
theorem certifyU2_3x4U2_below :
    TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.inst3x4U2 TSPCheck2.Upper.lay3x4U2 30 2 85296645 =
      false := by
  native_decide

end TSPShardsSmall2.Upper
