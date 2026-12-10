/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.DP

/-!
# Shard of the CI instance of milestone M5a

Owned by WP-U5 (BLUEPRINT.md Sections 2.3 and 7.2, row WP-U5): one `native_decide` of
`TSPCheck.Upper.certify` for `TSPCheck.Upper.inst08544` (window 4 without spurs, `4 × 6` classes,
`h` the double nearest `√5`, `m = 3`, `T = 24`, scale `10^7`): 30 sweeps of integer value
iteration from the zero table in 4 tasks, then the check of (9.3) at all 3,400,704 states with the
bound `8544000 / 10^7`. The residual of the table is `8543851 / 10^7` (`lean_work/wp/WP-U5.md`;
logged `0.8543848354913909`, `PROJECT/upper/spur/logs/values.log:16`). Measured on the Mac: about
25 s and 0.13 GB besides the `lean` process.
-/

/-- The CI certificate of milestone M5a passes. -/
theorem TSPShardsSmall.Upper.certify_08544 :
    TSPCheck.Upper.certify TSPCheck.Upper.inst08544 30 4 8544000 = true := by
  native_decide
