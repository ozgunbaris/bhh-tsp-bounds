/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.Spur

/-!
# Shard of the small spur instance

Owned by WP-U6b (BLUEPRINT.md Sections 2.3 and 7.2): one `native_decide` of the check with spurs
for `TSPCheck.Upper.inst08489` (window 4, `3 × 8`, `h` the double nearest `√5`, logged
`0.8488231504650444`), 30 sweeps in 4 tasks, bound `8489000 / 10^7`.
-/

namespace TSPShardsSmall.Upper

/-- The check with spurs of the small spur instance passes with the bound `0.8489`. -/
theorem certifySpur_08489 :
    TSPCheck.Upper.certifySpur TSPCheck.Upper.inst08489 30 4 8489000 = true := by
  native_decide

end TSPShardsSmall.Upper
