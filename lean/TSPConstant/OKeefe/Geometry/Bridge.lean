/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Pair

/-!
# The interface disk `cdisk` and O'Keefe's `disk`

The interface (BLUEPRINT.md Section 5.3) defines the closed disk `cdisk p r` as the set of points
at Euclidean distance at most `r` from `p`, so it is empty for `r < 0`. O'Keefe's
`BHHBounds.disk p r` is the set of points whose squared distance to `p` is at most `r ^ 2`, which
is the disk of radius `|r|`. For `0 ≤ r` the two sets are equal (`cdisk_eq_disk`), so O'Keefe's
area of a disk (`BHHBounds.Geometry.volume_disk`) and of the intersection of two disks
(`BHHBounds.Geometry.volume_disk_inter`) apply to `cdisk` with a nonnegative radius.
-/

namespace TSPConstant

open BHHBounds (Pt)

/-- For `0 ≤ r`, the interface disk `cdisk p r` is O'Keefe's closed disk `BHHBounds.disk p r`. -/
theorem cdisk_eq_disk (p : Pt) {r : ℝ} (hr : 0 ≤ r) : cdisk p r = BHHBounds.disk p r := by
  ext q
  exact BHHBounds.euclidDist_le_iff hr

end TSPConstant
