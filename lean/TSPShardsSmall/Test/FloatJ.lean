/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Test.FloatJ

/-!
# Test that `native_decide` runs precompiled code

The acceptance test of WP0 (BLUEPRINT.md Section 7.2): `10^5` cells of the J grid with index 17 in
`Float` with directed rounding. With the precompiled library `TSPCheck` the build of this file takes
about 1 s (`bench_lower.md:125`: 1.0 s); with the routines in the interpreter it takes about 37 s.
The bound `79322.3` is the bound of the `10^6`-cell test of the benchmark, so it holds with a wide
margin; the time is the point of the test. The theorem is used by no proof.
-/

/-- `10^5` J cells in `Float` are each at most `1` and sum to at most `79322.3`. -/
theorem TSPCheck.Test.FloatJ.check_100000 :
    TSPCheck.Test.FloatJ.jCheckF 17 100000 12345 79322.3 = true := by
  native_decide
