/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPMainSmallL2.ClaimCI
import TSPMainSmallL2.WCCI

/-!
# Axiom audit of the stage-S4 CI instances

`ciClaim` (claim term, `RECORD_S4_claimloop.md`) and `ciWC` (group term W_C, `RECORD_S4_wc.md`) rest on
the three standard axioms and on the `native_decide` axioms of their own two shards each.
-/

/-- info: 'TSPMainSmallL2.ciClaim' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsL2.ClaimCI.s0._native.native_decide.ax_1_1,
TSPShardsL2.ClaimCI.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMainSmallL2.ciClaim

/-- info: 'TSPMainSmallL2.ciWC' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsL2.WCCI.s0._native.native_decide.ax_1_1,
TSPShardsL2.WCCI.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMainSmallL2.ciWC
