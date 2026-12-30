/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPMainSmallL2.Lower

/-!
# Axiom audit of the CI instance `ci2_0653` (stage S0)

The eventual and L forms of `ci2_0653` rest on the eight phase-1 shards of `ci0650p` for J, T, T₂,
T₃ (`TSPShardsSmall.Lower.PB0650`) and the three standard axioms. In stage S0 they also listed
`sorryAx` from the term theorems of phase 2; since 17 December 2026 (stage S4, `RECORD_S4_claim.md`)
the three term theorems of `TSPConstantL2.Terms` are proved.
-/

/-- info: 'TSPMainSmallL2.ci2_0653_eventually' depends on axioms: [propext,
Classical.choice, Quot.sound, TSPShardsSmall.Lower.PB0650.J.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.J.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T2.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T2.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T3.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T3.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMainSmallL2.ci2_0653_eventually

/-- info: 'TSPMainSmallL2.ci2_0653_lower' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.PB0650.J.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.J.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T2.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T2.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T3.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.PB0650.T3.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMainSmallL2.ci2_0653_lower
