/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPMainSmall

/-!
# Axiom audit of the L forms of the CI instances

Owned by WP-N10 (BLUEPRINT.md Sections 4.2 and 7.1, check A3): `#guard_msgs in #print axioms` of
the L forms of `TSPMainSmall` and their eventual forms, which list `propext`, `Classical.choice`,
`Quot.sound` and one axiom `<theorem>._native.native_decide.ax_1_1` per shard. The block between
the markers `gen_shards ci064` is written by `scripts/gen_shards.py` from the shard names of the CI
instance of milestone M1 (`TSPMain.expectedTourLength_ge_064`, `TSPMain.lower_064`). The lines of
`TSPMain.upper_08544` and its eventual form belong to WP-U5 (`TSPAudit/WP_U5.lean`), whose proof
still depends on an unproved statement of WP-U4.
-/

-- BEGIN gen_shards ci064 audit
/-- info: 'TSPMain.expectedTourLength_ge_064' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.expectedTourLength_ge_064

/-- info: 'TSPMain.lower_064' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.lower_064
-- END gen_shards ci064 audit

-- BEGIN gen_shards ci0653 audit
/-- info: 'TSPConstant.WP_N10c.ci0653_eventually' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.Ah6.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T2h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T3h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.TFa.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Wn10.s0._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.ci0653_eventually

/-- info: 'TSPConstant.WP_N10c.ci0653_lower' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.Ah6.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T2h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T3h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.TFa.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Wn10.s0._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.ci0653_lower
-- END gen_shards ci0653 audit
