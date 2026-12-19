import TSPMainSmall2.Upper

/-!
# Axiom audit of the CI instance of the U2 check

Task L3 (8 December 2026), in the form of the phase-1 `TSPAudit/MainSmall.lean`; written by
`scripts/gen_u2_targets.py` from the template of the U2 audit `TSPMain2/Audit.lean`.
`#guard_msgs in #print axioms` of the eventual, L and limit forms of the CI instance, of its two
shard theorems and of its bridge. The bounds list `propext`, `Classical.choice`, `Quot.sound` and
the one axiom `<shard>._native.native_decide.ax_1_1` that Lean 4.36 creates for the `native_decide`
of the shard, as the phase-1 main theorems with shards do; the bridge lists the three standard
axioms only. The axioms of the soundness theorems of task L2 are fixed by
`TSPConstant2/Upper/Audit.lean`. A default target.
-/

/-- info: 'TSPMain2.expectedTourLength_le_3x4U2' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall2.Upper.certifyU2_3x4U2._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain2.expectedTourLength_le_3x4U2

/-- info: 'TSPMain2.upper_3x4U2' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall2.Upper.certifyU2_3x4U2._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain2.upper_3x4U2

/-- info: 'TSPMain2.limit_le_3x4U2' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall2.Upper.certifyU2_3x4U2._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain2.limit_le_3x4U2

/-- info: 'TSPShardsSmall2.Upper.certifyU2_3x4U2' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall2.Upper.certifyU2_3x4U2._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall2.Upper.certifyU2_3x4U2

/-- info: 'TSPShardsSmall2.Upper.certifyU2_3x4U2_below' depends on axioms: [propext,
Classical.choice, Quot.sound, TSPShardsSmall2.Upper.certifyU2_3x4U2_below._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall2.Upper.certifyU2_3x4U2_below

/-- info: 'TSPMain2.represents_3x4U2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain2.represents_3x4U2
