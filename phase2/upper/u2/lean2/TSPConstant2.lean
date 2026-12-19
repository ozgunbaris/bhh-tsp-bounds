import TSPConstant2.Upper.Bytes
import TSPConstant2.Upper.Gather
import TSPConstant2.Upper.CheckSpec
import TSPConstant2.Upper.BlockSound
import TSPConstant2.Upper.U2Sound
import TSPConstant2.Upper.InstU2
import TSPConstant2.Upper.Audit
import TSPConstant2.Upper.Guard

/-!
# Soundness of the U2 check (phase 2)

32-bit table lemmas and the gather lemma, the loop lemmas of the check, the general soundness
theorem `certOp_le_of_blockBound`, the U2 corollaries (eventual form, L form, limit form), the U2
problem with `represents_U2`, the axiom audit and the guard of task L2. A default target.
-/
