/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Term
import TSPConstantL2.Claim.Joint
import TSPConstantL2.Claim.Group
import TSPConstantL2.Limit.Sample
import TSPConstantL2.Limit.GroupC
import TSPConstantL2.Limit.Gap2
import TSPConstantL2.Limit.Claim
import TSPConstantL2.Prob.SampleExt
import TSPConstantL2.Terms
import TSPConstantL2.Lower.Assembly
import TSPConstantL2.Cert.Lower
import TSPConstantL2.Lower.Numbers
import TSPConstantL2.Prob.Harris
import TSPConstantL2.Overlap.All
import TSPConstantL2.Gap2.All
import TSPConstantL2.Gap2Prob.All
import TSPConstantL2.Gap2.JgBridge
import TSPConstantL2.Gap2Cert.All

/-!
# Definitions, mathematics and soundness of phase 2 (library `TSPConstantL2`)

Stage S0 (`lean_lower2/RECORD.md`): the definitions of the new terms, the claim of Mfc.5t with the
tour inequality (C1) and the sign of its group term (C2), the term theorems (`sorry`), the pathwise
inequality and the combination lemmas, and the Harris inequality `TSPConstantL2.Prob.Harris`
(label H1, a separate task; `lean_lower2/H1_RECORD.md`).
-/
