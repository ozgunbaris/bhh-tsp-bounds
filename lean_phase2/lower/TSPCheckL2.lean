/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/

/-!
# Checkers of phase 2 (library `TSPCheckL2`, `precompileModules = true`)

Empty in stage S0. Stage S2 adds `TSPCheckL2.Gap2.bandFloat` (gap term and overlap correction),
stage S4 `TSPCheckL2.Claim.rangeQuickFloat` and `TSPCheckL2.WC.rangeFloat` (`lean_lower2/PLAN.md`
Sections 3.2 to 3.5); they use only core Lean and the phase-1 library `TSPCheck`.
-/
