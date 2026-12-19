import TSPCheck2.Upper.Layout
import TSPCheck2.Upper.Check
import TSPCheck2.Upper.InstU2
import TSPCheck2.Upper.Sweep
import TSPCheck2.Upper.Inst

/-!
# Checker of stored tables (phase 2, core Lean)

The layout of the stored table and the full table it stands for (`Layout.lean`), the check of every
state of the full table (`Check.lean`), the production sweeps and `certifyU2` (`Sweep.lean`), the
6 x 10 instance `instU2` (`InstU2.lean`) and the small and medium instances with the test helpers
(`Inst.lean`). Compiled to shared libraries (`precompileModules`); a default target.
-/
