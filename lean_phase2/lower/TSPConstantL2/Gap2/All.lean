/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Defs
import TSPConstantL2.Gap2.Basic
import TSPConstantL2.Gap2.Propagation
import TSPConstantL2.Gap2.Monotone
import TSPConstantL2.Gap2.Bonus
import TSPConstantL2.Gap2.Coupling
import TSPConstantL2.Gap2.HarrisBounds
import TSPConstantL2.Gap2.Cell
import TSPConstantL2.Gap2.LensDeriv
import TSPConstantL2.Gap2.AreaMono
import TSPConstantL2.Gap2.LensHess
import TSPConstantL2.Gap2.TriDisc
import TSPConstantL2.Gap2.TriPolar
import TSPConstantL2.Gap2.TriRadial
import TSPConstantL2.Gap2.PoissonJ
import TSPConstantL2.Gap2.PoissonBridge
import TSPConstantL2.Gap2.TriDeriv
import TSPConstantL2.Gap2.AtomAreas

/-!
# Stage S1 of the gap term: G6 to G10 (`lean_lower2/RECORD_S1_gapgeom.md`)

`Defs` (definitions of the objects of a configuration `(p₂, p₃)`), `Basic` (counts, Poisson
monotonicity, the Möbius identity), `Propagation` (G6), `Monotone` (G9), `Bonus` (G10 and the main
term), `Coupling` (G8), `HarrisBounds` (G7 and the G5 targets `MargX`, `MargB23x`, `MargB1`,
`MargB23p`), `Cell` (the `p₁` average of the integrand of `cellVal`, input of G13), `LensDeriv`,
`LensHess`, `TriDisc` (G12: derivatives and smoothness of the lens area, three-disc reductions),
`AreaMono` (G9(f)), `TriPolar`, `TriRadial` (three-disc area as a radial integral and a sum of
arc terms), `PoissonJ`, `PoissonBridge` (J as an explicit function of the Poisson means, its
derivatives, and its identification with the product of three Poisson laws), `TriDeriv` (first
and second derivatives of the three-disc area for a fixed arc order), `AtomAreas` (the atom areas
through disc, lens and three-disc areas). `JgBridge` imports `Gap2Prob/Atoms.lean` and is built
after `TSPConstantL2.Gap2Prob.All`; it is not imported here.
-/
