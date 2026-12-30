/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlReal
import TSPConstantL2.Gap2Cert.OvlPoisSound
import TSPConstantL2.Gap2Cert.OvlStateSound
import TSPCheckL2.Gap2.OvlBox
import TSPConstantL2.Gap2Cert.OvlTrigSound
import TSPConstantL2.Gap2Cert.OvlDistSound
import TSPConstantL2.Gap2Cert.OvlDiscSound
import TSPConstantL2.Gap2Cert.OvlMeasSound
import TSPConstantL2.Gap2Cert.OvlRaySound
import TSPConstantL2.Gap2Cert.OvlSweepSound
import TSPConstantL2.Gap2Cert.OvlBoxSound
import TSPConstantL2.Gap2Cert.OvlPtSound
import TSPConstantL2.Gap2Cert.OvlSubSound
import TSPConstantL2.Gap2Cert.OvlPieceSound
import TSPConstantL2.Gap2Cert.OvlLoopSound
import TSPCheckL2.Gap2.OvlMain
import TSPConstantL2.Gap2Cert.OvlMainSound

/-!
# Overlap tables O8, O9 with `Corr > 0`: all modules

The real side (`OvlReal`: `FarCorr` from pieces, the density against `gammaLo`), the checker
(`OvlPois`, `OvlGeom`, `OvlBox`: `corr_box` of `ovl_verified.py`) and the soundness of its Poisson
part (`OvlPoisSound`: factor tables and `D_cov`; `OvlStateSound`: `c_state` against `corrDens`)
and of its geometry (`OvlTrigSound`: sine and cosine; `OvlDistSound`: distance ranges and
statuses; `OvlDiscSound`: the discs of Lemma O4; `OvlSubSound`, `OvlPieceSound`: a sub-piece and
an angle piece; `OvlLoopSound`: the loops of `corrBox` and `corrBox_farCorr`, which gives the
hypothesis `FarCorr` of `Subcell.lean` from a value of `corrBox`; `OvlMain`, `OvlMainSound`:
`main_box` in Lean (`mainBoxL`), `corrBoxM` without Python input, `corrBoxM_farCorr_hyp` under
the named hypotheses `GeoRowsHyp` and `D23Hyp` on the main-cell geometry). `OvlHyp.lean` proves
these two hypotheses and states `corrBoxM_farCorr` (only named hypothesis `TriAGHyp`); it imports
the main-cell chain and is imported by `Gap2Cert/All.lean`, not here.
See `RECORD_S2_ovl.md`.
-/
