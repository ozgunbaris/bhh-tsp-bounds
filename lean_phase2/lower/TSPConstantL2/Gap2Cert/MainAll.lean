/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBox
import TSPConstantL2.Gap2Cert.MainIntegral
import TSPConstantL2.Gap2Cert.MainRule
import TSPConstantL2.Gap2Cert.MainJetSound
import TSPConstantL2.Gap2Cert.MainTrig
import TSPConstantL2.Gap2Cert.MainBase
import TSPConstantL2.Gap2Cert.MainD23
import TSPConstantL2.Gap2Cert.MainRho
import TSPConstantL2.Gap2Cert.MainLens
import TSPConstantL2.Gap2Cert.MainDer
import TSPConstantL2.Gap2Cert.MainLens2
import TSPConstantL2.Gap2Cert.MainTri
import TSPConstantL2.Gap2Cert.MainPois
import TSPConstantL2.Gap2Cert.MainIdent
import TSPConstantL2.Gap2Cert.MainGeoSem
import TSPConstantL2.Gap2Cert.MainBoxSem
import TSPConstantL2.Gap2Cert.MainStateSem
import TSPConstantL2.Gap2Cert.MainCount
import TSPConstantL2.Gap2Cert.MainL12Gen
import TSPConstantL2.Gap2Cert.MainOvlHyp
import TSPConstantL2.Gap2Cert.MainRowSem
import TSPConstantL2.Gap2Cert.MainRowBox
import TSPConstantL2.Gap2Cert.MainRefine
import TSPCheckL2.Gap2.MainCell

/-!
# G12 (iv): the main-cell modules

The checker `TSPCheckL2.Gap2.MainCell.cellBounds` (modules `TSPCheckL2/Gap2/MainJet`,
`MainGeom`, `MainCell`) and the proved parts of its soundness: box helpers (`MainBox`), the
integral rules (`MainIntegral`), the soundness of `l12Bounds` (`MainRule`) and the first-order
soundness of the jet operations (`MainJetSound`), the sine and cosine enclosures (`MainTrig`),
the second-order semantics and the base jets (`MainBase`, `MainD23`), the columns `D^±`
(`MainRho`), the lens jets (`MainLens`, `MainLens2`), the second-order rules (`MainDer`), the
three-disc jets (`MainTri`, with the named hypotheses `TriAGHyp`, `TriHessHyp`), the Poisson jets
(`MainPois`), the real functions of the jets and their identification with `Gmain`, `Dlt`, `Ev`
(`MainIdent`), the semantics of `geomFromBase` (`MainGeoSem`), the geometry jets of a cell with
centre data (`MainBoxSem`), the integrand jets of one count state (`MainStateSem`), the count states of a cell
(`MainCount`), `l12Bounds` and `D^±` on regions of any widths (`MainL12Gen`), the main-cell hypotheses of the overlap checker on geometric boxes
(`MainOvlHyp`), the meaning of a row and the additivity of rows (`MainRowSem`), the rows of
`boundsBox` (`MainRowBox`), and the refinement, `cellBounds` and the final theorem
`cellBounds_valid`: every row of `cellBounds` with `ok` satisfies `MainC.Valid` (`MainRefine`).
State and open items: `RECORD_S2_main.md`.
-/
