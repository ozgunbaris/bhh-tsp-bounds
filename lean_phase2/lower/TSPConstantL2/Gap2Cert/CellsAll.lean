/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.CellsGeom
import TSPCheckL2.Gap2.CellsBox
import TSPCheckL2.Gap2.CellsEnum
import TSPConstantL2.Gap2Cert.CellsMap
import TSPConstantL2.Gap2Cert.CellsSound
import TSPConstantL2.Gap2Cert.CellsStruct
import TSPConstantL2.Gap2Cert.CellsSide
import TSPConstantL2.Gap2Cert.CellsGeo
import TSPConstantL2.Gap2Cert.CellsCov
import TSPConstantL2.Gap2Cert.CellsStatus
import TSPConstantL2.Gap2Cert.CellsDisj
import TSPConstantL2.Gap2Cert.CellsRule
import TSPConstantL2.Gap2Cert.CellsJet
import TSPConstantL2.Gap2Cert.CellsFace
import TSPConstantL2.Gap2Cert.CellsTrig
import TSPConstantL2.Gap2Cert.CellsBase
import TSPConstantL2.Gap2Cert.CellsBase2
import TSPConstantL2.Gap2Cert.CellsFront
import TSPConstantL2.Gap2Cert.CellsD23
import TSPConstantL2.Gap2Cert.CellsD23R
import TSPConstantL2.Gap2Cert.CellsD23J
import TSPConstantL2.Gap2Cert.CellsD23B
import TSPConstantL2.Gap2Cert.CellsHull
import TSPConstantL2.Gap2Cert.CellsRowsC
import TSPConstantL2.Gap2Cert.CellsGeoU
import TSPConstantL2.Gap2Cert.CellsStateU
import TSPConstantL2.Gap2Cert.CellsColU
import TSPConstantL2.Gap2Cert.CellsRhoU
import TSPConstantL2.Gap2Cert.CellsRowU
import TSPConstantL2.Gap2Cert.CellsDU
import TSPConstantL2.Gap2Cert.CellsUSound
import TSPConstantL2.Gap2Cert.CellsStatesU
import TSPConstantL2.Gap2Cert.CellsBaseU
import TSPConstantL2.Gap2Cert.CellsIdentU
import TSPConstantL2.Gap2Cert.CellsBndU
import TSPConstantL2.Gap2Cert.CellsFinalU
import TSPConstantL2.Gap2Cert.CellsRefineU

/-!
# G12 (v): aligned cells, index module

The checker of the aligned cells (`TSPCheckL2/Gap2/CellsGeom.lean`, `CellsBox.lean`), the change of
variables of the cell map (`CellsMap.lean`) and the interface for the band checker
(`CellsSound.lean`). Record: `RECORD_S2_cells.md`.
-/
