/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandGeom
import TSPConstantL2.Gap2Cert.BandTab
import TSPConstantL2.Gap2Cert.BandSound
import TSPConstantL2.Gap2Cert.BandAligned
import TSPConstantL2.Gap2Cert.BandPiece
import TSPConstantL2.Gap2Cert.BandOvl
import TSPConstantL2.Gap2Cert.BandMain
import TSPConstantL2.Gap2Cert.BandFloat

/-!
# The band checker of the gap term: all modules

Checker: `TSPCheckL2/Gap2/Band.lean`, `BandFloat.lean`. Soundness: `BandGeom` (builder of
`GapData2`), `BandTab` (tables, `gather`, rounded sums), `BandSound` (sub-cells, rows, pieces
of box cells), `BandAligned` (aligned cells of `Cells.columnCells`), `BandPiece`
(`exists_gapData2_of_bands`), `BandOvl` (adapter to `Ovl.corrBoxM_farCorr`), `BandMain` (adapter to
`MainCell.cellBounds_valid`, `exists_gapData2_of_bands_full`), `BandFloat`
(`exists_gapData2_of_bandsFloat`). CI instance: `TSPShardsL2/Gap2CIS0.lean`,
`TSPMainSmallL2/Gap2CI.lean`.
-/
