/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FloatFastEq
import TSPConstantL2.Gap2Cert.MainFastEq
import TSPConstantL2.Gap2Cert.MainFastEqValid
import TSPConstantL2.Gap2Cert.OvlSweepFastEq
import TSPConstantL2.Gap2Cert.OvlFastEq
import TSPConstantL2.Gap2Cert.CellsFastEq

/-! The equality theorems of the fast main-cell checker (`MainFastEq.cellBoundsF_eq`,
`MainCell.cellBoundsF_valid`) and of the native-comparison `Float` instance
(`FloatFastEq.instFastN_eq`), of the fast overlap box (`OvlFastEq.corrBoxMF_eq`) and of the fast
aligned-cell checker (`CellsFastEq.cellBoundsCF_eq`); record `RECORD_S2_speed2.md`. -/
