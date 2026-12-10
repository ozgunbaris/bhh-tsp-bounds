/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.DR
import TSPCheck.Arith.Fix
import TSPCheck.Arith.FloatDir
import TSPCheck.Arith.FloatDir.Fast
import TSPCheck.Arith.FloatDir.Lower
import TSPCheck.Arith.Interval
import TSPCheck.Elem
import TSPCheck.Elem.Basic
import TSPCheck.Elem.Exp
import TSPCheck.Elem.Gauss
import TSPCheck.Elem.Log
import TSPCheck.Elem.Trig
import TSPCheck.Gamma
import TSPCheck.Geom.FreeArea
import TSPCheck.Geom.GapRegions
import TSPCheck.Geom.Group4
import TSPCheck.Geom.Lens
import TSPCheck.Geom.Ring
import TSPCheck.Geom.TriCell
import TSPCheck.Geom.Union3
import TSPCheck.Geom.Union4
import TSPCheck.Lower.Gap
import TSPCheck.Lower.GapFast
import TSPCheck.Lower.GapFast.Float
import TSPCheck.Lower.J
import TSPCheck.Lower.JFast
import TSPCheck.Lower.JFast.Code
import TSPCheck.Lower.Mbar
import TSPCheck.Lower.Mbar.Core
import TSPCheck.Lower.Mbar.Fast
import TSPCheck.Lower.MbarQuick
import TSPCheck.Lower.MbarQuick.Area
import TSPCheck.Lower.MbarQuick.Cell
import TSPCheck.Lower.MbarQuick.Gamma
import TSPCheck.Lower.MbarQuick.Mono
import TSPCheck.Lower.MbarQuick.MonoArea
import TSPCheck.Lower.MbarQuick.MonoGamma
import TSPCheck.Lower.Params
import TSPCheck.Lower.T
import TSPCheck.Lower.T2
import TSPCheck.Lower.T3
import TSPCheck.Lower.TFast
import TSPCheck.Lower.TFast.Code
import TSPCheck.Lower.W
import TSPCheck.Lower.WFast
import TSPCheck.Test.FloatJ
import TSPCheck.Upper.Aut
import TSPCheck.Upper.Classes
import TSPCheck.Upper.DP
import TSPCheck.Upper.Par
import TSPCheck.Upper.Spur
import TSPCheck.Upper.Tables

/-!
# The checker library

Core Lean only, compiled with `precompileModules = true` (BLUEPRINT.md Section 2.3). The library
glob `TSPCheck.*` builds every file under `TSPCheck/`; this root file imports them all.
-/
