/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPShardsSmall.Test.FloatJ
import TSPShardsSmall.Lower.Ah6S0
import TSPShardsSmall.Lower.J768S0
import TSPShardsSmall.Lower.J768S1
import TSPShardsSmall.Lower.JF3072S0
import TSPShardsSmall.Lower.JF3072S1
import TSPShardsSmall.Lower.Mh3S0
import TSPShardsSmall.Lower.Mh3S1
import TSPShardsSmall.Lower.T2h4S0
import TSPShardsSmall.Lower.T3h4S0
import TSPShardsSmall.Lower.TFaS0
import TSPShardsSmall.Lower.TaS0
import TSPShardsSmall.Lower.TaS1
import TSPShardsSmall.Lower.TaS2
import TSPShardsSmall.Lower.TaS3
import TSPShardsSmall.Lower.Wn10S0
import TSPShardsSmall.Upper.CI08544
import TSPShardsSmall.Upper.Spur08489

/-!
# Shards of the CI instances

Generated files `TSPShardsSmall/{Lower,Upper}/*.lean` (`scripts/gen_shards.py`, WP-N10), each with
one theorem `TSPCheck.<term>.<check> <numerals> = true := by native_decide` that imports only
`TSPCheck` (BLUEPRINT.md Section 2.3). The library glob builds every file under `TSPShardsSmall/`;
this root imports the test of the precompiled library (`TSPShardsSmall/Test/FloatJ.lean`), and the
generator adds the imports of the shards.
-/
