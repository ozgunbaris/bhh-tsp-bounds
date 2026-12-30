/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.WCCert.Decide
import TSPConstantL2.WCCert.Claims
import TSPConstantL2.WCCert.Rule
import TSPConstantL2.WCCert.Sym
import TSPConstantL2.WCCert.Cell
import TSPConstantL2.WCCert.Main

/-!
# Soundness of the check of `W_C` (stage S4, W3)

`TSPConstantL2.WCCert.WC_def_ge_of_rangesFloat`: shards of `TSPCheckL2.WC.rangeFloat` (mode `1`,
the claim bound `Ĉ` of `mft/impl/group/README.md` Section 3) bound `WC_def kappa0 c0` from below.
Record: `RECORD_S4_wc.md`.
-/
