/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPAudit.WP0
import TSPAudit.WP1a
import TSPAudit.WP1b
import TSPAudit.WP_P1
import TSPAudit.WP_P2a
import TSPAudit.WP_P2b
import TSPAudit.WP_P3
import TSPAudit.WP_P4
import TSPAudit.WP_P5a
import TSPAudit.WP_P5b
import TSPAudit.WP_P5c
import TSPAudit.WP_P6
import TSPAudit.WP_P7a
import TSPAudit.WP_P7b
import TSPAudit.WP_T1
import TSPAudit.WP_T2
import TSPAudit.WP_T3
import TSPAudit.WP_T9
import TSPAudit.WP_N1
import TSPAudit.WP_N2a
import TSPAudit.WP_N2b
import TSPAudit.WP_N3a
import TSPAudit.WP_N3b
import TSPAudit.WP_N4
import TSPAudit.WP_N5
import TSPAudit.WP_N10
import TSPAudit.WP_U1
import TSPAudit.WP_U2
import TSPAudit.WP_U3
import TSPAudit.WP_U4
import TSPAudit.WP_U5
import TSPAudit.FIX
import TSPAudit.FIX2a
import TSPAudit.FIX2b
import TSPAudit.MainSmall
import TSPAudit.WP_N11
import TSPAudit.WP_N6
import TSPAudit.WP_N7
import TSPAudit.WP_N8
import TSPAudit.WP_N8c
import TSPAudit.WP_N9
import TSPAudit.WP_T45
import TSPAudit.WP_T6
import TSPAudit.WP_T7
import TSPAudit.WP_T8
import TSPAudit.WP_T9b
import TSPAudit.WP_U6a
import TSPAudit.WP_U6b
import TSPAudit.WP_N10c
import TSPAudit.WP_N11b
import TSPAudit.WP_N7b
import TSPAudit.WP_N9b
import TSPAudit.WP_U6c
import TSPAudit.WP_U6d

/-!
# Axiom audits

One file per work package (`TSPAudit/<package>.lean`) and `TSPAudit/MainSmall.lean` for the L forms
of the CI instances (BLUEPRINT.md Sections 2.3 and 7.1, check A3). Built by the integrator at
milestone acceptance; not a default target, because an audit fails while an upstream `sorry`
remains.
-/
