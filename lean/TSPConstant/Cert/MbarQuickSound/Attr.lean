/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Simp sets of WP-N8c

Helper module of WP-N8c: the simp sets that rewrite the generic interval and bound operations at
`FloatDir.instFast` into the monomorphic ones of `TSPCheck/Lower/MbarQuick/Mono.lean`
(`TSPConstant/Cert/MbarQuickSound/Mono.lean`, `MonoGamma.lean`).
-/

/-- The rewriting of the generic interval operations at `instFast` into the monomorphic ones. -/
register_simp_attr wpn8c_mono

/-- The rewriting of the generic bounds at `instFast` into the monomorphic ones. -/
register_simp_attr wpn8c_fb

/-- The reduction of conditionals after a case split. -/
register_simp_attr wpn8c_close
