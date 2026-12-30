/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.BandFloat
import TSPConstant.Cert.Lower
import TSPShardsL2.Gap2CIS0

/-!
# CI instance of the band checker (gap term)

The shard `TSPShardsL2.Gap2CI.s0` (one `native_decide`) checks one piece of the gap term: level
`t = 0.01`, one row `r₃ ∈ [1, 1.01]`, `s ∈ [0.1, 0.11]`, two `φ` cells, coarse tables, overlap
correction off. With the soundness theorem `exists_gapData2_of_bandsFloat` it gives a `GapData2`
at `κ₀`, `c₀` whose value is at least `32273047271 / 10^19` (about 3.2273e-9), the shard bound rounded
down to 19 decimals. The
value is small because the instance has eight sub-cells; it checks that the checker, its soundness
proof and the shard form fit together.
-/

namespace TSPMainSmallL2

open TSPConstant TSPConstantL2 TSPConstantL2.Gap2.Band TSPShardsL2.Gap2CI TSPCheckL2.Gap2.Band

/-- The bound of the CI piece as a family indexed by `k` (one entry). -/
def ciGap2B (k : ℕ) : Float :=
  Float.ofBits (List.getD [4479877574003640192] k 0)

/-- The bound of the CI piece is at least `32273047271 / 10^19` (exact in natural numbers). -/
theorem ciGap2_sum :
    (32273047271 : ℝ) / 10 ^ 19 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (ciGap2B k) :=
  WP_N10c.sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _ (by decide +kernel)

/-- **CI instance of the gap term**: a `GapData2` at `κ₀`, `c₀` with value at least
`32273047271 / 10^19`. -/
theorem ciGap2 :
    ∃ A : GapData2 kappa0 c0, (32273047271 : ℝ) / 10 ^ 19 ≤ A.value := by
  obtain ⟨A, hA⟩ := exists_gapData2_of_bandsFloat ciCfg ciTs [ciPiece] (fun _ => ciV)
    (fun P hP => by
      rw [List.mem_singleton] at hP
      subst hP
      exact s0)
    rfl
  refine ⟨A, le_trans ciGap2_sum (le_trans (le_of_eq ?_) hA)⟩
  simp only [Finset.sum_range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  rfl

end TSPMainSmallL2
