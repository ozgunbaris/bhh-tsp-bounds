/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.PoissonBridge
import TSPConstantL2.Gap2.AtomAreas
import TSPConstantL2.Gap2Prob.Atoms

/-!
# G12, integrand step: `Jg` and `v_ab` as explicit functions of the atom areas

`Jg_eq_JexpN`: `Jg(n₂, n₃) = JexpN n₂ n₃ a b U` with `a = |B₂ \ B₃ \ O|`, `b = |B₃ \ B₂ \ O|`,
`U = |B₂ ∩ B₃ \ O|`; `vab_eq_vexp`: the same for `v_ab(i)`. The derivatives of `JexpN` and `vexp` in
`(a, b, U)` are in `PoissonJ.lean`.

This module imports `Gap2Prob/Atoms.lean` (`atomProb_two_counts`), so it is built after
`TSPConstantL2.Gap2Prob.Atoms` and is not imported by `TSPConstantL2.Gap2.All`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2


/-- **`Jg` as an explicit function of the atom areas.** -/
theorem Jg_eq_JexpN (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) :
    Jg κ c t p2 p3 n2 n3 =
      JexpN n2 n3 (areaA κ c t p2 p3) (areaB κ c t p2 p3) (areaU κ c t p2 p3) := by
  unfold Jg
  have hS : ∀ j, MeasurableSet (![gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] j) := by
    intro j; fin_cases j <;> exact measurableSet_gdisk _ _ _ _ _
  have hfin : ∀ j, volume (![gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] j) ≠ ∞ := by
    intro j; fin_cases j <;> exact volume_gdisk_ne_top _ _ _ _ _
  rw [atomProb_two_counts hS (measurableSet_Od p3) hfin 0 1
    (fun x y => 3 ≤ x + n2 ∧ 3 ≤ y + n3)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h := prodPoisson_eq_JexpN (areaA κ c t p2 p3).toNNReal (areaB κ c t p2 p3).toNNReal
    (areaU κ c t p2 p3).toNNReal n2 n3
  have hA : ((areaA κ c t p2 p3).toNNReal : ℝ) = areaA κ c t p2 p3 :=
    Real.coe_toNNReal _ area_nonneg'
  have hB : ((areaB κ c t p2 p3).toNNReal : ℝ) = areaB κ c t p2 p3 :=
    Real.coe_toNNReal _ area_nonneg'
  have hU : ((areaU κ c t p2 p3).toNNReal : ℝ) = areaU κ c t p2 p3 :=
    Real.coe_toNNReal _ area_nonneg'
  rw [hA, hB, hU] at h
  exact h

/-- **`v_ab(i)` as an explicit function of the atom areas.** -/
theorem vab_eq_vexp (κ c t : ℝ) (p2 p3 : Pt) (i2 i3 : ℕ) (e2 e3 : Bool) :
    vab κ c t p2 p3 i2 i3 e2 e3 =
      vexp (k2c κ c t p2 p3 + i2) (k3c κ c t p2 p3 + i3) (areaA κ c t p2 p3) (areaB κ c t p2 p3)
        (areaU κ c t p2 p3) e2 e3 := by
  unfold vab vexp
  have : Jg κ c t p2 p3 = fun m2 m3 =>
      JexpN m2 m3 (areaA κ c t p2 p3) (areaB κ c t p2 p3) (areaU κ c t p2 p3) := by
    funext m2 m3; exact Jg_eq_JexpN κ c t p2 p3 m2 m3
  rw [this]

/-- **The derivative of `J` along a curve of configurations**, through the atom areas. -/
theorem hasDerivAt_Jg_comp {κ c t : ℝ → ℝ} {p2 p3 : ℝ → Pt} {a' b' U' τ : ℝ}
    (ha : HasDerivAt (fun y => areaA (κ y) (c y) (t y) (p2 y) (p3 y)) a' τ)
    (hb : HasDerivAt (fun y => areaB (κ y) (c y) (t y) (p2 y) (p3 y)) b' τ)
    (hU : HasDerivAt (fun y => areaU (κ y) (c y) (t y) (p2 y) (p3 y)) U' τ) (n2 n3 : ℕ) :
    HasDerivAt (fun y => Jg (κ y) (c y) (t y) (p2 y) (p3 y) n2 n3)
      (Jda (3 - n2) (3 - n3) (areaA (κ τ) (c τ) (t τ) (p2 τ) (p3 τ))
          (areaB (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) (areaU (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) * a' +
        Jdb (3 - n2) (3 - n3) (areaA (κ τ) (c τ) (t τ) (p2 τ) (p3 τ))
          (areaB (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) (areaU (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) * b' +
        JdU (3 - n2) (3 - n3) (areaA (κ τ) (c τ) (t τ) (p2 τ) (p3 τ))
          (areaB (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) (areaU (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) * U') τ := by
  have e : (fun y => Jg (κ y) (c y) (t y) (p2 y) (p3 y) n2 n3) = fun y =>
      Jexp (3 - n2) (3 - n3) (areaA (κ y) (c y) (t y) (p2 y) (p3 y))
        (areaB (κ y) (c y) (t y) (p2 y) (p3 y)) (areaU (κ y) (c y) (t y) (p2 y) (p3 y)) := by
    funext y; exact Jg_eq_JexpN _ _ _ _ _ _ _
  rw [e]
  exact hasDerivAt_Jexp_comp ha hb hU _ _

/-- **The derivative of `v_ab(i)` along a curve of configurations on which `k₂'`, `k₃'` are
constant**, through the atom areas. -/
theorem hasDerivAt_vab_comp {κ c t : ℝ → ℝ} {p2 p3 : ℝ → Pt} {a' b' U' τ : ℝ} {k2 k3 : ℕ}
    (hk2 : ∀ y, k2c (κ y) (c y) (t y) (p2 y) (p3 y) = k2)
    (hk3 : ∀ y, k3c (κ y) (c y) (t y) (p2 y) (p3 y) = k3)
    (ha : HasDerivAt (fun y => areaA (κ y) (c y) (t y) (p2 y) (p3 y)) a' τ)
    (hb : HasDerivAt (fun y => areaB (κ y) (c y) (t y) (p2 y) (p3 y)) b' τ)
    (hU : HasDerivAt (fun y => areaU (κ y) (c y) (t y) (p2 y) (p3 y)) U' τ)
    (i2 i3 : ℕ) (e2 e3 : Bool) :
    HasDerivAt (fun y => vab (κ y) (c y) (t y) (p2 y) (p3 y) i2 i3 e2 e3)
      (mob (fun m2 m3 =>
        Jda (3 - m2) (3 - m3) (areaA (κ τ) (c τ) (t τ) (p2 τ) (p3 τ))
            (areaB (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) (areaU (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) * a' +
          Jdb (3 - m2) (3 - m3) (areaA (κ τ) (c τ) (t τ) (p2 τ) (p3 τ))
            (areaB (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) (areaU (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) * b' +
          JdU (3 - m2) (3 - m3) (areaA (κ τ) (c τ) (t τ) (p2 τ) (p3 τ))
            (areaB (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) (areaU (κ τ) (c τ) (t τ) (p2 τ) (p3 τ)) * U')
        (k2 + i2) (k3 + i3) e2 e3) τ := by
  have e : (fun y => vab (κ y) (c y) (t y) (p2 y) (p3 y) i2 i3 e2 e3) = fun y =>
      vexp (k2 + i2) (k3 + i3) (areaA (κ y) (c y) (t y) (p2 y) (p3 y))
        (areaB (κ y) (c y) (t y) (p2 y) (p3 y)) (areaU (κ y) (c y) (t y) (p2 y) (p3 y)) e2 e3 := by
    funext y; rw [vab_eq_vexp, hk2, hk3]
  rw [e]
  exact hasDerivAt_vexp_comp ha hb hU _ _ _ _

end Gap2

end

end TSPConstantL2
