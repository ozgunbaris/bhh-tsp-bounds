/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# G12 (iv): boxes of cell coordinates

Stage S2 of `lean_lower2/PLAN.md`, G12 (iv) (`gap2/verified_proto/vp_main.py`). A main cell is a box
`[a₀, b₀] × [a₁, b₁] × [a₂, b₂]` in the coordinates `q = (r₃, s, φ)`, stored in Lean as
`ℝ × ℝ × ℝ`. This file fixes the notation shared by the jet semantics (`MainJetSound.lean`) and
the integral rules (`MainIntegral.lean`):

* `crd q i`: coordinate `i` of `q` (`0 ↦ r₃`, `1 ↦ s`, `2 ↦ φ`);
* `upd q i v`: `q` with coordinate `i` replaced by `v`;
* `cbox a b`, `obox a b`: the closed and the open box;
* `ctr a b`: the centre, `vol a b`: the volume `∏ (bᵢ - aᵢ)`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

/-- A point of cell coordinates `(r₃, s, φ)`. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- Coordinate `i` of `q`. -/
def crd (q : P3) : Fin 3 → ℝ
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2

/-- `q` with coordinate `i` replaced by `v`. -/
def upd (q : P3) : Fin 3 → ℝ → P3
  | 0, v => (v, q.2.1, q.2.2)
  | 1, v => (q.1, v, q.2.2)
  | 2, v => (q.1, q.2.1, v)

/-- The point with coordinates `x`. -/
def mk3 (x : Fin 3 → ℝ) : P3 := (x 0, x 1, x 2)

/-- The closed box `[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`. -/
def cbox (a b : Fin 3 → ℝ) : Set P3 := Icc (a 0) (b 0) ×ˢ Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)

/-- The open box `(a₀, b₀) × (a₁, b₁) × (a₂, b₂)`. -/
def obox (a b : Fin 3 → ℝ) : Set P3 := Ioo (a 0) (b 0) ×ˢ Ioo (a 1) (b 1) ×ˢ Ioo (a 2) (b 2)

/-- The centre of the box. -/
def ctr (a b : Fin 3 → ℝ) : P3 := ((a 0 + b 0) / 2, (a 1 + b 1) / 2, (a 2 + b 2) / 2)

/-- The volume of the box. -/
def vol (a b : Fin 3 → ℝ) : ℝ := (b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)

@[simp] theorem crd_upd_self (q : P3) (i : Fin 3) (v : ℝ) : crd (upd q i v) i = v := by
  fin_cases i <;> rfl

theorem crd_upd_ne (q : P3) {i j : Fin 3} (h : j ≠ i) (v : ℝ) : crd (upd q i v) j = crd q j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h

@[simp] theorem upd_crd_self (q : P3) (i : Fin 3) : upd q i (crd q i) = q := by
  fin_cases i <;> rfl

theorem upd_upd_self (q : P3) (i : Fin 3) (v w : ℝ) : upd (upd q i v) i w = upd q i w := by
  fin_cases i <;> rfl

theorem crd_ctr (a b : Fin 3 → ℝ) (i : Fin 3) : crd (ctr a b) i = (a i + b i) / 2 := by
  fin_cases i <;> rfl

theorem mem_cbox_iff {a b : Fin 3 → ℝ} {q : P3} : q ∈ cbox a b ↔ ∀ i, crd q i ∈ Icc (a i) (b i) := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

theorem mem_obox_iff {a b : Fin 3 → ℝ} {q : P3} : q ∈ obox a b ↔ ∀ i, crd q i ∈ Ioo (a i) (b i) := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

theorem obox_subset_cbox (a b : Fin 3 → ℝ) : obox a b ⊆ cbox a b := fun q hq =>
  mem_cbox_iff.2 fun i => Ioo_subset_Icc_self (mem_obox_iff.1 hq i)

theorem upd_mem_cbox {a b : Fin 3 → ℝ} {q : P3} (hq : q ∈ cbox a b) {i : Fin 3} {v : ℝ}
    (hv : v ∈ Icc (a i) (b i)) : upd q i v ∈ cbox a b := by
  refine mem_cbox_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using hv
  · rw [crd_upd_ne q h]; exact mem_cbox_iff.1 hq j

theorem ctr_mem_cbox {a b : Fin 3 → ℝ} (h : ∀ i, a i ≤ b i) : ctr a b ∈ cbox a b :=
  mem_cbox_iff.2 fun i => by
    rw [crd_ctr]; constructor <;> linarith [h i]

theorem measurableSet_cbox (a b : Fin 3 → ℝ) : MeasurableSet (cbox a b) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem measurableSet_obox (a b : Fin 3 → ℝ) : MeasurableSet (obox a b) :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

end MainCell

end

end Gap2

end TSPConstantL2
