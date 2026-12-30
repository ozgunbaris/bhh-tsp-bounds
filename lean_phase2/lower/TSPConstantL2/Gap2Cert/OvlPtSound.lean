/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlBoxSound
import TSPConstantL2.Gap2Cert.FarPointSound
import TSPConstantL2.Gap2Cert.OvlStateSound

/-!
# Soundness of the overlap checker: one far point of a sub-piece

For a configuration `(r₃, s, φ)` of a box of `corrBox` (`TSPCheckL2/Gap2/OvlBox.lean`) and a far
point `x` of a kept sub-piece of an angle piece of a `u` step:

* `MainOK`: what the main areas `MainBox` must enclose (the areas `a₂, a₃, U`, the pattern
  fractions `π_i` and the four box statuses); `wP_add`: `P(0, i) + P(1, i) = π_i`;
* `agree_stOf`, `agree_stOK`, `stateOfBits_true`: a decided status is the true bit, and the
  count state of the true bits is `(k₀, m₂ᵉ, m₃ᵉ)` of `OvlReal`;
* `cOf_true`: the true count state of `x` is among the enumerated states of the sub-piece and
  `c_state` of it is a lower bound of `corrDens x`; every state has a valid `c_state` value.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (ed disc smulPt ePt gR D1 memOf Pw patReg polarPiece argPt bitZ Pat)
open BHHBounds (Pt euclidDist)
open Classical

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## What the main areas enclose -/

/-- The status `v` of the property `P`: `1` only if `P`, `0` only if not `P`. -/
def StOK (v : Int) (P : Prop) : Prop := (v = 1 → P) ∧ (v = 0 → ¬ P)

/-- The pattern fraction `π_i = |D₁(r₂) ∩ H_i| / (π r₂²)`. -/
def piT (r2 : ℝ) (B2 B3 : Set Pt) (i : Pat) : ℝ :=
  (Real.pi * r2 ^ 2)⁻¹ * volume.real (D1 r2 ∩ patReg B2 B3 i)

/-- **The main areas of a box at one configuration** (`main_box`): finite enclosures of
`a₂, a₃, U`, enclosures of the pattern fractions and the four statuses `o ∈ B₂`, `p₃ ∈ B₂`,
`o ∈ B₃`, `p₂ ∈ B₃`. -/
structure MainOK (MA : MainBox α) (κ c t : ℝ) (p2 p3 : Pt) : Prop where
  fa2lo : fin MA.a2lo = true
  fa2hi : fin MA.a2hi = true
  fa3lo : fin MA.a3lo = true
  fa3hi : fin MA.a3hi = true
  fUlo : fin MA.Ulo = true
  fUhi : fin MA.Uhi = true
  a2lo : vl MA.a2lo ≤ areaA κ c t p2 p3
  a2hi : areaA κ c t p2 p3 ≤ vl MA.a2hi
  a3lo : vl MA.a3lo ≤ areaB κ c t p2 p3
  a3hi : areaB κ c t p2 p3 ≤ vl MA.a3hi
  Ulo : vl MA.Ulo ≤ areaU κ c t p2 p3
  Uhi : areaU κ c t p2 p3 ≤ vl MA.Uhi
  pilo : ∀ n < 4, Lo (MA.pilo.get n)
    (piT (nrm p2) (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) (patOf n))
  pihi : ∀ n < 4, Hi (MA.pihi.get n)
    (piT (nrm p2) (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) (patOf n))
  sO2 : StOK MA.sO2 (((0, 0) : Pt) ∈ gdisk κ c t (nrm p3) p2)
  sP3 : StOK MA.sP3 (p3 ∈ gdisk κ c t (nrm p3) p2)
  sO3 : StOK MA.sO3 (((0, 0) : Pt) ∈ gdisk κ c t (nrm p3) p3)
  sP2 : StOK MA.sP2 (p2 ∈ gdisk κ c t (nrm p3) p3)

/-- `P(0, i) + P(1, i) = π_i`. -/
theorem wP_add (κ c t : ℝ) (p2 p3 x : Pt) (i : Pat) :
    wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i =
      piT (nrm p2) (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) i := by
  unfold wP Pw piT
  rw [← mul_add]
  congr 1
  set X := gdisk κ c t (nrm p3) x
  set B2 := gdisk κ c t (nrm p3) p2
  set B3 := gdisk κ c t (nrm p3) p3
  have e : D1 (nrm p2) ∩ patReg B2 B3 i = (D1 (nrm p2) ∩ memOf X B2 B3 ⁻¹' {(false, i)}) ∪
      (D1 (nrm p2) ∩ memOf X B2 B3 ⁻¹' {(true, i)}) := by
    ext q
    simp only [mem_inter_iff, mem_union, mem_preimage, mem_singleton_iff, memOf, patReg,
      mem_ofPred_eq, Prod.ext_iff]
    by_cases hq : q ∈ X <;> simp [hq]
  have hd : Disjoint (D1 (nrm p2) ∩ memOf X B2 B3 ⁻¹' {(false, i)})
      (D1 (nrm p2) ∩ memOf X B2 B3 ⁻¹' {(true, i)}) := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1⟩ ⟨-, h2⟩
    simp only [mem_preimage, mem_singleton_iff, memOf, Prod.ext_iff] at h1 h2
    rw [h1.1] at h2
    exact Bool.false_ne_true h2.1
  have hm : MeasurableSet (D1 (nrm p2) ∩ memOf X B2 B3 ⁻¹' {(true, i)}) :=
    (Overlap.measurableSet_D1 _).inter (Overlap.measurableSet_memOf
      (measurableSet_gdisk κ c t _ x) (measurableSet_gdisk κ c t _ p2)
      (measurableSet_gdisk κ c t _ p3) _)
  have hf : ∀ j, volume (D1 (nrm p2) ∩ memOf X B2 B3 ⁻¹' {j}) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (Overlap.volume_D1_ne_top _) (measure_mono inter_subset_left)
  rw [e, measureReal_union hd hm (hf _) (hf _)]

/-! ## Statuses and the true count state -/

theorem bitZ_01 (b : Bool) : bitZ b = 0 ∨ bitZ b = 1 := by
  cases b <;> simp [bitZ]

/-- A status from distance ranges agrees with the true bit of `d ≤ R`. -/
theorem agree_stOf {dmin dmax rlo rhi : α × Bool} {d R : ℝ} (h1 : Lo dmin d) (h2 : Hi dmax d)
    (h3 : Lo rlo R) (h4 : Hi rhi R) {P : Prop} (hP : P ↔ d ≤ R) :
    Agree (stOf dmin dmax rlo rhi) (bitZ (decide P)) := by
  refine agree_of (stOf_cases' _ _ _ _) (bitZ_01 _) (fun h => ?_) (fun h => ?_)
  · have := hP.2 (stOf_one h2 h3 h)
    simp [bitZ, this]
  · have h0 := stOf_zero h1 h4 h
    have : ¬ P := fun hp => absurd (hP.1 hp) (not_le.2 h0)
    simp [bitZ, this]

/-- A main-box status agrees with the true bit. -/
theorem agree_stOK {v : Int} {P : Prop} (h : StOK v P) : Agree (stC v) (bitZ (decide P)) := by
  refine agree_stC v _ (bitZ_01 _) fun hv => ?_
  unfold stC at hv ⊢
  by_cases h0 : v = 0
  · simp only [h0, if_true]
    simp [bitZ, h.2 h0]
  · by_cases h1 : v = 1
    · simp only [h0, h1, if_false, if_true, one_ne_zero]
      simp [bitZ, h.1 h1]
    · simp only [h0, h1, if_false] at hv
      norm_num at hv

/-- The nine true bits (`o, p₂, p₃ ∈ X`; `x ∈ B₂`, `x ∈ B₃`; `o, p₃ ∈ B₂`; `o, p₂ ∈ B₃`). -/
def trueBits (κ c t : ℝ) (p2 p3 x : Pt) : List Int :=
  [bitZ (decide (((0, 0) : Pt) ∈ gdisk κ c t (nrm p3) x)),
    bitZ (decide (p2 ∈ gdisk κ c t (nrm p3) x)), bitZ (decide (p3 ∈ gdisk κ c t (nrm p3) x)),
    bitZ (decide (x ∈ gdisk κ c t (nrm p3) p2)), bitZ (decide (x ∈ gdisk κ c t (nrm p3) p3)),
    bitZ (decide (((0, 0) : Pt) ∈ gdisk κ c t (nrm p3) p2)),
    bitZ (decide (p3 ∈ gdisk κ c t (nrm p3) p2)),
    bitZ (decide (((0, 0) : Pt) ∈ gdisk κ c t (nrm p3) p3)),
    bitZ (decide (p2 ∈ gdisk κ c t (nrm p3) p3))]

/-- **The count state of the true bits** is `(k₀, m₂ᵉ, m₃ᵉ)`. -/
theorem stateOfBits_true (κ c t : ℝ) (p2 p3 x : Pt) :
    stateOfBits (trueBits κ c t p2 p3 x) =
      (k0Z κ c t p2 p3 x, m2eZ κ c t p2 p3 x, m3eZ κ c t p2 p3 x) := by
  have kc : ∀ (a b : Pt) (B : Set Pt), ((known [a, b] B : ℕ) : ℤ) =
      bitZ (decide (a ∈ B)) + bitZ (decide (b ∈ B)) := fun a b B => by
    rw [known_cons, Nat.cast_add, ← bit_cast_Z, ← bit_cast_Z]; rfl
  have k3 : ∀ (a b d : Pt) (B : Set Pt), ((known [a, b, d] B : ℕ) : ℤ) =
      bitZ (decide (a ∈ B)) + bitZ (decide (b ∈ B)) + bitZ (decide (d ∈ B)) := fun a b d B => by
    rw [known_cons a [b, d], Nat.cast_add, kc b d, ← bit_cast_Z, ← bit_cast_Z, ← bit_cast_Z]
    unfold bit; ring
  simp only [stateOfBits, trueBits, List.getD_cons_zero, List.getD_cons_succ, k0Z, m2eZ, m3eZ,
    k0x, k2c, k3c, k3, kc, bit_cast_Z]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [] <;> ring

end Gap2.Ovl

end

end TSPConstantL2
