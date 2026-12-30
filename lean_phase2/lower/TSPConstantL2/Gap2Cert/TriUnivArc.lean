/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivPolar

/-!
# G12 (iii), code 5: the integral over the arc set `P ∩ Q` of one circle

With `a = arccos γⱼ`, `b = arccos γₖ` and `|Δ| ≤ 2π`, the angles `ψ ∈ (-π, π]` with
`γⱼ ≤ cos(ψ - Δ)` and `γₖ ≤ cos ψ` are, up to finitely many points, the disjoint union of the three
intervals `(lo m, hi m]`, `lo m = max(Δ + 2πm - a, -b)`, `hi m = min(Δ + 2πm + a, b)`, `m = -1, 0, 1`
(`arcSet_eq`). **`arc_integral`**: for continuous `g`,
`∫_{-π}^{π} 1[γⱼ ≤ cos(ψ - Δ), γₖ ≤ cos ψ] g = Σₘ ∫_{lo m}^{max(lo m, hi m)} g`;
`integral_arc_cos`, `integral_arc_sin`: the closed forms `2 sin(L/2) cos μ`, `2 sin(L/2) sin μ`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

/-! ## `γ ≤ cos t` as a half-width -/

/-- For `|t| ≤ π`, `t ≠ 0`: `γ ≤ cos t ↔ |t| ≤ arccos γ`. -/
theorem cos_ge_iff {γ t : ℝ} (ht : |t| ≤ Real.pi) (h0 : t ≠ 0) :
    γ ≤ Real.cos t ↔ |t| ≤ Real.arccos γ := by
  rw [← Real.cos_abs t]
  have ha0 : 0 ≤ |t| := abs_nonneg t
  rcases lt_or_ge γ (-1) with hg | hg
  · rw [Real.arccos_of_le_neg_one hg.le]
    exact ⟨fun _ => ht, fun _ => by linarith [Real.neg_one_le_cos |t|]⟩
  rcases le_or_gt γ 1 with hg' | hg'
  · constructor
    · intro h
      by_contra hc
      push_neg at hc
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg γ) ht hc
      rw [Real.cos_arccos hg hg'] at this
      linarith
    · intro h
      have := Real.cos_le_cos_of_nonneg_of_le_pi ha0 (Real.arccos_le_pi γ) h
      rwa [Real.cos_arccos hg hg'] at this
  · rw [Real.arccos_of_one_le hg'.le]
    have hpos : 0 < |t| := abs_pos.mpr h0
    constructor
    · intro h; linarith [Real.cos_le_one |t|]
    · intro h; linarith

/-- The excluded values of `t = ψ - Δ`: the multiples `kπ`, `|k| ≤ 3`. -/
def GoodT (t : ℝ) : Prop :=
  t ≠ -3 * Real.pi ∧ t ≠ -2 * Real.pi ∧ t ≠ -Real.pi ∧ t ≠ 0 ∧ t ≠ Real.pi ∧ t ≠ 2 * Real.pi ∧
    t ≠ 3 * Real.pi

/-- **`γ ≤ cos t` for `|t| ≤ 3π`**: `t` lies within `a = arccos γ` of `-2π`, `0` or `2π`. -/
theorem cos_ge_iff3 {γ t : ℝ} (ht : |t| ≤ 3 * Real.pi) (hg : GoodT t) :
    γ ≤ Real.cos t ↔
      |t + 2 * Real.pi| ≤ Real.arccos γ ∨ |t| ≤ Real.arccos γ ∨ |t - 2 * Real.pi| ≤ Real.arccos γ := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
  have hp := Real.pi_pos
  have ha := Real.arccos_le_pi γ
  have c1 : Real.cos (t + 2 * Real.pi) = Real.cos t := Real.cos_add_two_pi t
  have c2 : Real.cos (t - 2 * Real.pi) = Real.cos t := Real.cos_sub_two_pi t
  have n1 : t + 2 * Real.pi ≠ 0 := fun h => g2 (by linarith)
  have n3 : t - 2 * Real.pi ≠ 0 := fun h => g6 (by linarith)
  have tb := abs_le.mp ht
  constructor
  · intro h
    rcases lt_or_ge t (-Real.pi) with h1 | h1
    · left
      have hb : |t + 2 * Real.pi| ≤ Real.pi := by
        rw [abs_le]; constructor <;> linarith
      have h' : γ ≤ Real.cos (t + 2 * Real.pi) := by rw [c1]; exact h
      exact (cos_ge_iff hb n1).mp h'
    rcases le_or_gt t Real.pi with h2 | h2
    · right; left
      exact (cos_ge_iff (abs_le.mpr ⟨h1, h2⟩) g4).mp h
    · right; right
      have hb : |t - 2 * Real.pi| ≤ Real.pi := by
        rw [abs_le]; constructor <;> linarith
      have h' : γ ≤ Real.cos (t - 2 * Real.pi) := by rw [c2]; exact h
      exact (cos_ge_iff hb n3).mp h'
  · rintro (h | h | h)
    · have := (cos_ge_iff (h.trans ha) n1).mpr h
      rwa [c1] at this
    · exact (cos_ge_iff (h.trans ha) g4).mpr h
    · have := (cos_ge_iff (h.trans ha) n3).mpr h
      rwa [c2] at this

/-- At most one of the three windows holds. -/
theorem windows_excl {t a : ℝ} (ha : a ≤ Real.pi) (hg : GoodT t) :
    ¬(|t + 2 * Real.pi| ≤ a ∧ |t| ≤ a) ∧ ¬(|t| ≤ a ∧ |t - 2 * Real.pi| ≤ a) ∧
      ¬(|t + 2 * Real.pi| ≤ a ∧ |t - 2 * Real.pi| ≤ a) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
  have hp := Real.pi_pos
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [abs_le] at h1 h2
    exact g3 (by linarith [h1.1, h1.2, h2.1, h2.2])
  · rw [abs_le] at h1 h2
    exact g5 (by linarith [h1.1, h1.2, h2.1, h2.2])
  · rw [abs_le] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The arc set -/

/-- The lower end `max(Δ + 2πm - a, -b)`. -/
def arcLo (Δ a b : ℝ) (m : ℤ) : ℝ := max (Δ + 2 * Real.pi * m - a) (-b)

/-- The upper end `min(Δ + 2πm + a, b)`. -/
def arcHi (Δ a b : ℝ) (m : ℤ) : ℝ := min (Δ + 2 * Real.pi * m + a) b

theorem mem_arc_iff {Δ a b ψ : ℝ} (m : ℤ) (hlo : ψ ≠ arcLo Δ a b m) :
    ψ ∈ Ioc (arcLo Δ a b m) (arcHi Δ a b m) ↔
      |ψ - Δ - 2 * Real.pi * m| ≤ a ∧ |ψ| ≤ b := by
  unfold arcLo arcHi at *
  rw [mem_Ioc, max_lt_iff, le_min_iff, abs_le, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hl1 : Δ + 2 * Real.pi * m - a ≤ ψ := by linarith
    have hl2 : -b ≤ ψ := h3
    have hne : ψ ≠ max (Δ + 2 * Real.pi * m - a) (-b) := hlo
    refine ⟨⟨lt_of_le_of_ne hl1 fun h => ?_, lt_of_le_of_ne hl2 fun h => ?_⟩, by linarith, h4⟩
    · apply hne
      rw [← h]; exact (max_eq_left (by rw [h]; exact hl2)).symm
    · apply hne
      rw [← h]; exact (max_eq_right (by rw [h]; exact hl1)).symm

/-- The integrand of the arc set. -/
def arcInt (γj γk Δ : ℝ) (g : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  if γj ≤ Real.cos (ψ - Δ) ∧ γk ≤ Real.cos ψ then g ψ else 0

/-- The integrand as the sum of the three intervals. -/
def arcSum (Δ a b : ℝ) (g : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  (Ioc (arcLo Δ a b (-1)) (arcHi Δ a b (-1))).indicator g ψ +
    (Ioc (arcLo Δ a b 0) (arcHi Δ a b 0)).indicator g ψ +
    (Ioc (arcLo Δ a b 1) (arcHi Δ a b 1)).indicator g ψ

/-- **The pointwise identity off finitely many angles.** -/
theorem arcInt_eq_arcSum {γj γk Δ ψ : ℝ} (g : ℝ → ℝ) (hΔ : |Δ| ≤ 2 * Real.pi)
    (hψ : |ψ| ≤ Real.pi) (h0 : ψ ≠ 0) (hg : GoodT (ψ - Δ))
    (hl : ψ ≠ arcLo Δ (Real.arccos γj) (Real.arccos γk) (-1) ∧
      ψ ≠ arcLo Δ (Real.arccos γj) (Real.arccos γk) 0 ∧
      ψ ≠ arcLo Δ (Real.arccos γj) (Real.arccos γk) 1) :
    arcInt γj γk Δ g ψ = arcSum Δ (Real.arccos γj) (Real.arccos γk) g ψ := by
  have ht : |ψ - Δ| ≤ 3 * Real.pi := by
    rw [abs_le] at hΔ hψ ⊢; constructor <;> linarith
  have hk := cos_ge_iff (γ := γk) hψ h0
  have hj := cos_ge_iff3 (γ := γj) ht hg
  have hx := windows_excl (Real.arccos_le_pi γj) hg
  set a := Real.arccos γj
  set b := Real.arccos γk
  have e : ∀ m : ℤ, ψ ≠ arcLo Δ a b m → (Ioc (arcLo Δ a b m) (arcHi Δ a b m)).indicator g ψ =
      if |ψ - Δ - 2 * Real.pi * m| ≤ a ∧ |ψ| ≤ b then g ψ else 0 := by
    intro m hm
    unfold Set.indicator
    simp only [mem_arc_iff m hm]
  unfold arcInt arcSum
  rw [e (-1) hl.1, e 0 hl.2.1, e 1 hl.2.2]
  push_cast
  have r1 : ψ - Δ - 2 * Real.pi * (-1) = ψ - Δ + 2 * Real.pi := by ring
  have r0 : ψ - Δ - 2 * Real.pi * 0 = ψ - Δ := by ring
  have r2 : ψ - Δ - 2 * Real.pi * 1 = ψ - Δ - 2 * Real.pi := by ring
  rw [r1, r0, r2]
  simp only [hk, hj]
  by_cases hb : |ψ| ≤ b
  · simp only [hb, and_true]
    by_cases w1 : |ψ - Δ + 2 * Real.pi| ≤ a
    · have n0 : ¬|ψ - Δ| ≤ a := fun h => hx.1 ⟨w1, h⟩
      have n2 : ¬|ψ - Δ - 2 * Real.pi| ≤ a := fun h => hx.2.2 ⟨w1, h⟩
      simp only [w1, n0, n2, true_or, if_true, if_false, add_zero]
    · by_cases w0 : |ψ - Δ| ≤ a
      · have n2 : ¬|ψ - Δ - 2 * Real.pi| ≤ a := fun h => hx.2.1 ⟨w0, h⟩
        simp only [w1, w0, n2, true_or, or_true, if_true, if_false, add_zero, zero_add]
      · simp only [w1, w0, false_or, if_false, zero_add]
  · simp only [hb, and_false, if_false, add_zero]

/-! ## Integrals -/

theorem integral_indicator_Ioc {g : ℝ → ℝ} {lo hi : ℝ} (hlo : -Real.pi ≤ lo) (hhi : hi ≤ Real.pi) :
    ∫ ψ in (-Real.pi)..Real.pi, (Ioc lo hi).indicator g ψ = ∫ ψ in lo..max lo hi, g ψ := by
  have hp := Real.pi_pos
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (le_max_left _ _)]
  have h1 : Ioc (-Real.pi) Real.pi ∩ Ioc lo hi = Ioc lo hi :=
    inter_eq_right.mpr (Ioc_subset_Ioc hlo hhi)
  have h2 : Ioc lo hi = Ioc lo (max lo hi) := by
    rcases le_total lo hi with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Ioc_self, Ioc_eq_empty (not_lt.mpr h)]
  rw [h1, h2]

theorem intervalIntegrable_indicator_Ioc {g : ℝ → ℝ} (hg : Continuous g) (lo hi a b : ℝ) :
    IntervalIntegrable ((Ioc lo hi).indicator g) volume a b := by
  refine (hg.abs.intervalIntegrable a b).mono_fun'
    ((hg.measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ψ => ?_)
  show ‖(Ioc lo hi).indicator g ψ‖ ≤ |g ψ|
  rw [Real.norm_eq_abs]
  by_cases h : ψ ∈ Ioc lo hi
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, abs_zero]; exact abs_nonneg _

/-- **The integral over the arc set.** -/
theorem arc_integral {γj γk Δ : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (hΔ : |Δ| ≤ 2 * Real.pi) :
    ∫ ψ in (-Real.pi)..Real.pi, arcInt γj γk Δ g ψ =
      (∫ ψ in (arcLo Δ (Real.arccos γj) (Real.arccos γk) (-1))..(max
          (arcLo Δ (Real.arccos γj) (Real.arccos γk) (-1))
          (arcHi Δ (Real.arccos γj) (Real.arccos γk) (-1))), g ψ) +
      (∫ ψ in (arcLo Δ (Real.arccos γj) (Real.arccos γk) 0)..(max
          (arcLo Δ (Real.arccos γj) (Real.arccos γk) 0)
          (arcHi Δ (Real.arccos γj) (Real.arccos γk) 0)), g ψ) +
      (∫ ψ in (arcLo Δ (Real.arccos γj) (Real.arccos γk) 1)..(max
          (arcLo Δ (Real.arccos γj) (Real.arccos γk) 1)
          (arcHi Δ (Real.arccos γj) (Real.arccos γk) 1)), g ψ) := by
  set a := Real.arccos γj
  set b := Real.arccos γk
  have hb0 : 0 ≤ b := Real.arccos_nonneg γk
  have hbp : b ≤ Real.pi := Real.arccos_le_pi γk
  have hlo : ∀ m : ℤ, -Real.pi ≤ arcLo Δ a b m := fun m =>
    (show -Real.pi ≤ -b by linarith).trans (le_max_right _ _)
  have hhi : ∀ m : ℤ, arcHi Δ a b m ≤ Real.pi := fun m => (min_le_right _ _).trans hbp
  -- the exceptional angles
  set E : Set ℝ := {0, arcLo Δ a b (-1), arcLo Δ a b 0, arcLo Δ a b 1,
    Δ - 3 * Real.pi, Δ - 2 * Real.pi, Δ - Real.pi, Δ, Δ + Real.pi, Δ + 2 * Real.pi,
    Δ + 3 * Real.pi} with hE
  have hEc : E.Countable := (Set.toFinite E).countable
  have hae : ∀ᵐ ψ ∂volume, ψ ∈ Set.uIoc (-Real.pi) Real.pi →
      arcInt γj γk Δ g ψ = arcSum Δ a b g ψ := by
    filter_upwards [hEc.ae_notMem volume] with ψ hψE hψ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hψ
    simp only [hE, mem_insert_iff, mem_singleton_iff, not_or] at hψE
    obtain ⟨n0, nl1, nl0, nl2, d1, d2, d3, d4, d5, d6, d7⟩ := hψE
    refine arcInt_eq_arcSum g hΔ (abs_le.mpr ⟨hψ.1.le, hψ.2⟩) n0 ?_ ?_
    · refine ⟨fun h => d1 (by linarith), fun h => d2 (by linarith), fun h => d3 (by linarith),
        fun h => d4 (by linarith), fun h => d5 (by linarith), fun h => d6 (by linarith),
        fun h => d7 (by linarith)⟩
    · exact ⟨nl1, nl0, nl2⟩
  rw [intervalIntegral.integral_congr_ae hae]
  unfold arcSum
  have i1 := intervalIntegrable_indicator_Ioc hg (arcLo Δ a b (-1)) (arcHi Δ a b (-1))
    (-Real.pi) Real.pi
  have i2 := intervalIntegrable_indicator_Ioc hg (arcLo Δ a b 0) (arcHi Δ a b 0) (-Real.pi) Real.pi
  have i3 := intervalIntegrable_indicator_Ioc hg (arcLo Δ a b 1) (arcHi Δ a b 1) (-Real.pi) Real.pi
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    integral_indicator_Ioc (hlo _) (hhi _), integral_indicator_Ioc (hlo _) (hhi _),
    integral_indicator_Ioc (hlo _) (hhi _)]

end T3

end Gap2

end

end TSPConstantL2
