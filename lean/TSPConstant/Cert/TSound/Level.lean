/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound
import TSPConstant.Limit.Triangle
import TSPCheck.Lower.T

/-!
# The level edges of the check of `T`

Helper module of WP-N5 (BLUEPRINT.md Sections 4.2 and 5.6) for Proposition 6.7 (`prop:Tcells`,
paper:961-1000) on the grid of paper:1056-1058. The level cell `l` of a grid `g` is
`(ζ_{l-1}, ζ_l]` with the exact edges `edgeR g m = ∑_{j<m} w1 · ratio^j`, which depend on `g` and
`m` only; the checker `TSPCheck.T.levelAt` bounds them by rounded steps (`edgeAt_ok`), and a used
level has `0 < ζ_{l-1} < ζ_l` with machine bounds of both edges and of the width
(`levelAt_ok`). The edges increase (`edgeR_mono`), so the level cells of a grid are disjoint.
-/

namespace TSPConstant

namespace WP_N5

open TSPCheck

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The edge `ζ_m = ∑_{j<m} w1 · ratio^j` of the grid `g` (Proposition 6.7, paper:1056). -/
noncomputable def edgeR (g : TGrid) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (g.w1 : ℝ) * (g.ratio : ℝ) ^ j

/-- The width `ζ_{m+1} - ζ_m = w1 · ratio^m`. -/
theorem edgeR_succ (g : TGrid) (m : ℕ) :
    edgeR g (m + 1) = edgeR g m + (g.w1 : ℝ) * (g.ratio : ℝ) ^ m := by
  simp only [edgeR, Finset.sum_range_succ]

/-- The edges increase for `w1 > 0` and `ratio > 0`. -/
theorem edgeR_mono (g : TGrid) (hw : 0 < (g.w1 : ℝ)) (hr : 0 < (g.ratio : ℝ)) {m m' : ℕ}
    (h : m ≤ m') : edgeR g m ≤ edgeR g m' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun j _ _ => (mul_pos hw (pow_pos hr j)).le

/-- The soundness of the edge bounds `e` at the index `m`. -/
def EdgeOK (g : TGrid) (m : ℕ) (e : T.Edge α) : Prop :=
  Elem.Lo e.eLo (edgeR g m) ∧ Elem.Hi e.eHi (edgeR g m) ∧
    Elem.Lo e.wLo ((g.w1 : ℝ) * (g.ratio : ℝ) ^ m) ∧
    Elem.Hi e.wHi ((g.w1 : ℝ) * (g.ratio : ℝ) ^ m)

theorem edgeStep_ok (g : TGrid) (hw : 0 ≤ (g.w1 : ℝ)) (hr : 0 ≤ (g.ratio : ℝ))
    {rLo rHi : α × Bool} (hrl : Elem.Lo rLo (g.ratio : ℝ)) (hrh : Elem.Hi rHi (g.ratio : ℝ))
    {m : ℕ} {e : T.Edge α} (h : EdgeOK g m e) : EdgeOK g (m + 1) (T.edgeStep rLo rHi e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp : 0 ≤ (g.w1 : ℝ) * (g.ratio : ℝ) ^ m := mul_nonneg hw (pow_nonneg hr m)
  have e2 : (g.w1 : ℝ) * (g.ratio : ℝ) ^ (m + 1) = (g.w1 : ℝ) * (g.ratio : ℝ) ^ m * g.ratio := by
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edgeR_succ]
    exact Elem.lo_add h1 h3
  · rw [edgeR_succ]
    exact Elem.hi_add h2 h4
  · rw [e2]
    exact Elem.lo_mul h3 hrl hp hr
  · rw [e2]
    exact Elem.hi_mul h4 hrh hp hr

theorem edgeIter_ok (g : TGrid) (hw : 0 ≤ (g.w1 : ℝ)) (hr : 0 ≤ (g.ratio : ℝ))
    {rLo rHi : α × Bool} (hrl : Elem.Lo rLo (g.ratio : ℝ)) (hrh : Elem.Hi rHi (g.ratio : ℝ)) :
    ∀ (n m : ℕ) (e : T.Edge α), EdgeOK g m e → EdgeOK g (m + n) (T.edgeIter rLo rHi n e) := by
  intro n
  induction n with
  | zero => intro m e h; simpa [T.edgeIter] using h
  | succ n ih =>
    intro m e h
    have := ih (m + 1) _ (edgeStep_ok g hw hr hrl hrh h)
    rw [show m + (n + 1) = m + 1 + n by ring]
    simpa [T.edgeIter] using this

/-- **Soundness of the edge bounds**: `edgeAt g m` bounds `ζ_m` and `w1 · ratio^m`. -/
theorem edgeAt_ok (g : TGrid) (hw : 0 ≤ (g.w1 : ℝ)) (hr : 0 ≤ (g.ratio : ℝ)) (m : ℕ) :
    EdgeOK g m (T.edgeAt g m : T.Edge α) := by
  have hW := Elem.lo_hi_of_encl (Encl.ofRat (α := α) g.w1)
  have hR := Elem.lo_hi_of_encl (Encl.ofRat (α := α) g.ratio)
  have h0 : EdgeOK g 0 (⟨Elem.zLo, Elem.zHi, ((Ival.ofRat g.w1 : Ival α).lo,
      (Ival.ofRat g.w1 : Ival α).ok), ((Ival.ofRat g.w1 : Ival α).hi,
      (Ival.ofRat g.w1 : Ival α).ok)⟩ : T.Edge α) := by
    refine ⟨Elem.lo_zLo (by simp [edgeR]), Elem.hi_zHi (by simp [edgeR]), ?_, ?_⟩
    · simpa using hW.1
    · simpa using hW.2
  have := edgeIter_ok g hw hr hR.1 hR.2 m 0 _ h0
  simpa [T.edgeAt] using this

/-- **Soundness of a used level** (Proposition 6.7, the level cell `(ζ_{l-1}, ζ_l]`). -/
theorem levelAt_ok (g : TGrid) (l : ℕ) (h : (T.levelAt g l : T.Level α).ok = true) :
    2 ≤ l ∧ 0 < (g.w1 : ℝ) ∧ 0 < (g.ratio : ℝ) ∧
    (T.levelAt g l : T.Level α).zlo.2 = true ∧
    0 < vl (T.levelAt g l : T.Level α).zlo.1 ∧
    vl (T.levelAt g l : T.Level α).zlo.1 ≤ edgeR g (l - 1) ∧
    Elem.Lo (T.levelAt g l : T.Level α).zlo (edgeR g (l - 1)) ∧
    Elem.Hi (T.levelAt g l : T.Level α).zhi (edgeR g l) ∧
    (T.levelAt g l : T.Level α).zhi.2 = true ∧
    Elem.Lo (T.levelAt g l : T.Level α).w (edgeR g l - edgeR g (l - 1)) ∧
    (T.levelAt g l : T.Level α).w.2 = true ∧
    0 < vl (T.levelAt g l : T.Level α).w.1 := by
  simp only [T.levelAt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hw⟩, hr⟩, hz2⟩, hzp⟩, hzh⟩, hw2⟩, hwp⟩, -⟩ := h
  have hwR : 0 < (g.w1 : ℝ) := by exact_mod_cast hw
  have hrR : 0 < (g.ratio : ℝ) := by exact_mod_cast hr
  obtain ⟨h1, h2, h3, h4⟩ := edgeAt_ok (α := α) g hwR.le hrR.le (l - 1)
  have hl1 : l - 1 + 1 = l := by omega
  have hwid : edgeR g l - edgeR g (l - 1) = (g.w1 : ℝ) * (g.ratio : ℝ) ^ (l - 1) := by
    rw [← hl1, edgeR_succ]
    simp only [hl1]
    ring
  refine ⟨hl, hwR, hrR, hz2, (Elem.pos_spec hzp).2, (h1 hz2).2, h1, ?_, hzh, ?_, hw2,
    (Elem.pos_spec hwp).2⟩
  · have := Elem.hi_add h2 h4
    rwa [← edgeR_succ, hl1] at this
  · rw [hwid]
    exact h3

end WP_N5

end TSPConstant
