/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriDeriv

/-!
# G12 (iii): real pair quantities of two circles and their monotonicity

For a pair of circles with centre distance `d` and radii `rᵢ`, `rⱼ`:

* `trGam d rᵢ rⱼ = (d² + rᵢ² - rⱼ²)/(2 d rᵢ)` (`cos` of the half-angle of the arc of circle `i`
  inside disc `j`), `trA d rᵢ rⱼ = (d² + rᵢ² - rⱼ²)/(2d)` (signed distance from `cᵢ` to the radical
  line), `trH d rᵢ rⱼ = √(f₁⁺ f₂⁺ f₃⁺ f₄)/(2d)` (half chord, with `f⁺ = max(f, 0)`);
* `Cross d rᵢ rⱼ`: `0 < d`, `|rᵢ - rⱼ| < d < rᵢ + rⱼ` (the circles cross);
* monotonicity in each argument with the sign conditions of `_pair_geom` of `vp_geom_tri.py`:
  `γ` decreases in `rⱼ`, has the sign of `d² + rⱼ² - rᵢ²` in `d` and of `rᵢ² + rⱼ² - d²` in `rᵢ`;
  `a` increases in `rᵢ`, decreases in `rⱼ`, has the sign of `d² + rⱼ² - rᵢ²` in `d`; `h²` has the
  sign of `aⱼᵢ` in `rᵢ`, of `aᵢⱼ` in `rⱼ` and of `-aᵢⱼ aⱼᵢ` in `d`. Each statement is for two
  points of a segment, with the sign condition at one end (the end where it implies the sign
  on the whole segment);
* `trH_eq`: for crossing circles `h = √(rᵢ² - aᵢⱼ²)`, and `0 ≤ h ≤ min(rᵢ, rⱼ)`, `|aᵢⱼ| ≤ rᵢ`.
-/

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

/-- `γᵢⱼ = (d² + rᵢ² - rⱼ²)/(2 d rᵢ)`. -/
def trGam (d ri rj : ℝ) : ℝ := (d ^ 2 + ri ^ 2 - rj ^ 2) / (2 * d * ri)

/-- `aᵢⱼ = (d² + rᵢ² - rⱼ²)/(2d)`. -/
def trA (d ri rj : ℝ) : ℝ := (d ^ 2 + ri ^ 2 - rj ^ 2) / (2 * d)

/-- The product under the root of the half chord, with the first three factors clamped at `0`. -/
def trK (d ri rj : ℝ) : ℝ :=
  max 0 (d + ri - rj) * max 0 (d - ri + rj) * max 0 (ri + rj - d) * (ri + rj + d)

/-- The half chord `h = √K/(2d)`. -/
def trH (d ri rj : ℝ) : ℝ := √(trK d ri rj) / (2 * d)

/-- The circles cross: `0 < d`, `|rᵢ - rⱼ| < d < rᵢ + rⱼ`. -/
def Cross (d ri rj : ℝ) : Prop := 0 < d ∧ ri - rj < d ∧ rj - ri < d ∧ d < ri + rj

theorem Cross.ri_pos {d ri rj : ℝ} (h : Cross d ri rj) : 0 < ri := by
  obtain ⟨-, h2, h3, h4⟩ := h; linarith

theorem Cross.rj_pos {d ri rj : ℝ} (h : Cross d ri rj) : 0 < rj := by
  obtain ⟨-, h2, h3, h4⟩ := h; linarith

theorem Cross.symm {d ri rj : ℝ} (h : Cross d ri rj) : Cross d rj ri := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, h3, h2, by linarith⟩

theorem trK_eq {d ri rj : ℝ} (h : Cross d ri rj) :
    trK d ri rj = 4 * d ^ 2 * ri ^ 2 - (d ^ 2 + ri ^ 2 - rj ^ 2) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold trK
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem trK_pos {d ri rj : ℝ} (h : Cross d ri rj) : 0 < trK d ri rj := by
  have hc := h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold trK
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  have := hc.ri_pos
  have := hc.rj_pos
  apply mul_pos (mul_pos (mul_pos _ _) _) _ <;> linarith

/-- `h² = rᵢ² - aᵢⱼ²` for crossing circles. -/
theorem trH_sq {d ri rj : ℝ} (h : Cross d ri rj) : trH d ri rj ^ 2 = ri ^ 2 - trA d ri rj ^ 2 := by
  have hd := h.1
  unfold trH trA
  rw [div_pow, Real.sq_sqrt (trK_pos h).le, trK_eq h]
  field_simp
  ring

theorem trH_pos {d ri rj : ℝ} (h : Cross d ri rj) : 0 < trH d ri rj := by
  unfold trH
  exact div_pos (Real.sqrt_pos.mpr (trK_pos h)) (by linarith [h.1])

theorem trH_nonneg (d ri rj : ℝ) (hd : 0 ≤ d) : 0 ≤ trH d ri rj := by
  unfold trH
  positivity

theorem trH_symm (d ri rj : ℝ) : trH d ri rj = trH d rj ri := by
  unfold trH trK
  rw [show d + rj - ri = d - ri + rj by ring, show d - rj + ri = d + ri - rj by ring,
    show rj + ri - d = ri + rj - d by ring, show rj + ri + d = ri + rj + d by ring]
  ring_nf

theorem trA_add (d ri rj : ℝ) (hd : d ≠ 0) : trA d ri rj + trA d rj ri = d := by
  unfold trA; field_simp; ring

theorem trGam_eq (d ri rj : ℝ) (hri : ri ≠ 0) : trGam d ri rj = trA d ri rj / ri := by
  unfold trGam trA
  rw [div_div, mul_assoc]

theorem trA_sq_lt {d ri rj : ℝ} (h : Cross d ri rj) : trA d ri rj ^ 2 < ri ^ 2 := by
  have := trH_sq h
  have := trH_pos h
  nlinarith

theorem abs_trA_le {d ri rj : ℝ} (h : Cross d ri rj) : |trA d ri rj| ≤ ri := by
  have h1 := trA_sq_lt h
  have h2 := h.ri_pos
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (trA d ri rj + ri), sq_nonneg (trA d ri rj - ri)]

theorem trH_le_left {d ri rj : ℝ} (h : Cross d ri rj) : trH d ri rj ≤ ri := by
  have h1 := trH_sq h
  have h2 := h.ri_pos
  have h3 := trH_pos h
  nlinarith [sq_nonneg (trA d ri rj)]

theorem trH_le_right {d ri rj : ℝ} (h : Cross d ri rj) : trH d ri rj ≤ rj := by
  rw [trH_symm]; exact trH_le_left h.symm

theorem abs_trGam_lt {d ri rj : ℝ} (h : Cross d ri rj) : |trGam d ri rj| < 1 := by
  rw [trGam_eq d ri rj h.ri_pos.ne', abs_div, abs_of_pos h.ri_pos, div_lt_one h.ri_pos]
  have h1 := trA_sq_lt h
  have h2 := h.ri_pos
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (trA d ri rj + ri), sq_nonneg (trA d ri rj - ri)]

/-! ## Monotonicity of `γ` -/

theorem trGam_anti_rj {d ri r1 r2 : ℝ} (hd : 0 < d) (hri : 0 < ri) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    trGam d ri r2 ≤ trGam d ri r1 := by
  unfold trGam
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem trGam_mono_d {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2) (hri : 0 < ri)
    (hs : 0 < d1 ^ 2 + rj ^ 2 - ri ^ 2) : trGam d1 ri rj ≤ trGam d2 ri rj := by
  unfold trGam
  have h2 : 0 < d2 := h1.trans_le h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (d2 - d1) * (d1 * d2 + rj ^ 2 - ri ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d1 * ri) - (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d2 * ri) =
      2 * ri * ((d2 - d1) * (d1 * d2 + rj ^ 2 - ri ^ 2)) := by ring
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ri) hp]

theorem trGam_anti_d {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2) (hri : 0 < ri)
    (hs : d2 ^ 2 + rj ^ 2 - ri ^ 2 < 0) : trGam d2 ri rj ≤ trGam d1 ri rj := by
  unfold trGam
  have h2 : 0 < d2 := h1.trans_le h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (d2 - d1) * (-(d1 * d2 + rj ^ 2 - ri ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d1 * ri) - (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d2 * ri) =
      2 * ri * ((d2 - d1) * (d1 * d2 + rj ^ 2 - ri ^ 2)) := by ring
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ri) hp]

theorem trGam_mono_ri {d r1 r2 rj : ℝ} (hd : 0 < d) (h1 : 0 < r1) (h12 : r1 ≤ r2)
    (hs : 0 < r1 ^ 2 + rj ^ 2 - d ^ 2) : trGam d r1 rj ≤ trGam d r2 rj := by
  unfold trGam
  have h2 : 0 < r2 := h1.trans_le h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (r2 - r1) * (r1 * r2 + rj ^ 2 - d ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : (d ^ 2 + r2 ^ 2 - rj ^ 2) * (2 * d * r1) - (d ^ 2 + r1 ^ 2 - rj ^ 2) * (2 * d * r2) =
      2 * d * ((r2 - r1) * (r1 * r2 + rj ^ 2 - d ^ 2)) := by ring
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * d) hp]

theorem trGam_anti_ri {d r1 r2 rj : ℝ} (hd : 0 < d) (h1 : 0 < r1) (h12 : r1 ≤ r2)
    (hs : r2 ^ 2 + rj ^ 2 - d ^ 2 < 0) : trGam d r2 rj ≤ trGam d r1 rj := by
  unfold trGam
  have h2 : 0 < r2 := h1.trans_le h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (r2 - r1) * (-(r1 * r2 + rj ^ 2 - d ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : (d ^ 2 + r2 ^ 2 - rj ^ 2) * (2 * d * r1) - (d ^ 2 + r1 ^ 2 - rj ^ 2) * (2 * d * r2) =
      2 * d * ((r2 - r1) * (r1 * r2 + rj ^ 2 - d ^ 2)) := by ring
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * d) hp]

/-! ## Monotonicity of `a` -/

theorem trA_mono_ri {d r1 r2 rj : ℝ} (hd : 0 < d) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    trA d r1 rj ≤ trA d r2 rj := by
  unfold trA
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem trA_anti_rj {d ri r1 r2 : ℝ} (hd : 0 < d) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    trA d ri r2 ≤ trA d ri r1 := by
  unfold trA
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem trA_mono_d {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2)
    (hs : 0 < d1 ^ 2 + rj ^ 2 - ri ^ 2) : trA d1 ri rj ≤ trA d2 ri rj := by
  unfold trA
  have h2 : 0 < d2 := h1.trans_le h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (d2 - d1) * (d1 * d2 + rj ^ 2 - ri ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d1) - (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d2) =
      2 * ((d2 - d1) * (d1 * d2 + rj ^ 2 - ri ^ 2)) := by ring
  nlinarith

theorem trA_anti_d {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2)
    (hs : d2 ^ 2 + rj ^ 2 - ri ^ 2 < 0) : trA d2 ri rj ≤ trA d1 ri rj := by
  unfold trA
  have h2 : 0 < d2 := h1.trans_le h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (d2 - d1) * (-(d1 * d2 + rj ^ 2 - ri ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have key : (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d1) - (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (2 * d2) =
      2 * ((d2 - d1) * (d1 * d2 + rj ^ 2 - ri ^ 2)) := by ring
  nlinarith

/-! ## Monotonicity of the half chord -/

/-- `4d² h² = 4d²rᵢ² - (d² + rᵢ² - rⱼ²)²` as a polynomial in the arguments. -/
def trQ (d ri rj : ℝ) : ℝ := 4 * d ^ 2 * ri ^ 2 - (d ^ 2 + ri ^ 2 - rj ^ 2) ^ 2

theorem trH_eq_sqrt {d ri rj : ℝ} (h : Cross d ri rj) : trH d ri rj = √(trQ d ri rj) / (2 * d) := by
  unfold trH trQ; rw [trK_eq h]

/-- `h` is monotone in `Q/d²` (`h = √(Q/(4d²))`). -/
theorem trH_eq_sqrt' {d ri rj : ℝ} (h : Cross d ri rj) :
    trH d ri rj = √(trQ d ri rj / (4 * d ^ 2)) := by
  rw [trH_eq_sqrt h, Real.sqrt_div' _ (by positivity)]
  congr 1
  rw [show (4 : ℝ) * d ^ 2 = (2 * d) ^ 2 by ring, Real.sqrt_sq (by linarith [h.1])]

theorem trH_le_of {d1 ri1 rj1 d2 ri2 rj2 : ℝ} (h1 : Cross d1 ri1 rj1) (h2 : Cross d2 ri2 rj2)
    (hle : trQ d1 ri1 rj1 / (4 * d1 ^ 2) ≤ trQ d2 ri2 rj2 / (4 * d2 ^ 2)) :
    trH d1 ri1 rj1 ≤ trH d2 ri2 rj2 := by
  rw [trH_eq_sqrt' h1, trH_eq_sqrt' h2]
  exact Real.sqrt_le_sqrt hle

/-- In `rᵢ`: `Q/d²` increases when `d² + rⱼ² - rᵢ² > 0` at both ends. -/
theorem trQ_mono_ri {d r1 r2 rj : ℝ} (hd : 0 < d) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2)
    (hs1 : 0 < d ^ 2 + rj ^ 2 - r1 ^ 2) (hs2 : 0 < d ^ 2 + rj ^ 2 - r2 ^ 2) :
    trQ d r1 rj / (4 * d ^ 2) ≤ trQ d r2 rj / (4 * d ^ 2) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have key : trQ d r2 rj - trQ d r1 rj =
      (r2 ^ 2 - r1 ^ 2) * ((d ^ 2 + rj ^ 2 - r1 ^ 2) + (d ^ 2 + rj ^ 2 - r2 ^ 2)) := by
    unfold trQ; ring
  nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ r2 ^ 2 - r1 ^ 2) (by linarith :
    (0 : ℝ) ≤ (d ^ 2 + rj ^ 2 - r1 ^ 2) + (d ^ 2 + rj ^ 2 - r2 ^ 2))]

theorem trQ_anti_ri {d r1 r2 rj : ℝ} (hd : 0 < d) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2)
    (hs1 : d ^ 2 + rj ^ 2 - r1 ^ 2 < 0) (hs2 : d ^ 2 + rj ^ 2 - r2 ^ 2 < 0) :
    trQ d r2 rj / (4 * d ^ 2) ≤ trQ d r1 rj / (4 * d ^ 2) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have key : trQ d r2 rj - trQ d r1 rj =
      (r2 ^ 2 - r1 ^ 2) * ((d ^ 2 + rj ^ 2 - r1 ^ 2) + (d ^ 2 + rj ^ 2 - r2 ^ 2)) := by
    unfold trQ; ring
  nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ r2 ^ 2 - r1 ^ 2) (by linarith :
    (0 : ℝ) ≤ -((d ^ 2 + rj ^ 2 - r1 ^ 2) + (d ^ 2 + rj ^ 2 - r2 ^ 2)))]

theorem trQ_symm (d ri rj : ℝ) : trQ d ri rj = trQ d rj ri := by unfold trQ; ring

theorem trQ_mono_rj {d ri r1 r2 : ℝ} (hd : 0 < d) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2)
    (hs1 : 0 < d ^ 2 + ri ^ 2 - r1 ^ 2) (hs2 : 0 < d ^ 2 + ri ^ 2 - r2 ^ 2) :
    trQ d ri r1 / (4 * d ^ 2) ≤ trQ d ri r2 / (4 * d ^ 2) := by
  rw [trQ_symm d ri r1, trQ_symm d ri r2]; exact trQ_mono_ri hd h1 h12 hs1 hs2

theorem trQ_anti_rj {d ri r1 r2 : ℝ} (hd : 0 < d) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2)
    (hs1 : d ^ 2 + ri ^ 2 - r1 ^ 2 < 0) (hs2 : d ^ 2 + ri ^ 2 - r2 ^ 2 < 0) :
    trQ d ri r2 / (4 * d ^ 2) ≤ trQ d ri r1 / (4 * d ^ 2) := by
  rw [trQ_symm d ri r1, trQ_symm d ri r2]; exact trQ_anti_ri hd h1 h12 hs1 hs2

/-- In `d`: `Q/(4d²) = rᵢ² - (t + K)²/(4t)` with `t = d²`, `K = rᵢ² - rⱼ²`; it decreases when
`(t + K)(t - K) > 0` at both ends and increases when it is negative at both ends. -/
theorem trQ_d_diff {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h2 : 0 < d2) :
    trQ d2 ri rj / (4 * d2 ^ 2) - trQ d1 ri rj / (4 * d1 ^ 2) =
      (d2 ^ 2 - d1 ^ 2) * ((ri ^ 2 - rj ^ 2) ^ 2 - d1 ^ 2 * d2 ^ 2) / (4 * d1 ^ 2 * d2 ^ 2) := by
  unfold trQ
  field_simp
  ring

theorem trQ_anti_d {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2)
    (hs1 : 0 < (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (d1 ^ 2 + rj ^ 2 - ri ^ 2))
    (hs2 : 0 < (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (d2 ^ 2 + rj ^ 2 - ri ^ 2)) :
    trQ d2 ri rj / (4 * d2 ^ 2) ≤ trQ d1 ri rj / (4 * d1 ^ 2) := by
  have h2 : 0 < d2 := h1.trans_le h12
  rw [← sub_nonpos, trQ_d_diff h1 h2]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have e1 : (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (d1 ^ 2 + rj ^ 2 - ri ^ 2) = d1 ^ 4 - (ri ^ 2 - rj ^ 2) ^ 2 := by
    ring
  have hd : d1 ^ 2 ≤ d2 ^ 2 := by nlinarith
  have : (ri ^ 2 - rj ^ 2) ^ 2 - d1 ^ 2 * d2 ^ 2 ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) this

theorem trQ_mono_d {d1 d2 ri rj : ℝ} (h1 : 0 < d1) (h12 : d1 ≤ d2)
    (hs1 : (d1 ^ 2 + ri ^ 2 - rj ^ 2) * (d1 ^ 2 + rj ^ 2 - ri ^ 2) < 0)
    (hs2 : (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (d2 ^ 2 + rj ^ 2 - ri ^ 2) < 0) :
    trQ d1 ri rj / (4 * d1 ^ 2) ≤ trQ d2 ri rj / (4 * d2 ^ 2) := by
  have h2 : 0 < d2 := h1.trans_le h12
  rw [← sub_nonneg, trQ_d_diff h1 h2]
  apply div_nonneg _ (by positivity)
  have e2 : (d2 ^ 2 + ri ^ 2 - rj ^ 2) * (d2 ^ 2 + rj ^ 2 - ri ^ 2) = d2 ^ 4 - (ri ^ 2 - rj ^ 2) ^ 2 := by
    ring
  have hd : d1 ^ 2 ≤ d2 ^ 2 := by nlinarith
  have : 0 ≤ (ri ^ 2 - rj ^ 2) ^ 2 - d1 ^ 2 * d2 ^ 2 := by nlinarith
  exact mul_nonneg (by linarith) this

/-! ## Unit vectors -/

/-- `a/√(a² + c)` is nondecreasing in `a` for `c ≥ 0`. -/
theorem div_sqrt_mono {a1 a2 c : ℝ} (hc : 0 ≤ c) (h : a1 ≤ a2) :
    a1 / √(a1 ^ 2 + c) ≤ a2 / √(a2 ^ 2 + c) := by
  rcases le_or_gt a1 0 with ha1 | ha1
  · rcases le_or_gt a2 0 with ha2 | ha2
    · -- both nonpositive
      rcases eq_or_lt_of_le ha2 with h2 | h2
      · rw [h2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          zero_div]
        exact div_nonpos_of_nonpos_of_nonneg ha1 (Real.sqrt_nonneg _)
      have hs1 : 0 < √(a1 ^ 2 + c) := Real.sqrt_pos.mpr (by nlinarith)
      have hs2 : 0 < √(a2 ^ 2 + c) := Real.sqrt_pos.mpr (by nlinarith)
      rw [div_le_div_iff₀ hs1 hs2]
      -- a1 √(a2² + c) ≤ a2 √(a1² + c), i.e. (-a2) √(a1² + c) ≤ (-a1) √(a2² + c)
      have k1 : (-a2) * √(a1 ^ 2 + c) = √(a2 ^ 2 * (a1 ^ 2 + c)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_neg h2]
      have k2 : (-a1) * √(a2 ^ 2 + c) = √(a1 ^ 2 * (a2 ^ 2 + c)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonpos ha1]
      have : √(a2 ^ 2 * (a1 ^ 2 + c)) ≤ √(a1 ^ 2 * (a2 ^ 2 + c)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hc (by nlinarith : (0 : ℝ) ≤ a1 ^ 2 - a2 ^ 2)])
      linarith
    · exact (div_nonpos_of_nonpos_of_nonneg ha1 (Real.sqrt_nonneg _)).trans
        (div_nonneg ha2.le (Real.sqrt_nonneg _))
  · have ha2 : 0 < a2 := ha1.trans_le h
    have hs1 : 0 < √(a1 ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < √(a2 ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hs1 hs2]
    have k1 : a1 * √(a2 ^ 2 + c) = √(a1 ^ 2 * (a2 ^ 2 + c)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha1.le]
    have k2 : a2 * √(a1 ^ 2 + c) = √(a2 ^ 2 * (a1 ^ 2 + c)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha2.le]
    have : √(a1 ^ 2 * (a2 ^ 2 + c)) ≤ √(a2 ^ 2 * (a1 ^ 2 + c)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hc (by nlinarith : (0 : ℝ) ≤ a2 ^ 2 - a1 ^ 2)])
    linarith

/-- For `a > 0`, `a/√(a² + c)` is nonincreasing in `c ≥ 0`. -/
theorem div_sqrt_anti_pos {a c1 c2 : ℝ} (ha : 0 < a) (hc : 0 ≤ c1) (h : c1 ≤ c2) :
    a / √(a ^ 2 + c2) ≤ a / √(a ^ 2 + c1) :=
  div_le_div_of_nonneg_left ha.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by linarith))

/-- For `a < 0`, `a/√(a² + c)` is nondecreasing in `c ≥ 0`. -/
theorem div_sqrt_mono_neg {a c1 c2 : ℝ} (ha : a < 0) (hc : 0 ≤ c1) (h : c1 ≤ c2) :
    a / √(a ^ 2 + c1) ≤ a / √(a ^ 2 + c2) := by
  have := div_sqrt_anti_pos (a := -a) (by linarith) hc h
  rw [neg_sq] at this
  rw [neg_div, neg_div] at this
  linarith

/-- For `a ≥ 0`, `a/√(a² + c)` is nonincreasing in `c ≥ 0`. -/
theorem div_sqrt_anti_nonneg {a c1 c2 : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c1) (h : c1 ≤ c2) :
    a / √(a ^ 2 + c2) ≤ a / √(a ^ 2 + c1) := by
  rcases eq_or_lt_of_le ha with h0 | h0
  · rw [← h0]; simp
  · exact div_sqrt_anti_pos h0 hc h

/-- For `a ≤ 0`, `a/√(a² + c)` is nondecreasing in `c ≥ 0`. -/
theorem div_sqrt_mono_nonpos {a c1 c2 : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c1) (h : c1 ≤ c2) :
    a / √(a ^ 2 + c1) ≤ a / √(a ^ 2 + c2) := by
  rcases eq_or_lt_of_le ha with h0 | h0
  · rw [h0]; simp
  · exact div_sqrt_mono_neg h0 hc h

theorem abs_div_sqrt_le (a c : ℝ) (hc : 0 ≤ c) : |a / √(a ^ 2 + c)| ≤ 1 := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  have hs : 0 < √(a ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hs, div_le_one hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

end T3

end Gap2

end

end TSPConstantL2
