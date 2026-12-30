/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemmas O4(a), O4(b), O5 (ray intervals) and the exclusion of `R₂ ∪ R₃` (Lemma O7)

Statements O4, O5 and the geometric part of O7 of `lean_lower2/PLAN.md` Section 3.3 (Lemmas O4,
O5, O7 of `gap2/overlap/DESIGN_OVERLAP.md`, Sections 4.7, 4.8, 4.10 of the proof note), pointwise
forms. Points are `ℝ × ℝ` with the Euclidean distance `ed`, which is by definition phase-1
`BHHBounds.euclidDist`, and `disc c r` is phase-1 `TSPConstant.cdisk c r` (empty for `r < 0`).

* `disc_subset_disc_of_le`, `disc_subset_disc_of_ge` (Lemma O4(a)): a disc about `c₀` of radius at
  most `R - |c - c₀|` lies in `B(c, R)`, and `B(c, R)` lies in the disc about `c₀` of radius at least
  `R + |c - c₀|`; taken for every `z` of a set, these give the inner and outer discs of a box.
* `disc_ray_mono` (Lemma O4(b)): along a ray, `B(q e, W(q)) ⊆ B(q' e, W(q'))` for `q ≤ q'` when `W`
  grows at least as fast as `q` (assumption T).
* `not_mem_Rset` (Lemma O7): a certified `|x - p| > σ_W (|x| - r)` excludes `x` from
  `R = {x : |x - p| ≤ σ_W (|x| - r)}`.
* `mem_disc_ray_iff`, `ray_sure`, `ray_possible`, `ray_quad_iff` (Lemma O5): on the ray
  `x_c + r e`, membership in `B(c, R)` is `r² - 2 b r + d² - R² ≤ 0` with `b = (c - x_c)·e`; the
  set at `b_min` (sure) is contained in the set at every `b ≥ b_min`, which is contained in the set
  at `b_max` (possible); the set is `[b - √(b² - k), b + √(b² - k)]` (`k = d² - R²`) and
  `r₋ = k / r₊`.
-/

open Set

namespace TSPConstantL2.Overlap

noncomputable section

/-- The Euclidean distance on `ℝ × ℝ` (phase-1 `BHHBounds.euclidDist`, by definition). -/
def ed (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The closed disc `{q : |q - c| ≤ r}` (phase-1 `TSPConstant.cdisk c r`). -/
def disc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {q | ed q c ≤ r}

/-- The point as a complex number. -/
def toC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

theorem ed_eq_norm (p q : ℝ × ℝ) : ed p q = ‖toC p - toC q‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rfl

theorem ed_nonneg (p q : ℝ × ℝ) : 0 ≤ ed p q := Real.sqrt_nonneg _

theorem ed_comm (p q : ℝ × ℝ) : ed p q = ed q p := by
  rw [ed_eq_norm, ed_eq_norm, norm_sub_rev]

theorem ed_triangle (p q r : ℝ × ℝ) : ed p r ≤ ed p q + ed q r := by
  rw [ed_eq_norm, ed_eq_norm, ed_eq_norm]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem ed_sq (p q : ℝ × ℝ) : ed p q ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-! ### Lemma O4(a) and O4(b) -/

/-- **Lemma O4(a), inner disc**: `B(c₀, r) ⊆ B(c, R)` when `r ≤ R - |c - c₀|`. -/
theorem disc_subset_disc_of_le {c c0 : ℝ × ℝ} {r R : ℝ} (h : r ≤ R - ed c c0) :
    disc c0 r ⊆ disc c R := fun q hq => by
  have := ed_triangle q c0 c
  have h2 : ed c0 c = ed c c0 := ed_comm _ _
  simp only [disc, mem_setOf_eq] at hq ⊢
  linarith

/-- **Lemma O4(a), outer disc**: `B(c, R) ⊆ B(c₀, r)` when `R + |c - c₀| ≤ r`. -/
theorem disc_subset_disc_of_ge {c c0 : ℝ × ℝ} {r R : ℝ} (h : R + ed c c0 ≤ r) :
    disc c R ⊆ disc c0 r := fun q hq => by
  have := ed_triangle q c c0
  simp only [disc, mem_setOf_eq] at hq ⊢
  linarith

/-- Over a family of discs `B(c z, R z)`, `z ∈ Z`: a disc about `c₀` whose radius is below every
`R z - |c z - c₀|` lies in all of them (`inf` form of Lemma O4(a)). -/
theorem disc_subset_iInter {ι : Type*} {c : ι → ℝ × ℝ} {R : ι → ℝ} {c0 : ℝ × ℝ} {r : ℝ}
    (h : ∀ z, r ≤ R z - ed (c z) c0) : disc c0 r ⊆ ⋂ z, disc (c z) (R z) :=
  subset_iInter fun z => disc_subset_disc_of_le (h z)

/-- `sup` form of Lemma O4(a): every `B(c z, R z)` lies in one disc about `c₀`. -/
theorem iUnion_subset_disc {ι : Type*} {c : ι → ℝ × ℝ} {R : ι → ℝ} {c0 : ℝ × ℝ} {r : ℝ}
    (h : ∀ z, R z + ed (c z) c0 ≤ r) : (⋃ z, disc (c z) (R z)) ⊆ disc c0 r :=
  iUnion_subset fun z => disc_subset_disc_of_ge (h z)

/-- The point `q e`. -/
def smulPt (q : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := (q * e.1, q * e.2)

theorem ed_smulPt (q q' : ℝ) {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    ed (smulPt q e) (smulPt q' e) = |q - q'| := by
  unfold ed smulPt
  rw [show (q * e.1 - q' * e.1) ^ 2 + (q * e.2 - q' * e.2) ^ 2 = (q - q') ^ 2 *
    (e.1 ^ 2 + e.2 ^ 2) by ring, he, mul_one, Real.sqrt_sq_eq_abs]

/-- **Lemma O4(b)**: along a ray with unit direction `e`, `B(q e, W q) ⊆ B(q' e, W q')` for
`q ≤ q'` when `W q' - W q ≥ q' - q` (slope at least 1, assumption T). -/
theorem disc_ray_mono {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (W : ℝ → ℝ) {q q' : ℝ}
    (hqq : q ≤ q') (hW : q' - q ≤ W q' - W q) :
    disc (smulPt q e) (W q) ⊆ disc (smulPt q' e) (W q') := by
  refine disc_subset_disc_of_ge ?_
  rw [ed_smulPt q q' he, abs_of_nonpos (by linarith)]
  linarith

/-- For the affine radius `W q = (q - c - t)/κ - r₃` of phase 2 (`0 < κ ≤ 1`), the slope
condition of `disc_ray_mono` holds. -/
theorem wR_slope {κ c t r3 q q' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hqq : q ≤ q') :
    q' - q ≤ ((q' - c - t) / κ - r3) - ((q - c - t) / κ - r3) := by
  have : ((q' - c - t) / κ - r3) - ((q - c - t) / κ - r3) = (q' - q) / κ := by
    field_simp; ring
  rw [this, le_div_iff₀ hκ]
  nlinarith

/-! ### Lemma O7: the exclusion of `R₂ ∪ R₃` -/

/-- `R = {x : |x - p| ≤ σ_W (|x| - r)}` (DESIGN Lemma 4 with check C3 correction 1). -/
def Rset (p : ℝ × ℝ) (r σW : ℝ) : Set (ℝ × ℝ) := {x | ed x p ≤ σW * (ed x (0, 0) - r)}

/-- **Lemma O7, exclusion**: with `|x| = r₃ + u` and `|p| = r₃ - s` (`s = 0` for `p₃`), a certified
`|x - p| > σ_W (s + u)` excludes `x` from `R`. -/
theorem not_mem_Rset {p x : ℝ × ℝ} {r3 s u σW : ℝ} (hx : ed x (0, 0) = r3 + u)
    (h : σW * (s + u) < ed x p) : x ∉ Rset p (r3 - s) σW := by
  intro hR
  simp only [Rset, mem_setOf_eq, hx] at hR
  have : r3 + u - (r3 - s) = s + u := by ring
  rw [this] at hR
  linarith

/-! ### Lemma O5: sure and possible intervals on a ray -/

/-- The point `x_c + r e`. -/
def rayPt (xc e : ℝ × ℝ) (r : ℝ) : ℝ × ℝ := (xc.1 + r * e.1, xc.2 + r * e.2)

/-- **Lemma O5, the ray in a disc**: for a unit direction `e` and `R ≥ 0`, `x_c + r e ∈ B(c, R)` iff
`r² - 2 b r + (d² - R²) ≤ 0`, with `b = (c - x_c)·e` and `d = |c - x_c|`. -/
theorem mem_disc_ray_iff {xc e c : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {R : ℝ} (hR : 0 ≤ R)
    (r : ℝ) :
    rayPt xc e r ∈ disc c R ↔
      r ^ 2 - 2 * ((c.1 - xc.1) * e.1 + (c.2 - xc.2) * e.2) * r + (ed c xc ^ 2 - R ^ 2) ≤ 0 := by
  simp only [disc, mem_setOf_eq]
  have hd := ed_sq c xc
  set X := ((rayPt xc e r).1 - c.1) ^ 2 + ((rayPt xc e r).2 - c.2) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hXe : X = r ^ 2 * (e.1 ^ 2 + e.2 ^ 2) -
      2 * ((c.1 - xc.1) * e.1 + (c.2 - xc.2) * e.2) * r +
      ((c.1 - xc.1) ^ 2 + (c.2 - xc.2) ^ 2) := by
    simp only [hX, rayPt]; ring
  rw [he, mul_one] at hXe
  have key : ed (rayPt xc e r) c ≤ R ↔ X ≤ R ^ 2 := by
    unfold ed
    constructor
    · intro h
      have h1 := Real.sq_sqrt hX0
      have h2 := Real.sqrt_nonneg X
      nlinarith
    · intro h
      calc Real.sqrt X ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h
        _ = R := Real.sqrt_sq hR
  rw [key, hXe, hd]
  constructor <;> intro h <;> linarith

/-- **Lemma O5, sure set**: for `r ≥ 0`, the quadratic condition at `b_min` implies it at every
`b ≥ b_min`. -/
theorem ray_sure {b bmin k r : ℝ} (hb : bmin ≤ b) (hr : 0 ≤ r)
    (h : r ^ 2 - 2 * bmin * r + k ≤ 0) : r ^ 2 - 2 * b * r + k ≤ 0 := by
  nlinarith

/-- **Lemma O5, possible set**: for `r ≥ 0`, the condition at any `b ≤ b_max` implies it at
`b_max`. -/
theorem ray_possible {b bmax k r : ℝ} (hb : b ≤ bmax) (hr : 0 ≤ r)
    (h : r ^ 2 - 2 * b * r + k ≤ 0) : r ^ 2 - 2 * bmax * r + k ≤ 0 := by
  nlinarith

/-- The roots: for `b² ≥ k`, `r² - 2 b r + k ≤ 0` iff `b - √(b² - k) ≤ r ≤ b + √(b² - k)`. -/
theorem ray_quad_iff {b k r : ℝ} (hk : k ≤ b ^ 2) :
    r ^ 2 - 2 * b * r + k ≤ 0 ↔ b - Real.sqrt (b ^ 2 - k) ≤ r ∧ r ≤ b + Real.sqrt (b ^ 2 - k) := by
  have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 - k by linarith)
  have hs0 := Real.sqrt_nonneg (b ^ 2 - k)
  set q := Real.sqrt (b ^ 2 - k)
  have e : r ^ 2 - 2 * b * r + k = (r - (b - q)) * (r - (b + q)) := by nlinarith
  rw [e]
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.1 hc with h1 | h1
    · push_neg at h1; nlinarith
    · push_neg at h1; nlinarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- For `b² < k` no `r` satisfies the condition (the ray misses the disc). -/
theorem ray_quad_empty {b k r : ℝ} (hk : b ^ 2 < k) : ¬ (r ^ 2 - 2 * b * r + k ≤ 0) := by
  intro h; nlinarith [sq_nonneg (r - b)]

/-- `r₋ = k / r₊`: the lower root as `(d² - R²)/r₊(b)`. -/
theorem root_mul {b k : ℝ} (hk : k ≤ b ^ 2) :
    (b - Real.sqrt (b ^ 2 - k)) * (b + Real.sqrt (b ^ 2 - k)) = k := by
  have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 - k by linarith)
  nlinarith

end

end TSPConstantL2.Overlap
