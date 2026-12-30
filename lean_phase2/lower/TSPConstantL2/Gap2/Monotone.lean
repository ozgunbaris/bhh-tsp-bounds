/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Propagation

/-!
# G9: monotonicity along rays, arcs and half-angles (Lemma 3.7 (a) to (e) of the proof note)

For `0 < κ ≤ 1` and a unit vector `v`, along the ray `x = ρ v`:
* (a) `B(x, g(ρ))` increases with `ρ` (`gdisk_ray_subset`), so `k_x`, `k₀`, `A_x`, `fc` are
  nondecreasing and `Q(k, A_x)` is nonincreasing (`known_ray_mono`, `Ax_ray_mono`, `fcx_ray_mono`,
  `Qf_ray_anti`);
* (b) `1{x ∈ R_p}` is nondecreasing (`mem_regR_ray`);
* (c) along a ray of `p₁` the disc `B(p₁, w₁)` increases (the same `gdisk_ray_subset`), so
  `P(E₁ | F)` is nondecreasing (`PE1_ray_mono`);
* (d) `1{x ∈ B(p, R)}` is nonincreasing for `ρ ≥ |p|` (`mem_cdisk_ray_anti`; REPORT issue 3);
* (e) `o ∈ X` iff `(2κ - 1) r₃ ≤ (1 - κ) u - c - t` with `|x| = r₃ + u` (`origin_mem_gdisk_iff`);
* full-circle memberships: `p ∈ X` for every direction when `|x| + |p| ≤ g`, and `x ∈ R_p` when
  `|x| + |p| ≤ (|x| - |p|)/κ` (`mem_gdisk_of_norm_add_le`, `mem_regR_of_norm_add_le`).

Arcs (on the circle `|x| = ρ`, `x = ρ(cos θ, sin θ)`, `p = r(cos φ, sin φ)`):
`x ∈ B(p, R)` iff `γ ≤ cos (θ - φ)` with `γ = (ρ² + r² - R²)/(2ρr)` (`mem_cdisk_polar_iff`), that is
`|δ| ≤ arccos γ` for the angle `δ ∈ [-π, π]` of `θ - φ` when `γ ≤ 1` (`mem_iff_abs_le_halfAng`);
the sure and possible tests of Lemma 3.11 are `le_cos_of_abs_le` and `abs_le_of_le_cos` (closed
arcs, a half-angle `π` is the whole circle; REPORT issue 2). The half-angles of the `G` arcs
(`{p ∈ X}`) and the `R` arcs are nondecreasing in `ρ`, those of the `B` arcs nonincreasing
(`halfAng_G_mono`, `halfAng_R_mono`, `halfAng_B_anti`).

Lemma 3.7 (f) (`A_x` nondecreasing in `r₃` at fixed `u`) is not proved here (open item).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Rays -/

theorem sqDist_ray {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (ρ ρ' : ℝ) :
    BHHBounds.sqDist (ray v ρ) (ray v ρ') = (ρ - ρ') ^ 2 := by
  unfold BHHBounds.sqDist ray
  linear_combination (ρ - ρ') ^ 2 * hv

theorem dist_ray {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    euclidDist (ray v ρ) (ray v ρ') = ρ' - ρ := by
  unfold BHHBounds.euclidDist
  rw [sqDist_ray hv, show (ρ - ρ') ^ 2 = (ρ' - ρ) ^ 2 by ring, Real.sqrt_sq (by linarith)]

theorem nrm_ray {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) : nrm (ray v ρ) = ρ := by
  have h0 : ((0, 0) : Pt) = ray v 0 := by simp [ray]
  unfold nrm
  rw [h0, BHHBounds.euclidDist_symm, dist_ray hv hρ, sub_zero]

theorem sub_le_sub_div {κ a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ha : 0 ≤ a) : a ≤ a / κ := by
  rw [le_div_iff₀ hκ]
  nlinarith

/-- **G9 (a), (c).** `B(ρ v, g(ρ)) ⊆ B(ρ' v, g(ρ'))` for `0 ≤ ρ ≤ ρ'`, since
`g(ρ') - g(ρ) = (ρ' - ρ)/κ ≥ ρ' - ρ = |ρ' v - ρ v|`. -/
theorem gdisk_ray_subset {κ c t r3 : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    gdisk κ c t r3 (ray v ρ) ⊆ gdisk κ c t r3 (ray v ρ') := by
  intro q hq
  have hq' : euclidDist q (ray v ρ) ≤ wR κ c t (nrm (ray v ρ)) r3 := hq
  rw [nrm_ray hv hρ] at hq'
  show euclidDist q (ray v ρ') ≤ wR κ c t (nrm (ray v ρ')) r3
  rw [nrm_ray hv (hρ.trans h)]
  have h1 := BHHBounds.euclidDist_triangle q (ray v ρ) (ray v ρ')
  rw [dist_ray hv h] at h1
  have h2 := sub_le_sub_div hκ hκ1 (sub_nonneg.mpr h)
  have he : wR κ c t ρ' r3 = wR κ c t ρ r3 + (ρ' - ρ) / κ := by unfold wR; ring
  linarith

theorem known_ray_mono {κ c t r3 : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') (L : List Pt) :
    known L (gdisk κ c t r3 (ray v ρ)) ≤ known L (gdisk κ c t r3 (ray v ρ')) :=
  known_mono (gdisk_ray_subset hκ hκ1 hv hρ h)

theorem area_gdisk_diff_mono {κ c t r3 : ℝ} {x x' : Pt} (h : gdisk κ c t r3 x ⊆ gdisk κ c t r3 x')
    (O : Set Pt) : area (gdisk κ c t r3 x \ O) ≤ area (gdisk κ c t r3 x' \ O) :=
  area_le_area (diff_subset_diff_left h)
    (ne_top_of_le_ne_top (volume_gdisk_ne_top _ _ _ _ _) (measure_mono diff_subset))

/-- `A_x = |X \ O|` is nondecreasing along rays. -/
theorem Ax_ray_mono {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (p3 : Pt) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    Ax κ c t p3 (ray v ρ) ≤ Ax κ c t p3 (ray v ρ') :=
  area_gdisk_diff_mono (gdisk_ray_subset hκ hκ1 hv hρ h) _

/-- `fc = |D₁ ∩ X|/(π r₂²)` is nondecreasing along rays. -/
theorem fcx_ray_mono {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (p2 p3 : Pt) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    fcx κ c t p2 p3 (ray v ρ) ≤ fcx κ c t p2 p3 (ray v ρ') := by
  unfold fcx
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  exact area_le_area (inter_subset_inter_right _ (gdisk_ray_subset hκ hκ1 hv hρ h))
    (ne_top_of_le_ne_top (volume_gdisk_ne_top _ _ _ _ _) (measure_mono inter_subset_right))

/-- **G9 (a).** `Q(k_x, A_x)` (with `k_x` the count of any fixed list of known points in `X`) is
nonincreasing along rays. -/
theorem Qf_ray_anti {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (p3 : Pt) (L : List Pt) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') :
    Qf (known L (gdisk κ c t (nrm p3) (ray v ρ'))) (Ax κ c t p3 (ray v ρ')) ≤
      Qf (known L (gdisk κ c t (nrm p3) (ray v ρ))) (Ax κ c t p3 (ray v ρ)) :=
  (Qf_anti_k (known_ray_mono hκ hκ1 hv hρ h L) _).trans
    (Qf_anti_A _ (Ax_ray_mono hκ hκ1 p3 hv hρ h))

/-- **G9 (c).** `P(E₁ | F)` is nondecreasing along rays of `p₁`. -/
theorem PE1_ray_mono {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (p2 p3 : Pt) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') :
    PE1 κ c t (ray v r) p2 p3 ≤ PE1 κ c t (ray v r') p2 p3 := by
  unfold PE1
  exact (Sf_mono_k (known_ray_mono hκ hκ1 hv hr h _) _).trans
    (Sf_mono_A _ (Ax_ray_mono hκ hκ1 p3 hv hr h))

/-- **G9 (b).** `1{x ∈ R_p}` is nondecreasing along rays. -/
theorem mem_regR_ray {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1)
    {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') {p : Pt} (hx : ray v ρ ∈ regR κ p) :
    ray v ρ' ∈ regR κ p := by
  have hx' : euclidDist (ray v ρ) p ≤ (nrm (ray v ρ) - nrm p) / κ := hx
  show euclidDist (ray v ρ') p ≤ (nrm (ray v ρ') - nrm p) / κ
  rw [nrm_ray hv hρ] at hx'
  rw [nrm_ray hv (hρ.trans h)]
  have h1 := BHHBounds.euclidDist_triangle (ray v ρ') (ray v ρ) p
  have h3 : euclidDist (ray v ρ') (ray v ρ) = ρ' - ρ := by
    rw [BHHBounds.euclidDist_symm]; exact dist_ray hv h
  have h2 := sub_le_sub_div hκ hκ1 (sub_nonneg.mpr h)
  have he : (ρ' - nrm p) / κ = (ρ - nrm p) / κ + (ρ' - ρ) / κ := by ring
  linarith

theorem dot_le_nrm {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (p : Pt) :
    v.1 * p.1 + v.2 * p.2 ≤ nrm p := by
  rw [nrm_eq_sqrt]
  apply Real.le_sqrt_of_sq_le
  have key : (v.1 * p.1 + v.2 * p.2) ^ 2 + (v.1 * p.2 - v.2 * p.1) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * hv
  nlinarith [sq_nonneg (v.1 * p.2 - v.2 * p.1)]

/-- `|ρ v - p|²` is nondecreasing in `ρ ≥ |p|`. -/
theorem sqDist_ray_le {v p : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : nrm p ≤ ρ)
    (h : ρ ≤ ρ') : BHHBounds.sqDist (ray v ρ) p ≤ BHHBounds.sqDist (ray v ρ') p := by
  have hd := dot_le_nrm hv p
  have key : BHHBounds.sqDist (ray v ρ') p - BHHBounds.sqDist (ray v ρ) p =
      (ρ' - ρ) * (ρ' + ρ - 2 * (v.1 * p.1 + v.2 * p.2)) := by
    unfold BHHBounds.sqDist ray
    linear_combination (ρ' ^ 2 - ρ ^ 2) * hv
  have : 0 ≤ (ρ' - ρ) * (ρ' + ρ - 2 * (v.1 * p.1 + v.2 * p.2)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- **G9 (d)** (REPORT issue 3). `1{x ∈ B(p, R)}` is nonincreasing along rays for `ρ ≥ |p|`. -/
theorem mem_cdisk_ray_anti {v p : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ ρ' : ℝ} (hρ : nrm p ≤ ρ)
    (h : ρ ≤ ρ') {R : ℝ} (hx : ray v ρ' ∈ cdisk p R) : ray v ρ ∈ cdisk p R := by
  show euclidDist (ray v ρ) p ≤ R
  exact le_trans (Real.sqrt_le_sqrt (sqDist_ray_le hv hρ h)) hx

/-- **G9 (e)** (REPORT issue 4(i)). With `|x| = r₃ + u`: `o ∈ X` iff
`(2κ - 1) r₃ ≤ (1 - κ) u - c - t`. -/
theorem origin_mem_gdisk_iff {κ c t r3 u : ℝ} (hκ : 0 < κ) {x : Pt} (hx : nrm x = r3 + u) :
    ((0, 0) : Pt) ∈ gdisk κ c t r3 x ↔ (2 * κ - 1) * r3 ≤ (1 - κ) * u - c - t := by
  show euclidDist (0, 0) x ≤ wR κ c t (nrm x) r3 ↔ _
  rw [BHHBounds.euclidDist_symm]
  change nrm x ≤ wR κ c t (nrm x) r3 ↔ _
  rw [hx]
  unfold wR
  rw [le_sub_iff_add_le, le_div_iff₀ hκ]
  constructor <;> intro h <;> linarith

/-- Full-circle membership in `X`: `p ∈ X` when `|x| + |p| ≤ g`. -/
theorem mem_gdisk_of_norm_add_le {κ c t r3 : ℝ} {p x : Pt}
    (h : nrm x + nrm p ≤ wR κ c t (nrm x) r3) : p ∈ gdisk κ c t r3 x := by
  show euclidDist p x ≤ wR κ c t (nrm x) r3
  have h1 := BHHBounds.euclidDist_triangle p (0, 0) x
  have h2 : euclidDist (0, 0) x = nrm x := BHHBounds.euclidDist_symm _ _
  have h3 : euclidDist p (0, 0) = nrm p := rfl
  linarith

/-- Full-circle membership in `R_p`: `x ∈ R_p` when `|x| + |p| ≤ (|x| - |p|)/κ`. -/
theorem mem_regR_of_norm_add_le {κ : ℝ} {p x : Pt} (h : nrm x + nrm p ≤ (nrm x - nrm p) / κ) :
    x ∈ regR κ p := by
  show euclidDist x p ≤ (nrm x - nrm p) / κ
  have h1 := BHHBounds.euclidDist_triangle x (0, 0) p
  have h2 : euclidDist (0, 0) p = nrm p := BHHBounds.euclidDist_symm _ _
  have h3 : euclidDist x (0, 0) = nrm x := rfl
  linarith

/-- Outside `R_p` a point is bounded: `x ∉ R_p` gives `(1 - κ)|x| < (1 + κ)|p|` (`0 < κ`). -/
theorem norm_lt_of_not_mem_regR {κ : ℝ} (hκ : 0 < κ) {p x : Pt} (h : x ∉ regR κ p) :
    (1 - κ) * nrm x < (1 + κ) * nrm p := by
  have h' : ¬ euclidDist x p ≤ (nrm x - nrm p) / κ := h
  rw [not_le, div_lt_iff₀ hκ] at h'
  have h1 := BHHBounds.euclidDist_triangle x (0, 0) p
  have h2 : euclidDist (0, 0) p = nrm p := BHHBounds.euclidDist_symm _ _
  have h3 : euclidDist x (0, 0) = nrm x := rfl
  nlinarith

/-! ## Arcs and half-angles -/

theorem sqDist_polar (ρ θ r φ : ℝ) :
    BHHBounds.sqDist (ρ * Real.cos θ, ρ * Real.sin θ) (r * Real.cos φ, r * Real.sin φ) =
      ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos (θ - φ) := by
  unfold BHHBounds.sqDist
  rw [Real.cos_sub]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ + r ^ 2 * Real.sin_sq_add_cos_sq φ

/-- **Arcs.** For `ρ, r > 0` and `R ≥ 0`: `ρ(cos θ, sin θ) ∈ B(r(cos φ, sin φ), R)` iff
`(ρ² + r² - R²)/(2ρr) ≤ cos (θ - φ)`. -/
theorem mem_cdisk_polar_iff {ρ r R θ φ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R) :
    ((ρ * Real.cos θ, ρ * Real.sin θ) : Pt) ∈ cdisk (r * Real.cos φ, r * Real.sin φ) R ↔
      (ρ ^ 2 + r ^ 2 - R ^ 2) / (2 * ρ * r) ≤ Real.cos (θ - φ) := by
  show euclidDist _ _ ≤ R ↔ _
  rw [BHHBounds.euclidDist_le_iff hR, sqDist_polar, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The arc test with the centre on the first axis. -/
theorem mem_cdisk_axis_iff {ρ r R δ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R) :
    ((ρ * Real.cos δ, ρ * Real.sin δ) : Pt) ∈ cdisk (r, 0) R ↔
      (ρ ^ 2 + r ^ 2 - R ^ 2) / (2 * ρ * r) ≤ Real.cos δ := by
  have h := mem_cdisk_polar_iff (θ := δ) (φ := 0) hρ hr hR
  rwa [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at h

/-- **Sure membership** (closed arcs): `|δ| ≤ α ≤ π` and `γ ≤ cos α` give `γ ≤ cos δ`. -/
theorem le_cos_of_abs_le {γ δ α : ℝ} (h : |δ| ≤ α) (hα : α ≤ Real.pi) (hγ : γ ≤ Real.cos α) :
    γ ≤ Real.cos δ := by
  rw [← Real.cos_abs δ]
  exact hγ.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) hα h)

/-- **Possible membership**: `γ ≤ cos δ`, `|δ| ≤ π`, `0 ≤ α` and `cos α ≤ γ` give `|δ| ≤ α`. -/
theorem abs_le_of_le_cos {γ δ α : ℝ} (hδ : |δ| ≤ Real.pi) (hα : 0 ≤ α) (hγ : Real.cos α ≤ γ)
    (h : γ ≤ Real.cos δ) : |δ| ≤ α := by
  by_contra hc
  push Not at hc
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hα hδ hc
  rw [Real.cos_abs] at this
  linarith

/-- **Arc as a half-angle.** For `γ ≤ 1` and `|δ| ≤ π`: `γ ≤ cos δ` iff `|δ| ≤ arccos γ`
(a half-angle `π` is the whole circle). -/
theorem le_cos_iff_abs_le_arccos {γ δ : ℝ} (hγ : γ ≤ 1) (hδ : |δ| ≤ Real.pi) :
    γ ≤ Real.cos δ ↔ |δ| ≤ Real.arccos γ := by
  rcases lt_or_ge γ (-1) with h1 | h1
  · rw [Real.arccos_eq_pi.2 h1.le]
    exact ⟨fun _ => hδ, fun _ => h1.le.trans (Real.neg_one_le_cos δ)⟩
  · have hc := Real.cos_arccos h1 hγ
    exact ⟨fun h => abs_le_of_le_cos hδ (Real.arccos_nonneg _) hc.le h,
      fun h => le_cos_of_abs_le h (Real.arccos_le_pi _) hc.ge⟩

/-- **Arc as a half-angle**, in polar coordinates: for `γ ≤ 1` (`|ρ - r| ≤ R`), `|δ| ≤ π` and
`cos δ = cos (θ - φ)`, `x ∈ B(p, R)` iff `|δ| ≤ halfAng ρ r R`. -/
theorem mem_iff_abs_le_halfAng {ρ r R θ φ δ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R)
    (hγ : (ρ ^ 2 + r ^ 2 - R ^ 2) / (2 * ρ * r) ≤ 1) (hδ : |δ| ≤ Real.pi)
    (hcos : Real.cos δ = Real.cos (θ - φ)) :
    ((ρ * Real.cos θ, ρ * Real.sin θ) : Pt) ∈ cdisk (r * Real.cos φ, r * Real.sin φ) R ↔
      |δ| ≤ halfAng ρ r R := by
  rw [mem_cdisk_polar_iff hρ hr hR, ← hcos, halfAng]
  exact le_cos_iff_abs_le_arccos hγ hδ

/-- Inclusion of arcs gives the order of the half-angles. -/
theorem arccos_le_arccos_of_imp {γ₁ γ₂ : ℝ}
    (h : ∀ δ, 0 ≤ δ → δ ≤ Real.pi → γ₁ ≤ Real.cos δ → γ₂ ≤ Real.cos δ) :
    Real.arccos γ₁ ≤ Real.arccos γ₂ := by
  rcases lt_or_ge 1 γ₁ with h1 | h1
  · rw [Real.arccos_eq_zero.2 h1.le]; exact Real.arccos_nonneg _
  rcases lt_or_ge γ₁ (-1) with h2 | h2
  · have := h Real.pi Real.pi_pos.le le_rfl (by rw [Real.cos_pi]; linarith)
    rw [Real.cos_pi] at this
    rw [Real.arccos_eq_pi.2 this]; exact Real.arccos_le_pi _
  · have hc := Real.cos_arccos h2 h1
    have := h (Real.arccos γ₁) (Real.arccos_nonneg _) (Real.arccos_le_pi _) hc.ge
    rw [hc] at this
    exact Real.arccos_le_arccos this

theorem unit_cos_sin (δ : ℝ) : (Real.cos δ, Real.sin δ).1 ^ 2 + (Real.cos δ, Real.sin δ).2 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq δ

theorem ray_cos_sin (δ ρ : ℝ) :
    ray (Real.cos δ, Real.sin δ) ρ = (ρ * Real.cos δ, ρ * Real.sin δ) := rfl

theorem mem_gdisk_ray_iff {κ c t r3 : ℝ} {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (q : Pt) :
    q ∈ gdisk κ c t r3 (ray v ρ) ↔ ray v ρ ∈ cdisk q (wR κ c t ρ r3) := by
  show euclidDist q (ray v ρ) ≤ wR κ c t (nrm (ray v ρ)) r3 ↔ euclidDist (ray v ρ) q ≤ _
  rw [nrm_ray hv hρ, BHHBounds.euclidDist_symm]

/-- **G arcs.** The half-angle of `{p ∈ X}` (`|p| = r`, `X = B(x, g(ρ))`, `|x| = ρ`) is
nondecreasing in `ρ`. -/
theorem halfAng_G_mono {κ c t r3 r ρ ρ' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hr : 0 < r)
    (hρ : 0 < ρ) (h : ρ ≤ ρ') (hw : 0 ≤ wR κ c t ρ r3) :
    halfAng ρ r (wR κ c t ρ r3) ≤ halfAng ρ' r (wR κ c t ρ' r3) := by
  have hw' : 0 ≤ wR κ c t ρ' r3 := by
    have : wR κ c t ρ r3 ≤ wR κ c t ρ' r3 := by
      unfold wR; gcongr
    linarith
  apply arccos_le_arccos_of_imp
  intro δ _ _ hγ
  have hv := unit_cos_sin δ
  have hm : ((r, 0) : Pt) ∈ gdisk κ c t r3 (ray (Real.cos δ, Real.sin δ) ρ) := by
    rw [mem_gdisk_ray_iff hv hρ.le, ray_cos_sin, mem_cdisk_axis_iff hρ hr hw]
    exact hγ
  have hm' := gdisk_ray_subset hκ hκ1 hv hρ.le h hm
  rwa [mem_gdisk_ray_iff hv (hρ.le.trans h), ray_cos_sin,
    mem_cdisk_axis_iff (hρ.trans_le h) hr hw'] at hm'

/-- **R arcs.** The half-angle of `R_p` (`|p| = r`, radius `(ρ - r)/κ`) is nondecreasing in
`ρ ≥ r`. -/
theorem halfAng_R_mono {κ r ρ ρ' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hr : 0 < r) (hrρ : r ≤ ρ)
    (h : ρ ≤ ρ') : halfAng ρ r ((ρ - r) / κ) ≤ halfAng ρ' r ((ρ' - r) / κ) := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hR : 0 ≤ (ρ - r) / κ := div_nonneg (by linarith) hκ.le
  have hR' : 0 ≤ (ρ' - r) / κ := div_nonneg (by linarith) hκ.le
  have hnr : nrm ((r, 0) : Pt) = r := nrm_pt3 hr.le
  apply arccos_le_arccos_of_imp
  intro δ _ _ hγ
  have hv := unit_cos_sin δ
  have hm : ray (Real.cos δ, Real.sin δ) ρ ∈ regR κ ((r, 0) : Pt) := by
    show euclidDist _ _ ≤ (nrm (ray (Real.cos δ, Real.sin δ) ρ) - nrm ((r, 0) : Pt)) / κ
    rw [nrm_ray hv hρ.le, hnr]
    have := (mem_cdisk_axis_iff hρ hr hR).2 hγ
    exact this
  have hm' := mem_regR_ray hκ hκ1 hv hρ.le h hm
  have hm'' : euclidDist (ray (Real.cos δ, Real.sin δ) ρ') ((r, 0) : Pt) ≤
      (nrm (ray (Real.cos δ, Real.sin δ) ρ') - nrm ((r, 0) : Pt)) / κ := hm'
  rw [nrm_ray hv (hρ.le.trans h), hnr] at hm''
  exact (mem_cdisk_axis_iff (hρ.trans_le h) hr hR').1 hm''

/-- **B arcs.** The half-angle of `B(p, R)` (`|p| = r`, fixed `R ≥ 0`) is nonincreasing in
`ρ ≥ r` (REPORT issue 3). -/
theorem halfAng_B_anti {r ρ ρ' R : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (h : ρ ≤ ρ') (hR : 0 ≤ R) :
    halfAng ρ' r R ≤ halfAng ρ r R := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hnr : nrm ((r, 0) : Pt) = r := nrm_pt3 hr.le
  apply arccos_le_arccos_of_imp
  intro δ _ _ hγ
  have hv := unit_cos_sin δ
  have hm : ray (Real.cos δ, Real.sin δ) ρ' ∈ cdisk ((r, 0) : Pt) R := by
    rw [ray_cos_sin]; exact (mem_cdisk_axis_iff (hρ.trans_le h) hr hR).2 hγ
  have hm' := mem_cdisk_ray_anti hv (p := ((r, 0) : Pt)) (by rw [hnr]; exact hrρ) h hm
  rw [ray_cos_sin] at hm'
  exact (mem_cdisk_axis_iff hρ hr hR).1 hm'

end Gap2

end

end TSPConstantL2
