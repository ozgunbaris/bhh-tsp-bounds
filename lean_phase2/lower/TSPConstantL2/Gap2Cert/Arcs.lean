/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Steps
import TSPConstantL2.Gap2.Monotone
import TSPConstantL2.Overlap.LemmaA

/-!
# G11, pointwise rules: arcs, counts and the area `A_x` (Lemma 3.11)

The tables decide, for a point `x = |x| e(θ)` (`θ = arg x`) of an angular interval of the sweep,
which of the discs `R₂, R₃, B₂, B₃` contain `x` and which of `o, p₂, p₃` lie in `X = B(x, g(|x|))`.
Every such test is an arc test on the circle `|x| = ρ` (`mem_cdisk_iff_cos`):
`x ∈ B(r e(φ), R)` iff `γ ≤ cos (θ - φ)` with `γ = (ρ² + r² - R²)/(2ρr)`.

* `mem_of_sure_arc`: an upper bound `γ ≤ cos α` and `|θ - φ + 2πk| ≤ α ≤ π` give membership
  (sure arc, `ha_minus` of `vp_tables.py`);
* `abs_le_of_mem_arc`: a lower bound `cos α ≤ γ` and membership give `|θ - φ + 2πk| ≤ α`
  (possible arc, `ha_plus`).

The discs: `x ∈ R_p` iff `x ∈ B(p, (|x| - |p|)/κ)` (`mem_regR_iff_cdisk`), `p ∈ X` iff
`x ∈ B(p, g(|x|))` (`mem_gdisk_center_iff`), `B₂, B₃` are discs about `p₂, p₃`.
`k₀ = 1{o ∈ X} + 1{p₂ ∈ X} + 1{p₃ ∈ X}` (`k0x_eq`). The area `A_x` depends on `|x|` and `r₃`
only: `A_x = Aform κ c t r₃ (|x| - r₃)` with `Aform r₃ u = π max(g, 0)² - lens(r₃, g, r₃ + u)`,
`g = g_{r₃}(r₃ + u)` (`Ax_eq_Aform`), and Lemma A gives `Aform r₃^{lo} u_a ≤ Aform r₃ u` on a box
(`Aform_box`). With `Qf` antitone in `k` and `A`, `Q(k₀, A_x) ≤ Q(k⁻, A⁻)` (`Qx_le`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt toC smulPt ePt gR disc)

namespace Gap2

/-! ## Polar form of a point -/

theorem toC_zero : toC ((0 : ℝ), (0 : ℝ)) = 0 := Complex.ext rfl rfl

theorem nrm_eq_norm_toC (x : Pt) : nrm x = ‖toC x‖ := by
  rw [nrm_eq_ed', Overlap.ed_eq_norm, toC_zero, sub_zero]

/-- `x = |x| (cos arg x, sin arg x)`. -/
theorem polar_eq (x : Pt) : x = (nrm x * Real.cos (argPt x), nrm x * Real.sin (argPt x)) := by
  rw [nrm_eq_norm_toC]
  unfold argPt
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rfl

theorem polar_eq_smulPt (x : Pt) : x = smulPt (nrm x) (ePt (argPt x)) := polar_eq x

/-! ## Arc tests -/

/-- **Arc test.** For `|x| > 0`, `r > 0`, `R ≥ 0`: `x ∈ B(r e(φ), R)` iff
`(|x|² + r² - R²)/(2|x|r) ≤ cos (arg x - φ)`. -/
theorem mem_cdisk_iff_cos {x : Pt} {r R φ : ℝ} (hx : 0 < nrm x) (hr : 0 < r) (hR : 0 ≤ R) :
    x ∈ cdisk (r * Real.cos φ, r * Real.sin φ) R ↔
      (nrm x ^ 2 + r ^ 2 - R ^ 2) / (2 * nrm x * r) ≤ Real.cos (argPt x - φ) := by
  have h := mem_cdisk_polar_iff (θ := argPt x) (φ := φ) hx hr hR
  rwa [← polar_eq x] at h

/-- **Sure arc**: `γ(x) ≤ γ ≤ cos α`, `α ≤ π` and `|arg x - φ + 2πk| ≤ α` give `x ∈ B(r e(φ), R)`. -/
theorem mem_of_sure_arc {x : Pt} {r R φ γ α : ℝ} (k : ℤ) (hx : 0 < nrm x) (hr : 0 < r)
    (hR : 0 ≤ R) (hγ : (nrm x ^ 2 + r ^ 2 - R ^ 2) / (2 * nrm x * r) ≤ γ)
    (hα : γ ≤ Real.cos α) (hαπ : α ≤ Real.pi)
    (hδ : |argPt x - φ + k * (2 * Real.pi)| ≤ α) :
    x ∈ cdisk (r * Real.cos φ, r * Real.sin φ) R := by
  rw [mem_cdisk_iff_cos hx hr hR, ← Real.cos_add_int_mul_two_pi _ k]
  exact hγ.trans (le_cos_of_abs_le hδ hαπ hα)

/-- **Possible arc**: `cos α ≤ γ ≤ γ(x)`, `0 ≤ α`, `|arg x - φ + 2πk| ≤ π` and
`x ∈ B(r e(φ), R)` give `|arg x - φ + 2πk| ≤ α`. -/
theorem abs_le_of_mem_arc {x : Pt} {r R φ γ α : ℝ} (k : ℤ) (hx : 0 < nrm x) (hr : 0 < r)
    (hR : 0 ≤ R) (hγ : γ ≤ (nrm x ^ 2 + r ^ 2 - R ^ 2) / (2 * nrm x * r)) (hα0 : 0 ≤ α)
    (hα : Real.cos α ≤ γ) (hδπ : |argPt x - φ + k * (2 * Real.pi)| ≤ Real.pi)
    (hmem : x ∈ cdisk (r * Real.cos φ, r * Real.sin φ) R) :
    |argPt x - φ + k * (2 * Real.pi)| ≤ α := by
  rw [mem_cdisk_iff_cos hx hr hR, ← Real.cos_add_int_mul_two_pi _ k] at hmem
  exact abs_le_of_le_cos hδπ hα0 (hα.trans hγ) hmem

/-- A disc of negative radius is empty. -/
theorem not_mem_cdisk_of_neg {x p : Pt} {R : ℝ} (hR : R < 0) : x ∉ cdisk p R := fun h =>
  absurd (lt_of_le_of_lt (show euclidDist x p ≤ R from h) hR) (not_lt.2 (BHHBounds.euclidDist_nonneg x p))

/-- `p₃ = r₃ e(0)` in the form of the arc test. -/
theorem pt3_polar (r3 : ℝ) : pt3 r3 = (r3 * Real.cos 0, r3 * Real.sin 0) := by
  simp [pt3]

theorem nrm_pt3' {r3 : ℝ} (h : 0 ≤ r3) : nrm (pt3 r3) = r3 := by
  rw [Overlap.pt3_eq, Overlap.nrm_smulPt_ePt h]

theorem nrm_pt2' {r3 s φ : ℝ} (h : 0 ≤ r3 - s) : nrm (pt2 r3 s φ) = r3 - s := by
  rw [Overlap.pt2_eq, Overlap.nrm_smulPt_ePt h]

/-! ## The discs as discs about `p` -/

/-- `x ∈ R_p` iff `x ∈ B(p, (|x| - |p|)/κ)`. -/
theorem mem_regR_iff_cdisk (κ : ℝ) (x p : Pt) :
    x ∈ regR κ p ↔ x ∈ cdisk p ((nrm x - nrm p) / κ) := Iff.rfl

/-- `p ∈ X = B(x, g(|x|))` iff `x ∈ B(p, g(|x|))`. -/
theorem mem_gdisk_center_iff (κ c t r3 : ℝ) (x p : Pt) :
    p ∈ gdisk κ c t r3 x ↔ x ∈ cdisk p (wR κ c t (nrm x) r3) := by
  show euclidDist p x ≤ _ ↔ euclidDist x p ≤ _
  rw [BHHBounds.euclidDist_symm]

/-- `x ∈ B_p` (`B₂`, `B₃`) is membership in the disc about `p`. -/
theorem mem_gdisk_iff (κ c t r3 : ℝ) (x p : Pt) :
    x ∈ gdisk κ c t r3 p ↔ x ∈ cdisk p (wR κ c t (nrm p) r3) := Iff.rfl

/-! ## Counts -/

theorem one_le_bit {B : Set Pt} {p : Pt} (h : p ∈ B) : 1 ≤ bit B p := by
  classical
  unfold bit
  rw [known_singleton, if_pos h]

/-- `k₀ = 1{o ∈ X} + 1{p₂ ∈ X} + 1{p₃ ∈ X}`. -/
theorem k0x_eq (κ c t : ℝ) (p2 p3 x : Pt) :
    k0x κ c t p2 p3 x = bit (gdisk κ c t (nrm p3) x) (0, 0) + bit (gdisk κ c t (nrm p3) x) p2 +
      bit (gdisk κ c t (nrm p3) x) p3 := known_three _ _ _ _

/-- The lower count from sure memberships: `k⁻ = [o sure] + [p₂ sure] + [p₃ sure] ≤ k₀`. -/
theorem k0x_ge (κ c t : ℝ) (p2 p3 x : Pt) (bo b2 b3 : Bool)
    (ho : bo = true → ((0, 0) : Pt) ∈ gdisk κ c t (nrm p3) x)
    (h2 : b2 = true → p2 ∈ gdisk κ c t (nrm p3) x)
    (h3 : b3 = true → p3 ∈ gdisk κ c t (nrm p3) x) :
    bo.toNat + b2.toNat + b3.toNat ≤ k0x κ c t p2 p3 x := by
  rw [k0x_eq]
  have e : ∀ (b : Bool) (p : Pt), (b = true → p ∈ gdisk κ c t (nrm p3) x) →
      b.toNat ≤ bit (gdisk κ c t (nrm p3) x) p := by
    intro b p h
    cases b
    · simp
    · simpa using one_le_bit (h rfl)
  have := e bo _ ho
  have := e b2 _ h2
  have := e b3 _ h3
  omega

/-! ## The area `A_x` -/

/-- `A(r₃, u) = π max(g, 0)² - lens(r₃, g, r₃ + u)` with `g = g_{r₃}(r₃ + u)`. -/
def Aform (κ c t r3 u : ℝ) : ℝ :=
  Real.pi * max (gR κ c t r3 (r3 + u)) 0 ^ 2 - lens r3 (gR κ c t r3 (r3 + u)) (r3 + u)

/-- `A_x = A(r₃, |x| - r₃)`: the area depends on `|x|` and `r₃` only. -/
theorem Ax_eq_Aform (κ c t : ℝ) (p3 x : Pt) :
    Ax κ c t p3 x = Aform κ c t (nrm p3) (nrm x - nrm p3) := by
  have hq : 0 ≤ nrm x := nrm_nonneg x
  have hR : 0 ≤ nrm p3 := nrm_nonneg p3
  have e1 : gdisk κ c t (nrm p3) x =
      disc (smulPt (nrm x) (ePt (argPt x))) (gR κ c t (nrm p3) (nrm x)) := by
    unfold gdisk
    conv_lhs => rw [polar_eq_smulPt x]
    exact Overlap.cdisk_wR_polar κ c t (nrm p3) hq (argPt x)
  have e2 : Od p3 = disc (0, 0) (nrm p3) := rfl
  unfold Ax area
  rw [e1, e2, ← measureReal_def, Overlap.volume_real_sdiff_eq hq hR, Aform,
    show nrm p3 + (nrm x - nrm p3) = nrm x by ring]

/-- **Lemma A on a box**: `A(r₃^{lo}, u_a) ≤ A(r₃, u)` for `r₃^{lo} ≤ r₃`, `u_a ≤ u`. -/
theorem Aform_box {κ c t r3lo r3 ua u : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hk : Real.pi ^ 2 / 12 ≤ 1 / κ - 1) (hk2 : 1 / κ - 1 < 2) (hr : 0 < r3lo) (h1 : r3lo ≤ r3)
    (hu : 0 ≤ ua) (h3 : ua ≤ u) : Aform κ c t r3lo ua ≤ Aform κ c t r3 u := by
  have h := (Overlap.lemmaA_box (θ := 0) (c := c) (t := t) hκ hκ1 hk hk2 hr h1 le_rfl hu h3
    le_rfl).1
  rwa [Overlap.volume_real_sdiff_eq (by linarith) hr.le,
    Overlap.volume_real_sdiff_eq (by linarith) (by linarith)] at h

/-- **Point rule of the upper tables**: `k ≤ k₀` and `A ≤ A_x` give `Q(k₀, A_x) ≤ Q(k, A)`. -/
theorem Qx_le {κ c t : ℝ} {p2 p3 x : Pt} {k : ℕ} {A : ℝ} (hk : k ≤ k0x κ c t p2 p3 x)
    (hA : A ≤ Ax κ c t p3 x) : Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) ≤ Qf k A :=
  (Qf_anti_A _ hA).trans (Qf_anti_k hk A)

end Gap2

end

end TSPConstantL2
