/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.GboxSound
import TSPConstantL2.Gap2Cert.Arcs

/-!
# G11, far tables: the six arcs of a `u` step (`_far_point` of `vp_tables.py`)

For a configuration `p₃ = r₃ e(0)`, `p₂ = (r₃ - s) e(φ)` and a point `x = ρ e(θ)` the far tables use
six discs: `R₃`, `{x : p₃ ∈ X}` (`G₃`), `B₃` about `p₃` and `R₂`, `{x : p₂ ∈ X}` (`G₂`), `B₂` about
`p₂`. This file states each as a disc about `r e(ψ)` with the radius of `_far_point`, as the
`AffBox` of `Pick.lean` at the grid point `u` (`ρ = r₃ + u`): `famBox` and `famBox_G`
(`AffBox.G r₃ s` is the arc test value `γ` of the family at `ρ = r₃ + u`), `mem_fam_iff` (membership
of the ray point `ρ e(θ)` is the arc test), and the transfer along a ray: the `R` and `G` families
grow with `ρ` (`fam_grow`), the `B` families shrink for `ρ ≥ r` (`fam_shrink`).

The arc rules at a ray point: `ray_mem_of_sure` (an angle inside a sure half-width gives
membership) and `inHw_of_ray_mem` (membership gives an angle inside a possible half-width), with the
shift `2πk`.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant
open TSPCheckL2.Gap2 (Hw)
open TSPConstant.DirArithModel (val)
open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)

/-! ## Arc rules at a ray point -/

/-- The angle `δ` lies in the half-width `h`. -/
def InHw {α : Type} [DirArith α] [DirArithModel α] : Hw α → ℝ → Prop
  | .empty, _ => False
  | .full, _ => True
  | .w a, δ => |δ| ≤ val a

/-- The unit vector `e(θ)`. -/
def eθ (θ : ℝ) : Pt := (Real.cos θ, Real.sin θ)

theorem eθ_norm (θ : ℝ) : (eθ θ).1 ^ 2 + (eθ θ).2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ

theorem x_eq_ray (x : Pt) : x = ray (eθ (argPt x)) (nrm x) := polar_eq x

/-- The arc test at the ray point `ρ e(θ)`. -/
theorem ray_mem_iff {θ ρ r R ψ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R) :
    ray (eθ θ) ρ ∈ cdisk (r * Real.cos ψ, r * Real.sin ψ) R ↔ gam ρ r R ≤ Real.cos (θ - ψ) :=
  mem_cdisk_polar_iff hρ hr hR

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **Sure arc at a ray point.** -/
theorem ray_mem_of_sure {h : Hw α} {θ ρ r R ψ : ℝ} (k : ℤ) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R)
    (hS : SureHw h (gam ρ r R)) (hin : InHw h (θ - ψ + k * (2 * Real.pi))) :
    ray (eθ θ) ρ ∈ cdisk (r * Real.cos ψ, r * Real.sin ψ) R := by
  rw [ray_mem_iff hρ hr hR]
  cases h with
  | empty => exact absurd hin id
  | full => exact hS _
  | w a =>
    have := hS _ hin
    rwa [Real.cos_add_int_mul_two_pi] at this

/-- **Possible arc at a ray point.** -/
theorem inHw_of_ray_mem {h : Hw α} {θ ρ r R ψ : ℝ} (k : ℤ) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R)
    (hP : PossHw h (gam ρ r R)) (hδ : |θ - ψ + k * (2 * Real.pi)| ≤ Real.pi)
    (hmem : ray (eθ θ) ρ ∈ cdisk (r * Real.cos ψ, r * Real.sin ψ) R) :
    InHw h (θ - ψ + k * (2 * Real.pi)) := by
  rw [ray_mem_iff hρ hr hR, ← Real.cos_add_int_mul_two_pi _ k] at hmem
  cases h with
  | empty => exact hP _ hmem
  | full => trivial
  | w a => exact hP _ hδ hmem

/-! ## The six families -/

/-- The families of `_far_point`: `0 R₃`, `1 G₃`, `2 B₃`, `3 R₂`, `4 G₂`, `5 B₂`. -/
inductive Fam where
  | R3 | G3 | B3 | R2 | G2 | B2

/-- Membership of `x` in the family's set at the configuration `(r₃, s, φ)`. -/
def famMem (κ c t : ℝ) (r3 s φ : ℝ) : Fam → Pt → Prop
  | .R3, x => x ∈ regR κ (pt3 r3)
  | .G3, x => pt3 r3 ∈ gdisk κ c t r3 x
  | .B3, x => x ∈ gdisk κ c t r3 (pt3 r3)
  | .R2, x => x ∈ regR κ (pt2 r3 s φ)
  | .G2, x => pt2 r3 s φ ∈ gdisk κ c t r3 x
  | .B2, x => x ∈ gdisk κ c t r3 (pt2 r3 s φ)

/-- The centre angle `ψ` (`0` for `p₃`, `φ` for `p₂`). -/
def famAng (φ : ℝ) : Fam → ℝ
  | .R3 | .G3 | .B3 => 0
  | _ => φ

/-- The centre norm `r`. -/
def famR (r3 s : ℝ) : Fam → ℝ
  | .R3 | .G3 | .B3 => r3
  | _ => r3 - s

/-- The radius at `ρ`. -/
def famRad (κ c t r3 s ρ : ℝ) : Fam → ℝ
  | .R3 => (ρ - r3) / κ
  | .G3 => wR κ c t ρ r3
  | .B3 => wR κ c t r3 r3
  | .R2 => (ρ - (r3 - s)) / κ
  | .G2 => wR κ c t ρ r3
  | .B2 => wR κ c t (r3 - s) r3

/-- The affine forms of `_far_point` at the grid point `u` (`ρ = u + r₃`). -/
def famBox (κ c t u : ℝ) : Fam → AffBox
  | .R3 => ⟨u, 1, 0, 0, 1, 0, u / κ, 0, 0⟩
  | .G3 => ⟨u, 1, 0, 0, 1, 0, (u - c - t) / κ, 1 / κ - 1, 0⟩
  | .B3 => ⟨u, 1, 0, 0, 1, 0, (-c - t) / κ, 1 / κ - 1, 0⟩
  | .R2 => ⟨u, 1, 0, 0, 1, -1, u / κ, 0, 1 / κ⟩
  | .G2 => ⟨u, 1, 0, 0, 1, -1, (u - c - t) / κ, 1 / κ - 1, 0⟩
  | .B2 => ⟨u, 1, 0, 0, 1, -1, (-c - t) / κ, 1 / κ - 1, -(1 / κ)⟩

theorem famBox_G (κ c t u r3 s : ℝ) (F : Fam) :
    (famBox κ c t u F).G r3 s = gam (r3 + u) (famR r3 s F) (famRad κ c t r3 s (r3 + u) F) ∧
      (famBox κ c t u F).RR r3 s = famRad κ c t r3 s (r3 + u) F := by
  constructor
  · cases F <;> simp only [famBox, AffBox.G, AffBox.rho, AffBox.rr, AffBox.RR, famR, famRad, wR] <;>
      congr 1 <;> ring
  · cases F <;> simp only [famBox, AffBox.RR, famRad, wR] <;> ring

/-- **Membership as an arc test** at the ray point `ρ e(θ)`, `ρ > 0`. -/
theorem mem_fam_iff {κ c t r3 s φ : ℝ} (F : Fam) {θ ρ : ℝ} (hρ : 0 < ρ) (hr3 : 0 ≤ r3)
    (hr2 : 0 ≤ r3 - s) :
    famMem κ c t r3 s φ F (ray (eθ θ) ρ) ↔
      ray (eθ θ) ρ ∈ cdisk (famR r3 s F * Real.cos (famAng φ F), famR r3 s F * Real.sin (famAng φ F))
        (famRad κ c t r3 s ρ F) := by
  have hn : nrm (ray (eθ θ) ρ) = ρ := nrm_ray (eθ_norm θ) hρ.le
  have h3 : pt3 r3 = (r3 * Real.cos 0, r3 * Real.sin 0) := pt3_polar r3
  have n3 : nrm (pt3 r3) = r3 := nrm_pt3' hr3
  have n2 : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hr2
  cases F
  · show _ ∈ regR κ (pt3 r3) ↔ _ ∈ cdisk (r3 * Real.cos 0, r3 * Real.sin 0) ((ρ - r3) / κ)
    rw [← h3, mem_regR_iff_cdisk, hn, n3]
  · show pt3 r3 ∈ gdisk κ c t r3 _ ↔ _ ∈ cdisk (r3 * Real.cos 0, r3 * Real.sin 0) (wR κ c t ρ r3)
    rw [← h3, mem_gdisk_center_iff, hn]
  · show _ ∈ gdisk κ c t r3 (pt3 r3) ↔ _ ∈ cdisk (r3 * Real.cos 0, r3 * Real.sin 0) (wR κ c t r3 r3)
    rw [← h3, mem_gdisk_iff, n3]
  · show _ ∈ regR κ (pt2 r3 s φ) ↔ _ ∈ cdisk ((r3 - s) * Real.cos φ, (r3 - s) * Real.sin φ)
      ((ρ - (r3 - s)) / κ)
    rw [mem_regR_iff_cdisk, hn, n2]; rfl
  · show pt2 r3 s φ ∈ gdisk κ c t r3 _ ↔ _ ∈ cdisk ((r3 - s) * Real.cos φ, (r3 - s) * Real.sin φ)
      (wR κ c t ρ r3)
    rw [mem_gdisk_center_iff, hn]; rfl
  · show _ ∈ gdisk κ c t r3 (pt2 r3 s φ) ↔ _ ∈ cdisk ((r3 - s) * Real.cos φ,
      (r3 - s) * Real.sin φ) (wR κ c t (r3 - s) r3)
    rw [mem_gdisk_iff, n2]; rfl

/-- The growing families. -/
def Fam.grows : Fam → Bool
  | .R3 | .G3 | .R2 | .G2 => true
  | _ => false

/-- **Growth along rays** of the `R` and `G` families. -/
theorem fam_grow {κ c t r3 s φ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {F : Fam} (hF : F.grows = true)
    {θ ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') (hm : famMem κ c t r3 s φ F (ray (eθ θ) ρ)) :
    famMem κ c t r3 s φ F (ray (eθ θ) ρ') := by
  have hv := eθ_norm θ
  cases F
  · exact mem_regR_ray hκ hκ1 hv hρ h hm
  · exact gdisk_ray_subset hκ hκ1 hv hρ h hm
  · exact absurd hF (by decide)
  · exact mem_regR_ray hκ hκ1 hv hρ h hm
  · exact gdisk_ray_subset hκ hκ1 hv hρ h hm
  · exact absurd hF (by decide)

/-- **Shrinking along rays** of the `B` families for `ρ ≥ r`. -/
theorem fam_shrink {κ c t r3 s φ : ℝ} {F : Fam} (hF : F.grows = false) (hr3 : 0 ≤ r3)
    (hr2 : 0 ≤ r3 - s) {θ ρ ρ' : ℝ} (hρ : famR r3 s F ≤ ρ) (h : ρ ≤ ρ')
    (hm : famMem κ c t r3 s φ F (ray (eθ θ) ρ')) : famMem κ c t r3 s φ F (ray (eθ θ) ρ) := by
  have hv := eθ_norm θ
  cases F
  · exact absurd hF (by decide)
  · exact absurd hF (by decide)
  · exact mem_cdisk_ray_anti hv (by rw [nrm_pt3' hr3]; exact hρ) h hm
  · exact absurd hF (by decide)
  · exact absurd hF (by decide)
  · exact mem_cdisk_ray_anti hv (by rw [nrm_pt2' hr2]; exact hρ) h hm

theorem famR_pos {r3 s : ℝ} (hr3 : 0 < r3) (hr2 : 0 < r3 - s) (F : Fam) : 0 < famR r3 s F := by
  cases F <;> simp only [famR] <;> assumption

/-- **Sure arc over a step.** The sure half-width `h` holds at the grid radius `ρg` (the inner end
for a growing family, the outer end for a shrinking one); every `x` on the right side of `ρg` with
its angle in the arc is in the family's set. -/
theorem fam_mem_of_sure {κ c t r3 s φ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (F : Fam) (hr3 : 0 < r3)
    (hr2 : 0 < r3 - s) {h : Hw α} {ρg : ℝ} (hρg : 0 < ρg)
    (hS : SureHw h (gam ρg (famR r3 s F) (famRad κ c t r3 s ρg F)))
    (hR : h ≠ .empty → 0 ≤ famRad κ c t r3 s ρg F) {x : Pt}
    (hx : if F.grows then ρg ≤ nrm x else famR r3 s F ≤ nrm x ∧ nrm x ≤ ρg) (k : ℤ)
    (hin : InHw h (argPt x - famAng φ F + k * (2 * Real.pi))) : famMem κ c t r3 s φ F x := by
  have hne : h ≠ .empty := by rintro rfl; exact hin
  have hg := ray_mem_of_sure (θ := argPt x) k hρg (famR_pos hr3 hr2 F) (hR hne) hS hin
  rw [← mem_fam_iff F hρg hr3.le hr2.le] at hg
  rw [x_eq_ray x]
  cases hF : F.grows
  · rw [hF] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    exact fam_shrink hF hr3.le hr2.le hx.1 hx.2 hg
  · rw [hF] at hx
    simp only [↓reduceIte] at hx
    exact fam_grow hκ hκ1 hF hρg.le hx hg

/-- **Possible arc over a step.** The possible half-width `h` holds at the grid radius `ρg` (the
outer end for a growing family, the inner end for a shrinking one); every `x` of the family's set on
the right side of `ρg` has its angle in the arc. -/
theorem inHw_of_fam_mem {κ c t r3 s φ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (F : Fam) (hr3 : 0 < r3)
    (hr2 : 0 < r3 - s) {h : Hw α} {ρg : ℝ} (hρg : 0 < ρg)
    (hP : PossHw h (gam ρg (famR r3 s F) (famRad κ c t r3 s ρg F))) {x : Pt}
    (hx : if F.grows then nrm x ≤ ρg else famR r3 s F ≤ ρg ∧ ρg ≤ nrm x)
    (hm : famMem κ c t r3 s φ F x) (k : ℤ)
    (hδ : |argPt x - famAng φ F + k * (2 * Real.pi)| ≤ Real.pi) :
    InHw h (argPt x - famAng φ F + k * (2 * Real.pi)) := by
  rw [x_eq_ray x] at hm
  have hg : famMem κ c t r3 s φ F (ray (eθ (argPt x)) ρg) := by
    cases hF : F.grows
    · rw [hF] at hx
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      exact fam_shrink hF hr3.le hr2.le hx.1 hx.2 hm
    · rw [hF] at hx
      simp only [↓reduceIte] at hx
      exact fam_grow hκ hκ1 hF (nrm_nonneg x) hx hm
  rw [mem_fam_iff F hρg hr3.le hr2.le] at hg
  rcases lt_or_ge (famRad κ c t r3 s ρg F) 0 with hneg | hR
  · exact absurd hg (not_mem_cdisk_of_neg hneg)
  · exact inHw_of_ray_mem k hρg (famR_pos hr3 hr2 F) hR hP hδ hg

end Gap2

end

end TSPConstantL2
