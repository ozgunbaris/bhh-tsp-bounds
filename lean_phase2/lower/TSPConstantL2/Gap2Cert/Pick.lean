/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# G11, box enclosures: the rule of `gbox` in real numbers

`vp_tables.gbox` encloses `γ = (ρ² + r² - R²)/(2ρr)` over a box `r₃ ∈ [a₃, b₃]`, `s ∈ [a_s, b_s]`
where `ρ, r, R` are affine in `(r₃, s)`. For each variable it encloses the partial derivative over
the box; a variable whose derivative has a certified sign is fixed at the end where the maximum
(minimum) lies, otherwise at a point `m` of the interval with the error `max(d⁺, -d⁻)·h`,
`|y - m| ≤ h` (mean value theorem). This file proves the rule:

* `slope_bounds`: `d⁻ (x₂ - x₁) ≤ g x₂ - g x₁ ≤ d⁺ (x₂ - x₁)` from `g' ∈ [d⁻, d⁺]`;
* `PickMax`, `PickMin` (the three cases of `pick`) and `pickMax_sound`, `pickMin_sound`;
* `box_max`, `box_min` for a function of two variables, one variable after the other;
* `hasDerivAt_gam_line`: the derivative of `γ` along a line is `dgamF`
  (`(ρρₓ + r rₓ - R Rₓ)/(ρ r) - γ (ρₓ/ρ + rₓ/r)`, the formula of `dgam`);
* `gam_box`: `γ_min - e ≤ γ(r₃, s) ≤ γ_max + e` at every point of the box, the statement used by
  the computable enclosure.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

/-! ## One variable -/

theorem slope_bounds {g g' : ℝ → ℝ} {a b dl dh : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hb : ∀ x ∈ Icc a b, g' x ∈ Icc dl dh)
    {x1 x2 : ℝ} (h1 : x1 ∈ Icc a b) (h2 : x2 ∈ Icc a b) (h12 : x1 ≤ x2) :
    dl * (x2 - x1) ≤ g x2 - g x1 ∧ g x2 - g x1 ≤ dh * (x2 - x1) := by
  rcases h12.lt_or_eq with h | h
  · have hsub : Icc x1 x2 ⊆ Icc a b := Icc_subset_Icc h1.1 h2.2
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g g' h
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hsub (Ioo_subset_Icc_self hx)))
    have hpos : 0 < x2 - x1 := sub_pos.2 h
    have hξb := hb ξ (hsub (Ioo_subset_Icc_self hξ))
    rw [eq_div_iff hpos.ne'] at he
    constructor
    · rw [← he]; exact mul_le_mul_of_nonneg_right hξb.1 hpos.le
    · rw [← he]; exact mul_le_mul_of_nonneg_right hξb.2 hpos.le
  · subst h; simp

/-- The choice of `pick` for a maximum: the right end when `d⁻ ≥ 0`, the left end when `d⁺ ≤ 0`,
otherwise a point `x` with the error `e ≥ max(d⁺, -d⁻) |y - x|` on the interval. -/
def PickMax (a b dl dh x e : ℝ) : Prop :=
  x ∈ Icc a b ∧ 0 ≤ e ∧
    ((0 ≤ dl ∧ x = b) ∨ (dh ≤ 0 ∧ x = a) ∨ ∀ y ∈ Icc a b, max dh (-dl) * |y - x| ≤ e)

/-- The choice of `pick` for a minimum. -/
def PickMin (a b dl dh x e : ℝ) : Prop :=
  x ∈ Icc a b ∧ 0 ≤ e ∧
    ((0 ≤ dl ∧ x = a) ∨ (dh ≤ 0 ∧ x = b) ∨ ∀ y ∈ Icc a b, max dh (-dl) * |y - x| ≤ e)

theorem pickMax_sound {g g' : ℝ → ℝ} {a b dl dh x e : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hb : ∀ x ∈ Icc a b, g' x ∈ Icc dl dh)
    (hp : PickMax a b dl dh x e) {y : ℝ} (hy : y ∈ Icc a b) : g y ≤ g x + e := by
  obtain ⟨hx, he, hc⟩ := hp
  rcases hc with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | hm
  · have := (slope_bounds hd hb hy hx hy.2).1
    nlinarith [hy.2]
  · have := (slope_bounds hd hb hx hy hy.1).2
    nlinarith [hy.1]
  · have hmy := hm y hy
    rcases le_total x y with hxy | hxy
    · have := (slope_bounds hd hb hx hy hxy).2
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hmy
      have : dh * (y - x) ≤ max dh (-dl) * (y - x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hxy)
      linarith
    · have := (slope_bounds hd hb hy hx hxy).1
      rw [abs_of_nonpos (sub_nonpos.2 hxy)] at hmy
      have : -dl * (x - y) ≤ max dh (-dl) * (x - y) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hxy)
      nlinarith

theorem pickMin_sound {g g' : ℝ → ℝ} {a b dl dh x e : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hb : ∀ x ∈ Icc a b, g' x ∈ Icc dl dh)
    (hp : PickMin a b dl dh x e) {y : ℝ} (hy : y ∈ Icc a b) : g x - e ≤ g y := by
  obtain ⟨hx, he, hc⟩ := hp
  rcases hc with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | hm
  · have := (slope_bounds hd hb hx hy hy.1).1
    nlinarith [hy.1]
  · have := (slope_bounds hd hb hy hx hy.2).2
    nlinarith [hy.2]
  · have hmy := hm y hy
    rcases le_total x y with hxy | hxy
    · have := (slope_bounds hd hb hx hy hxy).1
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hmy
      have : -dl * (y - x) ≤ max dh (-dl) * (y - x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hxy)
      nlinarith
    · have := (slope_bounds hd hb hy hx hxy).2
      rw [abs_of_nonpos (sub_nonpos.2 hxy)] at hmy
      have : dh * (x - y) ≤ max dh (-dl) * (x - y) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hxy)
      linarith

/-! ## Two variables -/

theorem box_max {F F3 Fs : ℝ → ℝ → ℝ} {a3 b3 as bs : ℝ}
    (h3 : ∀ s ∈ Icc as bs, ∀ r ∈ Icc a3 b3, HasDerivAt (fun r => F r s) (F3 r s) r)
    (hs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, HasDerivAt (fun s => F r s) (Fs r s) s)
    {d3l d3h dsl dsh : ℝ} (hb3 : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, F3 r s ∈ Icc d3l d3h)
    (hbs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, Fs r s ∈ Icc dsl dsh)
    {x3 e3 xs es : ℝ} (p3 : PickMax a3 b3 d3l d3h x3 e3) (ps : PickMax as bs dsl dsh xs es)
    {r s : ℝ} (hr : r ∈ Icc a3 b3) (hs' : s ∈ Icc as bs) : F r s ≤ F x3 xs + e3 + es := by
  have h1 := pickMax_sound (g := fun r => F r s) (g' := fun r => F3 r s) (h3 s hs')
    (fun r hr => hb3 r hr s hs') p3 hr
  have h2 := pickMax_sound (g := fun s => F x3 s) (g' := fun s => Fs x3 s) (hs x3 p3.1)
    (fun s hs => hbs x3 p3.1 s hs) ps hs'
  linarith

theorem box_min {F F3 Fs : ℝ → ℝ → ℝ} {a3 b3 as bs : ℝ}
    (h3 : ∀ s ∈ Icc as bs, ∀ r ∈ Icc a3 b3, HasDerivAt (fun r => F r s) (F3 r s) r)
    (hs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, HasDerivAt (fun s => F r s) (Fs r s) s)
    {d3l d3h dsl dsh : ℝ} (hb3 : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, F3 r s ∈ Icc d3l d3h)
    (hbs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, Fs r s ∈ Icc dsl dsh)
    {x3 e3 xs es : ℝ} (p3 : PickMin a3 b3 d3l d3h x3 e3) (ps : PickMin as bs dsl dsh xs es)
    {r s : ℝ} (hr : r ∈ Icc a3 b3) (hs' : s ∈ Icc as bs) : F x3 xs - e3 - es ≤ F r s := by
  have h1 := pickMin_sound (g := fun r => F r s) (g' := fun r => F3 r s) (h3 s hs')
    (fun r hr => hb3 r hr s hs') p3 hr
  have h2 := pickMin_sound (g := fun s => F x3 s) (g' := fun s => Fs x3 s) (hs x3 p3.1)
    (fun s hs => hbs x3 p3.1 s hs) ps hs'
  linarith

/-! ## The function `γ` -/

/-- `γ = (ρ² + r² - R²)/(2ρr)`, the cosine of the half-angle of the arc of `|x| = ρ` in a disc of
radius `R` about a point of norm `r`. -/
def gam (ρ r R : ℝ) : ℝ := (ρ ^ 2 + r ^ 2 - R ^ 2) / (2 * ρ * r)

/-- The derivative of `γ` along a line with the rates `ρₓ, rₓ, Rₓ`. -/
def dgamF (ρ r R px qx Rx : ℝ) : ℝ :=
  (ρ * px + r * qx - R * Rx) / (ρ * r) - gam ρ r R * (px / ρ + qx / r)

theorem hasDerivAt_gam_line {P0 P1 Q0 Q1 R0 R1 t : ℝ} (hρ : P0 + P1 * t ≠ 0)
    (hr : Q0 + Q1 * t ≠ 0) :
    HasDerivAt (fun t => gam (P0 + P1 * t) (Q0 + Q1 * t) (R0 + R1 * t))
      (dgamF (P0 + P1 * t) (Q0 + Q1 * t) (R0 + R1 * t) P1 Q1 R1) t := by
  have hl : ∀ A B : ℝ, HasDerivAt (fun t => A + B * t) B t := fun A B => by
    simpa using ((hasDerivAt_id t).const_mul B).const_add A
  have hsq : ∀ A B : ℝ, HasDerivAt (fun t => (A + B * t) ^ 2) (2 * (A + B * t) * B) t :=
    fun A B => by
      have := (hl A B).mul (hl A B)
      convert this using 1
      · funext t; simp only [Pi.mul_apply]; ring
      · ring
  have hN : HasDerivAt (fun t => (P0 + P1 * t) ^ 2 + (Q0 + Q1 * t) ^ 2 - (R0 + R1 * t) ^ 2)
      (2 * (P0 + P1 * t) * P1 + 2 * (Q0 + Q1 * t) * Q1 - 2 * (R0 + R1 * t) * R1) t :=
    ((hsq P0 P1).add (hsq Q0 Q1)).sub (hsq R0 R1)
  have hD : HasDerivAt (fun t => 2 * (P0 + P1 * t) * (Q0 + Q1 * t))
      (2 * (P1 * (Q0 + Q1 * t) + (P0 + P1 * t) * Q1)) t := by
    have := ((hl P0 P1).const_mul 2).mul (hl Q0 Q1)
    convert this using 1
    ring
  have hD0 : 2 * (P0 + P1 * t) * (Q0 + Q1 * t) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hρ) hr
  have := hN.div hD hD0
  unfold gam
  convert this using 1
  unfold dgamF gam
  generalize P0 + P1 * t = a at hρ ⊢
  generalize Q0 + Q1 * t = b at hr ⊢
  generalize R0 + R1 * t = c
  field_simp

/-- The affine forms of the box: `ρ = p₀ + p₁ r₃ + p₂ s`, `r = q₀ + q₁ r₃ + q₂ s`,
`R = R₀ + R₁ r₃ + R₂ s`. -/
structure AffBox where
  p0 : ℝ
  p1 : ℝ
  p2 : ℝ
  q0 : ℝ
  q1 : ℝ
  q2 : ℝ
  R0 : ℝ
  R1 : ℝ
  R2 : ℝ

namespace AffBox

def rho (B : AffBox) (r s : ℝ) : ℝ := B.p0 + B.p1 * r + B.p2 * s
def rr (B : AffBox) (r s : ℝ) : ℝ := B.q0 + B.q1 * r + B.q2 * s
def RR (B : AffBox) (r s : ℝ) : ℝ := B.R0 + B.R1 * r + B.R2 * s

/-- `γ` at the point `(r₃, s)`. -/
def G (B : AffBox) (r s : ℝ) : ℝ := gam (B.rho r s) (B.rr r s) (B.RR r s)

/-- `∂γ/∂r₃`. -/
def G3 (B : AffBox) (r s : ℝ) : ℝ := dgamF (B.rho r s) (B.rr r s) (B.RR r s) B.p1 B.q1 B.R1

/-- `∂γ/∂s`. -/
def Gs (B : AffBox) (r s : ℝ) : ℝ := dgamF (B.rho r s) (B.rr r s) (B.RR r s) B.p2 B.q2 B.R2

theorem hasDerivAt_G3 (B : AffBox) {r s : ℝ} (hρ : B.rho r s ≠ 0) (hr : B.rr r s ≠ 0) :
    HasDerivAt (fun r => B.G r s) (B.G3 r s) r := by
  have e : (fun r => B.G r s) = fun r => gam ((B.p0 + B.p2 * s) + B.p1 * r)
      ((B.q0 + B.q2 * s) + B.q1 * r) ((B.R0 + B.R2 * s) + B.R1 * r) := by
    funext r; unfold G rho rr RR; congr 1 <;> ring
  have e2 : B.G3 r s = dgamF ((B.p0 + B.p2 * s) + B.p1 * r) ((B.q0 + B.q2 * s) + B.q1 * r)
      ((B.R0 + B.R2 * s) + B.R1 * r) B.p1 B.q1 B.R1 := by
    unfold G3 rho rr RR; congr 1 <;> ring
  rw [e, e2]
  refine hasDerivAt_gam_line ?_ ?_
  · convert hρ using 1; unfold rho; ring
  · convert hr using 1; unfold rr; ring

theorem hasDerivAt_Gs (B : AffBox) {r s : ℝ} (hρ : B.rho r s ≠ 0) (hr : B.rr r s ≠ 0) :
    HasDerivAt (fun s => B.G r s) (B.Gs r s) s := by
  have e : (fun s => B.G r s) = fun s => gam ((B.p0 + B.p1 * r) + B.p2 * s)
      ((B.q0 + B.q1 * r) + B.q2 * s) ((B.R0 + B.R1 * r) + B.R2 * s) := by
    funext s; unfold G rho rr RR; congr 1 <;> ring
  have e2 : B.Gs r s = dgamF ((B.p0 + B.p1 * r) + B.p2 * s) ((B.q0 + B.q1 * r) + B.q2 * s)
      ((B.R0 + B.R1 * r) + B.R2 * s) B.p2 B.q2 B.R2 := by
    unfold Gs rho rr RR; congr 1
  rw [e, e2]
  refine hasDerivAt_gam_line ?_ ?_
  · convert hρ using 1; unfold rho; ring
  · convert hr using 1; unfold rr; ring

/-- **The rule of `gbox`**: with `ρ, r > 0` on the box, derivative enclosures over the box and the
two picks, `γ(x₃, x_s) - e₃ - e_s ≤ γ ≤ γ(x₃', x_s') + e₃' + e_s'` at every point of the box. -/
theorem gam_box (B : AffBox) {a3 b3 as bs : ℝ}
    (hpos : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, 0 < B.rho r s ∧ 0 < B.rr r s)
    {d3l d3h dsl dsh : ℝ} (hb3 : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, B.G3 r s ∈ Icc d3l d3h)
    (hbs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, B.Gs r s ∈ Icc dsl dsh) :
    (∀ {x3 e3 xs es : ℝ}, PickMax a3 b3 d3l d3h x3 e3 → PickMax as bs dsl dsh xs es →
      ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, B.G r s ≤ B.G x3 xs + e3 + es) ∧
    (∀ {x3 e3 xs es : ℝ}, PickMin a3 b3 d3l d3h x3 e3 → PickMin as bs dsl dsh xs es →
      ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, B.G x3 xs - e3 - es ≤ B.G r s) := by
  have h3 : ∀ s ∈ Icc as bs, ∀ r ∈ Icc a3 b3, HasDerivAt (fun r => B.G r s) (B.G3 r s) r :=
    fun s hs r hr => B.hasDerivAt_G3 (hpos r hr s hs).1.ne' (hpos r hr s hs).2.ne'
  have hs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, HasDerivAt (fun s => B.G r s) (B.Gs r s) s :=
    fun r hr s hs => B.hasDerivAt_Gs (hpos r hr s hs).1.ne' (hpos r hr s hs).2.ne'
  exact ⟨fun p3 ps r hr s hs' => box_max h3 hs hb3 hbs p3 ps hr hs',
    fun p3 ps r hr s hs' => box_min h3 hs hb3 hbs p3 ps hr hs'⟩

end AffBox

end Gap2

end

end TSPConstantL2
