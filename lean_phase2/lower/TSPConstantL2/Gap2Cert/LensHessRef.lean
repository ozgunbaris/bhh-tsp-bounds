/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.LensRefSound

/-!
# The partial derivatives of `A_aa` and `A_dd` (real side of `aaaRefine`, `addRefine`)

At a crossing point the entries `hAA = 2α - 2 cot γ` and `hDD = 2 cos α cos β/sin γ` have, along
each coordinate, the derivatives used by `aaaDer` and `addDer`:

* `hasDerivAt_hAA_a`, `_b`, `_d`: `T_a = -2(cot γ/a + cos α q)`, `T_b = 2(csc γ/a - cos β q)`,
  `T_d = 2(q - cot β/d)`, `q = d csc³ γ/(ab)`;
* `hasDerivAt_hDD_d`, `_a`, `_b`: the three expressions of `addDer` in `sin`, `cos`, `cot` of
  `α, β` and `csc γ`, `cot γ`.

Each proof computes the derivative of the algebraic form (`hAA`, `hDD` in `LensTri`) and checks
it against the angle form with `S = √P`, `S² = P` (the multiplier of `S² - P` was found with a
computer algebra system and is checked here by `field_simp; ring`).
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace Lens

/-! ## `P` and `√P` along one coordinate -/

theorem hasDerivAt_lensP_a (a b d : ℝ) :
    HasDerivAt (fun x => lensP x b d) (4 * a * (b ^ 2 + d ^ 2 - a ^ 2)) a := by
  have e : (fun x => lensP x b d) = fun x => -x ^ 4 + 2 * (b ^ 2 + d ^ 2) * x ^ 2 -
      (b ^ 2 - d ^ 2) ^ 2 := by funext x; unfold lensP; ring
  rw [e]
  exact ((((hasDerivAt_pow 4 a).neg).add ((hasDerivAt_pow 2 a).const_mul
    (2 * (b ^ 2 + d ^ 2)))).sub_const _).congr_deriv (by norm_num; ring)

theorem hasDerivAt_lensP_b (a b d : ℝ) :
    HasDerivAt (fun y => lensP a y d) (4 * b * (a ^ 2 + d ^ 2 - b ^ 2)) b := by
  have e : (fun y => lensP a y d) = fun y => -y ^ 4 + 2 * (a ^ 2 + d ^ 2) * y ^ 2 -
      (a ^ 2 - d ^ 2) ^ 2 := by funext y; unfold lensP; ring
  rw [e]
  exact ((((hasDerivAt_pow 4 b).neg).add ((hasDerivAt_pow 2 b).const_mul
    (2 * (a ^ 2 + d ^ 2)))).sub_const _).congr_deriv (by norm_num; ring)

theorem hasDerivAt_lensP_d (a b d : ℝ) :
    HasDerivAt (fun z => lensP a b z) (4 * d * (a ^ 2 + b ^ 2 - d ^ 2)) d := by
  have e : (fun z => lensP a b z) = fun z => -z ^ 4 + 2 * (a ^ 2 + b ^ 2) * z ^ 2 -
      (a ^ 2 - b ^ 2) ^ 2 := by funext z; unfold lensP; ring
  rw [e]
  exact ((((hasDerivAt_pow 4 d).neg).add ((hasDerivAt_pow 2 d).const_mul
    (2 * (a ^ 2 + b ^ 2)))).sub_const _).congr_deriv (by norm_num; ring)

theorem lensP_sq_eq {a b d : ℝ} (hc : LensCross a b d) :
    √(lensP a b d) ^ 2 = (a + b - d) * (d + a - b) * (d - a + b) * (d + a + b) := by
  rw [Real.sq_sqrt hc.lensP_pos.le]; rfl

/-! ## The angle forms of the derivatives -/

/-- `q = d csc³ γ/(ab)`. -/
def qG (a b d : ℝ) : ℝ :=
  d * ((1 / Real.sin (lensAng a d b) * (1 / Real.sin (lensAng a d b))) *
    (1 / Real.sin (lensAng a d b))) / (a * b)

/-- `cot` of the angle `lensAng s t ρ`. -/
def cotL (s t ρ : ℝ) : ℝ := Real.cos (lensAng s t ρ) / Real.sin (lensAng s t ρ)

def aaTa (a b d : ℝ) : ℝ := -2 * (cotL a d b / a + Real.cos (lensAng a b d) * qG a b d)
def aaTb (a b d : ℝ) : ℝ := 2 * ((1 / Real.sin (lensAng a d b)) / a - Real.cos (lensAng b a d) * qG a b d)
def aaTd (a b d : ℝ) : ℝ := 2 * (qG a b d - cotL b a d / d)

/-- `w = d cot γ csc γ/(ab)`. -/
def wG (a b d : ℝ) : ℝ :=
  cotL a d b * (1 / Real.sin (lensAng a d b)) * d / (a * b)

def ddTd (a b d : ℝ) : ℝ :=
  2 * ((1 / Real.sin (lensAng a d b)) *
    (((Real.sin (lensAng a b d) * Real.cos (lensAng b a d) * cotL b a d +
      Real.cos (lensAng a b d) * Real.sin (lensAng b a d) * cotL a b d) / d) -
      Real.cos (lensAng a b d) * Real.cos (lensAng b a d) * wG a b d))

def ddTa (a b d : ℝ) : ℝ :=
  2 * ((1 / Real.sin (lensAng a d b)) *
    ((Real.sin (lensAng a b d) * Real.cos (lensAng b a d) * cotL a d b / a -
      Real.cos (lensAng a b d) * Real.sin (lensAng b a d) * (1 / Real.sin (lensAng a d b)) / b) +
      Real.cos (lensAng a b d) ^ 2 * Real.cos (lensAng b a d) * wG a b d))

def ddTb (a b d : ℝ) : ℝ :=
  2 * ((1 / Real.sin (lensAng a d b)) *
    ((Real.cos (lensAng a b d) * Real.sin (lensAng b a d) * cotL a d b / b -
      Real.sin (lensAng a b d) * Real.cos (lensAng b a d) * (1 / Real.sin (lensAng a d b)) / a) +
      Real.cos (lensAng a b d) * Real.cos (lensAng b a d) ^ 2 * wG a b d))

section Forms

variable {a b d : ℝ} (hc : LensCross a b d)
include hc

theorem sin_alp : Real.sin (lensAng a b d) = √(lensP a b d) / (2 * d * a) :=
  sin_lensAng hc.1 hc.rho_pos

theorem sin_bet : Real.sin (lensAng b a d) = √(lensP a b d) / (2 * d * b) := by
  rw [sin_lensAng hc.2.1 hc.rho_pos, lensP_comm]

theorem hasDerivAt_hAA_a : HasDerivAt (fun x => hAA x b d) (aaTa a b d) a := by
  have hS0 := sqrtP_pos hc
  have hα := hasDerivAt_lensAng_comp (s := fun y => y) (t := fun _ => b) (ρ := fun _ => d)
    (hasDerivAt_id a) (hasDerivAt_const a b) (hasDerivAt_const a d) hc
  have hS := (hasDerivAt_lensP_a a b d).sqrt (ne_of_gt hc.lensP_pos)
  have hN : HasDerivAt (fun x => x ^ 2 + b ^ 2 - d ^ 2) (2 * a) a :=
    (((hasDerivAt_pow 2 a).add_const _).sub_const _).congr_deriv (by norm_num)
  have hq := hN.fun_div hS (ne_of_gt hS0)
  have h := (hα.const_mul 2).sub (hq.const_mul 2)
  have e : (fun x => hAA x b d) = fun x => 2 * lensAng x b d -
      2 * ((x ^ 2 + b ^ 2 - d ^ 2) / √(lensP x b d)) := by funext x; unfold hAA; ring
  rw [e]
  refine h.congr_deriv ?_
  unfold aaTa qG cotL
  rw [cos_alp hc, sin_gam hc.1 hc.2.1, cos_gam hc]
  have hS2 := lensP_sq_eq hc
  set S := √(lensP a b d)
  have ha := hc.1.ne'
  have hb := hc.2.1.ne'
  have hd := hc.rho_pos.ne'
  have hS' := hS0.ne'
  linear_combination (norm := skip) (-4 * a / S ^ 3) * hS2
  field_simp
  ring

theorem hasDerivAt_hAA_b : HasDerivAt (fun y => hAA a y d) (aaTb a b d) b := by
  have hS0 := sqrtP_pos hc
  have hα := hasDerivAt_lensAng_comp (s := fun _ => a) (t := fun y => y) (ρ := fun _ => d)
    (hasDerivAt_const b a) (hasDerivAt_id b) (hasDerivAt_const b d) hc
  have hS := (hasDerivAt_lensP_b a b d).sqrt (ne_of_gt hc.lensP_pos)
  have hN : HasDerivAt (fun y => a ^ 2 + y ^ 2 - d ^ 2) (2 * b) b :=
    (((hasDerivAt_pow 2 b).const_add _).sub_const _).congr_deriv (by norm_num)
  have hq := hN.fun_div hS (ne_of_gt hS0)
  have h := (hα.const_mul 2).sub (hq.const_mul 2)
  have e : (fun y => hAA a y d) = fun y => 2 * lensAng a y d -
      2 * ((a ^ 2 + y ^ 2 - d ^ 2) / √(lensP a y d)) := by funext y; unfold hAA; ring
  rw [e]
  refine h.congr_deriv ?_
  unfold aaTb qG
  rw [cos_bet hc, sin_gam hc.1 hc.2.1]
  have hS2 := lensP_sq_eq hc
  set S := √(lensP a b d)
  have ha := hc.1.ne'
  have hb := hc.2.1.ne'
  have hd := hc.rho_pos.ne'
  have hS' := hS0.ne'
  linear_combination (norm := skip) (-4 * b / S ^ 3) * hS2
  field_simp
  ring

theorem hasDerivAt_hAA_d : HasDerivAt (fun z => hAA a b z) (aaTd a b d) d := by
  have hS0 := sqrtP_pos hc
  have hα := hasDerivAt_lensAng_comp (s := fun _ => a) (t := fun _ => b) (ρ := fun z => z)
    (hasDerivAt_const d a) (hasDerivAt_const d b) (hasDerivAt_id d) hc
  have hS := (hasDerivAt_lensP_d a b d).sqrt (ne_of_gt hc.lensP_pos)
  have hN : HasDerivAt (fun z => a ^ 2 + b ^ 2 - z ^ 2) (-(2 * d)) d :=
    ((hasDerivAt_pow 2 d).const_sub _).congr_deriv (by norm_num)
  have hq := hN.fun_div hS (ne_of_gt hS0)
  have h := (hα.const_mul 2).sub (hq.const_mul 2)
  have e : (fun z => hAA a b z) = fun z => 2 * lensAng a b z -
      2 * ((a ^ 2 + b ^ 2 - z ^ 2) / √(lensP a b z)) := by funext z; unfold hAA; ring
  rw [e]
  refine h.congr_deriv ?_
  unfold aaTd qG cotL
  rw [cos_bet hc, sin_bet hc, sin_gam hc.1 hc.2.1]
  have hS2 := lensP_sq_eq hc
  set S := √(lensP a b d)
  have ha := hc.1.ne'
  have hb := hc.2.1.ne'
  have hd := hc.rho_pos.ne'
  have hS' := hS0.ne'
  linear_combination (norm := skip) (4 * d / S ^ 3) * hS2
  field_simp
  ring

theorem hasDerivAt_hDD_d : HasDerivAt (fun z => hDD a b z) (ddTd a b d) d := by
  have hS0 := sqrtP_pos hc
  have hS := (hasDerivAt_lensP_d a b d).sqrt (ne_of_gt hc.lensP_pos)
  have hM : HasDerivAt (fun z => z ^ 4 - (a ^ 2 - b ^ 2) ^ 2) (4 * d ^ 3) d :=
    ((hasDerivAt_pow 4 d).sub_const _).congr_deriv (by norm_num)
  have hD := (hasDerivAt_pow 2 d).fun_mul hS
  have h := hM.fun_div hD (mul_ne_zero (pow_ne_zero 2 hc.rho_pos.ne') hS0.ne')
  refine h.congr_deriv ?_
  unfold ddTd wG cotL
  rw [cos_alp hc, cos_bet hc, sin_alp hc, sin_bet hc, sin_gam hc.1 hc.2.1, cos_gam hc]
  set S := √(lensP a b d)
  have ha := hc.1.ne'
  have hb := hc.2.1.ne'
  have hd := hc.rho_pos.ne'
  have hS' := hS0.ne'
  field_simp
  ring

theorem hasDerivAt_hDD_a : HasDerivAt (fun x => hDD x b d) (ddTa a b d) a := by
  have hS0 := sqrtP_pos hc
  have hS := (hasDerivAt_lensP_a a b d).sqrt (ne_of_gt hc.lensP_pos)
  have hM : HasDerivAt (fun x => d ^ 4 - (x ^ 2 - b ^ 2) ^ 2) (-(4 * a * (a ^ 2 - b ^ 2))) a :=
    ((((hasDerivAt_pow 2 a).sub_const (b ^ 2)).pow 2).const_sub (d ^ 4)).congr_deriv
      (by norm_num; ring)
  have hD := hS.const_mul (d ^ 2)
  have h := hM.fun_div hD (mul_ne_zero (pow_ne_zero 2 hc.rho_pos.ne') hS0.ne')
  refine h.congr_deriv ?_
  unfold ddTa wG cotL
  rw [cos_alp hc, cos_bet hc, sin_alp hc, sin_bet hc, sin_gam hc.1 hc.2.1, cos_gam hc]
  have hS2 := lensP_sq_eq hc
  set S := √(lensP a b d)
  have ha := hc.1.ne'
  have hb := hc.2.1.ne'
  have hd := hc.rho_pos.ne'
  have hS' := hS0.ne'
  linear_combination (norm := skip)
    (-(a ^ 2 - b ^ 2 - d ^ 2) * (a ^ 2 - b ^ 2 + d ^ 2) / (S ^ 3 * a * d ^ 2)) * hS2
  field_simp
  ring

theorem hasDerivAt_hDD_b : HasDerivAt (fun y => hDD a y d) (ddTb a b d) b := by
  have hS0 := sqrtP_pos hc
  have hS := (hasDerivAt_lensP_b a b d).sqrt (ne_of_gt hc.lensP_pos)
  have hM : HasDerivAt (fun y => d ^ 4 - (a ^ 2 - y ^ 2) ^ 2) (4 * b * (a ^ 2 - b ^ 2)) b :=
    ((((hasDerivAt_pow 2 b).const_sub (a ^ 2)).pow 2).const_sub (d ^ 4)).congr_deriv
      (by norm_num; ring)
  have hD := hS.const_mul (d ^ 2)
  have h := hM.fun_div hD (mul_ne_zero (pow_ne_zero 2 hc.rho_pos.ne') hS0.ne')
  refine h.congr_deriv ?_
  unfold ddTb wG cotL
  rw [cos_alp hc, cos_bet hc, sin_alp hc, sin_bet hc, sin_gam hc.1 hc.2.1, cos_gam hc]
  have hS2 := lensP_sq_eq hc
  set S := √(lensP a b d)
  have ha := hc.1.ne'
  have hb := hc.2.1.ne'
  have hd := hc.rho_pos.ne'
  have hS' := hS0.ne'
  linear_combination (norm := skip)
    (-(a ^ 2 - b ^ 2 - d ^ 2) * (a ^ 2 - b ^ 2 + d ^ 2) / (S ^ 3 * b * d ^ 2)) * hS2
  field_simp
  ring

end Forms

/-! ## Mean value form and corner rule on a box -/

theorem mvt1 {g g' : ℝ → ℝ} {lo hi x c : ℝ} (hd : ∀ y ∈ Icc lo hi, HasDerivAt g (g' y) y)
    (hx : x ∈ Icc lo hi) (hc : c ∈ Icc lo hi) :
    ∃ ξ ∈ Icc lo hi, g x - g c = g' ξ * (x - c) := by
  rcases lt_trichotomy c x with h | h | h
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope g g' h
      (fun y hy => (hd y ⟨hc.1.trans hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hd y ⟨hc.1.trans hy.1.le, hy.2.le.trans hx.2⟩)
    refine ⟨ξ, ⟨hc.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩, ?_⟩
    rw [e, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
  · exact ⟨c, hc, by rw [h]; ring⟩
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope g g' h
      (fun y hy => (hd y ⟨hx.1.trans hy.1, hy.2.trans hc.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hd y ⟨hx.1.trans hy.1.le, hy.2.le.trans hc.2⟩)
    refine ⟨ξ, ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hc.2⟩, ?_⟩
    rw [e, show x - c = -(c - x) by ring, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
    ring

/-- Partial derivatives `fd, fa, fb` of `f d a b` along the three coordinates on a box. -/
def BoxDeriv (dl dh al ah bl bh : ℝ) (f fd fa fb : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ d a b, InBoxR dl dh al ah bl bh d a b →
    HasDerivAt (fun z => f z a b) (fd d a b) d ∧ HasDerivAt (fun x => f d x b) (fa d a b) a ∧
      HasDerivAt (fun y => f d a y) (fb d a b) b

/-- **Mean value form on a box**: the difference of `f` between two box points is
`td Δd + ta Δa + tb Δb` with values of the partials at box points. -/
theorem box_mvt {dl dh al ah bl bh : ℝ} {f fd fa fb : ℝ → ℝ → ℝ → ℝ}
    (hD : BoxDeriv dl dh al ah bl bh f fd fa fb) {Pd Pa Pb : ℝ → Prop}
    (hPd : ∀ d a b, InBoxR dl dh al ah bl bh d a b → Pd (fd d a b))
    (hPa : ∀ d a b, InBoxR dl dh al ah bl bh d a b → Pa (fa d a b))
    (hPb : ∀ d a b, InBoxR dl dh al ah bl bh d a b → Pb (fb d a b))
    {d a b dc ac bc : ℝ} (hp : InBoxR dl dh al ah bl bh d a b)
    (hq : InBoxR dl dh al ah bl bh dc ac bc) :
    ∃ td ta tb, Pd td ∧ Pa ta ∧ Pb tb ∧
      f d a b - f dc ac bc = td * (d - dc) + ta * (a - ac) + tb * (b - bc) := by
  obtain ⟨hd, ha, hb⟩ := hp
  obtain ⟨hdc, hac, hbc⟩ := hq
  obtain ⟨ξb, hξb, eb⟩ := mvt1 (g := fun y => f d a y) (g' := fun y => fb d a y)
    (fun y hy => (hD d a y ⟨hd, ha, hy⟩).2.2) hb hbc
  obtain ⟨ξa, hξa, ea⟩ := mvt1 (g := fun x => f d x bc) (g' := fun x => fa d x bc)
    (fun x hx => (hD d x bc ⟨hd, hx, hbc⟩).2.1) ha hac
  obtain ⟨ξd, hξd, ed⟩ := mvt1 (g := fun z => f z ac bc) (g' := fun z => fd z ac bc)
    (fun z hz => (hD z ac bc ⟨hz, hac, hbc⟩).1) hd hdc
  refine ⟨_, _, _, hPd _ _ _ ⟨hξd, hac, hbc⟩, hPa _ _ _ ⟨hd, hξa, hbc⟩, hPb _ _ _ ⟨hd, ha, hξb⟩,
    ?_⟩
  linarith

theorem step_corner {g g' : ℝ → ℝ} {lo hi x : ℝ} {s : Int} (hs : s = 1 ∨ s = -1)
    (hd : ∀ y ∈ Icc lo hi, HasDerivAt g (g' y) y)
    (hsg : (s = 1 → ∀ y ∈ Icc lo hi, 0 ≤ g' y) ∧ (s = -1 → ∀ y ∈ Icc lo hi, g' y ≤ 0))
    (hx : x ∈ Icc lo hi) :
    g (if s > 0 then lo else hi) ≤ g x ∧ g x ≤ g (if s > 0 then hi else lo) := by
  have M1 := mono_of_deriv hx.1 fun y hy => hd y ⟨hy.1, hy.2.trans hx.2⟩
  have M2 := mono_of_deriv hx.2 fun y hy => hd y ⟨hx.1.trans hy.1, hy.2⟩
  rcases hs with rfl | rfl
  · rw [if_pos (by norm_num), if_pos (by norm_num)]
    exact ⟨M1.1 fun y hy => hsg.1 rfl y ⟨hy.1, hy.2.trans hx.2⟩,
      M2.1 fun y hy => hsg.1 rfl y ⟨hx.1.trans hy.1, hy.2⟩⟩
  · rw [if_neg (by norm_num), if_neg (by norm_num)]
    exact ⟨M2.2 fun y hy => hsg.2 rfl y ⟨hx.1.trans hy.1, hy.2⟩,
      M1.2 fun y hy => hsg.2 rfl y ⟨hy.1, hy.2.trans hx.2⟩⟩

/-- **Corner rule on a box**: with certified signs of the three partials, `f` lies between its
values at the two corners chosen by the signs. -/
theorem corner3 {dl dh al ah bl bh : ℝ} {f fd fa fb : ℝ → ℝ → ℝ → ℝ}
    (hD : BoxDeriv dl dh al ah bl bh f fd fa fb) {sd sa sb : Int}
    (rd : sd = 1 ∨ sd = -1) (ra : sa = 1 ∨ sa = -1) (rb : sb = 1 ∨ sb = -1)
    (hsd : SignOn sd dl dh al ah bl bh fd) (hsa : SignOn sa dl dh al ah bl bh fa)
    (hsb : SignOn sb dl dh al ah bl bh fb) {d a b : ℝ} (hp : InBoxR dl dh al ah bl bh d a b) :
    f (if sd > 0 then dl else dh) (if sa > 0 then al else ah) (if sb > 0 then bl else bh) ≤
        f d a b ∧
      f d a b ≤
        f (if sd > 0 then dh else dl) (if sa > 0 then ah else al) (if sb > 0 then bh else bl) := by
  obtain ⟨hd, ha, hb⟩ := hp
  have mem : ∀ (s : Int) {lo hi x : ℝ}, x ∈ Icc lo hi →
      (if s > 0 then lo else hi) ∈ Icc lo hi ∧ (if s > 0 then hi else lo) ∈ Icc lo hi := by
    intro s lo hi x hx
    split_ifs
    · exact ⟨⟨le_rfl, hx.1.trans hx.2⟩, ⟨hx.1.trans hx.2, le_rfl⟩⟩
    · exact ⟨⟨hx.1.trans hx.2, le_rfl⟩, ⟨le_rfl, hx.1.trans hx.2⟩⟩
  obtain ⟨dm, dM⟩ := mem sd hd
  obtain ⟨am, aM⟩ := mem sa ha
  have sB : ∀ x z, x ∈ Icc dl dh → z ∈ Icc al ah → ∀ y ∈ Icc bl bh,
      f x z (if sb > 0 then bl else bh) ≤ f x z y ∧ f x z y ≤ f x z (if sb > 0 then bh else bl) :=
    fun x z hx hz y hy => step_corner (g := fun y => f x z y) (g' := fun y => fb x z y) rb
      (fun y hy => (hD x z y ⟨hx, hz, hy⟩).2.2)
      ⟨fun h y hy => hsb.1 h x z y ⟨hx, hz, hy⟩, fun h y hy => hsb.2 h x z y ⟨hx, hz, hy⟩⟩ hy
  have sA : ∀ x y, x ∈ Icc dl dh → y ∈ Icc bl bh → ∀ z ∈ Icc al ah,
      f x (if sa > 0 then al else ah) y ≤ f x z y ∧ f x z y ≤ f x (if sa > 0 then ah else al) y :=
    fun x y hx hy z hz => step_corner (g := fun z => f x z y) (g' := fun z => fa x z y) ra
      (fun z hz => (hD x z y ⟨hx, hz, hy⟩).2.1)
      ⟨fun h z hz => hsa.1 h x z y ⟨hx, hz, hy⟩, fun h z hz => hsa.2 h x z y ⟨hx, hz, hy⟩⟩ hz
  have sD : ∀ z y, z ∈ Icc al ah → y ∈ Icc bl bh → ∀ x ∈ Icc dl dh,
      f (if sd > 0 then dl else dh) z y ≤ f x z y ∧ f x z y ≤ f (if sd > 0 then dh else dl) z y :=
    fun z y hz hy x hx => step_corner (g := fun x => f x z y) (g' := fun x => fd x z y) rd
      (fun x hx => (hD x z y ⟨hx, hz, hy⟩).1)
      ⟨fun h x hx => hsd.1 h x z y ⟨hx, hz, hy⟩, fun h x hx => hsd.2 h x z y ⟨hx, hz, hy⟩⟩ hx
  exact ⟨((sB _ _ dm am b hb).1.trans (sA _ _ dm hb a ha).1).trans (sD _ _ ha hb d hd).1,
    ((sD _ _ ha hb d hd).2.trans (sA _ _ dM hb a ha).2).trans (sB _ _ dM aM b hb).2⟩

/-! ## Interval pieces -/

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheck.Elem TSPCheckL2.Gap2.LensJ

variable {α : Type} [DirArith α] [DirArithModel α]

theorem mvTerm_sound {T : Ival α} {t x : ℝ} {lo hi c : α} (hT : Encl T t)
    (flo : isFin lo = true) (fhi : isFin hi = true) (fc : isFin c = true)
    (hx : x ∈ Icc (val lo) (val hi)) : Encl (mvTerm T lo hi c) (t * (x - val c)) :=
  hT.mul (Encl.mkChk fun _ h1 h2 =>
    ⟨subDn_le_of_le flo fc h1 hx.1 le_rfl, le_subUp_of_le fhi fc h2 hx.2 le_rfl⟩)

theorem midC_spec {lo hi : α} (h : (midC lo hi).2 = true) :
    isFin lo = true ∧ isFin (midC lo hi).1 = true ∧ isFin hi = true ∧
      val (midC lo hi).1 ∈ Icc (val lo) (val hi) := by
  unfold midC at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨f1, f2, v1⟩ := leFin_sound h1
  obtain ⟨-, f3, v2⟩ := leFin_sound h2
  exact ⟨f1, f2, f3, v1, v2⟩

/-- `Z` bounds the tangents of the half angles `α, β, γ` at the point. -/
def ZOK (Z : ZAng α) (a b d : ℝ) : Prop :=
  (ZLo (some Z.zal) (lensAng a b d) ∧ ZHi Z.zah (lensAng a b d)) ∧
    (ZLo (some Z.zbl) (lensAng b a d) ∧ ZHi Z.zbh (lensAng b a d)) ∧
    (ZLo (some Z.zgl) (lensAng a d b) ∧ ZHi Z.zgh (lensAng a d b))

theorem aaaDer_sound {dl dh al ah bl bh : α} {Z : ZAng α} {zbh zgh : α × Bool}
    (hzb : zFin Z.zbl Z.zbh = some zbh) (hzg : zFin Z.zgl Z.zgh = some zgh) {d a b : ℝ}
    (hZ : ZOK Z a b d) (hd : d ∈ Icc (val dl) (val dh)) (ha : a ∈ Icc (val al) (val ah))
    (hb : b ∈ Icc (val bl) (val bh)) :
    Encl (aaaDer dl dh al ah bl bh Z zbh zgh).1 (aaTa a b d) ∧
      Encl (aaaDer dl dh al ah bl bh Z zbh zgh).2.1 (aaTb a b d) ∧
      Encl (aaaDer dl dh al ah bl bh Z zbh zgh).2.2 (aaTd a b d) := by
  obtain ⟨hA, hB, hG⟩ := hZ
  obtain ⟨hzb', hb2, hbpos, hbh2⟩ := zFin_some hzb
  obtain ⟨hzg', hg2, hgpos, hgh2⟩ := zFin_some hzg
  obtain ⟨a0, aπ⟩ := lensAng_mem a b d
  obtain ⟨b0, bπ⟩ := lensAng_mem b a d
  obtain ⟨g0, -⟩ := lensAng_mem a d b
  have hca := cosFromZ_sound hA.1 hA.2 a0 aπ
  have hcb := cosFromZ_sound hB.1 hB.2 b0 bπ
  rw [hzg'] at hG
  rw [hzb'] at hB
  have his := cscFromZ_sound hG.1 hG.2 g0 hg2 hgh2 hgpos
  have hct := cotFromZ_sound hG.1 hG.2 g0 hg2 hgh2 hgpos
  have hcb2 := cotFromZ_sound hB.1 hB.2 b0 hb2 hbh2 hbpos
  have eA : Encl (Ival.mkChk al ah true) a := Encl.mkChk fun _ _ _ => ha
  have eB : Encl (Ival.mkChk bl bh true) b := Encl.mkChk fun _ _ _ => hb
  have eD : Encl (Ival.mkChk dl dh true) d := Encl.mkChk fun _ _ _ => hd
  have hq := (eD.mul ((his.mul his).mul his)).div (eA.mul eB)
  unfold aaaDer cube
  dsimp only
  exact ⟨encl_mtwo.mul ((hct.div eA).add (hca.mul hq)), encl_two.mul ((his.div eA).sub (hcb.mul hq)),
    encl_two.mul (hq.sub (hcb2.div eD))⟩

/-! ## `sinFromZ` -/

/-- `2z/(1 + z²)`, the sine of `2 atan z`. -/
def phiZ (z : ℝ) : ℝ := (z + z) / (1 + z * z)

theorem phiZ_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ phiZ z := by unfold phiZ; positivity

theorem phiZ_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : phiZ x ≤ phiZ y := by
  unfold phiZ
  rw [div_le_div_iff₀ (by nlinarith [mul_self_nonneg x]) (by nlinarith [mul_self_nonneg y])]
  have h1 : x * y ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h1)]

theorem phiZ_anti {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : phiZ y ≤ phiZ x := by
  unfold phiZ
  rw [div_le_div_iff₀ (by nlinarith [mul_self_nonneg x]) (by nlinarith [mul_self_nonneg y])]
  have h1 : 1 ≤ x * y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h1)]

theorem sin_eq_phiZ {H : ℝ} (h0 : 0 ≤ H) (hπ : H < Real.pi) :
    Real.sin H = phiZ (Real.tan (H / 2)) := by
  conv_lhs => rw [← two_arctan_tan_half h0 hπ]
  rw [sin_two_arctan]
  unfold phiZ
  rw [show Real.tan (H / 2) + Real.tan (H / 2) = 2 * Real.tan (H / 2) by ring,
    show Real.tan (H / 2) * Real.tan (H / 2) = Real.tan (H / 2) ^ 2 by ring]

theorem hi_mulHi_self {z : α × Bool} (hz : z.2 = true → isFin z.1 = true) :
    Hi (mulHi z z) (val z.1 * val z.1) := by
  intro h
  simp only [mulHi, Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  exact ⟨h3, le_mulUp _ _ (hz h1) (hz h1) h3⟩

theorem lo_div_nonpos {a b : α × Bool} {x y : ℝ} (ha : Lo a x) (hb : Hi b y) (hx : x ≤ 0)
    (hy : 0 < y) : Lo (divLo a b) 0 := by
  intro h
  simp only [divLo, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f1, v1⟩ := ha h1
  obtain ⟨f2, v2⟩ := hb h2
  have hb0 : 0 < val b.1 := hy.trans_le v2
  exact ⟨h3, (divDn_le _ _ f1 f2 hb0 h3).trans (div_nonpos_of_nonpos_of_nonneg (v1.trans hx) hb0.le)⟩

theorem sinPtLo_lo {z : α × Bool} {y : ℝ}
    (hz : z.2 = true → isFin z.1 = true ∧ phiZ (max (val z.1) 0) ≤ y) (hy : 0 ≤ y) :
    Lo (sinPtLo z) y := by
  intro hf
  cases hz2 : z.2
  · simp [sinPtLo, divLo, addLo, hz2] at hf
  obtain ⟨fz, hle⟩ := hz hz2
  have L : Lo z (val z.1) := fun _ => ⟨fz, le_rfl⟩
  have Hd : Hi (addHi (cUp 1 0) (mulHi z z)) (1 + val z.1 * val z.1) :=
    hi_add hi_one (hi_mulHi_self fun _ => fz)
  rcases le_or_gt 0 (val z.1) with h0 | h0
  · have := lo_div (lo_add L L) Hd (by linarith) (by nlinarith [mul_self_nonneg (val z.1)])
    refine (this.mono ?_) hf
    rw [max_eq_left h0] at hle
    exact hle
  · have := lo_div_nonpos (lo_add L L) Hd (by linarith) (by nlinarith [mul_self_nonneg (val z.1)])
    exact (this.mono hy) hf

theorem sinPtLo_self {z : α × Bool} (fz : z.2 = true → isFin z.1 = true) :
    Lo (sinPtLo z) (phiZ (max (val z.1) 0)) :=
  sinPtLo_lo (fun h => ⟨fz h, le_rfl⟩) (phiZ_nonneg (le_max_right _ _))

theorem sinPtHi_hi {z : α × Bool} {y : ℝ} (fz : z.2 = true → isFin z.1 = true)
    (h0 : 0 ≤ val z.1) (hy : y ≤ phiZ (val z.1)) : Hi (sinPtHi z) y := by
  have H : Hi z (val z.1) := fun h => ⟨fz h, le_rfl⟩
  have L : Lo z (val z.1) := fun h => ⟨fz h, le_rfl⟩
  exact (hi_div (hi_add H H) (lo_add lo_one (lo_mul L L h0 h0)) (by linarith)).mono hy

theorem val_dyDn_one_le (h : isFin (ofDyadicDn 1 0 : α) = true) : val (ofDyadicDn 1 0 : α) ≤ 1 := by
  have := ofDyadicDn_le (α := α) 1 0 h; norm_num at this; exact this

theorem one_le_val_dyUp (h : isFin (ofDyadicUp 1 0 : α) = true) : 1 ≤ val (ofDyadicUp 1 0 : α) := by
  have := le_ofDyadicUp (α := α) 1 0 h; norm_num at this; exact this

/-- **`sinFromZ` encloses `sin H`** for `H ∈ [0, π]` with `tan(H/2)` bounded by `zl`, `zh`. -/
theorem sinFromZ_sound {zl : α × Bool} {zh : ZB α} {H : ℝ} (hl : ZLo (some zl) H) (hh : ZHi zh H)
    (h0 : 0 ≤ H) (hπ : H ≤ Real.pi) : Encl (sinFromZ zl zh) (Real.sin H) := by
  have s0 : 0 ≤ Real.sin H := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have s1 : Real.sin H ≤ 1 := Real.sin_le_one H
  have fzl : zl.2 = true → isFin zl.1 = true := fun h => (hl h).1
  have zlo : zl.2 = true → H < Real.pi → max (val zl.1) 0 ≤ Real.tan (H / 2) := fun h2 hlt =>
    max_le (le_tan_half_of h0 hlt (hl h2).2) (tan_half_nonneg h0 hlt)
  -- the upper end at `1 ≤ zl`
  have hiB : zl.2 = true → leC (ofDyadicUp 1 0) zl.1 = true → Hi (sinPtHi zl) (Real.sin H) := by
    intro h2 hle
    obtain ⟨f1, -, v1⟩ := leC_spec hle
    have z1 : 1 ≤ val zl.1 := (one_le_val_dyUp f1).trans v1
    refine sinPtHi_hi fzl (by linarith) ?_
    rcases hπ.lt_or_eq with hlt | heq
    · rw [sin_eq_phiZ h0 hlt]
      exact phiZ_anti z1 ((le_max_left _ _).trans (zlo h2 hlt))
    · rw [heq, Real.sin_pi]; exact phiZ_nonneg (by linarith)
  unfold sinFromZ
  dsimp only
  refine encl_of_lo_hi (lo_max ?_ (lo_zLo s0)) (hi_min ?_ (hi_one.mono s1))
  · rcases zh with _ | p
    · dsimp only
      split_ifs
      · exact lo_zLo s0
      · exact minLoC_lo (sinPtLo_self fzl) (lo_zLo le_rfl) (Or.inr s0)
    · dsimp only
      have hpi : p.2 = true → H < Real.pi := fun h2 => (hh h2).2.trans_lt (two_arctan_lt_pi _)
      have zhi : p.2 = true → Real.tan (H / 2) ≤ val p.1 := fun h2 =>
        tan_half_le_of h0 (hpi h2) (hh h2).2
      have fp : p.2 = true → isFin p.1 = true := fun h => (hh h).1
      -- lower bound from `p` when `1 ≤ tan(H/2)`
      have loP : (p.2 = true → 1 ≤ Real.tan (H / 2)) → Lo (sinPtLo p) (Real.sin H) := by
        intro h1
        refine sinPtLo_lo (fun h2 => ⟨fp h2, ?_⟩) s0
        have t1 := h1 h2
        rw [max_eq_left (by linarith [zhi h2]), sin_eq_phiZ h0 (hpi h2)]
        exact phiZ_anti t1 (zhi h2)
      have loL : (zl.2 = true → H < Real.pi ∧ Real.tan (H / 2) ≤ 1) →
          Lo (sinPtLo zl) (Real.sin H) := by
        intro h1
        refine sinPtLo_lo (fun h2 => ⟨fzl h2, ?_⟩) s0
        obtain ⟨hlt, t1⟩ := h1 h2
        rw [sin_eq_phiZ h0 hlt]
        exact phiZ_mono (le_max_right _ _) (zlo h2 hlt) t1
      split_ifs with hA hB
      · simp only [Bool.and_eq_true] at hA
        obtain ⟨-, -, v⟩ := leC_spec hA.2
        have p1 : val p.1 ≤ 1 := v.trans (val_dyDn_one_le (leC_spec hA.2).2.1)
        exact loL fun _ => ⟨hpi hA.1, (zhi hA.1).trans p1⟩
      · simp only [Bool.and_eq_true] at hB
        obtain ⟨-, -, v⟩ := leC_spec hB.2
        have z1 : 1 ≤ val zl.1 := (one_le_val_dyUp (leC_spec hB.2).1).trans v
        exact loP fun h2 => z1.trans ((le_max_left _ _).trans (zlo hB.1 (hpi h2)))
      · cases hp2 : p.2
        · exact minLoC_lo (sinPtLo_self fzl) (loP fun h => absurd h (by simp [hp2]))
            (Or.inr le_rfl)
        · rcases le_total (Real.tan (H / 2)) 1 with t1 | t1
          · exact minLoC_lo (loL fun _ => ⟨hpi hp2, t1⟩) (sinPtLo_self fp) (Or.inl le_rfl)
          · exact minLoC_lo (sinPtLo_self fzl) (loP fun _ => t1) (Or.inr le_rfl)
  · rcases zh with _ | p
    · dsimp only
      split_ifs with hB
      · simp only [Bool.and_eq_true] at hB
        exact hiB hB.1 hB.2
      · exact hi_one.mono s1
    · dsimp only
      split_ifs with hA hB
      · simp only [Bool.and_eq_true] at hA
        have hlt : H < Real.pi := (hh hA.1).2.trans_lt (two_arctan_lt_pi _)
        have t0 := tan_half_nonneg h0 hlt
        have zhi : Real.tan (H / 2) ≤ val p.1 := tan_half_le_of h0 hlt (hh hA.1).2
        obtain ⟨-, f2, v⟩ := leC_spec hA.2
        have p1 : val p.1 ≤ 1 := v.trans (val_dyDn_one_le f2)
        refine sinPtHi_hi (fun h => (hh h).1) (t0.trans zhi) ?_
        rw [sin_eq_phiZ h0 hlt]
        exact phiZ_mono t0 zhi p1
      · simp only [Bool.and_eq_true] at hB
        exact hiB hB.1 hB.2
      · exact hi_one.mono s1

end Lens

end Gap2

end

end TSPConstantL2
