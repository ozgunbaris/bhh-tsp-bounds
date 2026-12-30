/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlTrigSound
import TSPCheckL2.Gap2.OvlBox
import TSPConstantL2.Overlap.BoxDiscs
import TSPConstantL2.Gap2.Defs

/-!
# Soundness of the overlap checker: distance ranges and statuses

For `TSPCheckL2/Gap2/OvlGeom.lean` and `OvlBox.lean`, in every model `DirArithModel`:

* `cosRange_encl`: `cos_range_v` encloses `cos y` for `y ∈ [a, b]`;
* `ed_polar_sq`: `|ρ₁ e(θ₁) - ρ₂ e(θ₂)|² = ρ₁² + ρ₂² - 2 ρ₁ ρ₂ cos(θ₁ - θ₂)`;
* `quadF_ge_edges`, `quadG_le_corners`: the minimum of `ρ₁² + ρ₂² - 2 ch ρ₁ ρ₂` (`|ch| ≤ 1`) over a
  box with `ρ₂ ≥ r₂^lo > 0` is at least its minimum over the two lower edges (scaling towards `o`),
  and the maximum of `ρ₁² + ρ₂² - 2 cl ρ₁ ρ₂` is at a corner;
* `distRange_lo`, `distRange_hi`: `dist_range_v` bounds `|P - Q|` from below and above;
* `stOf_one`, `stOf_zero`: a decided status is the true one;
* `not_mem_regR_of`: the exclusion of `R` from a lower bound of `|x - p|`.
-/

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## `cos_range_v` -/

theorem twoPi_bounds (hC : constOK α = true) :
    Encl (Ival.mkChk (twoPiL : α) twoPiH true) (2 * Real.pi) := by
  obtain ⟨-, -, -, -, fpL, hpL, fpH, hpH⟩ := constOK_spec hC
  refine Encl.mkChk fun _ hl hh => ⟨?_, ?_⟩
  · have := DirArithModel.addDn_le _ _ fpL fpL hl
    unfold twoPiL; linarith
  · have := DirArithModel.le_addUp _ _ fpH fpH hh
    unfold twoPiH; linarith

theorem kTwoPi_encl (hC : constOK α = true) (k : ℤ) :
    Encl (kTwoPi (α := α) k) (2 * k * Real.pi) :=
  ((Encl.ofInt k).mul (twoPi_bounds hC)).congr (by ring)

theorem oddPi_encl (hC : constOK α = true) (k : ℤ) :
    Encl (oddPi (α := α) k) ((2 * k + 1) * Real.pi) := by
  obtain ⟨-, -, -, -, fpL, hpL, fpH, hpH⟩ := constOK_spec hC
  have hpi : Encl (Ival.mkChk (piL : α) piH true) Real.pi :=
    Encl.mkChk fun _ _ _ => ⟨hpL, hpH⟩
  exact ((Encl.ofInt (2 * k + 1)).mul hpi).congr (by push_cast; ring)

theorem flag_encl {I : Ival α} {x : ℝ} (h : Encl I x) (b : Bool) :
    Encl (⟨I.lo, I.hi, I.ok && b⟩ : Ival α) x := by
  intro hok
  simp only [Bool.and_eq_true] at hok
  exact h hok.1

/-- No point of the list test lies in `[a, b]`, for `|a|, |b| ≤ 12`. -/
theorem no_mult_of_all (hC : constOK α = true) {a b : α} (F : ℤ → Ival α) (val_of : ℤ → ℝ)
    (hF : ∀ k, Encl (F k) (val_of k))
    (h : ([-2, -1, 0, 1, 2] : List ℤ).all (fun k => (F k).ok && (ltC b (F k).lo || ltC (F k).hi a))
      = true) :
    ∀ k ∈ ([-2, -1, 0, 1, 2] : List ℤ), ¬ (vl a ≤ val_of k ∧ val_of k ≤ vl b) := by
  intro k hk hab
  have h1 := List.all_eq_true.1 h k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
  obtain ⟨hok, h2⟩ := h1
  have e := hF k hok
  rcases h2 with h2 | h2
  · have := (ltC_spec h2).2.2; linarith [e.2.2.1]
  · have := (ltC_spec h2).2.2; linarith [e.2.2.2]

theorem cosRange_end_encl (hC : constOK α = true) (x : α) (k : ℤ) :
    Encl (if k = 0 then cosPt x else
      (fun I : Ival α => (⟨I.lo, I.hi, I.ok && ((Ival.point x).sub (kTwoPi k)).ok⟩ : Ival α))
        ((cosIv ((Ival.point x).sub (kTwoPi k)).lo ((Ival.point x).sub (kTwoPi k)).hi).meet
          (ivOf (cDn (-1) 0) (cUp 1 0)))) (Real.cos (vl x)) := by
  split_ifs
  · exact cosPt_encl x
  · set r := (Ival.point x).sub (kTwoPi (α := α) k)
    have hr : Encl r (vl x - 2 * k * Real.pi) := (Encl.point x).sub (kTwoPi_encl hC k)
    intro hok
    simp only [Bool.and_eq_true] at hok
    have hr' := hr hok.2
    have hc : Encl (cosIv r.lo r.hi) (Real.cos (vl x)) := by
      have := cosIv_encl hC hr'.2.2.1 hr'.2.2.2
      rwa [show vl x - 2 * k * Real.pi = vl x - k * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi] at this
    exact (hc.meet (ivPM1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _))) hok.1

/-- **`cos_range_v`** encloses `cos y` for `y ∈ [a, b]`. -/
theorem cosRange_encl (hC : constOK α = true) {a b : α} {y : ℝ} (h1 : vl a ≤ y) (h2 : y ≤ vl b) :
    Encl (cosRange a b) (Real.cos y) := by
  have hπ3 := Real.pi_gt_three
  unfold cosRange
  split_ifs with hw
  · exact ivPM1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _)
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hw
  obtain ⟨-, hab⟩ := hw
  simp only [Bool.and_eq_true] at hab
  obtain ⟨⟨fu, fa, la⟩, ⟨fb, fd, ub⟩⟩ := hab |>.imp leC_spec leC_spec
  have la' : (-12 : ℝ) ≤ vl a := by
    have := DirArithModel.le_ofDyadicUp (α := α) (-12) 0 fu; norm_num at this; linarith
  have ub' : vl b ≤ 12 := by
    have := DirArithModel.ofDyadicDn_le (α := α) 12 0 fd; norm_num at this; linarith
  have c1 := cosRange_end_encl hC a (nearK a)
  have c2 := cosRange_end_encl hC b (nearK b)
  refine clip1_encl (ivOf_encl ?_ ?_) (Real.neg_one_le_cos _) (Real.cos_le_one _)
  · split_ifs with hl
    · exact (lo_cDn (α := α) (-1) 0).mono (by norm_num; exact Real.neg_one_le_cos _)
    · simp only [Bool.not_eq_true', Bool.not_eq_false] at hl
      have hno := no_mult_of_all hC (fun k => oddPi (α := α) k) (fun k => (2 * k + 1) * Real.pi)
        (oddPi_encl hC) hl
      refine (lo_minLB (lo_ofEncl c1) (lo_ofEncl c2)).mono (min_ends_le_cos h1 h2 fun k hk => ?_)
      by_cases hks : k ∈ ([-2, -1, 0, 1, 2] : List ℤ)
      · exact hno k hks hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hks
        rcases le_or_gt k (-3) with hk3 | hk3
        · have : (k : ℝ) ≤ -3 := by exact_mod_cast hk3
          nlinarith [hk.1]
        rcases le_or_gt 3 k with hk4 | hk4
        · have : (3 : ℝ) ≤ k := by exact_mod_cast hk4
          nlinarith [hk.2]
        omega
  · split_ifs with hh
    · exact (hi_cUp (α := α) 1 0).mono (by norm_num; exact Real.cos_le_one _)
    · simp only [Bool.not_eq_true', Bool.not_eq_false] at hh
      have hno := no_mult_of_all hC (fun k => kTwoPi (α := α) k) (fun k => 2 * k * Real.pi)
        (kTwoPi_encl hC) hh
      refine (hi_maxUB (hi_ofEncl c1) (hi_ofEncl c2)).mono (cos_le_max_ends h1 h2 fun k hk => ?_)
      by_cases hks : k ∈ ([-2, -1, 0, 1, 2] : List ℤ)
      · exact hno k hks hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hks
        rcases le_or_gt k (-3) with hk3 | hk3
        · have : (k : ℝ) ≤ -3 := by exact_mod_cast hk3
          nlinarith [hk.1]
        rcases le_or_gt 3 k with hk4 | hk4
        · have : (3 : ℝ) ≤ k := by exact_mod_cast hk4
          nlinarith [hk.2]
        omega

/-! ## Distances between points in polar form -/

open TSPConstantL2.Overlap in
/-- `|ρ₁ e(θ₁) - ρ₂ e(θ₂)|² = ρ₁² + ρ₂² - 2 ρ₁ ρ₂ cos(θ₁ - θ₂)`. -/
theorem ed_polar_sq (ρ1 ρ2 θ1 θ2 : ℝ) :
    ed (smulPt ρ1 (ePt θ1)) (smulPt ρ2 (ePt θ2)) ^ 2 =
      ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos (θ1 - θ2) := by
  rw [ed_sq]
  simp only [smulPt, ePt]
  rw [Real.cos_sub]
  nlinarith [Real.cos_sq_add_sin_sq θ1, Real.cos_sq_add_sin_sq θ2]

/-- `F(a, b) = a² + b² - 2 ch a b`. -/
def quadF (ch a b : ℝ) : ℝ := a ^ 2 + b ^ 2 - 2 * ch * a * b

theorem quadF_nonneg {ch : ℝ} (h1 : -1 ≤ ch) (h2 : ch ≤ 1) (a b : ℝ) : 0 ≤ quadF ch a b := by
  unfold quadF
  nlinarith [sq_nonneg (b - ch * a), mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - ch ^ 2 by nlinarith)]

theorem quadF_smul (ch l a b : ℝ) : quadF ch (l * a) (l * b) = l ^ 2 * quadF ch a b := by
  unfold quadF; ring

theorem quadF_comm (ch a b : ℝ) : quadF ch a b = quadF ch b a := by unfold quadF; ring

/-- **The minimum over a box is at least the minimum over its lower edges** (`|ch| ≤ 1`,
`ρ₁ ≥ 0`, `ρ₂ ≥ l₂ > 0`). -/
theorem quadF_ge_edges {ch l1 h1 l2 h2 ρ1 ρ2 E : ℝ} (hc1 : -1 ≤ ch) (hc2 : ch ≤ 1)
    (hρ1 : 0 ≤ ρ1) (hl1 : l1 ≤ ρ1) (hh1 : ρ1 ≤ h1) (hl2 : 0 < l2) (hl2' : l2 ≤ ρ2) (hh2 : ρ2 ≤ h2)
    (hE1 : ∀ b, l2 ≤ b → b ≤ h2 → E ≤ quadF ch l1 b)
    (hE2 : ∀ a, l1 ≤ a → a ≤ h1 → E ≤ quadF ch a l2) :
    E ≤ quadF ch ρ1 ρ2 := by
  have hρ2 : 0 < ρ2 := lt_of_lt_of_le hl2 hl2'
  have hF := quadF_nonneg hc1 hc2 ρ1 ρ2
  rcases le_or_gt (ρ2 * l1) (ρ1 * l2) with hc | hc
  · -- scale by `λ = l₂/ρ₂`
    set lam := l2 / ρ2 with hlam
    have hl0 : 0 < lam := div_pos hl2 hρ2
    have hl1' : lam ≤ 1 := (div_le_one hρ2).2 hl2'
    have e2 : lam * ρ2 = l2 := by rw [hlam]; field_simp
    have ha1 : l1 ≤ lam * ρ1 := by
      rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hρ2]; linarith
    have ha2 : lam * ρ1 ≤ h1 := by nlinarith
    have := hE2 (lam * ρ1) ha1 ha2
    rw [← e2, quadF_smul] at this
    have hsq : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · -- `l₁ > 0`, scale by `λ = l₁/ρ₁`
    have hl1p : 0 < l1 := by
      by_contra hn
      push_neg at hn
      nlinarith [mul_nonneg hρ1 hl2.le]
    have hρ1p : 0 < ρ1 := lt_of_lt_of_le hl1p hl1
    set lam := l1 / ρ1 with hlam
    have hl0 : 0 < lam := div_pos hl1p hρ1p
    have hl1' : lam ≤ 1 := (div_le_one hρ1p).2 hl1
    have e1 : lam * ρ1 = l1 := by rw [hlam]; field_simp
    have hb1 : l2 ≤ lam * ρ2 := by
      rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hρ1p]; linarith
    have hb2 : lam * ρ2 ≤ h2 := by nlinarith
    have := hE1 (lam * ρ2) hb1 hb2
    rw [← e1, quadF_smul] at this
    have hsq : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- A quadratic with leading coefficient `1` is at most its larger end value on an interval. -/
theorem quad_le_max_ends {β γ l h a : ℝ} (hl : l ≤ a) (hh : a ≤ h) :
    a ^ 2 + β * a + γ ≤ max (l ^ 2 + β * l + γ) (h ^ 2 + β * h + γ) := by
  rcases eq_or_lt_of_le (hl.trans hh) with he | hlt
  · have : a = l := le_antisymm (he ▸ hh) hl
    subst this; exact le_max_left _ _
  · have key : (h - l) * (a ^ 2 + β * a + γ) ≤
        (h - a) * (l ^ 2 + β * l + γ) + (a - l) * (h ^ 2 + β * h + γ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hh)]
    have m1 := le_max_left (l ^ 2 + β * l + γ) (h ^ 2 + β * h + γ)
    have m2 := le_max_right (l ^ 2 + β * l + γ) (h ^ 2 + β * h + γ)
    have : (h - l) * (a ^ 2 + β * a + γ) ≤
        (h - l) * max (l ^ 2 + β * l + γ) (h ^ 2 + β * h + γ) := by
      nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 hh),
        mul_le_mul_of_nonneg_left m2 (sub_nonneg.2 hl)]
    exact le_of_mul_le_mul_left this (by linarith)

/-- **The maximum over a box is at a corner.** -/
theorem quadG_le_corners {cl l1 h1 l2 h2 ρ1 ρ2 : ℝ} (hl1 : l1 ≤ ρ1) (hh1 : ρ1 ≤ h1)
    (hl2 : l2 ≤ ρ2) (hh2 : ρ2 ≤ h2) :
    quadF cl ρ1 ρ2 ≤ max (max (quadF cl l1 l2) (quadF cl l1 h2))
      (max (quadF cl h1 l2) (quadF cl h1 h2)) := by
  have hb : ∀ a, quadF cl a ρ2 ≤ max (quadF cl a l2) (quadF cl a h2) := by
    intro a
    have := quad_le_max_ends (β := -2 * cl * a) (γ := a ^ 2) hl2 hh2
    unfold quadF
    convert this using 2 <;> ring
  have ha := quad_le_max_ends (β := -2 * cl * ρ2) (γ := ρ2 ^ 2) hl1 hh1
  have ha' : quadF cl ρ1 ρ2 ≤ max (quadF cl l1 ρ2) (quadF cl h1 ρ2) := by
    unfold quadF
    convert ha using 2 <;> ring
  refine ha'.trans (max_le ?_ ?_)
  · exact (hb l1).trans (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  · exact (hb h1).trans (max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))

/-! ## `dist_range_v` -/

theorem lo_sqAbs {a : α} (fa : fin a = true) :
    Lo (lo0 (mulLo (chk (absPt a)) (chk (absPt a)))) (vl a ^ 2) := by
  have hax : vl (absPt a) ^ 2 = vl a ^ 2 := by
    unfold absPt
    split_ifs
    · rfl
    · rw [(DirArithModel.val_neg a fa).2, neg_sq]
  exact lo_lo0 (hax ▸ lo_sqPt _) (sq_nonneg _)

theorem hi_sqAbs {a : α} (fa : fin a = true) :
    Hi (mulHi (chk (absPt a)) (chk (absPt a))) (vl a ^ 2) := by
  have hax : vl (absPt a) ^ 2 = vl a ^ 2 := by
    unfold absPt
    split_ifs
    · rfl
    · rw [(DirArithModel.val_neg a fa).2, neg_sq]
  exact hax ▸ hi_sqPt _

/-- **`_edge_min`**: a lower bound of `F(a, b)` for `b ∈ [b^lo, b^hi]`. -/
theorem edgeMin_spec {a blo bhi ch : α} {omc2 : α × Bool} (fa : fin a = true)
    (hc1 : -1 ≤ vl ch) (hc2 : vl ch ≤ 1) (hom : Lo omc2 (1 - vl ch ^ 2)) {b : ℝ}
    (hb1 : vl blo ≤ b) (hb2 : b ≤ vl bhi) :
    Lo (edgeMin a blo bhi ch omc2) (quadF (vl ch) (vl a) b) := by
  have hm : Encl ((Ival.point a).mul (Ival.point ch)) (vl a * vl ch) :=
    (Encl.point a).mul (Encl.point ch)
  have h1c : 0 ≤ 1 - vl ch ^ 2 := by nlinarith
  have e : quadF (vl ch) (vl a) b = |b - vl a * vl ch| ^ 2 + vl a ^ 2 * (1 - vl ch ^ 2) := by
    rw [sq_abs]; unfold quadF; ring
  rw [e]
  unfold edgeMin
  dsimp only
  have hd : Lo (if ((Ival.point a).mul (Ival.point ch)).ok &&
        ltC ((Ival.point a).mul (Ival.point ch)).hi blo then
        lo0 (subLo (chk blo) (((Ival.point a).mul (Ival.point ch)).hi,
          ((Ival.point a).mul (Ival.point ch)).ok))
      else if ((Ival.point a).mul (Ival.point ch)).ok &&
        ltC bhi ((Ival.point a).mul (Ival.point ch)).lo then
        lo0 (subLo (((Ival.point a).mul (Ival.point ch)).lo,
          ((Ival.point a).mul (Ival.point ch)).ok) (chk bhi))
      else zLo) |b - vl a * vl ch| := by
    split_ifs with c1 c2
    · simp only [Bool.and_eq_true] at c1
      have e1 := hm c1.1
      have l1 := (ltC_spec c1.2).2.2
      have hpos : 0 ≤ b - vl a * vl ch := by linarith [e1.2.2.2]
      rw [abs_of_nonneg hpos]
      exact lo_lo0 ((lo_sub (lo_chk blo) (hi_ofEncl hm)).mono (by linarith [e1.2.2.2])) hpos
    · simp only [Bool.and_eq_true] at c2
      have e1 := hm c2.1
      have l1 := (ltC_spec c2.2).2.2
      have hneg : b - vl a * vl ch ≤ 0 := by linarith [e1.2.2.1]
      rw [abs_of_nonpos hneg]
      exact lo_lo0 ((lo_sub (lo_ofEncl hm) (hi_chk bhi)).mono (by linarith [e1.2.2.1]))
        (by linarith)
    · exact lo_zLo (abs_nonneg _)
  exact (lo_addL (lo_mulL hd hd (abs_nonneg _) (abs_nonneg _))
    (lo_mulL (lo_sqAbs fa) hom (sq_nonneg _) h1c) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (sq_nonneg _) h1c)).mono (le_of_eq (by ring))

theorem minLB_spec {a b : α × Bool} (h : (minLB a b).2 = true) :
    a.2 = true ∧ b.2 = true ∧ fin (minLB a b).1 = true ∧ vl (minLB a b).1 ≤ vl a.1 ∧
      vl (minLB a b).1 ≤ vl b.1 := by
  simp only [minLB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨-, -, f, v⟩ := DirArithModel.minChk_spec h3
  refine ⟨h1, h2, f, ?_, ?_⟩ <;> rw [v]
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem maxUB_spec {a b : α × Bool} (h : (maxUB a b).2 = true) :
    a.2 = true ∧ b.2 = true ∧ fin (maxUB a b).1 = true ∧ vl a.1 ≤ vl (maxUB a b).1 ∧
      vl b.1 ≤ vl (maxUB a b).1 := by
  simp only [maxUB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨-, -, f, v⟩ := DirArithModel.maxChk_spec h3
  refine ⟨h1, h2, f, ?_, ?_⟩ <;> rw [v]
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem chOK_spec {C : Ival α} (h : chOK C = true) :
    C.ok = true ∧ -1 ≤ vl C.hi ∧ vl C.hi ≤ 1 := by
  simp only [chOK, Bool.and_eq_true] at h
  obtain ⟨⟨hC, h1⟩, h2⟩ := h
  obtain ⟨f1, -, v1⟩ := leC_spec h1
  obtain ⟨-, f2, v2⟩ := leC_spec h2
  have a1 := DirArithModel.le_ofDyadicUp (α := α) (-1) 0 f1
  have a2 := DirArithModel.ofDyadicDn_le (α := α) 1 0 f2
  norm_num at a1 a2
  exact ⟨hC, by linarith, by linarith⟩

theorem omc2Of_spec {C : Ival α} (hC : C.ok = true) (hfin : fin C.hi = true)
    (h1 : -1 ≤ vl C.hi) (h2 : vl C.hi ≤ 1) : Lo (omc2Of C) (1 - vl C.hi ^ 2) := by
  unfold omc2Of
  rw [if_pos hC]
  exact lo_lo0 (lo_sub ((lo_cDn (α := α) 1 0).mono (by norm_num)) (hi_sqAbs hfin)) (by nlinarith)

/-- The four edge minima bound `F` on the box from below. -/
theorem edgeMin4_le {rlo1 rhi1 rlo2 rhi2 : α} {C : Ival α} (hok : chOK C = true)
    (h4 : (edgeMin4 rlo1 rhi1 rlo2 rhi2 C).2 = true) (f1 : fin rlo1 = true)
    (f2 : fin rlo2 = true) {ρ1 ρ2 : ℝ} (hρ1 : 0 ≤ ρ1) (h11 : vl rlo1 ≤ ρ1) (h12 : ρ1 ≤ vl rhi1)
    (hl2 : 0 < vl rlo2) (h21 : vl rlo2 ≤ ρ2) (h22 : ρ2 ≤ vl rhi2) :
    fin (edgeMin4 rlo1 rhi1 rlo2 rhi2 C).1 = true ∧
      vl (edgeMin4 rlo1 rhi1 rlo2 rhi2 C).1 ≤ quadF (vl C.hi) ρ1 ρ2 := by
  obtain ⟨hCo, m1, m2⟩ := chOK_spec hok
  have hfC : fin C.hi = true := by
    have := (chOK_spec hok)
    simp only [chOK, Bool.and_eq_true] at hok
    exact (leC_spec hok.2).1
  have hom := omc2Of_spec hCo hfC m1 m2
  unfold edgeMin4 at h4 ⊢
  obtain ⟨hA, -, fm, vA, -⟩ := minLB_spec h4
  obtain ⟨hA1, hA2, -, vA1, vA2⟩ := minLB_spec hA
  refine ⟨fm, quadF_ge_edges m1 m2 hρ1 h11 h12 hl2 h21 h22 (fun b hb1 hb2 => ?_)
    (fun a ha1 ha2 => ?_)⟩
  · have := ((edgeMin_spec f1 m1 m2 hom hb1 hb2) hA1).2
    linarith
  · have := ((edgeMin_spec f2 m1 m2 hom ha1 ha2) hA2).2
    rw [quadF_comm] at this
    linarith

/-- **`dist_range_v`, lower end**: a lower bound of `√(ρ₁² + ρ₂² - 2 ρ₁ ρ₂ cos Δ)` for
`ρ₁ ∈ [r^lo₁, r^hi₁]`, `ρ₁ ≥ 0`, `ρ₂ ∈ [r^lo₂, r^hi₂]`, `r^lo₂ > 0`, `Δ ∈ [d^lo, d^hi]`. -/
theorem distRange_lo (hC : constOK α = true) {rlo1 rhi1 rlo2 rhi2 dlo dhi : α} {ρ1 ρ2 Δ : ℝ}
    (hρ1 : 0 ≤ ρ1) (h11 : vl rlo1 ≤ ρ1) (h12 : ρ1 ≤ vl rhi1) (hl2 : 0 < vl rlo2)
    (h21 : vl rlo2 ≤ ρ2) (h22 : ρ2 ≤ vl rhi2) (hd1 : vl dlo ≤ Δ) (hd2 : Δ ≤ vl dhi) :
    Lo (distRange rlo1 rhi1 rlo2 rhi2 dlo dhi).1
      (Real.sqrt (ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos Δ)) := by
  have hCe := cosRange_encl hC hd1 hd2
  have hρ2 : 0 ≤ ρ2 := le_trans hl2.le h21
  have hX : 0 ≤ ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos Δ := by
    have := quadF_nonneg (Real.neg_one_le_cos Δ) (Real.cos_le_one Δ) ρ1 ρ2
    unfold quadF at this; nlinarith
  unfold distRange
  dsimp only
  refine lo_sqrt ?_
  split_ifs with hok
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hmn, hch⟩, ⟨⟨f1, -⟩, f2⟩, -⟩ := hok
    obtain ⟨hCo, -, -⟩ := chOK_spec hch
    have hcos : Real.cos Δ ≤ vl (cosRange dlo dhi).hi := (hCe hCo).2.2.2
    obtain ⟨fm, vm⟩ := edgeMin4_le hch hmn f1 f2 hρ1 h11 h12 hl2 h21 h22
    refine lo_lo0 (fun _ => ⟨fm, ?_⟩) hX
    unfold quadF at vm
    nlinarith [mul_nonneg hρ1 hρ2]
  · exact lo_zLo hX

theorem hi_cornerHi {C : Ival α} {a b : α} {cl : ℝ} (hC : C.ok = true → vl C.lo ≤ cl)
    (ha : 0 ≤ vl a) (hb : 0 ≤ vl b) : Hi (cornerHi C a b) (quadF cl (vl a) (vl b)) := by
  unfold cornerHi
  dsimp only
  have ht : Encl (((Ival.ofInt 2).mul ((Ival.point a).mul (Ival.point b))).mul (Ival.point C.lo))
      (2 * (vl a * vl b) * vl C.lo) :=
    (((Encl.ofInt 2).congr (by norm_num)).mul ((Encl.point a).mul (Encl.point b))).mul
      (Encl.point C.lo)
  have hl : Lo ((((Ival.ofInt 2).mul ((Ival.point a).mul (Ival.point b))).mul
      (Ival.point C.lo)).lo, (((Ival.ofInt 2).mul ((Ival.point a).mul (Ival.point b))).mul
      (Ival.point C.lo)).ok && C.ok) (2 * vl a * vl b * cl) := by
    intro hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨f, v⟩ := lo_ofEncl ht hf.1
    refine ⟨f, v.trans ?_⟩
    have := hC hf.2
    nlinarith [mul_nonneg ha hb]
  have := hi_sub (hi_add (hi_sqPt a) (hi_sqPt b)) hl
  unfold quadF
  exact this.mono (by linarith)

/-- **`dist_range_v`, upper end**. -/
theorem distRange_hi (hC : constOK α = true) {rlo1 rhi1 rlo2 rhi2 dlo dhi : α} {ρ1 ρ2 Δ : ℝ}
    (h11 : vl rlo1 ≤ ρ1) (h12 : ρ1 ≤ vl rhi1) (hl1 : 0 ≤ vl rlo1)
    (hl2 : 0 ≤ vl rlo2) (h21 : vl rlo2 ≤ ρ2) (h22 : ρ2 ≤ vl rhi2) (hd1 : vl dlo ≤ Δ)
    (hd2 : Δ ≤ vl dhi) :
    Hi (distRange rlo1 rhi1 rlo2 rhi2 dlo dhi).2
      (Real.sqrt (ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos Δ)) := by
  have hCe := cosRange_encl hC hd1 hd2
  have hρ1 : 0 ≤ ρ1 := le_trans hl1 h11
  have hρ2 : 0 ≤ ρ2 := le_trans hl2 h21
  have hX : 0 ≤ ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos Δ := by
    have := quadF_nonneg (Real.neg_one_le_cos Δ) (Real.cos_le_one Δ) ρ1 ρ2
    unfold quadF at this; nlinarith
  have hcl : (cosRange dlo dhi).ok = true → vl (cosRange dlo dhi).lo ≤ Real.cos Δ :=
    fun h => (hCe h).2.2.1
  have hq := quadG_le_corners (cl := Real.cos Δ) h11 h12 h21 h22
  unfold distRange
  dsimp only
  refine hi_sqrt ?_ hX
  intro hf
  unfold cornerMax at hf ⊢
  obtain ⟨hA, hB, fm, vA, vB⟩ := maxUB_spec hf
  obtain ⟨hA1, hA2, -, vA1, vA2⟩ := maxUB_spec hA
  obtain ⟨hB1, hB2, -, vB1, vB2⟩ := maxUB_spec hB
  have hh1 : 0 ≤ vl rhi1 := by linarith
  have hh2 : 0 ≤ vl rhi2 := by linarith
  have c1 := ((hi_cornerHi hcl hl1 hl2) hA1).2
  have c2 := ((hi_cornerHi hcl hl1 hh2) hA2).2
  have c3 := ((hi_cornerHi hcl hh1 hl2) hB1).2
  have c4 := ((hi_cornerHi hcl hh1 hh2) hB2).2
  refine ⟨fm, ?_⟩
  have e : ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos Δ = quadF (Real.cos Δ) ρ1 ρ2 := by
    unfold quadF; ring
  rw [e]
  refine hq.trans (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;> linarith

/-! ## Statuses and the exclusion of `R` -/

/-- Status `1`: `d ≤ R` for every `d` below `dmax` and `R` above `rlo`. -/
theorem stOf_one {dmin dmax rlo rhi : α × Bool} {d R : ℝ} (hd : Hi dmax d) (hR : Lo rlo R)
    (h : stOf dmin dmax rlo rhi = 1) : d ≤ R := by
  unfold stOf at h
  split_ifs at h with h1 h2
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨a1, a2⟩, a3⟩ := h1
    have := DirArithModel.le_sound _ _ (hd a1).1 (hR a2).1 a3
    linarith [(hd a1).2, (hR a2).2]
  · exact absurd h (by decide)

/-- Status `0`: `R < d`. -/
theorem stOf_zero {dmin dmax rlo rhi : α × Bool} {d R : ℝ} (hd : Lo dmin d) (hR : Hi rhi R)
    (h : stOf dmin dmax rlo rhi = 0) : R < d := by
  unfold stOf at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨a1, a2⟩, a3⟩ := h2
  have := (ltC_spec a3).2.2
  linarith [(hd a1).2, (hR a2).2]

omit [DirArithModel α] in
/-- `stOf` is `1`, `0` or `-1`. -/
theorem stOf_cases (dmin dmax rlo rhi : α × Bool) :
    stOf dmin dmax rlo rhi = 1 ∨ stOf dmin dmax rlo rhi = 0 ∨ stOf dmin dmax rlo rhi = -1 := by
  unfold stOf; split_ifs <;> simp

/-- `x ∉ R(p)` from `(|x| - |p|)/κ < |x - p|`. -/
theorem not_mem_regR_of {κ : ℝ} {p x : BHHBounds.Pt}
    (h : (Gap2.nrm x - Gap2.nrm p) / κ < BHHBounds.euclidDist x p) : x ∉ Gap2.regR κ p := by
  intro hx
  exact absurd hx (not_le.2 h)

end Gap2.Ovl

end

end TSPConstantL2
