/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriPairSound

/-!
# G12 (iii), code 5: soundness of the sine and cosine enclosures of `TriGeom.lean`

The series part (`tTrigLoop`, `tCosSer`, `tSinSer`, `tDbl`, `tSinCos2`) copies `MainCell` of
`TSPCheckL2/Gap2/MainJet.lean`, and its proofs copy those of `MainTrig.lean` (`MainJet` imports
`TriGeom`, so the copies are separate definitions).

* `tSinCos2_sound`: `sin`, `cos` at `φ/2` and `φ`;
* `tSinCosPt_sound`: `sin φ`, `cos φ` at a point of either sign;
* `tHull_encl`: the hull of the end values with `±1` at a possible critical point;
* **`tSinIv_sound`**, **`tCosIv_sound`**: `iv_sin`, `iv_cos` on `[lo, hi] ⊆ [-4, 4]` by the monotonicity
  of `sin` between `-3π/2, -π/2, π/2, 3π/2` and of `cos` between `-2π, -π, 0, π, 2π`.
-/

open Set Filter Topology Finset

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (tIsZeroI tDivZ tPm1 tTrigLoop tUnitArg tCosSer tSinSer tDbl tSinCos2
  tSinCosPt tHull tSinIv tCosIv two badI)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Alternating series (copied from `MainTrig`) -/

theorem t_alt_bound {f : ℕ → ℝ} {l : ℝ} (hfa : Antitone f)
    (hs : HasSum (fun n => (-1) ^ n * f n) l) (N : ℕ) :
    |l - ∑ i ∈ range N, (-1) ^ i * f i| ≤ f N := by
  have hfl := hs.tendsto_sum_nat
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 := hfa.alternating_series_le_tendsto hfl k
    have h2 := hfa.tendsto_le_alternating_series hfl k
    rw [show k + k = 2 * k by ring] at hk
    subst hk
    rw [sum_range_succ, pow_mul] at h2
    simp only [neg_one_sq, one_pow, one_mul] at h2
    rw [abs_le]; constructor <;> linarith
  · have h1 := hfa.alternating_series_le_tendsto hfl (k + 1)
    have h2 := hfa.tendsto_le_alternating_series hfl k
    subst hk
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, pow_succ, pow_mul] at h1
    simp only [neg_one_sq, one_pow, one_mul, neg_one_mul] at h1
    rw [abs_le]; constructor <;> linarith

/-- The terms `y^(2n+e)/(2n+e)!`. -/
def ttf (y : ℝ) (e n : ℕ) : ℝ := y ^ (2 * n + e) / ((2 * n + e).factorial : ℝ)

theorem ttf_succ (y : ℝ) (e n : ℕ) :
    ttf y e (n + 1) = ttf y e n * y ^ 2 / (((2 * n + 1 + e : ℕ) : ℝ) * ((2 * n + 1 + e : ℕ) + 1)) := by
  unfold ttf
  have e1 : 2 * (n + 1) + e = (2 * n + e + 1) + 1 := by ring
  have e2 : 2 * n + 1 + e = 2 * n + e + 1 := by ring
  rw [e1, e2, Nat.factorial_succ, Nat.factorial_succ]
  have : (0 : ℝ) < ((2 * n + e).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  ring

theorem ttf_nonneg {y : ℝ} (h0 : 0 ≤ y) (e n : ℕ) : 0 ≤ ttf y e n :=
  div_nonneg (pow_nonneg h0 _) (by positivity)

theorem ttf_anti {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (e : ℕ) : Antitone (ttf y e) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [ttf_succ]
  have hn := ttf_nonneg h0 e n
  have hy : y ^ 2 ≤ 1 := by nlinarith
  have hm : (1 : ℝ) ≤ ((2 * n + 1 + e : ℕ) : ℝ) * ((2 * n + 1 + e : ℕ) + 1) := by
    have : (1 : ℝ) ≤ ((2 * n + 1 + e : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1 + e)
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hy hn]

/-- Partial sums. -/
def ttS (y : ℝ) (e n : ℕ) : ℝ := ∑ i ∈ range n, (-1) ^ i * ttf y e i

theorem tIsZeroI_eq {I : Ival α} {x : ℝ} (hI : Encl I x) (h : tIsZeroI I = true) : x = 0 := by
  unfold tIsZeroI at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hok, h1⟩, h2⟩ := h
  obtain ⟨fl, -, l, u⟩ := hI hok
  obtain ⟨-, n1⟩ := isNonpos_sound h1
  obtain ⟨-, n2⟩ := isNonpos_sound h2
  rw [(val_neg _ fl).2] at n1
  linarith

theorem tDivZ_encl {I J : Ival α} {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) :
    Encl (tDivZ I J) (x / y) := by
  unfold tDivZ
  split_ifs with hz
  · rw [tIsZeroI_eq hI hz, zero_div]; exact Encl.zero
  · apply Encl.div _ hJ
    apply Encl.mkChk
    intro hok fl fh
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hIok, ft⟩ := hok
    obtain ⟨fl0, fh0, l0, u0⟩ := hI hIok
    obtain ⟨fnt, vnt⟩ := val_neg (ofDyadicUp 1 1000 : α) ft
    constructor
    · split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨c1, c2⟩ := hc
        have k1 := le_sound _ _ fl0 ft c2
        have k0 : 0 ≤ val (ofDyadicUp 1 1000 : α) := (val_ofDyadicUp_one_pos 1000 ft).le
        rw [vnt]
        have k2 := le_sound _ _ fnt fl0 c1
        rw [vnt] at k2
        linarith
      · exact l0
    · split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨c1, c2⟩ := hc
        exact u0.trans (le_sound _ _ fh0 ft c2)
      · exact u0

theorem tTrigLoop_encl {Y2 : Ival α} {y : ℝ} (hY : Encl Y2 (y ^ 2)) (e : ℕ) :
    ∀ (fuel n : ℕ) {M acc t : Ival α}, Encl M ((2 * n + 1 + e : ℕ) : ℝ) → Encl acc (ttS y e n) →
      Encl t (ttf y e n) → ∀ z, |z - ttS y e (n + fuel)| ≤ ttf y e (n + fuel) →
        Encl (tTrigLoop Y2 fuel n M acc t) z := by
  intro fuel
  induction fuel with
  | zero =>
    intro n M acc t _ hacc ht z hz
    simp only [Nat.add_zero] at hz
    simp only [tTrigLoop]
    have hd : Encl (Ival.mkChk (neg t.hi) t.hi t.ok) (z - ttS y e n) := by
      apply Encl.mkChk
      intro hok fn fh
      obtain ⟨-, -, -, u⟩ := ht hok
      obtain ⟨-, vn⟩ := val_neg t.hi fh
      rw [vn]
      have := abs_le.1 hz
      constructor <;> linarith
    exact (hacc.add hd).congr (by ring)
  | succ fuel ih =>
    intro n M acc t hM hacc ht z hz
    simp only [tTrigLoop]
    apply ih (n + 1)
    · refine (hM.add (Encl.ofInt (α := α) 2)).congr ?_
      push_cast; ring
    · split_ifs with hn
      · refine (hacc.add ht).congr ?_
        unfold ttS; rw [sum_range_succ, (Nat.even_iff.2 hn).neg_one_pow, one_mul]
      · refine (hacc.sub ht).congr ?_
        have ho : Odd n := Nat.odd_iff.2 (by omega)
        unfold ttS; rw [sum_range_succ, ho.neg_one_pow]; ring
    · rw [ttf_succ]
      exact tDivZ_encl (ht.mul hY) (hM.mul (hM.add Encl.one))
    · rwa [show n + 1 + fuel = n + (fuel + 1) by ring]

theorem tPm1_encl {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) : Encl (tPm1 : Ival α) x := by
  apply Encl.mkChk
  intro _ _ fh
  obtain ⟨-, vn⟩ := val_neg (oneUp : α) fh
  rw [vn]
  have := one_le_val_oneUp fh
  constructor <;> linarith

theorem tUnitArg_spec {Y : Ival α} {y : ℝ} (hY : Encl Y y) (h : tUnitArg Y = true) :
    0 ≤ y ∧ y ≤ 1 := by
  unfold tUnitArg at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hok, hl⟩, hh⟩ := h
  obtain ⟨-, -, l, u⟩ := hY hok
  obtain ⟨-, vl0⟩ := isNonneg_sound hl
  obtain ⟨-, f1, k⟩ := leFin_sound hh
  have := val_oneDn_le f1
  constructor <;> linarith

theorem tCosSer_sound {Y : Ival α} {y : ℝ} (hY : Encl Y y) : Encl (tCosSer Y) (Real.cos y) := by
  unfold tCosSer
  split_ifs with hu
  · obtain ⟨h0, h1⟩ := tUnitArg_spec hY hu
    refine Encl.meet ?_ (tPm1_encl (Real.neg_one_le_cos y) (Real.cos_le_one y))
    have hs : HasSum (fun n => (-1) ^ n * ttf y 0 n) (Real.cos y) := by
      have := Real.hasSum_cos y
      convert this using 1
      funext n; unfold ttf; simp only [Nat.add_zero]; ring
    apply tTrigLoop_encl hY.sqr 0 10 0
    · exact Encl.one.congr (by norm_num)
    · exact Encl.zero.congr (by simp [ttS])
    · exact Encl.one.congr (by simp [ttf])
    · exact t_alt_bound (ttf_anti h0 h1 0) hs (0 + 10)
  · exact Encl.of_not_ok rfl

theorem tSinSer_sound {Y : Ival α} {y : ℝ} (hY : Encl Y y) : Encl (tSinSer Y) (Real.sin y) := by
  unfold tSinSer
  split_ifs with hu
  · obtain ⟨h0, h1⟩ := tUnitArg_spec hY hu
    refine Encl.meet ?_ (tPm1_encl (Real.neg_one_le_sin y) (Real.sin_le_one y))
    have hs : HasSum (fun n => (-1) ^ n * ttf y 1 n) (Real.sin y) := by
      have := Real.hasSum_sin y
      convert this using 1
      funext n; unfold ttf; ring
    apply tTrigLoop_encl hY.sqr 1 10 0
    · exact (Encl.ofInt (α := α) 2).congr (by norm_num)
    · exact Encl.zero.congr (by simp [ttS])
    · exact hY.congr (by simp [ttf])
    · exact t_alt_bound (ttf_anti h0 h1 1) hs (0 + 10)
  · exact Encl.of_not_ok rfl

theorem tDbl_sound {S C : Ival α} {x : ℝ} (hS : Encl S (Real.sin x)) (hC : Encl C (Real.cos x)) :
    Encl (tDbl S C).1 (Real.sin (2 * x)) ∧ Encl (tDbl S C).2 (Real.cos (2 * x)) := by
  refine ⟨Encl.meet (((Encl.ofInt (α := α) 2).mul (hS.mul hC)).congr ?_)
      (tPm1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _)),
    Encl.meet ((Encl.one.sub ((Encl.ofInt (α := α) 2).mul hS.sqr)).congr ?_)
      (tPm1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _))⟩
  · rw [Real.sin_two_mul]; push_cast; ring
  · rw [Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq x
    push_cast; linarith

theorem t_small_sc {t : α} {x : ℝ} (hf : isFin t = true) (fo : isFin (oneDn : α) = true)
    (hx : |x| ≤ val t) (t1 : val t ≤ 1) :
    Encl (Ival.mkChk (neg t) t (isFin t)) (Real.sin x) ∧
      Encl (Ival.mkChk (subDn oneDn t) oneUp (isFin t)) (Real.cos x) := by
  have h0 : 0 ≤ val t := (abs_nonneg x).trans hx
  constructor
  · apply Encl.mkChk
    intro _ _ _
    have k := (Real.abs_sin_le_abs (x := x)).trans hx
    rw [(val_neg t hf).2]
    exact ⟨by linarith [neg_abs_le (Real.sin x)], (le_abs_self _).trans k⟩
  · apply Encl.mkChk
    intro _ fl fh
    refine ⟨?_, (Real.cos_le_one x).trans (one_le_val_oneUp fh)⟩
    have k1 := subDn_le oneDn t fo hf fl
    have k2 := val_oneDn_le fo
    have k3 := Real.one_sub_sq_div_two_le_cos (x := x)
    have k4 : x ^ 2 ≤ val t ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    nlinarith

/-- **`sin`, `cos` at `φ/2` and `φ`.** -/
theorem tSinCos2_sound (φ : α) :
    Encl (tSinCos2 φ).1.1 (Real.sin (val φ / 2)) ∧ Encl (tSinCos2 φ).1.2 (Real.cos (val φ / 2)) ∧
      Encl (tSinCos2 φ).2.1 (Real.sin (val φ)) ∧ Encl (tSinCos2 φ).2.2 (Real.cos (val φ)) := by
  unfold tSinCos2
  dsimp only
  split_ifs with hs
  · simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨fφ, a1⟩, a2⟩, a3⟩ := hs
    obtain ⟨ft, fo, t1⟩ := leFin_sound a3
    have t1' := t1.trans (val_oneDn_le fo)
    have fn := (val_neg _ ft).1
    have b1 := le_sound _ _ fn fφ a1
    have b2 := le_sound _ _ fφ ft a2
    rw [(val_neg _ ft).2] at b1
    have hx : |val φ| ≤ val (ofDyadicUp 1 100 : α) := abs_le.2 ⟨b1, b2⟩
    have hx2 : |val φ / 2| ≤ val (ofDyadicUp 1 100 : α) := by
      rw [abs_div, abs_two]; linarith [abs_nonneg (val φ)]
    obtain ⟨s1, c1⟩ := t_small_sc ft fo hx2 t1'
    obtain ⟨s2, c2⟩ := t_small_sc ft fo hx t1'
    exact ⟨s1, c1, s2, c2⟩
  have hY : Encl ((Ival.point φ).mul (Ival.ofDyadic 1 2)) (val φ / 4) :=
    ((Encl.point φ).mul (Encl.ofDyadic (α := α) 1 2)).congr (by push_cast; ring)
  obtain ⟨h1, h2⟩ := tDbl_sound (tSinSer_sound hY) (tCosSer_sound hY)
  rw [show 2 * (val φ / 4) = val φ / 2 by ring] at h1 h2
  obtain ⟨h3, h4⟩ := tDbl_sound h1 h2
  rw [show 2 * (val φ / 2) = val φ by ring] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **`sin φ`, `cos φ` at a point.** -/
theorem tSinCosPt_sound (φ : α) :
    Encl (tSinCosPt φ).1 (Real.sin (val φ)) ∧ Encl (tSinCosPt φ).2 (Real.cos (val φ)) := by
  unfold tSinCosPt
  by_cases hf : isFin φ = true
  · rw [if_neg (by simp [hf])]
    split_ifs with hn
    · obtain ⟨-, -, h3, h4⟩ := tSinCos2_sound φ
      exact ⟨h3, h4⟩
    · obtain ⟨-, -, h3, h4⟩ := tSinCos2_sound (neg φ)
      rw [(val_neg φ hf).2, Real.sin_neg] at h3
      rw [(val_neg φ hf).2, Real.cos_neg] at h4
      exact ⟨h3.neg.congr (neg_neg _), h4⟩
  · rw [if_pos (by simp [hf])]
    exact ⟨tPm1_encl (Real.neg_one_le_sin _) (Real.sin_le_one _),
      tPm1_encl (Real.neg_one_le_cos _) (Real.cos_le_one _)⟩

/-! ## The hull -/

theorem tHull_encl {A B : Ival α} {a b y : ℝ} (hA : Encl A a) (hB : Encl B b) (top bot : Bool)
    (hy1 : -1 ≤ y) (hy2 : y ≤ 1) (htop : top = false → y ≤ max a b)
    (hbot : bot = false → min a b ≤ y) : Encl (tHull A B top bot) y := by
  unfold tHull
  dsimp only
  apply Encl.mkChk
  intro hok fl fh
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨hAo, hBo⟩, hl⟩, hh⟩, f1⟩ := hok
  obtain ⟨-, -, la, ua⟩ := hA hAo
  obtain ⟨-, -, lb, ub⟩ := hB hBo
  constructor
  · cases bot with
    | true =>
      simp only [ite_true]
      rw [(val_neg _ f1).2]
      linarith [one_le_val_oneUp f1]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hl ⊢
      rcases hl with hl | hl
      · exact absurd hl (by simp)
      obtain ⟨-, -, -, e⟩ := minChk_spec hl
      rw [e]
      have := hbot rfl
      exact (min_le_min la lb).trans this
  · cases top with
    | true =>
      simp only [ite_true]
      linarith [one_le_val_oneUp f1]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hh ⊢
      rcases hh with hh | hh
      · exact absurd hh (by simp)
      obtain ⟨-, -, -, e⟩ := maxChk_spec hh
      rw [e]
      have := htop rfl
      exact this.trans (max_le_max ua ub)

/-! ## Monotonicity of `sin` and `cos` on `[-4, 4]` -/

theorem pi_gt_8_3 : (8 : ℝ) / 3 < Real.pi := by linarith [Real.pi_gt_three]

/-- `sin` on `[lo, hi] ⊆ [-4, 4]` with `π/2 ∉ [lo, hi]` is at most its larger end value. -/
theorem sin_le_max_ends {lo hi t : ℝ} (hlo : -4 ≤ lo) (hhi : hi ≤ 4) (h1 : lo ≤ t) (h2 : t ≤ hi)
    (hc : hi < Real.pi / 2 ∨ Real.pi / 2 < lo) : Real.sin t ≤ max (Real.sin lo) (Real.sin hi) := by
  have hp := pi_gt_8_3
  rcases hc with hc | hc
  · by_cases ht : -(Real.pi / 2) ≤ t
    · exact (Real.sin_le_sin_of_le_of_le_pi_div_two ht (by linarith) h2).trans (le_max_right _ _)
    · push_neg at ht
      have e1 : Real.sin t = Real.sin (-Real.pi - t) := by
        rw [show -Real.pi - t = -(t + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
      have e2 : Real.sin lo = Real.sin (-Real.pi - lo) := by
        rw [show -Real.pi - lo = -(lo + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
      rw [e1, e2]
      exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)).trans
        (le_max_left _ _)
  · have e1 : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
    have e2 : Real.sin lo = Real.sin (Real.pi - lo) := (Real.sin_pi_sub lo).symm
    rw [e1, e2]
    exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)).trans
      (le_max_left _ _)

/-- `sin` on `[lo, hi] ⊆ [-4, 4]` with `-π/2 ∉ [lo, hi]` is at least its smaller end value. -/
theorem min_ends_le_sin {lo hi t : ℝ} (hlo : -4 ≤ lo) (hhi : hi ≤ 4) (h1 : lo ≤ t) (h2 : t ≤ hi)
    (hc : hi < -(Real.pi / 2) ∨ -(Real.pi / 2) < lo) :
    min (Real.sin lo) (Real.sin hi) ≤ Real.sin t := by
  have := sin_le_max_ends (lo := -hi) (hi := -lo) (t := -t) (by linarith) (by linarith)
    (by linarith) (by linarith) (by rcases hc with hc | hc; · right; linarith
                                    · left; linarith)
  rw [Real.sin_neg, Real.sin_neg, Real.sin_neg] at this
  rw [min_le_iff]
  rcases le_max_iff.mp this with h | h
  · right; linarith
  · left; linarith

/-- `cos` on `[lo, hi] ⊆ [-4, 4]` with `0 ∉ [lo, hi]` is at most its larger end value. -/
theorem cos_le_max_ends {lo hi t : ℝ} (hlo : -4 ≤ lo) (hhi : hi ≤ 4) (h1 : lo ≤ t) (h2 : t ≤ hi)
    (hc : hi < 0 ∨ 0 < lo) : Real.cos t ≤ max (Real.cos lo) (Real.cos hi) := by
  have hp := pi_gt_8_3
  have key : ∀ {l h s : ℝ}, 0 < l → h ≤ 4 → l ≤ s → s ≤ h →
      Real.cos s ≤ max (Real.cos l) (Real.cos h) := by
    intro l h s hl hh hs1 hs2
    by_cases hs : s ≤ Real.pi
    · exact (Real.cos_le_cos_of_nonneg_of_le_pi hl.le hs hs1).trans (le_max_left _ _)
    · push_neg at hs
      have e1 : Real.cos s = Real.cos (2 * Real.pi - s) := by
        rw [Real.cos_two_pi_sub]
      have e2 : Real.cos h = Real.cos (2 * Real.pi - h) := by
        rw [Real.cos_two_pi_sub]
      rw [e1, e2]
      exact (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)).trans
        (le_max_right _ _)
  rcases hc with hc | hc
  · have := key (l := -hi) (h := -lo) (s := -t) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rw [Real.cos_neg, Real.cos_neg, Real.cos_neg] at this
    rwa [max_comm] at this
  · exact key hc hhi h1 h2

/-- `cos` on `[lo, hi] ⊆ [-4, 4]` with `±π ∉ [lo, hi]` is at least its smaller end value. -/
theorem min_ends_le_cos {lo hi t : ℝ} (hlo : -4 ≤ lo) (hhi : hi ≤ 4) (h1 : lo ≤ t) (h2 : t ≤ hi)
    (hc : (-Real.pi < lo ∧ hi < Real.pi) ∨ Real.pi < lo ∨ hi < -Real.pi) :
    min (Real.cos lo) (Real.cos hi) ≤ Real.cos t := by
  have hp := pi_gt_8_3
  have key : ∀ {l h s : ℝ}, Real.pi < l → h ≤ 4 → l ≤ s → s ≤ h →
      min (Real.cos l) (Real.cos h) ≤ Real.cos s := by
    intro l h s hl hh hs1 hs2
    have e1 : Real.cos s = Real.cos (2 * Real.pi - s) := by rw [Real.cos_two_pi_sub]
    have e2 : Real.cos l = Real.cos (2 * Real.pi - l) := by rw [Real.cos_two_pi_sub]
    rw [e1, e2]
    exact (min_le_left _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
  rcases hc with ⟨hc1, hc2⟩ | hc | hc
  · by_cases ht : 0 ≤ t
    · exact (min_le_right _ _).trans (Real.cos_le_cos_of_nonneg_of_le_pi ht hc2.le h2)
    · push_neg at ht
      rw [← Real.cos_neg t, ← Real.cos_neg lo]
      exact (min_le_left _ _).trans
        (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
  · exact key hc hhi h1 h2
  · have := key (l := -hi) (h := -lo) (s := -t) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rw [Real.cos_neg, Real.cos_neg, Real.cos_neg] at this
    rwa [min_comm] at this

/-! ## `iv_sin`, `iv_cos` -/

/-- The box `[-4, 4]` test. -/
theorem box4_spec {lo hi : α}
    (h : (leFin (neg (ofIntDn 4 : α)) lo && leFin hi (ofIntDn 4 : α) && leFin lo hi) = true) :
    isFin lo = true ∧ isFin hi = true ∧ -4 ≤ val lo ∧ val hi ≤ 4 ∧ val lo ≤ val hi := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨fm, fl, k1⟩ := leFin_sound h1
  obtain ⟨fh, fM, k2⟩ := leFin_sound h2
  obtain ⟨-, -, k3⟩ := leFin_sound h3
  have hM : val (ofIntDn 4 : α) ≤ 4 := by
    have := val_ofIntDn_le (α := α) 4 fM
    exact_mod_cast this
  have fM' : isFin (ofIntDn 4 : α) = true := fM
  rw [(val_neg _ fM').2] at k1
  exact ⟨fl, fh, by linarith, by linarith, k3⟩

/-- **`iv_sin`**: `tSinIv lo hi` encloses `sin t` for `t ∈ [lo, hi]`. -/
theorem tSinIv_sound {lo hi : α} {t : ℝ} (h1 : val lo ≤ t) (h2 : t ≤ val hi) :
    Encl (tSinIv lo hi) (Real.sin t) := by
  unfold tSinIv
  dsimp only
  split_ifs with hb
  · exact tPm1_encl (Real.neg_one_le_sin t) (Real.sin_le_one t)
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
  obtain ⟨-, -, b1, b2, -⟩ := box4_spec hb
  refine tHull_encl (tSinCosPt_sound lo).1 (tSinCosPt_sound hi).1 _ _ (Real.neg_one_le_sin t)
    (Real.sin_le_one t) (fun htop => ?_) (fun hbot => ?_)
  · simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true] at htop
    obtain ⟨⟨p1, p2⟩, p3⟩ := htop
    refine sin_le_max_ends b1 b2 h1 h2 ?_
    rcases p3 with p3 | p3
    · obtain ⟨-, -, k⟩ := ltC_sound p3
      obtain ⟨-, kp⟩ := TSPConstant.Elem.piHalfLo_sound (α := α) p1
      left; linarith
    · obtain ⟨-, -, k⟩ := ltC_sound p3
      obtain ⟨-, kp⟩ := TSPConstant.Elem.piHalfHi_sound (α := α) p2
      right; linarith
  · simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true] at hbot
    obtain ⟨⟨p1, p2⟩, p3⟩ := hbot
    refine min_ends_le_sin b1 b2 h1 h2 ?_
    obtain ⟨fh, kh⟩ := TSPConstant.Elem.piHalfHi_sound (α := α) p2
    obtain ⟨fl, kl⟩ := TSPConstant.Elem.piHalfLo_sound (α := α) p1
    rcases p3 with p3 | p3
    · obtain ⟨-, -, k⟩ := ltC_sound p3
      rw [(val_neg _ fh).2] at k
      left; linarith
    · obtain ⟨-, -, k⟩ := ltC_sound p3
      rw [(val_neg _ fl).2] at k
      right; linarith

/-- **`iv_cos`**: `tCosIv lo hi` encloses `cos t` for `t ∈ [lo, hi]`. -/
theorem tCosIv_sound {lo hi : α} {t : ℝ} (h1 : val lo ≤ t) (h2 : t ≤ val hi) :
    Encl (tCosIv lo hi) (Real.cos t) := by
  unfold tCosIv
  dsimp only
  split_ifs with hb
  · exact tPm1_encl (Real.neg_one_le_cos t) (Real.cos_le_one t)
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
  obtain ⟨fl, fh, b1, b2, -⟩ := box4_spec hb
  refine tHull_encl (tSinCosPt_sound lo).2 (tSinCosPt_sound hi).2 _ _ (Real.neg_one_le_cos t)
    (Real.cos_le_one t) (fun htop => ?_) (fun hbot => ?_)
  · simp only [Bool.not_eq_false', Bool.or_eq_true] at htop
    refine cos_le_max_ends b1 b2 h1 h2 ?_
    rcases htop with p | p
    · obtain ⟨-, k⟩ := isPos_sound p
      rw [(val_neg _ fh).2] at k
      left; linarith
    · obtain ⟨-, k⟩ := isPos_sound p
      right; exact k
  · simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true] at hbot
    obtain ⟨⟨p1, p2⟩, p3⟩ := hbot
    refine min_ends_le_cos b1 b2 h1 h2 ?_
    obtain ⟨fph, kh⟩ := TSPConstant.Elem.piHi_sound (α := α) p2
    obtain ⟨fpl, kl⟩ := TSPConstant.Elem.piLo_sound (α := α) p1
    rcases p3 with (⟨q1, q2⟩ | q) | q
    · obtain ⟨-, -, k1⟩ := ltC_sound q1
      obtain ⟨-, -, k2⟩ := ltC_sound q2
      rw [(val_neg _ fpl).2] at k1
      left; constructor <;> linarith
    · obtain ⟨-, -, k⟩ := ltC_sound q
      right; left; linarith
    · obtain ⟨-, -, k⟩ := ltC_sound q
      rw [(val_neg _ fph).2] at k
      right; right; linarith

end T3

end Gap2

end

end TSPConstantL2
