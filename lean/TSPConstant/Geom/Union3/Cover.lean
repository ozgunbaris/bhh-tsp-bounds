/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union3.Area

/-!
# Case (C) of Lemma A.2: a disk covered by two others

Helper module of WP-N3b (BLUEPRINT.md Sections 1.2 item 6 and 4.2): case (C) of Lemma A.2
(`lem:union`, paper:4107, :4122-4131). If the arcs of the circle of `B_i` inside `B_j` and `B_k`
have half-widths `φ_ij`, `φ_ik` with `φ_ij + φ_ik ≥ 2π - ω_i`, where `ω_i` is the angle at `v_i`
of the triangle of the centres, then `B_i ⊆ B_j ∪ B_k`, and the union of the three disks is the
union of two.

* `angle_add_angle_add_angle_le`: the three angles between three nonzero vectors of the plane add
  up to at most `2π`; so a direction outside both arcs is impossible (`arc_cover`);
* `cdisk_subset_of_circle`: a disk whose circle lies in `B_j ∪ B_k` lies in `B_j ∪ B_k` (the
  paper's ray argument, with the normals `p - v_j`, `p - v_k` in place of separating lines);
* `cdisk_subset_of_caseC`: case (C) with `φ_ij = ringPsi r_i ℓ_ij r_j`;
* `area_union3_le_of_caseC`: the area of the union of three disks is then
  `π r_j² + π r_k² - Λ(r_j, r_k, |v_j - v_k|)`.

Helpers are in the namespace `TSPConstant.WP_N3b`.
-/

open MeasureTheory Set InnerProductGeometry Complex

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist)

namespace WP_N3b

/-! ## Three directions -/

/-- `|toIocMod 2π (-π) t| ≤ 2π - |t|` for `|t| ≤ 2π`. -/
theorem abs_toIocMod_le_two_pi_sub {t : ℝ} (ht : |t| ≤ 2 * Real.pi) :
    |toIocMod Real.two_pi_pos (-Real.pi) t| ≤ 2 * Real.pi - |t| := by
  have hpi := Real.pi_pos
  rcases abs_le.1 ht with ⟨h1, h2⟩
  by_cases hm : t ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  · rw [(toIocMod_eq_self Real.two_pi_pos).2 hm]
    have h3 := hm.1
    have h4 := hm.2
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
    rcases hm with hm | hm
    · have e : toIocMod Real.two_pi_pos (-Real.pi) t = t + 2 * Real.pi := by
        rw [← toIocMod_add_right, (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      rw [e, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
      linarith
    · have e : toIocMod Real.two_pi_pos (-Real.pi) t = t - 2 * Real.pi := by
        rw [← toIocMod_sub, (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      rw [e, abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
      linarith

/-- The angle between a unit complex number `exp (α I)` with `α ∈ (-π, π]` and `1` is `|α|`. -/
theorem angle_exp_one_eq {a : ℝ} (ha : a ∈ Ioc (-Real.pi) Real.pi) :
    angle (Complex.exp (a * I)) 1 = |a| := by
  rw [angle_exp_one, (toIocMod_eq_self Real.two_pi_pos).2
    (by rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; exact ha)]

/-- **Three directions in the plane** (paper:4122-4126): the three angles between three nonzero
complex numbers add up to at most `2π`. -/
theorem angle_add_angle_add_angle_le {x u w : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) :
    angle x u + angle x w + angle u w ≤ 2 * Real.pi := by
  set X := x / u
  set W := w / u
  have hX : X ≠ 0 := div_ne_zero hx hu
  have hW : W ≠ 0 := div_ne_zero hw hu
  have e1 : angle x u = angle X 1 := by
    rw [← angle_mul_right (inv_ne_zero hu), mul_inv_cancel₀ hu]
    rfl
  have e2 : angle x w = angle X W := by
    rw [← angle_mul_right (inv_ne_zero hu)]
    rfl
  have e3 : angle u w = angle 1 W := by
    rw [← angle_mul_right (inv_ne_zero hu), mul_inv_cancel₀ hu]
    rfl
  set a := X.arg
  set b := W.arg
  have hXe : X = ((‖X‖ : ℂ)) * Complex.exp (a * I) := (norm_mul_exp_arg_mul_I X).symm
  have hWe : W = ((‖W‖ : ℂ)) * Complex.exp (b * I) := (norm_mul_exp_arg_mul_I W).symm
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW
  have ha : a ∈ Ioc (-Real.pi) Real.pi := ⟨neg_pi_lt_arg X, arg_le_pi X⟩
  have hb : b ∈ Ioc (-Real.pi) Real.pi := ⟨neg_pi_lt_arg W, arg_le_pi W⟩
  have f1 : angle X 1 = |a| := by
    rw [hXe, angle_ofReal_mul_left hXn, angle_exp_one_eq ha]
  have f3 : angle 1 W = |b| := by
    rw [hWe, angle_comm, angle_ofReal_mul_left hWn, angle_exp_one_eq hb]
  have f2 : angle X W = |toIocMod Real.two_pi_pos (-Real.pi) (a - b)| := by
    rw [hXe, hWe, angle_ofReal_mul_left hXn, angle_comm, angle_ofReal_mul_left hWn, angle_comm,
      angle_exp_exp]
  rw [e1, e2, e3, f1, f2, f3]
  have hpi := Real.pi_pos
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hT1 := abs_toIocMod_le (a - b)
  have hT2 := abs_toIocMod_le_two_pi_sub hab
  have ha1 := ha.1
  have ha2 := ha.2
  have hb1 := hb.1
  have hb2 := hb.2
  rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 b with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    rcases le_total a b with h3 | h3
    · rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hT1
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at hT1
      linarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at hT2
    linarith
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]
    rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hT2
    linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]
    rcases le_total a b with h3 | h3
    · rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hT1
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at hT1
      linarith

/-- **The arcs cover the circle** (paper:4122-4126): if `φ' + φ'' ≥ 2π - ω` for the angle `ω`
between `u` and `w`, every direction `x` is within `φ'` of `u` or within `φ''` of `w`. -/
theorem arc_cover {x u w : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) {φ' φ'' : ℝ}
    (h : 2 * Real.pi - angle u w ≤ φ' + φ'') : angle x u ≤ φ' ∨ angle x w ≤ φ'' := by
  by_contra hc
  push Not at hc
  have := angle_add_angle_add_angle_le hx hu hw
  linarith [hc.1, hc.2]

/-! ## The ray argument -/

/-- `⟨z, z i⟩ = 0`. -/
theorem inner_self_mul_I (z : ℂ) : inner ℝ z (z * I) = 0 := by
  rw [inner_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- Two vectors have a common direction `U ≠ 0` with `⟨N, U⟩ ≥ 0` and `⟨N', U⟩ ≥ 0`. -/
theorem exists_common_dir (N N' : ℂ) :
    ∃ U : ℂ, U ≠ 0 ∧ 0 ≤ inner ℝ N U ∧ 0 ≤ inner ℝ N' U := by
  set U0 : ℂ := ‖N'‖ • N + ‖N‖ • N'
  have cs := abs_real_inner_le_norm N N'
  have cs' := abs_real_inner_le_norm N' N
  by_cases h0 : U0 ≠ 0
  · refine ⟨U0, h0, ?_, ?_⟩
    · simp only [U0, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have := neg_abs_le (inner ℝ N N')
      nlinarith [norm_nonneg N, norm_nonneg N']
    · simp only [U0, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have := neg_abs_le (inner ℝ N' N)
      nlinarith [norm_nonneg N, norm_nonneg N']
  · push Not at h0
    by_cases h1 : N ≠ 0
    · refine ⟨N * I, mul_ne_zero h1 I_ne_zero, (inner_self_mul_I N).ge, le_of_eq ?_⟩
      have hn : ‖N‖ ≠ 0 := norm_ne_zero_iff.2 h1
      have hN' : N' = (-(‖N'‖ / ‖N‖)) • N := by
        have : ‖N‖ • N' = -(‖N'‖ • N) := eq_neg_of_add_eq_zero_right h0
        rw [neg_smul, div_eq_mul_inv, mul_comm, mul_smul, ← smul_neg, ← this, smul_smul,
          inv_mul_cancel₀ hn, one_smul]
      rw [hN', inner_smul_left, inner_self_mul_I]
      simp
    · push Not at h1
      by_cases h2 : N' ≠ 0
      · refine ⟨N' * I, mul_ne_zero h2 I_ne_zero, ?_, (inner_self_mul_I N').ge⟩
        rw [h1, inner_zero_left]
      · push Not at h2
        refine ⟨1, one_ne_zero, ?_, ?_⟩ <;> simp [h1, h2]

/-- Moving along a direction `U` with `⟨N, U⟩ ≥ 0` does not decrease `‖N + t U‖` for `t ≥ 0`. -/
theorem norm_le_norm_add_smul {N U : ℂ} (h : 0 ≤ inner ℝ N U) {t : ℝ} (ht : 0 ≤ t) :
    ‖N‖ ≤ ‖N + t • U‖ := by
  have e : ‖N + t • U‖ ^ 2 = ‖N‖ ^ 2 + 2 * (t * inner ℝ N U) + t ^ 2 * ‖U‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring
  have : ‖N‖ ^ 2 ≤ ‖N + t • U‖ ^ 2 := by
    rw [e]
    nlinarith [mul_nonneg ht h, sq_nonneg t, sq_nonneg ‖U‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- **A disk whose circle lies in two disks lies in them** (paper:4127-4131): a point `p` of
`B(v, r)` outside `B_j ∪ B_k` gives a ray from `p` along a direction `U` with `⟨p - v_j, U⟩ ≥ 0`,
`⟨p - v_k, U⟩ ≥ 0`, which stays outside `B_j ∪ B_k` and meets the circle `|q - v| = r`. -/
theorem cdisk_subset_of_circle {v vj vk : Pt} {r rj rk : ℝ}
    (hcirc : ∀ q : Pt, euclidDist q v = r → q ∈ cdisk vj rj ∪ cdisk vk rk) :
    cdisk v r ⊆ cdisk vj rj ∪ cdisk vk rk := by
  intro p hp
  by_contra hn
  simp only [mem_union, cdisk, mem_ofPred_eq, not_or, not_le] at hn hp
  obtain ⟨hj, hk⟩ := hn
  obtain ⟨U, hU0, hUj, hUk⟩ := exists_common_dir (ptC p - ptC vj) (ptC p - ptC vk)
  have hUn : 0 < ‖U‖ := norm_pos_iff.2 hU0
  set a := ptC p - ptC v
  set g : ℝ → ℝ := fun t => ‖a + t • U‖
  have hg : Continuous g := by fun_prop
  set T := (r + ‖a‖) / ‖U‖
  have ha : ‖a‖ ≤ r := by rw [norm_ptC_sub]; exact hp
  have hT : 0 ≤ T := div_nonneg (by linarith [norm_nonneg a]) hUn.le
  have hg0 : g 0 ≤ r := by simp [g, ha]
  have hgT : r ≤ g T := by
    have h1 : ‖T • U‖ - ‖a‖ ≤ ‖a + T • U‖ := by
      have := norm_sub_norm_le (T • U) (-a)
      rwa [norm_neg, sub_neg_eq_add, add_comm] at this
    have h2 : ‖T • U‖ = r + ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT, div_mul_cancel₀ _ hUn.ne']
    simp only [g]
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hT hg.continuousOn ⟨hg0, hgT⟩
  set q : Pt := ((ptC p + t • U).re, (ptC p + t • U).im)
  have hq : ptC q = ptC p + t • U := Complex.ext rfl rfl
  have hqv : euclidDist q v = r := by
    rw [← norm_ptC_sub, hq, ← hgt]
    simp only [g, a]
    congr 1
    ring
  rcases hcirc q hqv with hq1 | hq1 <;> simp only [cdisk, mem_ofPred_eq] at hq1
  · have := norm_le_norm_add_smul hUj ht.1
    rw [show ptC p - ptC vj + t • U = ptC q - ptC vj by rw [hq]; ring, norm_ptC_sub,
      norm_ptC_sub] at this
    linarith
  · have := norm_le_norm_add_smul hUk ht.1
    rw [show ptC p - ptC vk + t • U = ptC q - ptC vk by rw [hq]; ring, norm_ptC_sub,
      norm_ptC_sub] at this
    linarith

/-! ## Case (C) -/

/-- A point `x` of the circle `|x - v| = r` within the arc of half-width `ringPsi r ℓ b` around the
direction of `v'` (`ℓ = |v' - v| > 0`) lies in `B(v', b)` (`b ≥ 0`); the cosine of the arc may be
below `-1`, where `B(v, r) ⊆ B(v', b)`. -/
theorem mem_cdisk_of_angle_le {v v' q : Pt} {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hl : 0 < euclidDist v' v) (hq : euclidDist q v = r)
    (hc : (r ^ 2 + euclidDist v' v ^ 2 - b ^ 2) / (2 * r * euclidDist v' v) ≤ 1)
    (ha : angle (ptC q - ptC v) (ptC v' - ptC v) ≤ ringPsi r (euclidDist v' v) b) :
    euclidDist q v' ≤ b := by
  set ℓ := euclidDist v' v
  set c := (r ^ 2 + ℓ ^ 2 - b ^ 2) / (2 * r * ℓ)
  have hrl : 0 < 2 * r * ℓ := by positivity
  rcases lt_or_ge c (-1) with hc1 | hc1
  · have : r ^ 2 + ℓ ^ 2 - b ^ 2 < -(2 * r * ℓ) := by
      rwa [div_lt_iff₀ hrl, neg_one_mul] at hc1
    have h1 := BHHBounds.euclidDist_triangle q v v'
    rw [hq, BHHBounds.euclidDist_symm v v'] at h1
    nlinarith
  · have hx : ‖ptC q - ptC v‖ = r := by rw [norm_ptC_sub]; exact hq
    have hu : ‖ptC v' - ptC v‖ = ℓ := norm_ptC_sub v' v
    have hcos : c ≤ Real.cos (angle (ptC q - ptC v) (ptC v' - ptC v)) := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (Real.arccos_le_pi c) ha
      rwa [Real.cos_arccos hc1 hc] at h1
    rw [cos_angle, hx, hu, le_div_iff₀ (by positivity)] at hcos
    have hd : euclidDist q v' ^ 2 = r ^ 2 - 2 * inner ℝ (ptC q - ptC v) (ptC v' - ptC v) +
        ℓ ^ 2 := by
      rw [← norm_ptC_sub q v', show ptC q - ptC v' = (ptC q - ptC v) - (ptC v' - ptC v) by ring,
        norm_sub_sq_real, hx, hu]
    have : euclidDist q v' ^ 2 ≤ b ^ 2 := by
      rw [hd]
      have : c * (r * ℓ) = (r ^ 2 + ℓ ^ 2 - b ^ 2) / 2 := by
        simp only [c]
        field_simp
      nlinarith
    exact (sq_le_sq₀ (BHHBounds.euclidDist_nonneg _ _) hb).1 this

/-- **Case (C) of Lemma A.2** (paper:4107, :4122-4131): if the half-widths
`φ_ij = ringPsi r ℓ_ij r_j`, `φ_ik = ringPsi r ℓ_ik r_k` of the arcs of the circle of `B(v, r)`
inside `B_j`, `B_k` satisfy `φ_ij + φ_ik ≥ 2π - ω` for the angle `ω` at `v` of the triangle of the
centres, then `B(v, r) ⊆ B_j ∪ B_k`. The cosines of the arcs must be at most `1` (crossing or
containing circles). -/
theorem cdisk_subset_of_caseC {v vj vk : Pt} {r rj rk : ℝ} (hr : 0 < r) (hrj : 0 ≤ rj)
    (hrk : 0 ≤ rk) (hlj : 0 < euclidDist vj v) (hlk : 0 < euclidDist vk v)
    (hcj : (r ^ 2 + euclidDist vj v ^ 2 - rj ^ 2) / (2 * r * euclidDist vj v) ≤ 1)
    (hck : (r ^ 2 + euclidDist vk v ^ 2 - rk ^ 2) / (2 * r * euclidDist vk v) ≤ 1)
    (hC : 2 * Real.pi - vAngle v vj vk ≤
      ringPsi r (euclidDist vj v) rj + ringPsi r (euclidDist vk v) rk) :
    cdisk v r ⊆ cdisk vj rj ∪ cdisk vk rk := by
  refine cdisk_subset_of_circle fun q hq => ?_
  have hx : ptC q - ptC v ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub, hq]
    exact hr
  have hu : ptC vj - ptC v ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub]
    exact hlj
  have hw : ptC vk - ptC v ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub]
    exact hlk
  rcases arc_cover hx hu hw hC with h | h
  · exact Or.inl (mem_cdisk_of_angle_le hr hrj hlj hq hcj h)
  · exact Or.inr (mem_cdisk_of_angle_le hr hrk hlk hq hck h)

/-- The area of the union of two disks with any centres: `π s² + π t² - Λ(s, t, |p - q|)`. -/
theorem area_union2_cdisk (p q : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    area (cdisk p s ∪ cdisk q t) =
      Real.pi * s ^ 2 + Real.pi * t ^ 2 - lens s t (euclidDist p q) := by
  have h := measure_union_add_inter (μ := volume) (cdisk p s) (WP_N3a.measurableSet_cdisk q t)
  have f1 := WP_N3a.volume_cdisk_ne_top p s
  have f2 := WP_N3a.volume_cdisk_ne_top q t
  have fu : volume (cdisk p s ∪ cdisk q t) ≠ ⊤ := measure_union_ne_top f1 f2
  have fi : volume (cdisk p s ∩ cdisk q t) ≠ ⊤ :=
    ne_top_of_le_ne_top f1 (measure_mono inter_subset_left)
  have t1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add fu fi, ENNReal.toReal_add f1 f2] at t1
  rw [← area_cdisk_inter, ← WP_N3a.area_cdisk_eq p hs, ← WP_N3a.area_cdisk_eq q ht]
  unfold area
  linarith

end WP_N3b

end

end TSPConstant
