/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Ring

/-!
# The ring inside a disk (Lemma 8.11)

Owned by WP-N12a: Lemma 8.11 (`lem:ringin`, paper:1486-1505), the lower bound of the area of the
ring `s < |q - v| ≤ s'` inside `B(v'', b'')` and outside `B(v', b')`,
`½ (s'² - s²) (2ψ'' - (ψ'' + ψ' - ω)₊ - (ψ'' + ψ' + ω - 2π)₊)` with `ψ'' = ψ(s'; ℓ'', b'')`,
`ψ' = ψ(s; ℓ', b')` and the interior angle `ω` at `v`, and the monotonicity facts that the proof of
Proposition 8.12 (vii) uses (paper:1544-1551).

As WP-N3b's proof of Lemma 6.6 (`TSPConstant/Geom/Ring/Area.lean`), the proof measures cones
instead of arcs (`coneSet v u β`: the points whose direction from `v` is within `β` of `u`):

* `annulus_inter_cone_subset_cdisk`: on the ring, the cone around `v'' - v` of half-angle
  `ψ(s'; ℓ'', b'')` lies in `B(v'', b'')` when `b'' ≥ ℓ''` (the cosine `(ρ² + ℓ² - b²)/(2ρℓ)` does
  not decrease in `ρ`);
* `area_annulus_inter_cone_ge`: the part of the ring in a cone of half-angle `β ≤ π` has area at
  least `(s'² - s²) β` (the rest lies in the opposite cone of half-angle `π - β`);
* `area_annulus_inter_two_cones_le`: the part of the ring in two cones of half-angles `a`, `b`
  around directions at angle `ω` has area at most `½ (s'² - s²) ((a + b - ω)₊ + (a + b + ω - 2π)₊)`
  (the two arcs meet in at most two pieces, each in a cone of half its length);
* `RingIn.area_ge`: Lemma 8.11; `RingIn.area_ge_of_le`: the same with a lower bound of `ψ''`,
  an upper bound of `ψ'` and an angle in `[ω̲, ω̄]` (the expression is nondecreasing in `ψ''` and
  in the first angle, nonincreasing in `ψ'` and in the second angle, `RingIn.bracket_mono`), and
  `RingIn.ringPsi_le_of_le`: `ψ(ρ; ℓ, b)` is nondecreasing in `b ≥ 0`.

Helpers are in the namespace `TSPConstant.WP_N12a`.
-/

open MeasureTheory Set InnerProductGeometry Complex
open scoped ENNReal

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist euclidNorm)

namespace RingIn

/-- The bracket of Lemma 8.11, `2a - (a + b - ω₁)₊ - (a + b + ω₂ - 2π)₊`, with `a = ψ''`,
`b = ψ'`, the angle `ω₁` of the first correction and `ω₂` of the second. -/
def bracket (a b w1 w2 : ℝ) : ℝ :=
  2 * a - max 0 (a + b - w1) - max 0 (a + b + w2 - 2 * Real.pi)

/-- **Monotonicity of the bracket** (Lemma 8.11, last sentence, and Proposition 8.12, proof of
(vii)): nondecreasing in `a` and in the first angle, nonincreasing in `b` and in the second
angle. -/
theorem bracket_mono {a a' b b' w1 w1' w2 w2' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (h1 : w1 ≤ w1')
    (h2 : w2' ≤ w2) : bracket a b w1 w2 ≤ bracket a' b' w1' w2' := by
  unfold bracket
  have e1 : max 0 (a' + b' - w1') ≤ max 0 (a + b - w1) + (a' - a) := by
    refine max_le ?_ ?_
    · have := le_max_left 0 (a + b - w1)
      linarith
    · have := le_max_right 0 (a + b - w1)
      linarith
  have e2 : max 0 (a' + b' + w2' - 2 * Real.pi) ≤
      max 0 (a + b + w2 - 2 * Real.pi) + (a' - a) := by
    refine max_le ?_ ?_
    · have := le_max_left 0 (a + b + w2 - 2 * Real.pi)
      linarith
    · have := le_max_right 0 (a + b + w2 - 2 * Real.pi)
      linarith
  linarith

/-- **`ψ(ρ; ℓ, b)` is nondecreasing in `b ≥ 0`** (Proposition 8.12, proof of (vii)). -/
theorem ringPsi_le_of_le {ρ ℓ b b' : ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hb : 0 ≤ b) (hbb : b ≤ b') :
    ringPsi ρ ℓ b ≤ ringPsi ρ ℓ b' := by
  unfold ringPsi
  apply Real.arccos_le_arccos
  have h2 : b ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ hb hbb 2
  have hd : 0 < 2 * ρ * ℓ := by positivity
  rw [div_le_div_iff_of_pos_right hd]
  linarith

end RingIn

namespace WP_N12a

open WP_N3b

/-- Subadditivity of `area` for sets of finite measure. -/
theorem area_le_add {A B C : Set Pt} (hB : volume B ≠ ⊤) (hC : volume C ≠ ⊤) (h : A ⊆ B ∪ C) :
    area A ≤ area B + area C := by
  unfold area
  rw [← ENNReal.toReal_add hB hC]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB, hC⟩)
    ((measure_mono h).trans (measure_union_le _ _))

/-- **The cone in the disk** (Lemma 8.11, proof): for `ℓ = |v'' - v| > 0`, `b ≥ ℓ` and
`(s'² + ℓ² - b²)/(2s'ℓ) ≤ 1`, the points of the ring `s < |q - v| ≤ s'` whose direction from `v`
is within `ψ(s'; ℓ, b)` of the direction of `v''` lie in `B(v'', b)`. -/
theorem annulus_inter_cone_subset_cdisk {v v'' : Pt} {s s' b : ℝ} (hs : 0 < s)
    (hl : 0 < euclidDist v'' v) (hb : euclidDist v'' v ≤ b)
    (hC : (s' ^ 2 + euclidDist v'' v ^ 2 - b ^ 2) / (2 * s' * euclidDist v'' v) ≤ 1) :
    annulus v s s' ∩ coneSet v (ptC v'' - ptC v) (ringPsi s' (euclidDist v'' v) b) ⊆
      cdisk v'' b := by
  rintro q ⟨⟨h1, h2⟩, h3⟩
  simp only [coneSet, mem_ofPred_eq] at h3
  simp only [cdisk, mem_ofPred_eq]
  set x := ptC q - ptC v with hx
  set u := ptC v'' - ptC v with hu
  set ρ := euclidDist q v with hρd
  set ℓ := euclidDist v'' v with hℓd
  have hxn : ‖x‖ = ρ := norm_ptC_sub q v
  have hun : ‖u‖ = ℓ := norm_ptC_sub v'' v
  have hρ : 0 < ρ := hs.trans h1
  have hs' : 0 < s' := hρ.trans_le h2
  have hxu : ‖x - u‖ = euclidDist q v'' := by
    rw [hx, hu, show ptC q - ptC v - (ptC v'' - ptC v) = ptC q - ptC v'' by ring]
    exact norm_ptC_sub q v''
  set C := (s' ^ 2 + ℓ ^ 2 - b ^ 2) / (2 * s' * ℓ) with hCd
  -- `cos (angle x u) ≥ C`
  have hcos : C ≤ Real.cos (angle x u) := by
    have hle : Real.cos (ringPsi s' ℓ b) ≤ Real.cos (angle x u) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (Real.arccos_le_pi _) h3
    rcases le_or_gt (-1) C with hC1 | hC1
    · have : Real.cos (ringPsi s' ℓ b) = C := Real.cos_arccos hC1 hC
      linarith
    · have : ringPsi s' ℓ b = Real.pi := Real.arccos_of_le_neg_one hC1.le
      rw [this, Real.cos_pi] at hle
      linarith
  have hinner : inner ℝ x u = Real.cos (angle x u) * (ρ * ℓ) := by
    rw [← cos_angle_mul_norm_mul_norm, hxn, hun]
  have hsq : euclidDist q v'' ^ 2 = ρ ^ 2 + ℓ ^ 2 - 2 * inner ℝ x u := by
    rw [← hxu, norm_sub_sq_real, hxn, hun]
    ring
  -- `C ≥ (ρ² + ℓ² - b²)/(2ρℓ)`
  have hb2 : ℓ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hl.le hb 2
  have hkey : ρ ^ 2 + ℓ ^ 2 - b ^ 2 ≤ 2 * ρ * ℓ * C := by
    have e : 2 * ρ * ℓ * C = ρ * (s' ^ 2 + ℓ ^ 2 - b ^ 2) / s' := by
      rw [hCd]
      field_simp
    rw [e, le_div_iff₀ hs']
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by nlinarith : (0 : ℝ) ≤ ρ * s' + b ^ 2 - ℓ ^ 2)]
  have hd2 : euclidDist q v'' ^ 2 ≤ b ^ 2 := by
    rw [hsq, hinner]
    have : 2 * ρ * ℓ * C ≤ 2 * (Real.cos (angle x u) * (ρ * ℓ)) := by
      have := mul_le_mul_of_nonneg_left hcos (by positivity : (0 : ℝ) ≤ 2 * ρ * ℓ)
      linarith
    linarith
  have hb0 : 0 ≤ b := hl.le.trans hb
  nlinarith [BHHBounds.euclidDist_nonneg q v'']

/-- **The part of a ring in a cone, from below**: for `0 ≤ s ≤ s'`, `u ≠ 0` and `0 ≤ β ≤ π`, the
points of the ring `s < |q - v| ≤ s'` whose direction from `v` is within `β` of `u` have area at
least `(s'² - s²) β`. -/
theorem area_annulus_inter_cone_ge (v : Pt) {u : ℂ} (hu : u ≠ 0) {s s' β : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi) :
    (s' ^ 2 - s ^ 2) * β ≤ area (annulus v s s' ∩ coneSet v u β) := by
  have hR := WP_N3b.volume_annulus_ne_top v s s'
  have hfin : ∀ A : Set Pt, A ⊆ annulus v s s' → volume A ≠ ⊤ := fun A hA =>
    ne_top_of_le_ne_top hR (measure_mono hA)
  have hsub : annulus v s s' ⊆ (annulus v s s' ∩ coneSet v u β) ∪
      (annulus v s s' ∩ coneSet v (-u) (Real.pi - β)) := by
    intro q hq
    by_cases h : angle (ptC q - ptC v) u ≤ β
    · exact Or.inl ⟨hq, h⟩
    · refine Or.inr ⟨hq, ?_⟩
      simp only [coneSet, mem_ofPred_eq, angle_neg_right]
      linarith [not_le.1 h]
  have h1 := area_le_add (hfin _ inter_subset_left) (hfin _ inter_subset_left) hsub
  have h2 := WP_N3b.area_annulus_inter_cone_le v (neg_ne_zero.2 hu) hs hss (by linarith)
    (by linarith : Real.pi - β ≤ Real.pi)
  rw [WP_N3b.area_annulus v hs hss] at h1
  nlinarith

/-- The unit complex number `exp (θ i)`, scaled by a positive real, has the same angles. -/
theorem angle_ofReal_mul_right {r : ℝ} (hr : 0 < r) (x y : ℂ) :
    angle x ((r : ℂ) * y) = angle x y := by
  rw [angle_comm, WP_N3b.angle_ofReal_mul_left hr, angle_comm]

/-- The angle between `exp (θ i)` and `exp (γ i)` scaled by positive reals is at most
`|θ - γ|`, and equals `|toIocMod 2π (-π) (θ - γ)|`. -/
theorem angle_polar {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (θ γ : ℝ) :
    angle ((r : ℂ) * Complex.exp (θ * I)) ((r' : ℂ) * Complex.exp (γ * I)) =
      |toIocMod Real.two_pi_pos (-Real.pi) (θ - γ)| := by
  rw [WP_N3b.angle_ofReal_mul_left hr, angle_ofReal_mul_right hr', angle_exp_exp]

/-- A nonzero `x` is `u` times a positive real times `exp (arg (x/u) i)`. -/
theorem eq_mul_polar {x u : ℂ} (hu : u ≠ 0) :
    x = u * ((‖x / u‖ : ℂ) * Complex.exp ((x / u).arg * I)) := by
  rw [norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hu]

/-- **Two arcs meet in at most two pieces** (Lemma 8.11, proof), in angle coordinates: if
`|θ| ≤ a` and `|toIocMod 2π (-π) (θ - d)| ≤ b` with `θ, d ∈ (-π, π]`, then `θ` lies in one of the
intervals `[max (-a) (d + 2πj - b), min a (d + 2πj + b)]`, `j ∈ {-1, 0, 1}`. -/
theorem exists_piece {θ d a b : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hd : d ∈ Ioc (-Real.pi) Real.pi) (ha : |θ| ≤ a)
    (hb : |toIocMod Real.two_pi_pos (-Real.pi) (θ - d)| ≤ b) :
    ∃ j : ℤ, j ∈ ({-1, 0, 1} : Finset ℤ) ∧
      max (-a) (d + 2 * Real.pi * j - b) ≤ θ ∧ θ ≤ min a (d + 2 * Real.pi * j + b) := by
  set t := toIocMod Real.two_pi_pos (-Real.pi) (θ - d) with htd
  set k := toIocDiv Real.two_pi_pos (-Real.pi) (θ - d) with hkd
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (θ - d)
  have hsub := toIocMod_sub_self Real.two_pi_pos (-Real.pi) (θ - d)
  rw [← htd, ← hkd, zsmul_eq_mul] at hsub
  have hpi := Real.pi_pos
  have ht := abs_le.1 hb
  have hθa := abs_le.1 ha
  rw [← htd] at hmem
  have hθe : θ = t + d + 2 * Real.pi * k := by
    push_cast at hsub
    linarith
  have hk1 : ((-2 : ℤ) : ℝ) < k := by
    push_cast
    by_contra hk
    push Not at hk
    nlinarith [hθ.1, hθ.2, hd.1, hd.2, hmem.1, hmem.2]
  have hk2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by
    push_cast
    by_contra hk
    push Not at hk
    nlinarith [hθ.1, hθ.2, hd.1, hd.2, hmem.1, hmem.2]
  have hk1' : -2 < k := by exact_mod_cast hk1
  have hk2' : k < 2 := by exact_mod_cast hk2
  refine ⟨k, ?_, max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  interval_cases k <;> simp

/-- The interval of `exists_piece` lies in the cone of half-width `max 0 ((hi - lo)/2)` around its
midpoint. -/
theorem abs_sub_mid_le {lo hi θ : ℝ} (h1 : lo ≤ θ) (h2 : θ ≤ hi) :
    |θ - (lo + hi) / 2| ≤ max 0 ((hi - lo) / 2) :=
  (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_max_right _ _)

/-- **The part of a ring in two cones** (Lemma 8.11, proof): for `0 < s ≤ s'`, nonzero `u₁`,
`u₂` and half-angles `a, b ≤ π`, the points of the ring whose direction from `v` is within
`a` of `u₁` and within `b` of `u₂` have area at most
`½ (s'² - s²) ((a + b - ω)₊ + (a + b + ω - 2π)₊)`, `ω` the angle between `u₁` and `u₂`. -/
theorem area_annulus_inter_two_cones_le (v : Pt) {u₁ u₂ : ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    {s s' a b : ℝ} (hs : 0 < s) (hss : s ≤ s') (ha : a ≤ Real.pi) (hb : b ≤ Real.pi) :
    area (annulus v s s' ∩ coneSet v u₁ a ∩ coneSet v u₂ b) ≤
      (s' ^ 2 - s ^ 2) / 2 * (max 0 (a + b - angle u₁ u₂) +
        max 0 (a + b + angle u₁ u₂ - 2 * Real.pi)) := by
  set d := (u₂ / u₁).arg with hdd
  have hω : angle u₁ u₂ = |d| := by
    rw [angle_eq_abs_arg hu₁ hu₂, hdd, ← inv_div, arg_inv]
    split_ifs with h
    · rw [h, abs_of_pos Real.pi_pos]
    · rw [abs_neg]
  have hdI : d ∈ Ioc (-Real.pi) Real.pi := ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  have hpi := Real.pi_pos
  -- the pieces
  let lo : ℤ → ℝ := fun j => max (-a) (d + 2 * Real.pi * j - b)
  let hi : ℤ → ℝ := fun j => min a (d + 2 * Real.pi * j + b)
  let H : ℤ → ℝ := fun j => max 0 ((hi j - lo j) / 2)
  let m : ℤ → ℂ := fun j => u₁ * Complex.exp (((lo j + hi j) / 2 : ℝ) * I)
  have hm : ∀ j, m j ≠ 0 := fun j => mul_ne_zero hu₁ (Complex.exp_ne_zero _)
  have hH0 : ∀ j, 0 ≤ H j := fun j => le_max_left _ _
  have hHπ : ∀ j, H j ≤ Real.pi := fun j => by
    refine max_le hpi.le ?_
    have : hi j ≤ a := min_le_left _ _
    have : -a ≤ lo j := le_max_left _ _
    linarith
  set R := annulus v s s'
  have hsub : R ∩ coneSet v u₁ a ∩ coneSet v u₂ b ⊆
      ((R ∩ coneSet v (m (-1)) (H (-1))) ∪ (R ∩ coneSet v (m 0) (H 0))) ∪
        (R ∩ coneSet v (m 1) (H 1)) := by
    rintro q ⟨⟨hqR, hq1⟩, hq2⟩
    simp only [coneSet, mem_ofPred_eq] at hq1 hq2
    set x := ptC q - ptC v with hxd
    have hx0 : x ≠ 0 := by
      rw [← norm_pos_iff, hxd, norm_ptC_sub]
      exact hs.trans hqR.1
    set θ := (x / u₁).arg with hθd
    have hθI : θ ∈ Ioc (-Real.pi) Real.pi := ⟨neg_pi_lt_arg _, arg_le_pi _⟩
    have hn : 0 < ‖x / u₁‖ := norm_pos_iff.2 (div_ne_zero hx0 hu₁)
    have hn₂ : 0 < ‖u₂ / u₁‖ := norm_pos_iff.2 (div_ne_zero hu₂ hu₁)
    have hxe := eq_mul_polar (x := x) hu₁
    have hue := eq_mul_polar (x := u₂) hu₁
    have ha' : |θ| ≤ a := by
      rw [hθd, ← angle_eq_abs_arg hx0 hu₁]
      exact hq1
    have hb' : |toIocMod Real.two_pi_pos (-Real.pi) (θ - d)| ≤ b := by
      rw [← angle_polar hn hn₂, ← angle_mul_left hu₁, ← hxe, ← hue]
      exact hq2
    obtain ⟨j, hj, hlo, hhi⟩ := exists_piece hθI hdI ha' hb'
    have hcone : angle x (m j) ≤ H j := by
      have e : m j = u₁ * ((((1 : ℝ) : ℂ)) * Complex.exp (((lo j + hi j) / 2 : ℝ) * I)) := by
        simp [m]
      rw [e, hxe, angle_mul_left hu₁, angle_polar hn one_pos]
      exact (WP_N3b.abs_toIocMod_le _).trans (abs_sub_mid_le hlo hhi)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨hqR, hcone⟩)
    · exact Or.inl (Or.inr ⟨hqR, hcone⟩)
    · exact Or.inr ⟨hqR, hcone⟩
  have hR := WP_N3b.volume_annulus_ne_top v s s'
  have hfin : ∀ A : Set Pt, A ⊆ R → volume A ≠ ⊤ := fun A hA =>
    ne_top_of_le_ne_top hR (measure_mono hA)
  have hc : ∀ j, area (R ∩ coneSet v (m j) (H j)) ≤ (s' ^ 2 - s ^ 2) * H j := fun j =>
    WP_N3b.area_annulus_inter_cone_le v (hm j) hs.le hss (hH0 j) (hHπ j)
  have h3 := area_le_add (hfin _ (union_subset inter_subset_left inter_subset_left))
    (hfin _ inter_subset_left) hsub
  have h4 := area_le_add (hfin _ inter_subset_left) (hfin _ inter_subset_left)
    (subset_refl ((R ∩ coneSet v (m (-1)) (H (-1))) ∪ (R ∩ coneSet v (m 0) (H 0))))
  -- the lengths of the pieces
  have hds : 0 ≤ s' ^ 2 - s ^ 2 := by nlinarith
  have e2 : ∀ x : ℝ, 2 * max 0 (x / 2) = max 0 x := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]
      ring
    · rw [max_eq_left (by linarith), max_eq_left h]
      ring
  have hL0 : 2 * H 0 ≤ max 0 (a + b - |d|) := by
    have e : 2 * H 0 = max 0 (hi 0 - lo 0) := e2 _
    rw [e]
    refine max_le_max le_rfl ?_
    simp only [hi, lo, Int.cast_zero, mul_zero, add_zero]
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
      have := min_le_left a (d + b)
      have := le_max_right (-a) (d - b)
      linarith
    · rw [abs_of_nonpos h]
      have := min_le_right a (d + b)
      have := le_max_left (-a) (d - b)
      linarith
  have hL1 : 2 * H (-1) + 2 * H 1 ≤ max 0 (a + b + |d| - 2 * Real.pi) := by
    have e : ∀ j, 2 * H j = max 0 (hi j - lo j) := fun j => e2 _
    rw [e, e]
    have hm1 : hi (-1) - lo (-1) ≤ a + b + d - 2 * Real.pi := by
      simp only [hi, lo]
      push_cast
      have := min_le_right a (d + 2 * Real.pi * (-1) + b)
      have := le_max_left (-a) (d + 2 * Real.pi * (-1) - b)
      linarith
    have hp1 : hi 1 - lo 1 ≤ a + b - d - 2 * Real.pi := by
      simp only [hi, lo]
      push_cast
      have := min_le_left a (d + 2 * Real.pi * 1 + b)
      have := le_max_right (-a) (d + 2 * Real.pi * 1 - b)
      linarith
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
      have : max 0 (hi 1 - lo 1) = 0 := max_eq_left (by linarith)
      rw [this, add_zero]
      exact max_le_max le_rfl hm1
    · rw [abs_of_nonpos h]
      have : max 0 (hi (-1) - lo (-1)) = 0 := max_eq_left (by linarith)
      rw [this, zero_add]
      exact max_le_max le_rfl (by linarith)
  rw [hω]
  have := hc (-1)
  have := hc 0
  have := hc 1
  nlinarith

end WP_N12a

namespace RingIn

open WP_N12a WP_N3b

/-- **Lemma 8.11** (`lem:ringin`, paper:1486-1505): for a triangle `v, v', v''` with
`ℓ' = |v' - v| > 0`, `ℓ'' = |v'' - v| > 0`, interior angle `ω` at `v`, radii `0 < s ≤ s'`,
`b' ≥ ℓ'` and `b'' ≥ ℓ''`, the ring `s < |q - v| ≤ s'` inside `B(v'', b'')` and outside
`B(v', b')` has area at least
`½ (s'² - s²) (2ψ'' - (ψ'' + ψ' - ω)₊ - (ψ'' + ψ' + ω - 2π)₊)` with `ψ'' = ψ(s'; ℓ'', b'')` and
`ψ' = ψ(s; ℓ', b')`. -/
theorem area_ge {v v' v'' : Pt} {s s' b' b'' : ℝ} (hs : 0 < s) (hss : s ≤ s')
    (hl' : 0 < euclidDist v' v) (hl'' : 0 < euclidDist v'' v)
    (hb' : euclidDist v' v ≤ b') (hb'' : euclidDist v'' v ≤ b'') :
    (s' ^ 2 - s ^ 2) / 2 * bracket (ringPsi s' (euclidDist v'' v) b'')
      (ringPsi s (euclidDist v' v) b') (vAngle v v' v'') (vAngle v v' v'') ≤
      area ((annulus v s s' ∩ cdisk v'' b'') \ cdisk v' b') := by
  set a := ringPsi s' (euclidDist v'' v) b'' with had
  set b := ringPsi s (euclidDist v' v) b' with hbd
  set ω := vAngle v v' v'' with hωd
  set u' := ptC v' - ptC v
  set u'' := ptC v'' - ptC v
  have hu' : u' ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub]
    exact hl'
  have hu'' : u'' ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub]
    exact hl''
  have ha0 : 0 ≤ a := Real.arccos_nonneg _
  have ha1 : a ≤ Real.pi := Real.arccos_le_pi _
  have hb0 : 0 ≤ b := Real.arccos_nonneg _
  have hb1 : b ≤ Real.pi := Real.arccos_le_pi _
  have hds : 0 ≤ s' ^ 2 - s ^ 2 := by nlinarith
  have harea0 : 0 ≤ area ((annulus v s s' ∩ cdisk v'' b'') \ cdisk v' b') := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le ha0 with ha | ha
  · -- `ψ'' = 0`: the bound is at most `0`
    have : bracket a b ω ω ≤ 0 := by
      unfold bracket
      rw [← ha]
      have := le_max_left 0 (0 + b - ω)
      have := le_max_left 0 (0 + b + ω - 2 * Real.pi)
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) this).trans harea0
  -- `ψ'' > 0`, so the cosine at `s'` is below `1`
  have hC : (s' ^ 2 + euclidDist v'' v ^ 2 - b'' ^ 2) / (2 * s' * euclidDist v'' v) ≤ 1 :=
    (Real.arccos_pos.1 ha).le
  set R := annulus v s s'
  have hin'' := annulus_inter_cone_subset_cdisk hs hl'' hb'' hC
  have hin' := WP_N3b.annulus_inter_cdisk_subset_cone (s' := s') hs hl' hb'
  have hsub : R ∩ coneSet v u'' a ⊆ ((R ∩ cdisk v'' b'') \ cdisk v' b') ∪
      (R ∩ coneSet v u'' a ∩ coneSet v u' b) := by
    intro q hq
    by_cases h : q ∈ cdisk v' b'
    · exact Or.inr ⟨hq, hin' ⟨hq.1, h⟩⟩
    · exact Or.inl ⟨⟨hq.1, hin'' hq⟩, h⟩
  have hR := WP_N3b.volume_annulus_ne_top v s s'
  have hfin : ∀ A : Set Pt, A ⊆ R → volume A ≠ ⊤ := fun A hA =>
    ne_top_of_le_ne_top hR (measure_mono hA)
  have h1 := area_le_add (hfin _ (sdiff_subset.trans inter_subset_left))
    (hfin _ (inter_subset_left.trans inter_subset_left)) hsub
  have h2 := area_annulus_inter_cone_ge v hu'' hs.le hss ha0 ha1
  have h3 := area_annulus_inter_two_cones_le v hu'' hu' hs hss ha1 hb1
  have hω : angle u'' u' = ω := by rw [hωd, vAngle, angle_comm]
  rw [hω] at h3
  unfold bracket
  nlinarith

/-- **Lemma 8.11 with bounds of its entries** (Proposition 8.12 (vii) and the last paragraph of
its proof): with `a ≤ ψ(s'; ℓ'', b'')`, `ψ(s; ℓ', b') ≤ b` and `ω₁ ≤ ω ≤ ω₂`, the area of the ring
inside `B(v'', b'')` and outside `B(v', b')` is at least
`½ (s'² - s²) (2a - (a + b - ω₁)₊ - (a + b + ω₂ - 2π)₊)₊`. -/
theorem area_ge_of_le {v v' v'' : Pt} {s s' b' b'' : ℝ} (hs : 0 < s) (hss : s ≤ s')
    (hl' : 0 < euclidDist v' v) (hl'' : 0 < euclidDist v'' v)
    (hb' : euclidDist v' v ≤ b') (hb'' : euclidDist v'' v ≤ b'') {a b w1 w2 : ℝ}
    (ha : a ≤ ringPsi s' (euclidDist v'' v) b'') (hb : ringPsi s (euclidDist v' v) b' ≤ b)
    (hw1 : w1 ≤ vAngle v v' v'') (hw2 : vAngle v v' v'' ≤ w2) :
    (s' ^ 2 - s ^ 2) / 2 * max 0 (bracket a b w1 w2) ≤
      area ((annulus v s s' ∩ cdisk v'' b'') \ cdisk v' b') := by
  have hds : 0 ≤ (s' ^ 2 - s ^ 2) / 2 := by nlinarith
  rcases le_total (bracket a b w1 w2) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    exact ENNReal.toReal_nonneg
  · rw [max_eq_right h]
    exact (mul_le_mul_of_nonneg_left (bracket_mono ha hb hw1 hw2) hds).trans
      (area_ge hs hss hl' hl'' hb' hb'')

end RingIn

end

end TSPConstant
