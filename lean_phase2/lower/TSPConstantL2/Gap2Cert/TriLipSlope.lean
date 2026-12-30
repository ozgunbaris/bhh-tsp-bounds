/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriValue

/-!
# G12 (iii): Lipschitz slopes of the three-disc area

The gradient `lipG` used where no structure is certified (code 0, the code-4 fallback, boxes with a
radius interval reaching `0`):

* `lune_le`: `π r² - Λ(r, r, d) ≤ 2 r d` (the lune `D(p', r) \ D(p, r)` has area at most `2 r |p' - p|`);
* `annulus_le`: `|D(p, r') \ D(p, r)| ≤ 2π R (r' - r)` for `r ≤ r' ≤ R`;
* **`lipG_slopes`**: `TriSlopes B (lipG B)`.
-/

open Set MeasureTheory Filter Topology

namespace TSPConstantL2

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.Tri (V9 lipG)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## The lune -/

/-- `θ + sin θ cos θ ≤ 2 sin θ` on `[0, π/2]`. -/
theorem lune_trig {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    θ + Real.sin θ * Real.cos θ ≤ 2 * Real.sin θ := by
  let h : ℝ → ℝ := fun u => 2 * Real.sin u - Real.sin u * Real.cos u - u
  have hd : ∀ u, HasDerivAt h
      (2 * Real.cos u - (Real.cos u * Real.cos u + Real.sin u * (-Real.sin u)) - 1) u := fun u =>
    (((Real.hasDerivAt_sin u).const_mul 2).sub
      ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u))).sub (hasDerivAt_id u)
  have hmono : MonotoneOn h (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact HasDerivAt.continuousOn fun u _ => hd u
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hd u).deriv]
      have hc : 0 ≤ Real.cos u :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩
      have hc1 : Real.cos u ≤ 1 := Real.cos_le_one u
      have hs := Real.sin_sq_add_cos_sq u
      nlinarith [mul_nonneg hc (sub_nonneg.2 hc1)]
  have := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [h, Real.sin_zero, Real.cos_zero, mul_zero, sub_zero, zero_mul] at this
  linarith

/-- **The lune**: `π r² - Λ(r, r, d) ≤ 2 r d`. -/
theorem lune_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) : Real.pi * r ^ 2 - lens r r d ≤ 2 * r * d := by
  have hL := lens_nonneg r r d
  rcases le_or_gt (2 * r) d with h2 | h2
  · nlinarith [Real.pi_le_four, mul_le_mul_of_nonneg_left h2 hr]
  rcases hd.eq_or_lt with h0 | h0
  · subst h0
    have : lens r r 0 = Real.pi * r ^ 2 := by
      unfold lens
      rw [inter_self, WP_N3a.area_cdisk_eq _ hr]
    linarith
  have hr0 : 0 < r := by linarith
  rw [lens_eq_lensArccos hr0 hr0 (by simpa using h0) (by linarith)]
  unfold lensArccos
  set q := d / (2 * r) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; linarith
  have harg : (d ^ 2 + r ^ 2 - r ^ 2) / (2 * d * r) = q := by rw [hq]; field_simp; ring
  have hsq : √((r + r - d) * (d + r - r) * (d - r + r) * (d + r + r)) =
      4 * r ^ 2 * q * √(1 - q ^ 2) := by
    rw [show (r + r - d) * (d + r - r) * (d - r + r) * (d + r + r) =
        (4 * r ^ 2 * q) ^ 2 * (1 - q ^ 2) by rw [hq]; field_simp; ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hdq : d = 2 * r * q := by rw [hq]; field_simp
  rw [harg, hsq, Real.arccos_eq_pi_div_two_sub_arcsin]
  have ht := lune_trig (Real.arcsin_nonneg.2 hq0) (Real.arcsin_le_pi_div_two q)
  rw [Real.sin_arcsin (by linarith) hq1, Real.cos_arcsin] at ht
  have := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
  rw [hdq]
  nlinarith

/-! ## Areas of set differences -/

theorem euclidDist_symm (a b : Pt) : euclidDist a b = euclidDist b a := by
  unfold euclidDist BHHBounds.sqDist; ring_nf

theorem area_inter_sub_le {S S' R : Set Pt} (hS : volume S ≠ ⊤) (hS' : volume S' ≠ ⊤) :
    area (S' ∩ R) - area (S ∩ R) ≤ area (S' \ S) := by
  have f1 : volume (S ∩ R) ≠ ⊤ := ne_top_of_le_ne_top hS (measure_mono inter_subset_left)
  have f2 : volume (S' \ S) ≠ ⊤ := ne_top_of_le_ne_top hS' (measure_mono diff_subset)
  have h1 : volume (S' ∩ R) ≤ volume (S ∩ R) + volume (S' \ S) := by
    refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases hzS : z ∈ S
    · exact Or.inl ⟨hzS, hz.2⟩
    · exact Or.inr ⟨hz.1, hzS⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩) h1
  rw [ENNReal.toReal_add f1 f2] at this
  unfold area
  linarith

theorem area_inter_mono {S S' R : Set Pt} (h : S ⊆ S') (hS' : volume S' ≠ ⊤) :
    area (S ∩ R) ≤ area (S' ∩ R) :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top hS' (measure_mono inter_subset_left))
    (measure_mono (inter_subset_inter_left R h))

/-- The lune `D(p', r) \ D(p, r)`. -/
theorem area_lune_le (p p' : Pt) {r : ℝ} (hr : 0 ≤ r) :
    area (cdisk p' r \ cdisk p r) ≤ 2 * r * euclidDist p' p := by
  have hfin : volume (cdisk p' r ∩ cdisk p r) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cdisk_ne_top p' r) (measure_mono inter_subset_left)
  have h1 : volume (cdisk p' r \ cdisk p r) = volume (cdisk p' r) - volume (cdisk p' r ∩ cdisk p r) := by
    rw [← diff_self_inter]
    exact measure_diff inter_subset_left
      ((measurableSet_cdisk' p' r).inter (measurableSet_cdisk' p r)).nullMeasurableSet hfin
  have h2 : area (cdisk p' r \ cdisk p r) = Real.pi * r ^ 2 - lens r r (euclidDist p' p) := by
    unfold area
    rw [h1, ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) (volume_cdisk_ne_top p' r)]
    have e1 := WP_N3a.area_cdisk_eq p' hr
    have e2 := area_cdisk_inter p' p r r
    unfold area at e1 e2
    rw [e1, e2]
  rw [h2]
  exact lune_le hr (Real.sqrt_nonneg _)

/-- The annulus `D(p, r') \ D(p, r)`. -/
theorem area_annulus_le (p : Pt) {r r' R : ℝ} (hrr : r ≤ r') (hR : r' ≤ R) (hR0 : 0 ≤ R) :
    area (cdisk p r' \ cdisk p r) ≤ 2 * Real.pi * R * (r' - r) := by
  have hpi := Real.pi_pos
  rcases lt_or_ge r' 0 with h' | h'
  · rw [WP_N3a.cdisk_eq_empty p h', empty_diff]
    unfold area; rw [measure_empty, ENNReal.toReal_zero]
    have : 0 ≤ R * (r' - r) := mul_nonneg hR0 (by linarith)
    nlinarith
  have hsub : cdisk p r ⊆ cdisk p r' :=
    cdisk_subset_cdisk (by rw [BHHBounds.euclidDist_self]; linarith)
  have hfin : volume (cdisk p r) ≠ ⊤ := volume_cdisk_ne_top p r
  have h1 : volume (cdisk p r' \ cdisk p r) = volume (cdisk p r') - volume (cdisk p r) :=
    measure_diff hsub (measurableSet_cdisk' p r).nullMeasurableSet hfin
  have h2 : area (cdisk p r' \ cdisk p r) = area (cdisk p r') - area (cdisk p r) := by
    unfold area
    rw [h1, ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_cdisk_ne_top p r')]
  rw [h2, WP_N3a.area_cdisk_eq p h']
  rcases lt_or_ge r 0 with h0 | h0
  · have : area (cdisk p r) = 0 := by
      unfold area; rw [volume_cdisk_null h0.le, ENNReal.toReal_zero]
    rw [this]
    have k1 : r' ^ 2 ≤ R * (r' - r) := by nlinarith
    nlinarith
  · rw [WP_N3a.area_cdisk_eq p h0]
    have k1 : (r' + r) * (r' - r) ≤ 2 * R * (r' - r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

/-! ## One disc moved -/

/-- The area as the intersection of disc `i` with the other two. -/
theorem triArea_split (x : V9 ℝ) (i : Fin 3) :
    triArea x = area (cdisk (csOf x i) (x.rr i) ∩
      (cdisk (csOf x (i + 1)) (x.rr (i + 1)) ∩ cdisk (csOf x (i + 2)) (x.rr (i + 2)))) := by
  rw [triArea_perm x (i := i) (j := i + 1) (k := i + 2) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide), inter_assoc]

theorem addE_other (x : V9 ℝ) {i j : Fin 3} (c : Fin 3) (t : ℝ) (h : j ≠ i) :
    csOf (addE x i c t) j = csOf x j ∧ (addE x i c t).rr j = x.rr j := by
  have e : ∀ c', (addE x i c t).ent j c' = x.ent j c' := fun c' => by
    rw [ent_addE]; simp [h]
  unfold csOf V9.cx V9.cy V9.rr
  simp [e]

theorem addE_centre (x : V9 ℝ) (i : Fin 3) {c : Fin 3} (hc : c.val ≠ 2) (t : ℝ) :
    euclidDist (csOf (addE x i c t) i) (csOf x i) = |t| ∧ (addE x i c t).rr i = x.rr i := by
  unfold csOf V9.cx V9.cy V9.rr euclidDist BHHBounds.sqDist
  fin_cases c
  · simp [ent_addE, Real.sqrt_sq_eq_abs]
  · simp [ent_addE, Real.sqrt_sq_eq_abs]
  · exact absurd rfl hc

theorem addE_radius (x : V9 ℝ) (i : Fin 3) (t : ℝ) :
    csOf (addE x i 2 t) i = csOf x i ∧ (addE x i 2 t).rr i = x.rr i + t := by
  unfold csOf V9.cx V9.cy V9.rr
  simp [ent_addE]

/-- The area difference when disc `i` moves. -/
theorem triArea_addE (x : V9 ℝ) (i c : Fin 3) (t : ℝ) :
    ∃ R : Set Pt, triArea x = area (cdisk (csOf x i) (x.rr i) ∩ R) ∧
      triArea (addE x i c t) = area (cdisk (csOf (addE x i c t) i) ((addE x i c t).rr i) ∩ R) := by
  refine ⟨_, triArea_split x i, ?_⟩
  rw [triArea_split (addE x i c t) i]
  have h1 := addE_other x c t (i := i) (j := i + 1) (by fin_cases i <;> decide)
  have h2 := addE_other x c t (i := i) (j := i + 2) (by fin_cases i <;> decide)
  rw [h1.1, h1.2, h2.1, h2.2]

/-- **Centre moves**: `|ΔA| ≤ 2 R |t|`. -/
theorem slope_centre (x : V9 ℝ) (i : Fin 3) {c : Fin 3} (hc : c.val ≠ 2) (t : ℝ) {R : ℝ}
    (hR : x.rr i ≤ R) (hR0 : 0 ≤ R) :
    |triArea (addE x i c t) - triArea x| ≤ 2 * R * |t| := by
  obtain ⟨S, e1, e2⟩ := triArea_addE x i c t
  obtain ⟨hd, hrr⟩ := addE_centre x i hc t
  rw [e1, e2, hrr]
  set p := csOf x i
  set p' := csOf (addE x i c t) i
  rcases lt_or_ge (x.rr i) 0 with hn | hn
  · rw [WP_N3a.cdisk_eq_empty p hn, WP_N3a.cdisk_eq_empty p' hn, empty_inter, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (abs_nonneg t)
  have hd' : euclidDist p p' = |t| := by rw [euclidDist_symm]; exact hd
  have k1 := area_inter_sub_le (R := S) (volume_cdisk_ne_top p (x.rr i)) (volume_cdisk_ne_top p' (x.rr i))
  have k2 := area_inter_sub_le (R := S) (volume_cdisk_ne_top p' (x.rr i)) (volume_cdisk_ne_top p (x.rr i))
  have l1 := area_lune_le p p' hn
  have l2 := area_lune_le p' p hn
  rw [hd] at l1
  rw [hd'] at l2
  have := abs_nonneg t
  rw [abs_le]
  constructor <;> nlinarith

/-- **Radius moves**: `ΔA = θ t` with `0 ≤ θ ≤ 2π R`. -/
theorem slope_radius (x : V9 ℝ) (i : Fin 3) {t R : ℝ} (hR : x.rr i ≤ R) (hR' : x.rr i + t ≤ R)
    (hR0 : 0 ≤ R) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi * R ∧ triArea (addE x i 2 t) - triArea x = θ * t := by
  obtain ⟨S, e1, e2⟩ := triArea_addE x i 2 t
  obtain ⟨hp, hrr⟩ := addE_radius x i t
  rcases eq_or_ne t 0 with h0 | h0
  · refine ⟨0, le_rfl, by positivity, ?_⟩
    rw [h0, addE_zero]; ring
  refine ⟨(triArea (addE x i 2 t) - triArea x) / t, ?_, ?_, by field_simp⟩
  · rw [e1, e2, hp, hrr]
    set p := csOf x i
    rcases lt_or_gt_of_ne h0 with hn | hp'
    · have := area_inter_mono (R := S) (cdisk_subset_cdisk (p := p) (q := p) (r := x.rr i + t)
        (R := x.rr i) (by rw [BHHBounds.euclidDist_self]; linarith)) (volume_cdisk_ne_top p _)
      exact div_nonneg_of_nonpos (by linarith) hn.le
    · have := area_inter_mono (R := S) (cdisk_subset_cdisk (p := p) (q := p) (r := x.rr i)
        (R := x.rr i + t) (by rw [BHHBounds.euclidDist_self]; linarith)) (volume_cdisk_ne_top p _)
      exact div_nonneg (by linarith) hp'.le
  · rw [e1, e2, hp, hrr]
    set p := csOf x i
    rcases lt_or_gt_of_ne h0 with hn | hp'
    · have k := area_inter_sub_le (R := S) (volume_cdisk_ne_top p (x.rr i + t))
        (volume_cdisk_ne_top p (x.rr i))
      have l := area_annulus_le p (r := x.rr i + t) (r' := x.rr i) (by linarith) hR hR0
      rw [div_le_iff_of_neg hn]
      nlinarith
    · have k := area_inter_sub_le (R := S) (volume_cdisk_ne_top p (x.rr i))
        (volume_cdisk_ne_top p (x.rr i + t))
      have l := area_annulus_le p (r := x.rr i) (r' := x.rr i + t) (by linarith) hR' hR0
      rw [div_le_iff₀ hp']
      nlinarith

/-! ## `lipG` -/

theorem lipG_ent (B : V9 (Ival α)) (i c : Fin 3) :
    (lipG B).ent i c =
      if c.val = 2 then
        Ival.mkChk zeroDn (mulUp (Elem.piHi : α × Bool).1 (mulUp (ofIntUp 2) (B.rr i).hi))
          ((B.rr i).ok && isPos (B.rr i).hi && isFin (ofIntUp 2 : α) &&
            isFin (mulUp (ofIntUp 2) (B.rr i).hi) && (Elem.piHi : α × Bool).2 &&
            isFin (mulUp (Elem.piHi : α × Bool).1 (mulUp (ofIntUp 2) (B.rr i).hi)))
      else Ival.mkChk (neg (mulUp (ofIntUp 2) (B.rr i).hi)) (mulUp (ofIntUp 2) (B.rr i).hi)
        ((B.rr i).ok && isPos (B.rr i).hi && isFin (ofIntUp 2 : α) &&
          isFin (mulUp (ofIntUp 2) (B.rr i).hi)) := by
  unfold lipG
  rw [ent_ofFn9]

/-- **`lipG` gives slopes.** -/
theorem lipG_slopes (B : V9 (Ival α)) : TriSlopes B (lipG B) := by
  intro x hx i c t hy
  rw [lipG_ent]
  have hR : x.rr i ≤ val (B.rr i).hi ∨ (B.rr i).ok = false := by
    rcases h : (B.rr i).ok with _ | _
    · exact Or.inr rfl
    · exact Or.inl ((hx i 2).le_hi h)
  by_cases hc : c.val = 2
  · rw [if_pos hc]
    have hc2 : c = 2 := Fin.ext hc
    subst hc2
    by_cases hok : (B.rr i).ok && isPos (B.rr i).hi = true
    · simp only [Bool.and_eq_true] at hok
      have hR1 := (hx i 2).le_hi hok.1
      have hR2 : x.rr i + t ≤ val (B.rr i).hi := by
        have := (hy i 2).le_hi hok.1
        rwa [ent_addE, if_pos ⟨rfl, rfl⟩] at this
      have hpos := (isPos_sound hok.2).2
      obtain ⟨θ, h0, h1, he⟩ := slope_radius x i hR1 hR2 hpos.le
      refine ⟨θ, Encl.mkChk fun hk hlo hhi => ⟨(val_zeroDn_le hlo).trans h0, ?_⟩, he⟩
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨⟨⟨⟨-, -⟩, f2⟩, fL⟩, hpi⟩, fR⟩ := hk
      obtain ⟨fpi, lpi⟩ := Elem.piHi_sound hpi
      have hL : 2 * val (B.rr i).hi ≤ val (mulUp (ofIntUp 2 : α) (B.rr i).hi) :=
        le_mulUp_of_le f2 (isPos_sound hok.2).1 fL (by norm_num) hpos.le
          (by exact_mod_cast le_val_ofIntUp 2 f2) le_rfl
      have := le_mulUp_of_le fpi fL fR Real.pi_pos.le (by linarith) lpi hL
      have h1' : θ ≤ 2 * Real.pi * val (B.rr i).hi := h1
      have e2 : 2 * Real.pi * val (B.rr i).hi = Real.pi * (2 * val (B.rr i).hi) := by ring
      linarith
    · refine ⟨if t = 0 then 0 else (triArea (addE x i 2 t) - triArea x) / t,
        Encl.of_not_ok ?_, ?_⟩
      · have h0 : ((B.rr i).ok && isPos (B.rr i).hi) = false := by simpa using hok
        simp only [Ival.mkChk, h0, Bool.false_and]
      · split_ifs with h0
        · rw [h0, addE_zero]; ring
        · field_simp
  · rw [if_neg hc]
    by_cases hok : (B.rr i).ok && isPos (B.rr i).hi = true
    · simp only [Bool.and_eq_true] at hok
      have hR1 := (hx i 2).le_hi hok.1
      have hpos := (isPos_sound hok.2).2
      have hb := slope_centre x i hc t hR1 hpos.le
      refine ⟨if t = 0 then 0 else (triArea (addE x i c t) - triArea x) / t,
        Encl.mkChk fun hk hlo hhi => ?_, ?_⟩
      · simp only [Bool.and_eq_true] at hk
        obtain ⟨⟨⟨-, -⟩, f2⟩, fL⟩ := hk
        have hL : 2 * val (B.rr i).hi ≤ val (mulUp (ofIntUp 2 : α) (B.rr i).hi) :=
          le_mulUp_of_le f2 (isPos_sound hok.2).1 fL (by norm_num) hpos.le
            (by exact_mod_cast le_val_ofIntUp 2 f2) le_rfl
        rw [(val_neg _ fL).2]
        split_ifs with h0
        · constructor <;> nlinarith
        · have ht : 0 < |t| := abs_pos.2 h0
          have hq : |(triArea (addE x i c t) - triArea x) / t| ≤ 2 * val (B.rr i).hi := by
            rw [abs_div, div_le_iff₀ ht]; exact hb
          rw [abs_le] at hq
          constructor <;> linarith [hq.1, hq.2]
      · split_ifs with h0
        · rw [h0, addE_zero]; ring
        · field_simp
    · refine ⟨if t = 0 then 0 else (triArea (addE x i c t) - triArea x) / t,
        Encl.of_not_ok ?_, ?_⟩
      · have h0 : ((B.rr i).ok && isPos (B.rr i).hi) = false := by simpa using hok
        simp only [Ival.mkChk, h0, Bool.false_and]
      · split_ifs with h0
        · rw [h0, addE_zero]; ring
        · field_simp

end T3

end Gap2

end

end TSPConstantL2
