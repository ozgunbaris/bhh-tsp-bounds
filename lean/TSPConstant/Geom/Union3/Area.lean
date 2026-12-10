/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Ring.Area
import TSPConstant.OKeefe.Geometry.ThreeDiskArea

/-!
# The union of three disks: inclusion and exclusion, triangle and caps

Helper module of WP-N3b (BLUEPRINT.md Sections 1.2 item 6, 2.4 and 4.2): the real facts behind
the upper bound of the area of a union of three disks that replaces the Green formula of case (G)
of Lemma A.2 (`lem:union`, paper:4100-4170).

* `area_union3_eq`: inclusion and exclusion for three sets of finite measure.
* `capArea r e`: the area of the part of a disk of radius `r` beyond a line at signed distance
  `e` from its centre; `capArea_eq` gives the closed form `r² arccos (e/r) - e √(r² - e²)` for
  every `e` and `r > 0` (from O'Keefe's `volume_disk_cap_right` and WP-N3a's
  `segArea_eq_arccos`), `capArea_mono` the monotonicity, and `area_cap_le` the area of a cap with
  any centre and any unit normal (translation and rotation).
* `area_tri_le`: the triangle cut out by three half-planes through the vertices `A`, `B`, `C`
  has area at most `cross (B - A, C - A) / 2` (the image of the standard simplex under a linear
  map, `addHaar_image_linearMap`).
* `area_inter3_le_triCaps`: for every triangle `A, B, C` with positive orientation and any three
  disks, `|B₁ ∩ B₂ ∩ B₃| ≤ |T| + Σ_k |B_k \ P_k|` with the half-planes `P_k` of the edges `BC`,
  `CA`, `AB` (BLUEPRINT.md Section 1.2 item 6); no case hypothesis is needed, and computed vertices
  give a valid bound.

Helpers are in the namespace `TSPConstant.WP_N3b`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist euclidNorm)

/-- The cross product `a.1 b.2 - a.2 b.1` of two plane vectors. -/
def cross2 (a b : Pt) : ℝ := a.1 * b.2 - a.2 * b.1

/-- The area of the cap `{z : |z| ≤ r, z.1 ≥ e}` of the disk of radius `|r|` at the origin. -/
def capArea (r e : ℝ) : ℝ := area {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1}

/-- The closed triangle cut out by the half-planes on the left of the edges `B → C`, `C → A` and
`A → B`. -/
def triSet (A B C : Pt) : Set Pt :=
  {x | 0 ≤ cross2 (C - B) (x - B) ∧ 0 ≤ cross2 (A - C) (x - C) ∧ 0 ≤ cross2 (B - A) (x - A)}

/-- The signed distance of `v` from the line through `p` and `q`, positive on the left of
`p → q`. -/
def lineDist (p q v : Pt) : ℝ := cross2 (q - p) (v - p) / euclidDist q p

namespace WP_N3b

/-! ## Inclusion and exclusion -/

/-- **Inclusion and exclusion for three sets** of finite measure. -/
theorem area_union3_eq {X Y Z : Set Pt} (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (fX : volume X ≠ ⊤) (fY : volume Y ≠ ⊤) (fZ : volume Z ≠ ⊤) :
    area (X ∪ Y ∪ Z) = area X + area Y + area Z - area (X ∩ Y) - area (X ∩ Z) - area (Y ∩ Z) +
      area (X ∩ Y ∩ Z) := by
  have fin : ∀ A : Set Pt, A ⊆ X ∪ Y ∪ Z → volume A ≠ ⊤ := fun A hA =>
    ne_top_of_le_ne_top (measure_union_ne_top (measure_union_ne_top fX fY) fZ) (measure_mono hA)
  have h1 := measure_union_add_inter (μ := volume) X hY
  have h2 := measure_union_add_inter (μ := volume) (X ∪ Y) hZ
  have h3 := measure_union_add_inter (μ := volume) (X ∩ Z) (hY.inter hZ)
  rw [union_inter_distrib_right] at h2
  rw [show X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z by ext; simp [and_assoc, and_comm, and_left_comm]] at h3
  have t1 := congrArg ENNReal.toReal h1
  have t2 := congrArg ENNReal.toReal h2
  have t3 := congrArg ENNReal.toReal h3
  have sXY : X ∪ Y ⊆ X ∪ Y ∪ Z := subset_union_left
  have sXYi : X ∩ Y ⊆ X ∪ Y ∪ Z := inter_subset_left.trans (subset_union_left.trans sXY)
  have sXZ : X ∩ Z ⊆ X ∪ Y ∪ Z := inter_subset_right.trans subset_union_right
  have sYZ : Y ∩ Z ⊆ X ∪ Y ∪ Z := inter_subset_right.trans subset_union_right
  have sU : X ∩ Z ∪ Y ∩ Z ⊆ X ∪ Y ∪ Z := union_subset sXZ sYZ
  have s3 : X ∩ Y ∩ Z ⊆ X ∪ Y ∪ Z := inter_subset_left.trans sXYi
  rw [ENNReal.toReal_add (fin _ sXY) (fin _ sXYi), ENNReal.toReal_add fX fY] at t1
  rw [ENNReal.toReal_add (fin _ le_rfl) (fin _ sU), ENNReal.toReal_add (fin _ sXY) fZ] at t2
  rw [ENNReal.toReal_add (fin _ sU) (fin _ s3), ENNReal.toReal_add (fin _ sXZ) (fin _ sYZ)] at t3
  unfold area
  linarith

/-! ## Caps -/

/-- The cap set is measurable. -/
theorem measurableSet_capSet (r e : ℝ) :
    MeasurableSet {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} :=
  (measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    measurable_const).inter (measurableSet_le measurable_const measurable_fst)

/-- The cap set has finite measure. -/
theorem volume_capSet_ne_top (r e : ℝ) :
    volume {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume (BHHBounds.disk (0, 0) |r|)) ?_ (measure_mono ?_)
  · rw [BHHBounds.Geometry.volume_disk _ (abs_nonneg r)]
    exact ENNReal.ofReal_ne_top
  · intro z hz
    simp only [BHHBounds.disk, sqDist, mem_ofPred_eq, sub_zero, sq_abs] at hz ⊢
    exact hz.1

/-- **The closed form of a cap** (Appendix A, paragraph "Intersection of two disks"): for `r > 0`
and every `e`, `capArea r e = r² arccos (e/r) - e √(r² - e²)`; the arccosine and the square
root of Mathlib restrict their arguments, which gives `0` for `e ≥ r` and `π r²` for
`e ≤ -r`. -/
theorem capArea_eq {r : ℝ} (hr : 0 < r) (e : ℝ) :
    capArea r e = r ^ 2 * Real.arccos (e / r) - e * Real.sqrt (r ^ 2 - e ^ 2) := by
  rcases lt_or_ge r e with hre | hre
  · have hempty : {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h
      nlinarith [sq_nonneg z.2]
    rw [capArea, hempty, Real.arccos_of_one_le ((one_le_div hr).2 hre.le),
      Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    simp [area]
  rcases lt_or_ge e (-r) with hre' | hre'
  · have hset : {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} =
        {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ r * (-1) ≤ z.1} := by
      ext z
      simp only [mem_ofPred_eq, mul_neg, mul_one, and_congr_right_iff]
      intro h
      constructor
      · intro _
        nlinarith [sq_nonneg z.2, sq_nonneg (z.1 + r)]
      · intro h'
        linarith
    rw [capArea, hset, area, BHHBounds.Geometry.volume_disk_cap_right hr (by norm_num),
      BHHBounds.Geometry.segArea_neg_one, Real.arccos_of_le_neg_one
        (by rw [div_le_iff₀ hr]; linarith), Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  · have hc : e / r ∈ Icc (-1 : ℝ) 1 :=
      ⟨by rw [le_div_iff₀ hr]; linarith, by rw [div_le_iff₀ hr]; linarith⟩
    have hset : {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} =
        {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ r * (e / r) ≤ z.1} := by
      rw [mul_div_cancel₀ e hr.ne']
    rw [capArea, hset, area, BHHBounds.Geometry.volume_disk_cap_right hr hc,
      ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r)
        (BHHBounds.Geometry.segArea_nonneg hc.2)), segArea_eq_arccos hc]
    have hs : r * Real.sqrt (1 - (e / r) ^ 2) = Real.sqrt (r ^ 2 - e ^ 2) := by
      rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      congr 1
      field_simp
    have : r ^ 2 * (Real.arccos (e / r) - e / r * Real.sqrt (1 - (e / r) ^ 2)) =
        r ^ 2 * Real.arccos (e / r) - e * (r * Real.sqrt (1 - (e / r) ^ 2)) := by
      field_simp
    rw [this, hs]

/-- `0 ≤ capArea r e`. -/
theorem capArea_nonneg (r e : ℝ) : 0 ≤ capArea r e := ENNReal.toReal_nonneg

/-- **Monotonicity of caps**: larger for a larger radius and a smaller distance of the line. -/
theorem capArea_mono {r r' e e' : ℝ} (hr : r ^ 2 ≤ r' ^ 2) (he : e' ≤ e) :
    capArea r e ≤ capArea r' e' := by
  refine ENNReal.toReal_mono (volume_capSet_ne_top r' e') (measure_mono fun z hz => ?_)
  simp only [mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1.trans hr, he.trans hz.2⟩

/-- **The area of a cap with any centre and any unit normal**: the points of `B(v, r)` whose
component along the unit vector `n` exceeds `e` form a set of area `capArea r e`. -/
theorem area_cap_eq (v : Pt) {r : ℝ} (hr : 0 ≤ r) {n1 n2 : ℝ} (hn : n1 ^ 2 + n2 ^ 2 = 1)
    (e : ℝ) :
    area {x : Pt | euclidDist x v ≤ r ∧ e ≤ n1 * (x.1 - v.1) + n2 * (x.2 - v.2)} =
      capArea r e := by
  set R := BHHBounds.Geometry.rotLinearEquiv n1 n2 hn
  have hset : {x : Pt | euclidDist x v ≤ r ∧ e ≤ n1 * (x.1 - v.1) + n2 * (x.2 - v.2)} =
      (fun x => R (x - v)) ⁻¹' {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, R, BHHBounds.Geometry.rotLinearEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub]
    rw [BHHBounds.euclidDist_le_iff hr]
    have : (n1 * (x.1 - v.1) + n2 * (x.2 - v.2)) ^ 2 + (-n2 * (x.1 - v.1) + n1 * (x.2 - v.2)) ^ 2 =
        sqDist x v := by
      unfold sqDist
      linear_combination ((x.1 - v.1) ^ 2 + (x.2 - v.2) ^ 2) * hn
    rw [this]
  have hmp : MeasurePreserving (fun x => R (x - v)) volume volume :=
    (BHHBounds.Geometry.measurePreserving_rotLinearEquiv _ _ hn).comp
      (measurePreserving_sub_right volume v)
  rw [hset, area, hmp.measure_preimage (measurableSet_capSet r e).nullMeasurableSet]
  rfl

/-- The volume of a cap set is `ofReal (capArea r e)`. -/
theorem volume_capSet_eq (r e : ℝ) :
    volume {z : Pt | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 ∧ e ≤ z.1} = ENNReal.ofReal (capArea r e) :=
  (ENNReal.ofReal_toReal (volume_capSet_ne_top r e)).symm

/-! ## Triangles -/

/-- The linear map `(u, w) ↦ u a + w c`. -/
def linPair (a c : Pt) : Pt →ₗ[ℝ] Pt where
  toFun p := (p.1 * a.1 + p.2 * c.1, p.1 * a.2 + p.2 * c.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- The determinant of `linPair a c` is the cross product. -/
theorem det_linPair (a c : Pt) : LinearMap.det (linPair a c) = cross2 a c := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, linPair, b, cross2]
  ring

/-- **The area of a triangle**: the set cut out by the three half-planes of the edges of a
positively oriented triangle `A, B, C` has area at most `cross (B - A, C - A) / 2` (the image of
the standard simplex, whose area is O'Keefe's `volume_closedTriangle`, under a linear map). -/
theorem volume_triSet_le {A B C : Pt} (hD : 0 < cross2 (B - A) (C - A)) :
    volume (triSet A B C) ≤ ENNReal.ofReal (cross2 (B - A) (C - A) / 2) := by
  set D := cross2 (B - A) (C - A)
  set M := linPair (B - A) (C - A)
  set S : Set Pt := {p | 0 ≤ p.2 ∧ 0 ≤ 1 * p.1 - 0 * p.2 ∧ 0 ≤ 1 * (1 - p.1) - (1 - 0) * p.2}
  have hS : volume S = ENNReal.ofReal (1 * 1 / 2) :=
    BHHBounds.Geometry.volume_closedTriangle one_pos one_pos
  have hsub : triSet A B C ⊆ (fun x => x + (-A)) ⁻¹' (M '' S) := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨(cross2 (A - C) (x - C) / D, cross2 (B - A) (x - A) / D), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact div_nonneg h3 hD.le
    · simpa using div_nonneg h2 hD.le
    · have e : 1 * (1 - cross2 (A - C) (x - C) / D) - (1 - 0) * (cross2 (B - A) (x - A) / D) =
          cross2 (C - B) (x - B) / D := by
        field_simp
        simp only [D, cross2, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [e]
      exact div_nonneg h1 hD.le
    · simp only [M, linPair, LinearMap.coe_mk, AddHom.coe_mk]
      ext
      · simp only [Prod.fst_add, Prod.fst_neg]
        field_simp
        simp only [D, cross2, Prod.fst_sub, Prod.snd_sub]
        ring
      · simp only [Prod.snd_add, Prod.snd_neg]
        field_simp
        simp only [D, cross2, Prod.fst_sub, Prod.snd_sub]
        ring
  calc volume (triSet A B C) ≤ volume ((fun x => x + (-A)) ⁻¹' (M '' S)) := measure_mono hsub
    _ = volume (M '' S) := measure_preimage_add_right volume (-A) (M '' S)
    _ = ENNReal.ofReal |D| * ENNReal.ofReal (1 * 1 / 2) := by
        rw [Measure.addHaar_image_linearMap, det_linPair, hS]
    _ = ENNReal.ofReal (D / 2) := by
        rw [abs_of_pos hD, ← ENNReal.ofReal_mul hD.le]
        congr 1
        ring

/-- **The part of a disk beyond an edge is a cap**: the points of `B(v, r)` on the right of the
line `p → q` (`p ≠ q`) have area at most `capArea r (lineDist p q v)`. -/
theorem volume_cdisk_sdiff_halfPlane_le (v p q : Pt) (r : ℝ) (hpq : 0 < euclidDist q p) :
    volume (cdisk v r \ {x | 0 ≤ cross2 (q - p) (x - p)}) ≤
      ENNReal.ofReal (capArea r (lineDist p q v)) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [WP_N3a.cdisk_eq_empty v hr, empty_sdiff, measure_empty]
    exact zero_le
  set L := euclidDist q p
  have hL2 : L ^ 2 = (q - p).1 ^ 2 + (q - p).2 ^ 2 := by
    rw [BHHBounds.euclidDist_sq]
    simp [sqDist]
  have hn : ((q - p).2 / L) ^ 2 + (-(q - p).1 / L) ^ 2 = 1 := by
    rw [div_pow, div_pow, neg_sq, ← add_div, div_eq_one_iff_eq (by positivity), hL2]
    ring
  have hsub : cdisk v r \ {x | 0 ≤ cross2 (q - p) (x - p)} ⊆
      {x : Pt | euclidDist x v ≤ r ∧ lineDist p q v ≤
        (q - p).2 / L * (x.1 - v.1) + -(q - p).1 / L * (x.2 - v.2)} := by
    rintro x ⟨hx1, hx2⟩
    simp only [cdisk, mem_ofPred_eq, not_le] at hx1 hx2
    refine ⟨hx1, ?_⟩
    unfold lineDist
    rw [div_le_iff₀ hpq]
    have : ((q - p).2 / L * (x.1 - v.1) + -(q - p).1 / L * (x.2 - v.2)) * L =
        (q - p).2 * (x.1 - v.1) - (q - p).1 * (x.2 - v.2) := by
      field_simp
      ring
    rw [this]
    simp only [cross2, Prod.fst_sub, Prod.snd_sub] at hx2 ⊢
    nlinarith
  calc volume (cdisk v r \ {x | 0 ≤ cross2 (q - p) (x - p)})
      ≤ volume {x : Pt | euclidDist x v ≤ r ∧ lineDist p q v ≤
          (q - p).2 / L * (x.1 - v.1) + -(q - p).1 / L * (x.2 - v.2)} := measure_mono hsub
    _ = ENNReal.ofReal (capArea r (lineDist p q v)) := by
        have hfin : volume {x : Pt | euclidDist x v ≤ r ∧ lineDist p q v ≤
            (q - p).2 / L * (x.1 - v.1) + -(q - p).1 / L * (x.2 - v.2)} ≠ ⊤ :=
          ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top v r) (measure_mono fun x hx => hx.1)
        rw [← area_cap_eq v hr hn (lineDist p q v), area, ENNReal.ofReal_toReal hfin]

/-- Two different vertices of a positively oriented triangle. -/
theorem dist_pos_of_cross_pos {A B C : Pt} (hD : 0 < cross2 (B - A) (C - A)) :
    0 < euclidDist C B ∧ 0 < euclidDist A C ∧ 0 < euclidDist B A := by
  have key : ∀ p q : Pt, euclidDist p q = 0 → p = q := fun p q h => by
    have h2 : sqDist p q = 0 := by rw [← BHHBounds.euclidDist_sq, h]; ring
    simp only [sqDist] at h2
    have h3 : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h4 : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (by linarith) (by linarith)
  have pos : ∀ p q : Pt, p ≠ q → 0 < euclidDist p q := fun p q hpq =>
    lt_of_le_of_ne (BHHBounds.euclidDist_nonneg _ _) fun h => hpq (key _ _ h.symm)
  refine ⟨pos _ _ fun h => ?_, pos _ _ fun h => ?_, pos _ _ fun h => ?_⟩
  · subst h
    simp only [cross2, Prod.fst_sub, Prod.snd_sub] at hD
    nlinarith
  · subst h
    simp only [cross2, Prod.fst_sub, Prod.snd_sub, sub_self, Prod.fst_zero, Prod.snd_zero] at hD
    nlinarith
  · subst h
    simp only [cross2, Prod.fst_sub, Prod.snd_sub, sub_self, Prod.fst_zero, Prod.snd_zero] at hD
    nlinarith

/-- **Triangle and caps** (BLUEPRINT.md Section 1.2, item 6): for a positively oriented triangle
`A, B, C` and any three disks `B₁, B₂, B₃`, the triple intersection has area at most the area of
the triangle plus the parts of `B₁`, `B₂`, `B₃` beyond the edges `BC`, `CA`, `AB`. A point of the
triple intersection outside the triangle lies outside one of the three half-planes and inside its
disk. -/
theorem area_inter3_le_triCaps {A B C v1 v2 v3 : Pt} {r1 r2 r3 : ℝ}
    (hD : 0 < cross2 (B - A) (C - A)) :
    area (cdisk v1 r1 ∩ cdisk v2 r2 ∩ cdisk v3 r3) ≤ cross2 (B - A) (C - A) / 2 +
      capArea r1 (lineDist B C v1) + capArea r2 (lineDist C A v2) +
      capArea r3 (lineDist A B v3) := by
  obtain ⟨hBC, hCA, hAB⟩ := dist_pos_of_cross_pos hD
  set P1 : Set Pt := {x | 0 ≤ cross2 (C - B) (x - B)}
  set P2 : Set Pt := {x | 0 ≤ cross2 (A - C) (x - C)}
  set P3 : Set Pt := {x | 0 ≤ cross2 (B - A) (x - A)}
  have hsub : cdisk v1 r1 ∩ cdisk v2 r2 ∩ cdisk v3 r3 ⊆
      triSet A B C ∪ (cdisk v1 r1 \ P1) ∪ (cdisk v2 r2 \ P2) ∪ (cdisk v3 r3 \ P3) := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    by_cases g1 : x ∈ P1
    · by_cases g2 : x ∈ P2
      · by_cases g3 : x ∈ P3
        · exact Or.inl (Or.inl (Or.inl ⟨g1, g2, g3⟩))
        · exact Or.inr ⟨h3, g3⟩
      · exact Or.inl (Or.inr ⟨h2, g2⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h1, g1⟩))
  have c1 := capArea_nonneg r1 (lineDist B C v1)
  have c2 := capArea_nonneg r2 (lineDist C A v2)
  have c3 := capArea_nonneg r3 (lineDist A B v3)
  have d0 : 0 ≤ cross2 (B - A) (C - A) / 2 := by positivity
  have hv : volume (cdisk v1 r1 ∩ cdisk v2 r2 ∩ cdisk v3 r3) ≤
      ENNReal.ofReal (cross2 (B - A) (C - A) / 2 + capArea r1 (lineDist B C v1) +
        capArea r2 (lineDist C A v2) + capArea r3 (lineDist A B v3)) := by
    rw [ENNReal.ofReal_add (by positivity) c3, ENNReal.ofReal_add (by positivity) c2,
      ENNReal.ofReal_add d0 c1]
    calc volume (cdisk v1 r1 ∩ cdisk v2 r2 ∩ cdisk v3 r3)
        ≤ volume (triSet A B C ∪ (cdisk v1 r1 \ P1) ∪ (cdisk v2 r2 \ P2) ∪
            (cdisk v3 r3 \ P3)) := measure_mono hsub
      _ ≤ volume (triSet A B C) + volume (cdisk v1 r1 \ P1) + volume (cdisk v2 r2 \ P2) +
            volume (cdisk v3 r3 \ P3) := by
          refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
          refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
          exact measure_union_le _ _
      _ ≤ _ := by
          gcongr
          · exact volume_triSet_le hD
          · exact volume_cdisk_sdiff_halfPlane_le v1 B C r1 hBC
          · exact volume_cdisk_sdiff_halfPlane_le v2 C A r2 hCA
          · exact volume_cdisk_sdiff_halfPlane_le v3 A B r3 hAB
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hv

/-! ## Unions of three disks -/

/-- The area of a disk is at most `π r²` for every `r` (it is `0` for `r < 0`). -/
theorem area_cdisk_le (p : Pt) (r : ℝ) : area (cdisk p r) ≤ Real.pi * r ^ 2 := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [WP_N3a.cdisk_eq_empty p hr, area, measure_empty, ENNReal.toReal_zero]
    positivity
  · rw [WP_N3a.area_cdisk_eq p hr]

/-- **Inclusion and exclusion for three disks**, with the lens areas of the three pairs. -/
theorem area_union3_cdisk (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    area (cdisk p1 r1 ∪ cdisk p2 r2 ∪ cdisk p3 r3) =
      area (cdisk p1 r1) + area (cdisk p2 r2) + area (cdisk p3 r3) -
        lens r1 r2 (euclidDist p1 p2) - lens r1 r3 (euclidDist p1 p3) -
        lens r2 r3 (euclidDist p2 p3) + area (cdisk p1 r1 ∩ cdisk p2 r2 ∩ cdisk p3 r3) := by
  rw [area_union3_eq (WP_N3a.measurableSet_cdisk p2 r2) (WP_N3a.measurableSet_cdisk p3 r3)
    (WP_N3a.volume_cdisk_ne_top p1 r1) (WP_N3a.volume_cdisk_ne_top p2 r2)
    (WP_N3a.volume_cdisk_ne_top p3 r3), area_cdisk_inter, area_cdisk_inter, area_cdisk_inter]

/-- The triple intersection is at most each of the three lenses. -/
theorem area_inter3_le_lens (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    area (cdisk p1 r1 ∩ cdisk p2 r2 ∩ cdisk p3 r3) ≤ lens r1 r2 (euclidDist p1 p2) ∧
      area (cdisk p1 r1 ∩ cdisk p2 r2 ∩ cdisk p3 r3) ≤ lens r1 r3 (euclidDist p1 p3) ∧
      area (cdisk p1 r1 ∩ cdisk p2 r2 ∩ cdisk p3 r3) ≤ lens r2 r3 (euclidDist p2 p3) := by
  have fin : volume (cdisk p1 r1 ∩ cdisk p2 r2) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top p1 r1) (measure_mono inter_subset_left)
  have fin' : volume (cdisk p1 r1 ∩ cdisk p3 r3) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top p1 r1) (measure_mono inter_subset_left)
  have fin'' : volume (cdisk p2 r2 ∩ cdisk p3 r3) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top p2 r2) (measure_mono inter_subset_left)
  refine ⟨?_, ?_, ?_⟩ <;> rw [← area_cdisk_inter]
  · exact ENNReal.toReal_mono fin (measure_mono inter_subset_left)
  · exact ENNReal.toReal_mono fin' (measure_mono fun x hx => ⟨hx.1.1, hx.2⟩)
  · exact ENNReal.toReal_mono fin'' (measure_mono fun x hx => ⟨hx.1.2, hx.2⟩)

/-- The union of three disks is at most the sum of their areas. -/
theorem area_union3_le_sum (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    area (cdisk p1 r1 ∪ cdisk p2 r2 ∪ cdisk p3 r3) ≤
      area (cdisk p1 r1) + area (cdisk p2 r2) + area (cdisk p3 r3) := by
  have f1 := WP_N3a.volume_cdisk_ne_top p1 r1
  have f2 := WP_N3a.volume_cdisk_ne_top p2 r2
  have f3 := WP_N3a.volume_cdisk_ne_top p3 r3
  unfold area
  rw [← ENNReal.toReal_add f1 f2, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f2⟩) f3]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f2⟩, f3⟩)
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))

end WP_N3b

end

end TSPConstant
