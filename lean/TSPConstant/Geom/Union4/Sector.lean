/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union4.Tri

/-!
# The exact area of an intersection of disks

Helper module of WP-N8 (written by WP-N8b): the real geometry of Option 1 of the WP-N8 record for
Lemma A.1 (`lem:power`, paper:4049-4105), the exact area of the intersection of three or four
disks, which both bounds of the lemma use.

* `volume_eq_sum`: a convex set `K` with a point `p`, boundary points `v 0, …, v (n-1)` with
  positive consecutive cross products from `p`, sectors that meet in null sets, and caps (the part
  of a disk beyond a chord, `capS`) inside `K` and inside their sectors has area
  `∑ (cross2 (v k - p) (v (k+1) - p) / 2 + capArea (r k) (lineDist (v k) (v (k+1)) (a k)))`;
* the certificates that a cap lies in a half-plane or a disk: `aff_le_of_inCone` (multipliers at a
  point of the arc), `aff_nonpos_of_par` (an affine function that vanishes at both ends of the
  chord), `aff_nonpos_of_slab` (a slab around the chord), `aff_nonpos_of_disk` (the whole disk);
  `mem_cdisk_of_aff` turns the difference of two powers into disk membership;
* the vertices: `vtx` (an intersection point of two circles, `pw_vtx`) and `spt` (a point of a
  circle in a given direction, `pw_spt`);
* `inter_empty`: weights `λ ≥ 0` with `Λ t > |s|²` show that disks have no common point;
* `volume_line`, `sec_subset_of_cross`: lines are null sets and a sector lies on one side of a
  line through its apex when both of its edges do.
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open WP_N3b

noncomputable section

/-! ## Powers, disks and convexity -/

/-- The power `|z - a|² - r²` of the point `z` for the circle with centre `a` and radius `r`. -/
def pw (a : Pt) (r : ℝ) (z : Pt) : ℝ := (z.1 - a.1) ^ 2 + (z.2 - a.2) ^ 2 - r ^ 2

theorem mem_cdisk_iff_pw {a z : Pt} {r : ℝ} (hr : 0 ≤ r) : z ∈ cdisk a r ↔ pw a r z ≤ 0 := by
  simp only [cdisk, mem_ofPred_eq, pw]
  rw [BHHBounds.euclidDist_le_iff hr]
  simp only [sqDist]
  constructor <;> intro h <;> linarith

theorem pw_nonpos_of_mem {a z : Pt} {r : ℝ} (h : z ∈ cdisk a r) : pw a r z ≤ 0 := by
  have hr : 0 ≤ r := (BHHBounds.euclidDist_nonneg _ _).trans h
  exact (mem_cdisk_iff_pw hr).1 h

theorem mem_cdisk_of_pw {a z : Pt} {r : ℝ} (hr : 0 ≤ r) (h : pw a r z ≤ 0) : z ∈ cdisk a r :=
  (mem_cdisk_iff_pw hr).2 h

/-- Closed disks (of the Euclidean distance) are convex. -/
theorem convex_cdisk (a : Pt) (r : ℝ) : Convex ℝ (cdisk a r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [WP_N3a.cdisk_eq_empty a hr]
    exact convex_empty
  intro x hx y hy s t hs ht hst
  rw [mem_cdisk_iff_pw hr] at hx hy ⊢
  simp only [pw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have e1 : s * x.1 + t * y.1 - a.1 = s * (x.1 - a.1) + t * (y.1 - a.1) := by
    linear_combination a.1 * hst
  have e2 : s * x.2 + t * y.2 - a.2 = s * (x.2 - a.2) + t * (y.2 - a.2) := by
    linear_combination a.2 * hst
  rw [e1, e2]
  have key : (s * (x.1 - a.1) + t * (y.1 - a.1)) ^ 2 + (s * (x.2 - a.2) + t * (y.2 - a.2)) ^ 2 =
      s * ((x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2) + t * ((y.1 - a.1) ^ 2 + (y.2 - a.2) ^ 2) -
        s * t * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
    have : t = 1 - s := by linarith
    subst this
    ring
  rw [key]
  have h1 : s * ((x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2) ≤ s * r ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  have h2 : t * ((y.1 - a.1) ^ 2 + (y.2 - a.2) ^ 2) ≤ t * r ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have h3 : 0 ≤ s * t * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  have h4 : s * r ^ 2 + t * r ^ 2 = r ^ 2 := by rw [← add_mul, hst, one_mul]
  linarith

/-- A triangle lies in every convex set that contains its vertices. -/
theorem triSet_subset {K : Set Pt} (hK : Convex ℝ K) {A B C : Pt} (hA : A ∈ K) (hB : B ∈ K)
    (hC : C ∈ K) (hD : 0 < cross2 (B - A) (C - A)) : triSet A B C ⊆ K := by
  intro x ⟨h1, h2, h3⟩
  set D := cross2 (B - A) (C - A)
  have hsum : cross2 (C - B) (x - B) + cross2 (A - C) (x - C) + cross2 (B - A) (x - A) = D := by
    simp only [D, cross2, Prod.fst_sub, Prod.snd_sub]
    ring
  have hx : x = (cross2 (C - B) (x - B) / D) • A + (cross2 (A - C) (x - C) / D) • B +
      (cross2 (B - A) (x - A) / D) • C := by
    have hD' : D ≠ 0 := hD.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      simp only [D, cross2, Prod.fst_sub, Prod.snd_sub]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [D, cross2, Prod.fst_sub, Prod.snd_sub]
      ring
  rw [hx]
  have hw : cross2 (C - B) (x - B) / D + cross2 (A - C) (x - C) / D +
      cross2 (B - A) (x - A) / D = 1 := by
    rw [← add_div, ← add_div, hsum, div_self hD.ne']
  have ha : 0 ≤ cross2 (C - B) (x - B) / D := div_nonneg h1 hD.le
  have hb : 0 ≤ cross2 (A - C) (x - C) / D := div_nonneg h2 hD.le
  have hc : 0 ≤ cross2 (B - A) (x - A) / D := div_nonneg h3 hD.le
  set a := cross2 (C - B) (x - B) / D
  set b := cross2 (A - C) (x - C) / D
  set c := cross2 (B - A) (x - A) / D
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    rw [ha0, hb0, hc1, zero_smul, zero_smul, zero_add, zero_add, one_smul]
    exact hC
  · have hab' : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hy : (a / (a + b)) • A + (b / (a + b)) • B ∈ K :=
      hK hA hB (div_nonneg ha hab'.le) (div_nonneg hb hab'.le)
        (by rw [← add_div, div_self hab'.ne'])
    have hz := hK hy hC hab'.le hc (by linarith)
    have e : (a + b) • ((a / (a + b)) • A + (b / (a + b)) • B) + c • C = a • A + b • B + c • C := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab'.ne', mul_div_cancel₀ _ hab'.ne']
    rw [e] at hz
    exact hz

/-! ## Sectors and caps -/

/-- The closed sector at `p` from the direction `d` counterclockwise to the direction `d'`
(for `cross2 d d' > 0`, the cone spanned by `d` and `d'`). -/
def sec (p d d' : Pt) : Set Pt := {z | 0 ≤ cross2 d (z - p) ∧ cross2 d' (z - p) ≤ 0}

/-- The part of the disk `B(a, r)` strictly on the right of the line from `v` to `w`. -/
def capS (a : Pt) (r : ℝ) (v w : Pt) : Set Pt :=
  {z | z ∈ cdisk a r ∧ cross2 (w - v) (z - v) < 0}

theorem triSet_subset_sec (p v w : Pt) : triSet p v w ⊆ sec p (v - p) (w - p) := by
  intro x ⟨_, h2, h3⟩
  refine ⟨h3, ?_⟩
  have e : cross2 (p - w) (x - w) = -cross2 (w - p) (x - p) := by
    simp only [cross2, Prod.fst_sub, Prod.snd_sub]
    ring
  linarith

theorem disjoint_triSet_capS (p v w a : Pt) (r : ℝ) : Disjoint (triSet p v w) (capS a r v w) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact absurd hx.1 (not_le.2 hx'.2)

/-- **A convex set inside a sector** is the triangle and the cap (both parts of the decomposition
of the intersection of disks into sectors). -/
theorem inter_sec_eq {K : Set Pt} (hK : Convex ℝ K) {p v w a : Pt} {r : ℝ} (hp : p ∈ K)
    (hv : v ∈ K) (hw : w ∈ K) (hD : 0 < cross2 (v - p) (w - p)) (hKd : K ⊆ cdisk a r)
    (hcap : capS a r v w ⊆ K ∩ sec p (v - p) (w - p)) :
    K ∩ sec p (v - p) (w - p) = triSet p v w ∪ capS a r v w := by
  apply Subset.antisymm
  · rintro z ⟨hzK, hz1, hz2⟩
    by_cases h : 0 ≤ cross2 (w - v) (z - v)
    · refine Or.inl ⟨h, ?_, hz1⟩
      have e : cross2 (p - w) (z - w) = -cross2 (w - p) (z - p) := by
        simp only [cross2, Prod.fst_sub, Prod.snd_sub]
        ring
      linarith
    · exact Or.inr ⟨hKd hzK, not_le.1 h⟩
  · rintro z (hz | hz)
    · exact ⟨triSet_subset hK hp hv hw hD hz, triSet_subset_sec p v w hz⟩
    · exact hcap hz


/-! ## Cyclic sequences of directions and the covering by sectors -/

theorem cross2_lagrange (y u w : Pt) :
    cross2 u w * (y.1 ^ 2 + y.2 ^ 2) =
      (y.1 * u.1 + y.2 * u.2) * cross2 y w - cross2 y u * (y.1 * w.1 + y.2 * w.2) := by
  simp only [cross2]
  ring

/-- **A cyclic sequence with positive consecutive cross products does not lie in an open
half-plane**: there is no `y` with `cross2 y (d k) > 0` for all `k`. -/
theorem not_all_cross_pos {n : ℕ} [NeZero n] (d : Fin n → Pt)
    (hd : ∀ k, 0 < cross2 (d k) (d (k + 1))) (y : Pt) : ¬ ∀ k, 0 < cross2 y (d k) := by
  intro hy
  have hy0 : 0 < y.1 ^ 2 + y.2 ^ 2 := by
    rcases eq_or_ne y 0 with rfl | hne
    · have := hy 0
      simp [cross2] at this
    · have : y.1 ≠ 0 ∨ y.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (Prod.ext h.1 h.2)
      rcases this with h | h
      · have := sq_pos_of_ne_zero h
        positivity
      · have := sq_pos_of_ne_zero h
        positivity
  set f : Fin n → ℝ := fun k => (y.1 * (d k).1 + y.2 * (d k).2) / cross2 y (d k)
  have hstep : ∀ k, f (k + 1) < f k := by
    intro k
    have h1 := hy k
    have h2 := hy (k + 1)
    have hl := cross2_lagrange y (d k) (d (k + 1))
    simp only [f]
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith [mul_pos (hd k) hy0]
  have hsum : ∑ k, f (k + 1) = ∑ k, f k :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have hlt : ∑ k, f (k + 1) < ∑ k, f k :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hstep k
  linarith

/-- **The sectors of a cyclic sequence cover the plane**. -/
theorem exists_mem_sec {n : ℕ} [NeZero n] (p : Pt) (d : Fin n → Pt)
    (hd : ∀ k, 0 < cross2 (d k) (d (k + 1))) (z : Pt) : ∃ k, z ∈ sec p (d k) (d (k + 1)) := by
  by_contra hno
  push Not at hno
  have hno' : ∀ k, 0 ≤ cross2 (d k) (z - p) → 0 < cross2 (d (k + 1)) (z - p) := by
    intro k hk
    by_contra h
    exact hno k ⟨hk, not_lt.1 h⟩
  by_cases hex : ∃ k0, 0 ≤ cross2 (d k0) (z - p)
  · obtain ⟨k0, hk0⟩ := hex
    have hall : ∀ m : ℕ, ∀ k : Fin n, (k - k0).val = m → 0 ≤ cross2 (d k) (z - p) := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have h0 : k - k0 = 0 := Fin.ext (by simp [hk])
        rw [sub_eq_zero] at h0
        rw [h0]
        exact hk0
      | succ m ih =>
        intro k hk
        have hne : k - k0 ≠ 0 := by
          intro h
          rw [h] at hk
          simp at hk
        have h1 : ((k - 1) - k0).val = m := by
          have e : (k - 1) - k0 = (k - k0) - 1 := sub_right_comm k 1 k0
          rw [e, Fin.val_sub_one_of_ne_zero hne, hk]
          simp
        have := hno' _ (ih _ h1)
        rw [sub_add_cancel] at this
        exact this.le
    have hpos : ∀ k, 0 < cross2 (d k) (z - p) := by
      intro k
      have := hno' (k - 1) (hall _ _ rfl)
      rwa [sub_add_cancel] at this
    apply not_all_cross_pos d hd (-(z - p))
    intro k
    have := hpos k
    have e : cross2 (-(z - p)) (d k) = cross2 (d k) (z - p) := by
      simp only [cross2, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [e]
    exact this
  · push Not at hex
    apply not_all_cross_pos d hd (z - p)
    intro k
    have := hex k
    have e : cross2 (z - p) (d k) = -cross2 (d k) (z - p) := by
      simp only [cross2]
      ring
    rw [e]
    linarith

/-- A sector lies on one side of a line through its apex when both of its edges do. -/
theorem sec_subset_of_cross {p d d' w : Pt} (hD : 0 < cross2 d d') (h1 : cross2 w d ≤ 0)
    (h2 : cross2 w d' ≤ 0) : sec p d d' ⊆ {z | cross2 w (z - p) ≤ 0} := by
  intro z ⟨hz1, hz2⟩
  simp only [mem_ofPred_eq]
  have key : cross2 d d' * cross2 w (z - p) =
      (-cross2 d' (z - p)) * cross2 w d + cross2 d (z - p) * cross2 w d' := by
    simp only [cross2, Prod.fst_sub, Prod.snd_sub]
    ring
  have : cross2 d d' * cross2 w (z - p) ≤ 0 := by
    rw [key]
    have a1 : 0 ≤ -cross2 d' (z - p) := by linarith
    nlinarith [mul_nonneg a1 (neg_nonneg.2 h1), mul_nonneg hz1 (neg_nonneg.2 h2)]
  by_contra h
  push Not at h
  nlinarith [mul_pos hD h]

/-! ## Null lines -/

/-- A line has area `0`. -/
theorem volume_line {w : Pt} (hw : w ≠ 0) (p : Pt) :
    volume {z : Pt | cross2 w (z - p) = 0} = 0 := by
  set L : Submodule ℝ Pt := Submodule.span ℝ {w}
  have hw2 : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    have : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (Prod.ext h.1 h.2)
    rcases this with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity
  have hL : L ≠ ⊤ := by
    intro htop
    have hmem : ((-w.2, w.1) : Pt) ∈ L := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have e1 := congrArg Prod.fst hc
    have e2 := congrArg Prod.snd hc
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    nlinarith [sq_nonneg c, sq_nonneg (c * w.1 + w.2), sq_nonneg (c * w.2 - w.1)]
  have hsub : {z : Pt | cross2 w (z - p) = 0} ⊆ (fun z => z + -p) ⁻¹' (L : Set Pt) := by
    intro z hz
    simp only [mem_ofPred_eq, cross2, Prod.fst_sub, Prod.snd_sub] at hz
    simp only [mem_preimage, SetLike.mem_coe]
    refine Submodule.mem_span_singleton.2 ⟨(w.1 * (z.1 - p.1) + w.2 * (z.2 - p.2)) /
      (w.1 ^ 2 + w.2 ^ 2), ?_⟩
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_add, Prod.fst_neg]
      rw [div_mul_eq_mul_div, div_eq_iff hw2.ne']
      linear_combination w.2 * hz
    · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, Prod.snd_neg]
      rw [div_mul_eq_mul_div, div_eq_iff hw2.ne']
      linear_combination -w.1 * hz
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule volume L hL


/-! ## Measurability and the area of a cap -/

theorem measurable_cross2_sub (d p : Pt) : Measurable fun z : Pt => cross2 d (z - p) := by
  simp only [cross2, Prod.fst_sub, Prod.snd_sub]
  fun_prop

theorem measurableSet_sec (p d d' : Pt) : MeasurableSet (sec p d d') :=
  (measurableSet_le measurable_const (measurable_cross2_sub d p)).inter
    (measurableSet_le (measurable_cross2_sub d' p) measurable_const)

theorem measurableSet_capS (a : Pt) (r : ℝ) (v w : Pt) : MeasurableSet (capS a r v w) :=
  (WP_N3a.measurableSet_cdisk a r).inter
    (measurableSet_lt (measurable_cross2_sub (w - v) v) measurable_const)

theorem measurableSet_triSet (A B C : Pt) : MeasurableSet (triSet A B C) :=
  (measurableSet_le measurable_const (measurable_cross2_sub (C - B) B)).inter
    ((measurableSet_le measurable_const (measurable_cross2_sub (A - C) C)).inter
    (measurableSet_le measurable_const (measurable_cross2_sub (B - A) A)))

/-- **The area of a cap**: the part of `B(a, r)` strictly on the right of the line `v → w`
(`v ≠ w`) has area `capArea r e`, with `e` the signed distance `lineDist v w a` of the centre. -/
theorem volume_capS {a v w : Pt} {r : ℝ} (hr : 0 ≤ r) (hvw : 0 < euclidDist w v) :
    volume (capS a r v w) = ENNReal.ofReal (capArea r (lineDist v w a)) := by
  set L := euclidDist w v with hL
  set u := w - v with hu
  have hL2 : L ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
    rw [hL, BHHBounds.euclidDist_sq]
    simp [sqDist, u]
  have hn : (u.2 / L) ^ 2 + (-u.1 / L) ^ 2 = 1 := by
    rw [div_pow, div_pow, neg_sq, ← add_div, div_eq_one_iff_eq (by positivity), hL2]
    ring
  set C : Set Pt := {x : Pt | euclidDist x a ≤ r ∧
    lineDist v w a ≤ u.2 / L * (x.1 - a.1) + -u.1 / L * (x.2 - a.2)} with hC
  have key : ∀ x : Pt, u.2 / L * (x.1 - a.1) + -u.1 / L * (x.2 - a.2) - lineDist v w a =
      -cross2 u (x - v) / L := by
    intro x
    unfold lineDist
    rw [← hL, ← hu]
    field_simp
    simp only [cross2, Prod.fst_sub, Prod.snd_sub]
    ring
  have h1 : capS a r v w ⊆ C := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    have := key x
    have : 0 ≤ -cross2 u (x - v) / L := div_nonneg (by linarith) hvw.le
    linarith
  have h2 : C ⊆ capS a r v w ∪ {z : Pt | cross2 u (z - v) = 0} := by
    rintro x ⟨hx1, hx2⟩
    have hk := key x
    have hc : cross2 u (x - v) ≤ 0 := by
      have : 0 ≤ -cross2 u (x - v) / L := by linarith
      have := (div_nonneg_iff.1 this)
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
    rcases hc.lt_or_eq with h | h
    · exact Or.inl ⟨hx1, h⟩
    · exact Or.inr h
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : L ^ 2 = 0 := by rw [hL2, h0]; simp
    have : L = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    linarith
  have hCvol : volume C = ENNReal.ofReal (capArea r (lineDist v w a)) := by
    rw [← area_cap_eq a hr hn (lineDist v w a), area, ENNReal.ofReal_toReal]
    exact ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top a r) (measure_mono fun x hx => hx.1)
  apply le_antisymm
  · rw [← hCvol]
    exact measure_mono h1
  · rw [← hCvol]
    calc volume C ≤ volume (capS a r v w ∪ {z : Pt | cross2 u (z - v) = 0}) := measure_mono h2
      _ ≤ volume (capS a r v w) + volume {z : Pt | cross2 u (z - v) = 0} := measure_union_le _ _
      _ = volume (capS a r v w) := by rw [volume_line hu0 v, add_zero]

/-! ## The exact area of a convex set bounded by arcs -/

/-- **Area of a convex set by sectors from an interior point** (BLUEPRINT.md, Option 1 of the
WP-N8 record for Lemma A.1): if the convex set `K` contains `p` and the points `v k`, the
consecutive cross products from `p` are positive, the sectors meet in null sets, `K` lies in each
disk `B(a k, r k)` and the part of that disk beyond the chord `v k → v (k + 1)` lies in `K` and in
the sector `k`, then `|K|` is the sum of the triangles and the caps. -/
theorem volume_eq_sum {n : ℕ} [NeZero n] {K : Set Pt} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (p : Pt) (v a : Fin n → Pt) (r : Fin n → ℝ) (hp : p ∈ K) (hv : ∀ k, v k ∈ K)
    (hD : ∀ k, 0 < cross2 (v k - p) (v (k + 1) - p)) (hr : ∀ k, 0 ≤ r k)
    (hKd : ∀ k, K ⊆ cdisk (a k) (r k))
    (hcap : ∀ k, capS (a k) (r k) (v k) (v (k + 1)) ⊆ K ∩ sec p (v k - p) (v (k + 1) - p))
    (hsep : ∀ k l, k ≠ l →
      volume (sec p (v k - p) (v (k + 1) - p) ∩ sec p (v l - p) (v (l + 1) - p)) = 0) :
    volume K = ∑ k, ENNReal.ofReal (cross2 (v k - p) (v (k + 1) - p) / 2 +
      capArea (r k) (lineDist (v k) (v (k + 1)) (a k))) := by
  set S : Fin n → Set Pt := fun k => sec p (v k - p) (v (k + 1) - p)
  have hcov : K = ⋃ k ∈ (Finset.univ : Finset (Fin n)), K ∩ S k := by
    ext z
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := exists_mem_sec p (fun k => v k - p) hD z
      exact ⟨k, hz, hk⟩
    · rintro ⟨k, hz, -⟩
      exact hz
  have hvw : ∀ k, 0 < euclidDist (v (k + 1)) (v k) := by
    intro k
    rcases (BHHBounds.euclidDist_nonneg (v (k + 1)) (v k)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : sqDist (v (k + 1)) (v k) = 0 := by rw [← BHHBounds.euclidDist_sq, ← h]; ring
      simp only [sqDist] at h2
      have s1 := sq_nonneg ((v (k + 1)).1 - (v k).1)
      have s2 := sq_nonneg ((v (k + 1)).2 - (v k).2)
      have e1 : (v (k + 1)).1 = (v k).1 := by nlinarith
      have e2 : (v (k + 1)).2 = (v k).2 := by nlinarith
      have := hD k
      simp only [cross2, Prod.fst_sub, Prod.snd_sub, e1, e2] at this
      linarith
  have hpiece : ∀ k, volume (K ∩ S k) = ENNReal.ofReal (cross2 (v k - p) (v (k + 1) - p) / 2 +
      capArea (r k) (lineDist (v k) (v (k + 1)) (a k))) := by
    intro k
    rw [inter_sec_eq hK hp (hv k) (hv (k + 1)) (hD k) (hKd k) (hcap k),
      measure_union (disjoint_triSet_capS _ _ _ _ _) (measurableSet_capS _ _ _ _),
      WP_N8.volume_triSet_eq (hD k), volume_capS (hr k) (hvw k),
      ← ENNReal.ofReal_add (by linarith [hD k]) (capArea_nonneg _ _)]
  rw [hcov, measure_biUnion_finset₀]
  · exact Finset.sum_congr rfl fun k _ => hpiece k
  · intro k _ l _ hkl
    change volume ((K ∩ S k) ∩ (K ∩ S l)) = 0
    refine measure_mono_null ?_ (hsep k l hkl)
    exact fun z hz => ⟨hz.1.2, hz.2.2⟩
  · intro k _
    exact (hKm.inter (measurableSet_sec _ _ _)).nullMeasurableSet


/-! ## Certificates for caps -/

/-- The value at `x` of the affine function with gradient `g` and constant `g0`. -/
def aff (g : Pt) (g0 : ℝ) (x : Pt) : ℝ := g.1 * x.1 + g.2 * x.2 + g0

/-- The gradient `(-u.2, u.1)` of `x ↦ cross2 u (x - v)`. -/
def rot (u : Pt) : Pt := (-u.2, u.1)

/-- The cone condition: `g` lies in the cone spanned by `u1` and `u2`, tested by the signs of
three cross products (either orientation). -/
def InCone (u1 u2 g : Pt) : Prop :=
  (0 < cross2 u1 u2 ∧ 0 ≤ cross2 u1 g ∧ 0 ≤ cross2 g u2) ∨
    (cross2 u1 u2 < 0 ∧ cross2 u1 g ≤ 0 ∧ cross2 g u2 ≤ 0)

theorem dot_le_of_inCone {u1 u2 g y : Pt} (h : InCone u1 u2 g)
    (h1 : u1.1 * y.1 + u1.2 * y.2 ≤ 0) (h2 : u2.1 * y.1 + u2.2 * y.2 ≤ 0) :
    g.1 * y.1 + g.2 * y.2 ≤ 0 := by
  have key : (g.1 * y.1 + g.2 * y.2) * cross2 u1 u2 =
      cross2 g u2 * (u1.1 * y.1 + u1.2 * y.2) + cross2 u1 g * (u2.1 * y.1 + u2.2 * y.2) := by
    simp only [cross2]
    ring
  rcases h with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩
  · have : (g.1 * y.1 + g.2 * y.2) * cross2 u1 u2 ≤ 0 := by
      rw [key]
      nlinarith [mul_nonneg hb (neg_nonneg.2 h1), mul_nonneg ha (neg_nonneg.2 h2)]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc hs]
  · have : 0 ≤ (g.1 * y.1 + g.2 * y.2) * cross2 u1 u2 := by
      rw [key]
      nlinarith [mul_nonneg (neg_nonneg.2 hb) (neg_nonneg.2 h1),
        mul_nonneg (neg_nonneg.2 ha) (neg_nonneg.2 h2)]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc (neg_pos.2 hs)]

/-- **The multiplier certificate for a cap** (KKT form at a point `C` of the circle and of the
chord): the affine `G` is at most `G C` on the part of `B(a, r)` on the right of `v → w` when its
gradient lies in the cone spanned by `C - a` and the gradient of the chord function. -/
theorem aff_le_of_inCone {a v w C : Pt} {r : ℝ} (hC : pw a r C = 0)
    (hCl : cross2 (w - v) (C - v) = 0) {g : Pt} (g0 : ℝ) (hg : InCone (C - a) (rot (w - v)) g)
    {x : Pt} (hx : x ∈ cdisk a r) (hxl : cross2 (w - v) (x - v) ≤ 0) :
    aff g g0 x ≤ aff g g0 C := by
  have hpx := pw_nonpos_of_mem hx
  have h1 : (C - a).1 * (x - C).1 + (C - a).2 * (x - C).2 ≤ 0 := by
    simp only [pw] at hpx hC
    simp only [Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (x.1 - C.1), sq_nonneg (x.2 - C.2)]
  have h2 : (rot (w - v)).1 * (x - C).1 + (rot (w - v)).2 * (x - C).2 ≤ 0 := by
    have e : (rot (w - v)).1 * (x - C).1 + (rot (w - v)).2 * (x - C).2 =
        cross2 (w - v) (x - v) - cross2 (w - v) (C - v) := by
      simp only [rot, cross2, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e, hCl]
    linarith
  have := dot_le_of_inCone hg h1 h2
  simp only [aff, Prod.fst_sub, Prod.snd_sub] at this ⊢
  linarith

/-- **The disk certificate**: an affine function with `G a ≤ 0` and `r² |g|² ≤ (G a)²` is at
most `0` on `B(a, r)`. -/
theorem aff_nonpos_of_disk {a : Pt} {r : ℝ} {g : Pt} {g0 : ℝ} (h1 : aff g g0 a ≤ 0)
    (h2 : r ^ 2 * (g.1 ^ 2 + g.2 ^ 2) ≤ aff g g0 a ^ 2) {x : Pt} (hx : x ∈ cdisk a r) :
    aff g g0 x ≤ 0 := by
  have hr : 0 ≤ r := (BHHBounds.euclidDist_nonneg _ _).trans hx
  have hpx := pw_nonpos_of_mem hx
  simp only [pw] at hpx
  have e : aff g g0 x = aff g g0 a + (g.1 * (x.1 - a.1) + g.2 * (x.2 - a.2)) := by
    simp only [aff]
    ring
  have cs : (g.1 * (x.1 - a.1) + g.2 * (x.2 - a.2)) ^ 2 ≤
      (g.1 ^ 2 + g.2 ^ 2) * ((x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2) := by
    nlinarith [sq_nonneg (g.1 * (x.2 - a.2) - g.2 * (x.1 - a.1))]
  have hb : (g.1 * (x.1 - a.1) + g.2 * (x.2 - a.2)) ^ 2 ≤ aff g g0 a ^ 2 := by
    have : (g.1 ^ 2 + g.2 ^ 2) * ((x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2) ≤
        (g.1 ^ 2 + g.2 ^ 2) * r ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have : g.1 * (x.1 - a.1) + g.2 * (x.2 - a.2) ≤ -aff g g0 a := by
    have h3 : 0 ≤ -aff g g0 a := by linarith
    nlinarith [sq_nonneg (g.1 * (x.1 - a.1) + g.2 * (x.2 - a.2) + aff g g0 a)]
  rw [e]
  linarith

/-- The power difference of two circles is affine. -/
theorem pw_sub_pw (a b : Pt) (r s : ℝ) (x : Pt) :
    pw b s x - pw a r x =
      aff (2 * (a.1 - b.1), 2 * (a.2 - b.2)) (b.1 ^ 2 + b.2 ^ 2 - s ^ 2 - a.1 ^ 2 - a.2 ^ 2 + r ^ 2)
        x := by
  simp only [pw, aff]
  ring

/-- A point of `B(a, r)` where the power difference `pw b s - pw a r` is at most `0` lies in
`B(b, s)` (for `s ≥ 0`). -/
theorem mem_cdisk_of_aff {a b : Pt} {r s : ℝ} (hs : 0 ≤ s) {x : Pt} (hx : x ∈ cdisk a r)
    (h : aff (2 * (a.1 - b.1), 2 * (a.2 - b.2)) (b.1 ^ 2 + b.2 ^ 2 - s ^ 2 - a.1 ^ 2 - a.2 ^ 2 +
      r ^ 2) x ≤ 0) : x ∈ cdisk b s := by
  refine mem_cdisk_of_pw hs ?_
  have := pw_sub_pw a b r s x
  have := pw_nonpos_of_mem hx
  linarith

/-- **The parallel certificate**: an affine function that vanishes at both ends of the chord
`v → w` (`v ≠ w`) and whose gradient `g` has `⟨g, rot (w - v)⟩ ≥ 0` is at most `0` on the right of
the chord. -/
theorem aff_nonpos_of_par {v w g : Pt} {g0 : ℝ} (hvw : 0 < (w - v).1 ^ 2 + (w - v).2 ^ 2)
    (hv : aff g g0 v = 0) (hw : aff g g0 w = 0)
    (hk : 0 ≤ g.1 * (rot (w - v)).1 + g.2 * (rot (w - v)).2) {x : Pt}
    (hxl : cross2 (w - v) (x - v) ≤ 0) : aff g g0 x ≤ 0 := by
  simp only [aff, rot, cross2, Prod.fst_sub, Prod.snd_sub] at hv hw hk hxl hvw ⊢
  have hu : g.1 * (w.1 - v.1) + g.2 * (w.2 - v.2) = 0 := by linarith
  have key : ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) * (g.1 * x.1 + g.2 * x.2 + g0) =
      (g.1 * (w.1 - v.1) + g.2 * (w.2 - v.2)) *
          ((w.1 - v.1) * (x.1 - v.1) + (w.2 - v.2) * (x.2 - v.2)) +
        (g.1 * -(w.2 - v.2) + g.2 * (w.1 - v.1)) *
          ((w.1 - v.1) * (x.2 - v.2) - (w.2 - v.2) * (x.1 - v.1)) +
        ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) * (g.1 * v.1 + g.2 * v.2 + g0) := by ring
  rw [hu, hv, zero_mul, zero_add, mul_zero, add_zero] at key
  have h1 : ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) * (g.1 * x.1 + g.2 * x.2 + g0) ≤ 0 := by
    rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos hk hxl
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hvw hc]

/-- **The slab certificate**: for the cap of `B(a, r)` beyond the chord `v → w` (both ends on the
circle, the centre on the left: `c = cross2 (w - v) (a - v) ≥ 0`), an affine function with
gradient `g` is at most `0` on the cap if
`|u|² max 0 (-⟨g, rot u⟩) + (√(4 c² + |u|⁴) + 2 c) max (G v) (G w) ≤ 0` with `u = w - v`.
The cap lies in `{v + σ u + τ rot u : 0 ≤ σ ≤ 1, -|u|²/(2 (√(4 c² + |u|⁴) + 2 c)) ≤ τ ≤ 0}`. -/
theorem aff_nonpos_of_slab {a v w : Pt} {r : ℝ} (hv : pw a r v = 0) (hw : pw a r w = 0)
    (hvw : 0 < (w - v).1 ^ 2 + (w - v).2 ^ 2) (hc : 0 ≤ cross2 (w - v) (a - v)) {g : Pt}
    {g0 : ℝ} {x : Pt} (hx : x ∈ cdisk a r) (hxl : cross2 (w - v) (x - v) ≤ 0)
    (h : ((w - v).1 ^ 2 + (w - v).2 ^ 2) *
        max 0 (-(g.1 * (rot (w - v)).1 + g.2 * (rot (w - v)).2)) +
      (Real.sqrt (4 * cross2 (w - v) (a - v) ^ 2 + ((w - v).1 ^ 2 + (w - v).2 ^ 2) ^ 2) +
        2 * cross2 (w - v) (a - v)) * max (aff g g0 v) (aff g g0 w) ≤ 0) :
    aff g g0 x ≤ 0 := by
  have hpx := pw_nonpos_of_mem hx
  set n2 := (w - v).1 ^ 2 + (w - v).2 ^ 2 with hn2
  set c := cross2 (w - v) (a - v) with hcd
  set k := g.1 * (rot (w - v)).1 + g.2 * (rot (w - v)).2 with hkd
  set K := max 0 (-k) with hK
  set M := max (aff g g0 v) (aff g g0 w) with hM
  set R := Real.sqrt (4 * c ^ 2 + n2 ^ 2) with hR
  set P := (w - v).1 * (x - v).1 + (w - v).2 * (x - v).2 with hP
  set T := cross2 (w - v) (x - v) with hT
  have hR2 : R ^ 2 = 4 * c ^ 2 + n2 ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  -- the circle and disk conditions in the coordinates `P`, `T`
  have hB : 2 * ((w - v).1 * (a - v).1 + (w - v).2 * (a - v).2) = n2 := by
    simp only [pw, hn2, Prod.fst_sub, Prod.snd_sub] at hv hw ⊢
    linarith
  have hz : (x - v).1 ^ 2 + (x - v).2 ^ 2 ≤
      2 * ((x - v).1 * (a - v).1 + (x - v).2 * (a - v).2) := by
    simp only [pw, Prod.fst_sub, Prod.snd_sub] at hv hpx ⊢
    linarith
  have e1 : n2 * ((x - v).1 ^ 2 + (x - v).2 ^ 2) = P ^ 2 + T ^ 2 := by
    simp only [hn2, hP, hT, cross2]
    ring
  have e2 : n2 * ((x - v).1 * (a - v).1 + (x - v).2 * (a - v).2) =
      P * ((w - v).1 * (a - v).1 + (w - v).2 * (a - v).2) + T * c := by
    simp only [hn2, hP, hT, hcd, cross2]
    ring
  have hPT : P ^ 2 + T ^ 2 ≤ P * n2 + 2 * T * c := by
    have := mul_le_mul_of_nonneg_left hz hvw.le
    rw [e1, mul_left_comm, e2] at this
    have hPB : 2 * (P * ((w - v).1 * (a - v).1 + (w - v).2 * (a - v).2)) = P * n2 := by
      rw [← hB]
      ring
    linarith
  have hTc : T * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxl hc
  have hP0 : 0 ≤ P := by nlinarith [sq_nonneg T]
  have hP1 : P ≤ n2 := by nlinarith [sq_nonneg T]
  -- the bound of `S = -T`
  have hS2 : (2 * (-T) + 2 * c) ^ 2 ≤ 4 * c ^ 2 + n2 ^ 2 := by
    nlinarith [sq_nonneg (2 * P - n2)]
  have hS1 : 2 * (-T) + 2 * c ≤ R := (le_abs_self _).trans (Real.abs_le_sqrt hS2)
  have hSQ : 2 * (-T) * (R + 2 * c) ≤ n2 ^ 2 := by
    have h0 : 0 ≤ R + 2 * c := by linarith
    have h1 := mul_le_mul_of_nonneg_right (show 2 * (-T) ≤ R - 2 * c by linarith) h0
    have h2 : (R - 2 * c) * (R + 2 * c) = n2 ^ 2 := by linear_combination hR2
    linarith
  -- the affine function along the chord
  have e3 : n2 * aff g g0 x = (n2 - P) * aff g g0 v + P * aff g g0 w + k * T := by
    simp only [aff, hn2, hP, hT, hkd, rot, cross2, Prod.fst_sub, Prod.snd_sub]
    ring
  have h4 : (n2 - P) * aff g g0 v + P * aff g g0 w ≤ n2 * M := by
    have := mul_le_mul_of_nonneg_left (le_max_left (aff g g0 v) (aff g g0 w))
      (show 0 ≤ n2 - P by linarith)
    have := mul_le_mul_of_nonneg_left (le_max_right (aff g g0 v) (aff g g0 w)) hP0
    have e : (n2 - P) * M + P * M = n2 * M := by ring
    linarith
  have h5 : k * T ≤ K * (-T) := by
    have h0 := mul_nonneg (sub_nonneg.2 (le_max_right 0 (-k))) (neg_nonneg.2 hxl)
    have e : (max 0 (-k) - -k) * -T = K * -T - k * T := by rw [hK]; ring
    linarith
  have hK0 : 0 ≤ K := le_max_left _ _
  have hQ : 0 < R + 2 * c := by
    have : n2 ≤ R := (le_abs_self _).trans (Real.abs_le_sqrt (by linarith [sq_nonneg c]))
    linarith
  have h6 : n2 * aff g g0 x * (R + 2 * c) ≤ n2 * (n2 * K + (R + 2 * c) * M) := by
    have h7 : n2 * aff g g0 x ≤ n2 * M + K * (-T) := by linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hQ.le
    have h9 : K * (-T) * (R + 2 * c) ≤ K * n2 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hSQ hK0
      have e : K * -T * (R + 2 * c) * 2 = K * (2 * -T * (R + 2 * c)) := by ring
      have := mul_nonneg hK0 (sq_nonneg n2)
      linarith
    have e1 : (n2 * M + K * -T) * (R + 2 * c) = n2 * M * (R + 2 * c) + K * -T * (R + 2 * c) := by
      ring
    have e2 : n2 * (n2 * K + (R + 2 * c) * M) = n2 * M * (R + 2 * c) + K * n2 ^ 2 := by ring
    linarith
  have h10 : n2 * (n2 * K + (R + 2 * c) * M) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hvw.le h
  by_contra hcon
  push Not at hcon
  have := mul_pos (mul_pos hvw hcon) hQ
  linarith

/-! ## Intersection points of two circles and points on a circle -/

/-- The intersection point on the left of `a → b` of the circles `(a, r)` and `(b, s)`, in the
form `a + τ D + λ rot D` with `D = b - a`. -/
def vtx (a b : Pt) (r s : ℝ) : Pt :=
  let D := b - a
  let d2 := D.1 ^ 2 + D.2 ^ 2
  let τ := (d2 + r ^ 2 - s ^ 2) / (2 * d2)
  let l := Real.sqrt (r ^ 2 / d2 - τ ^ 2)
  (a.1 + τ * D.1 - l * D.2, a.2 + τ * D.2 + l * D.1)

theorem pw_vtx {a b : Pt} {r s : ℝ} (hd : 0 < (b - a).1 ^ 2 + (b - a).2 ^ 2)
    (hτ : ((((b - a).1 ^ 2 + (b - a).2 ^ 2) + r ^ 2 - s ^ 2) /
      (2 * ((b - a).1 ^ 2 + (b - a).2 ^ 2))) ^ 2 ≤ r ^ 2 / ((b - a).1 ^ 2 + (b - a).2 ^ 2)) :
    pw a r (vtx a b r s) = 0 ∧ pw b s (vtx a b r s) = 0 := by
  set D := b - a with hD
  set d2 := D.1 ^ 2 + D.2 ^ 2 with hd2
  set τ := (d2 + r ^ 2 - s ^ 2) / (2 * d2) with hτd
  set l := Real.sqrt (r ^ 2 / d2 - τ ^ 2) with hl
  have hl2 : l ^ 2 = r ^ 2 / d2 - τ ^ 2 := Real.sq_sqrt (by linarith)
  have hb1 : b.1 = a.1 + D.1 := by simp [hD]
  have hb2 : b.2 = a.2 + D.2 := by simp [hD]
  have hτ2 : τ * (2 * d2) = d2 + r ^ 2 - s ^ 2 := by
    rw [hτd]
    field_simp
  have hrd : r ^ 2 / d2 * d2 = r ^ 2 := by field_simp
  constructor
  · simp only [pw, vtx]
    rw [← hD, ← hd2, ← hτd, ← hl]
    have : (a.1 + τ * D.1 - l * D.2 - a.1) ^ 2 + (a.2 + τ * D.2 + l * D.1 - a.2) ^ 2 =
        (τ ^ 2 + l ^ 2) * d2 := by
      rw [hd2]
      ring
    rw [this, hl2]
    linarith
  · simp only [pw, vtx]
    rw [← hD, ← hd2, ← hτd, ← hl, hb1, hb2]
    have : (a.1 + τ * D.1 - l * D.2 - (a.1 + D.1)) ^ 2 +
        (a.2 + τ * D.2 + l * D.1 - (a.2 + D.2)) ^ 2 = ((τ - 1) ^ 2 + l ^ 2) * d2 := by
      rw [hd2]
      ring
    rw [this, hl2]
    nlinarith

/-- The point of the circle `(a, r)` in the direction `w ≠ 0`. -/
def spt (a : Pt) (r : ℝ) (w : Pt) : Pt :=
  (a.1 + r / Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * w.1, a.2 + r / Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * w.2)

theorem pw_spt {a w : Pt} (r : ℝ) (hw : 0 < w.1 ^ 2 + w.2 ^ 2) : pw a r (spt a r w) = 0 := by
  have hs := Real.sq_sqrt hw.le
  have hp := Real.sqrt_pos.2 hw
  simp only [pw, spt]
  have : (a.1 + r / Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * w.1 - a.1) ^ 2 +
      (a.2 + r / Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * w.2 - a.2) ^ 2 =
      r ^ 2 / (Real.sqrt (w.1 ^ 2 + w.2 ^ 2)) ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
    field_simp
    ring
  rw [this, hs]
  field_simp
  ring

/-! ## Empty intersections -/

/-- **Emptiness certificate**: weights `λ i ≥ 0` with `Λ t > |s|²` (`Λ = ∑ λ i`,
`s = ∑ λ i a i`, `t = ∑ λ i (|a i|² - r i²)`) show that the disks have no common point. -/
theorem inter_empty {m : ℕ} (a : Fin m → Pt) (r : Fin m → ℝ) (lam : Fin m → ℝ)
    (hl : ∀ i, 0 ≤ lam i)
    (h : (∑ i, lam i * (a i).1) ^ 2 + (∑ i, lam i * (a i).2) ^ 2 <
      (∑ i, lam i) * ∑ i, lam i * ((a i).1 ^ 2 + (a i).2 ^ 2 - r i ^ 2)) (x : Pt)
    (hx : ∀ i, x ∈ cdisk (a i) (r i)) : False := by
  have hsum : ∑ i, lam i * pw (a i) (r i) x ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (pw_nonpos_of_mem (hx i))
  have e0 : ∑ i, lam i * pw (a i) (r i) x = ∑ i, lam i * (x.1 ^ 2 + x.2 ^ 2) -
      ∑ i, 2 * (x.1 * (lam i * (a i).1) + x.2 * (lam i * (a i).2)) +
      ∑ i, lam i * ((a i).1 ^ 2 + (a i).2 ^ 2 - r i ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [pw]; ring
  have e : ∑ i, lam i * pw (a i) (r i) x = (∑ i, lam i) * (x.1 ^ 2 + x.2 ^ 2) -
      2 * (x.1 * ∑ i, lam i * (a i).1 + x.2 * ∑ i, lam i * (a i).2) +
      ∑ i, lam i * ((a i).1 ^ 2 + (a i).2 ^ 2 - r i ^ 2) := by
    rw [e0, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  set L := ∑ i, lam i
  set s1 := ∑ i, lam i * (a i).1
  set s2 := ∑ i, lam i * (a i).2
  set t := ∑ i, lam i * ((a i).1 ^ 2 + (a i).2 ^ 2 - r i ^ 2)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hl i
  have key : L * (L * (x.1 ^ 2 + x.2 ^ 2) - 2 * (x.1 * s1 + x.2 * s2) + t) =
      (L * x.1 - s1) ^ 2 + (L * x.2 - s2) ^ 2 + (L * t - s1 ^ 2 - s2 ^ 2) := by ring
  rw [e] at hsum
  have h1 : L * (L * (x.1 ^ 2 + x.2 ^ 2) - 2 * (x.1 * s1 + x.2 * s2) + t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hL hsum
  nlinarith [sq_nonneg (L * x.1 - s1), sq_nonneg (L * x.2 - s2)]

end

end WP_N8b

end TSPConstant
