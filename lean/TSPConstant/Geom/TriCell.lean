/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.TriCell.Basic
import TSPConstant.Num.ElemSound
import TSPCheck.Geom.TriCell

/-!
# Cell geometry of triangles

Owned by WP-N3 (BLUEPRINT.md Sections 4.2 and 5.6), written by its second part WP-N3b: the
soundness of the cell geometry of `TSPCheck/Geom/TriCell.lean` for every model
`TSPConstant.DirArithModel` of a `TSPCheck.DirArith` instance, the facts (i) and (iii) of
Proposition 6.7 (`prop:Tcells`, paper:961-1000) that WP-N5 needs: the squares lie in `D`, the
sides `λ₁₃ = |z|`, `λ₂₃ = |z - (1, 0)|` lie in `|ẑ - p| ± δ`, and the angles of the triangle
`(0, 0), (1, 0), z` are at most `ω̄_i` (Appendix A, paragraph "Angle bounds", paper:4236-4243).
The real side (`ptC`, `vAngle`, `triAngle`, `angle_le_arcsin`) is the helper module
`TSPConstant/Geom/TriCell/Basic.lean`.

Main results (namespace `TSPConstant.TriCell`; `Encl` is WP-N1's enclosure, `Lo`, `Hi` are
WP-N2a's one-sided bounds):

* `sqInD_sound : sqInD i j k = true → sqr (i/2^k) (j/2^k) (1/2^k) ⊆ shapeD`;
* `radius_sound`: every point of the square is within `radius` of the machine point `ẑ`;
* `sideIv_sound`, `distIv_sound`: the side enclosures;
* `angleHi_sound`, `marginHi_sound`: angle bounds of vectors and of the change of a direction;
* `geoAt_sound`: the cell geometry for every `z` within `δ` of `ẑ`;
* `cell_sound`: everything for the grid square `(i, j)` of side `2^-k`.
-/

open MeasureTheory Set InnerProductGeometry

namespace TSPConstant

open BHHBounds (Pt euclidDist sqDist)

namespace TriCell

open TSPCheck TSPCheck.TriCell DirArithModel WP_N3b Elem

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **A square that passes `sqInD` lies in `D`** (paper:965-966). -/
theorem sqInD_sound {i j : ℤ} {k : ℕ} (h : sqInD i j k = true) :
    sqr ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k) (1 / 2 ^ k) ⊆ shapeD := by
  simp only [sqInD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj, hi⟩, hc⟩ := h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hjR : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hiR : 2 * ((i : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast hi
  have hcR : ((2 : ℝ) ^ k - i) ^ 2 + ((j : ℝ) + 1) ^ 2 ≤ (2 ^ k) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).2 hc
    push_cast at this
    rw [← pow_mul, mul_comm k 2]
    linarith [this]
  intro z hz
  simp only [sqr, mem_prod, mem_Ico] at hz
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hz
  have hx2' : z.1 * 2 ^ k < i + 1 := by
    rw [← add_div, lt_div_iff₀ hk] at hx2
    linarith
  have hx1' : (i : ℝ) ≤ z.1 * 2 ^ k := by rwa [div_le_iff₀ hk] at hx1
  have hy1' : (j : ℝ) ≤ z.2 * 2 ^ k := by rwa [div_le_iff₀ hk] at hy1
  have hy2' : z.2 * 2 ^ k < j + 1 := by
    rw [← add_div, lt_div_iff₀ hk] at hy2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ z.2 * 2 ^ k := hjR.trans hy1'
    exact nonneg_of_mul_nonneg_left this hk
  · nlinarith
  · have h1 : 0 ≤ (1 - z.1) * 2 ^ k := by nlinarith
    have h2 : (1 - z.1) * 2 ^ k ≤ 2 ^ k - i := by nlinarith
    have h3 : 0 ≤ z.2 * 2 ^ k := hjR.trans hy1'
    have h4 : ((1 - z.1) * 2 ^ k) ^ 2 + (z.2 * 2 ^ k) ^ 2 ≤ (2 ^ k) ^ 2 := by
      nlinarith [mul_le_mul h2 h2 h1 (h1.trans h2), mul_le_mul hy2'.le hy2'.le h3 (h3.trans
        hy2'.le)]
    have h5 : ((1 - z.1) ^ 2 + z.2 ^ 2) * (2 ^ k) ^ 2 ≤ 1 * (2 ^ k) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h5 (by positivity)


/-- **`radius` bounds the distance from the centre** (the `δ = h/√2` of Proposition 6.7, here for
any machine centre): every point of the square is within `δ` of `ẑ`. -/
theorem radius_sound (i j : ℤ) (k : ℕ) (zx zy : α) (h : (radius i j k zx zy).2 = true) {z : Pt}
    (hz : z ∈ sqr ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k) (1 / 2 ^ k)) :
    euclidDist z (val zx, val zy) ≤ val (radius i j k zx zy).1 := by
  have hsp : ∀ (m : ℤ) (c : α), Encl (spanIv m k c)
      (max |(m : ℝ) / 2 ^ k - val c| |((m + 1 : ℤ) : ℝ) / 2 ^ k - val c|) := fun m c =>
    (((Encl.ofDyadic m k).sub (Encl.point c)).abs).max
      (((Encl.ofDyadic (m + 1) k).sub (Encl.point c)).abs)
  have hd := ((hsp i zx).sqr.add (hsp j zy).sqr).sqrt
  simp only [sqr, mem_prod, mem_Ico] at hz
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := hz
  have e1 : ∀ m : ℤ, (m : ℝ) / 2 ^ k + 1 / 2 ^ k = ((m + 1 : ℤ) : ℝ) / 2 ^ k := fun m => by
    push_cast
    ring
  rw [e1] at hx2 hy2
  have hx := abs_sub_le_max hx1 hx2.le (c := val zx)
  have hy := abs_sub_le_max hy1 hy2.le (c := val zy)
  refine le_trans ?_ (hd.le_hi h)
  unfold euclidDist sqDist
  apply Real.sqrt_le_sqrt
  have := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
  have := sq_le_sq' (neg_le_of_abs_le hy) (le_of_abs_le hy)
  dsimp only
  linarith

/-- `distIv` encloses the distance from the machine point `ẑ` to `p`. -/
theorem distIv_sound (zx zy : α) {px py : Ival α} {p : Pt} (hpx : Encl px p.1)
    (hpy : Encl py p.2) : Encl (distIv zx zy px py) (euclidDist (val zx, val zy) p) :=
  (((Encl.point zx).sub hpx).sqr.add ((Encl.point zy).sub hpy).sqr).sqrt

/-- **`sideIv` encloses `|z - p|`** for every `z` with `|z - ẑ| ≤ δ`. -/
theorem sideIv_sound {zx zy δ : α} {px py : Ival α} {p z : Pt} (hpx : Encl px p.1)
    (hpy : Encl py p.2) (hz : euclidDist z (val zx, val zy) ≤ val δ) :
    Encl (sideIv zx zy δ px py) (euclidDist z p) := by
  have hsym : Encl (Ival.mkChk (DirArith.neg δ) δ true)
      (euclidDist z p - euclidDist (val zx, val zy) p) := by
    refine Encl.mkChk fun _ _ hfin => ?_
    have hn := (val_neg δ hfin).2
    have hab := abs_euclidDist_sub_le z (val zx, val zy) p
    rw [hn]
    constructor <;> linarith [neg_abs_le (euclidDist z p - euclidDist (val zx, val zy) p),
      le_abs_self (euclidDist z p - euclidDist (val zx, val zy) p)]
  exact ((distIv_sound zx zy hpx hpy).add hsym).congr (by ring)

/-- **`angleHi` bounds the angle** between two complex vectors from enclosures of their
coordinates. -/
theorem angleHi_sound {a1 a2 b1 b2 : Ival α} {x y : ℂ} (h1 : Encl a1 x.re) (h2 : Encl a2 x.im)
    (h3 : Encl b1 y.re) (h4 : Encl b2 y.im) : Hi (angleHi a1 a2 b1 b2) (angle x y) := by
  have hc := ((h1.mul h3).add (h2.mul h4)).div
    ((h1.sqr.add h2.sqr).sqrt.mul (h3.sqr.add h4.sqr).sqrt)
  have hc' : Encl _ (inner ℝ x y / (‖x‖ * ‖y‖)) :=
    hc.congr (by rw [inner_eq, norm_eq_sqrt, norm_eq_sqrt])
  exact hi_min (acosHi_sound (lo_hi_of_encl hc').1) (piHi_sound.mono (angle_le_pi x y))

/-- **`marginHi` bounds the change of direction** from a point `p` with `|ẑ - p| = ‖c‖` when `z`
moves within `δ` of `ẑ`: `angle c w ≤ marginHi δ d` for `|w - c| ≤ δ`. -/
theorem marginHi_sound {δ : α} {d : Ival α} {c w : ℂ} (hd : Encl d ‖c‖)
    (hw : ‖w - c‖ ≤ val δ) : Hi (marginHi δ d) (angle c w) := by
  unfold marginHi
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨hp, hn⟩, hl⟩ := hcond
    have hr := (Encl.point δ).div hd
    have hc0 : 0 < ‖c‖ := hd.pos_of_certPos hp
    have hr0 : 0 ≤ val δ / ‖c‖ := hr.nonneg_of_certNonneg hn
    have hr1 := hr.le_of_certLe hl
    have hfin : DirArith.isFin (DirArith.ofDyadicDn (α := α) 1 1) = true := by
      simp only [Ival.certLe, DirArith.leFin, Bool.and_eq_true] at hl
      exact hl.2.1.2
    have hhalf := ofDyadicDn_le (α := α) 1 1 hfin
    have hδ : val δ ≤ ‖c‖ := by
      have : val δ / ‖c‖ ≤ 1 := by norm_num at hhalf; linarith
      rwa [div_le_one hc0] at this
    exact (asinHiLin_sound (lo_hi_of_encl hr).2 hr0).mono (angle_le_arcsin hc0 hw hδ)
  · intro h
    exact absurd h (by simp)

/-- **Soundness of the cell geometry** (Proposition 6.7 (i), (iii); paper:965-967, :4236-4243):
for every `z` within `δ` of `ẑ = (zx, zy)`, `l02` and `l12` enclose the sides `|z|` and
`|z - (1, 0)|`, and `(om0, ok)`, `(om1, ok)`, `(om2, ok)` are upper bounds (in the sense of
WP-N2a's `Hi`) of the angles of the triangle `(0, 0), (1, 0), z` at its three vertices. -/
theorem geoAt_sound (zx zy δ : α) {z : Pt} (hz : euclidDist z (val zx, val zy) ≤ val δ) :
    Encl (geoAt zx zy δ).l02 (side z 0 2) ∧ Encl (geoAt zx zy δ).l12 (side z 1 2) ∧
      Hi ((geoAt zx zy δ).om0, (geoAt zx zy δ).ok) (triAngle z 0) ∧
      Hi ((geoAt zx zy δ).om1, (geoAt zx zy δ).ok) (triAngle z 1) ∧
      Hi ((geoAt zx zy δ).om2, (geoAt zx zy δ).ok) (triAngle z 2) := by
  have ho : Encl (Ival.zero : Ival α) 0 := Encl.zero
  have he : Encl (Ival.one : Ival α) 1 := Encl.one
  set c := ptC (val zx, val zy) with hcdef
  set w := ptC z with hwdef
  have hwc : ‖w - c‖ ≤ val δ := by rwa [hwdef, hcdef, norm_ptC_sub]
  have hpx : Encl (Ival.point zx) c.re := Encl.point zx
  have hpy : Encl (Ival.point zy) c.im := Encl.point zy
  have hd0 : Encl (distIv zx zy Ival.zero Ival.zero) ‖c‖ := by
    have := distIv_sound zx zy (p := ((0 : ℝ), (0 : ℝ))) ho ho
    rwa [← norm_ptC_sub, ptC_zero, sub_zero] at this
  have hd1 : Encl (distIv zx zy Ival.one Ival.zero) ‖c - 1‖ := by
    have := distIv_sound zx zy (p := ((1 : ℝ), (0 : ℝ))) he ho
    rwa [← norm_ptC_sub, ptC_one] at this
  refine ⟨?_, ?_, ?_⟩
  · change Encl (sideIv zx zy δ Ival.zero Ival.zero) (side z 0 2)
    have := sideIv_sound (z := z) (p := ((0 : ℝ), (0 : ℝ))) ho ho hz
    simpa [side, triV, BHHBounds.euclidDist_symm] using this
  · change Encl (sideIv zx zy δ Ival.one Ival.zero) (side z 1 2)
    have := sideIv_sound (z := z) (p := ((1 : ℝ), (0 : ℝ))) he ho hz
    simpa [side, triV, BHHBounds.euclidDist_symm] using this
  · have hm0 : Hi (marginHi δ (distIv zx zy Ival.zero Ival.zero)) (angle c w) :=
      marginHi_sound hd0 hwc
    have hm1 : Hi (marginHi δ (distIv zx zy Ival.one Ival.zero)) (angle (c - 1) (w - 1)) :=
      marginHi_sound hd1 (by rwa [sub_sub_sub_cancel_right])
    have hb0 : Hi (angleHi Ival.one Ival.zero (Ival.point zx) (Ival.point zy)) (angle 1 c) :=
      angleHi_sound (by simpa using he) (by simpa using ho) hpx hpy
    have hb1 : Hi (angleHi ((Ival.point zx).sub Ival.one) (Ival.point zy) Ival.one.neg Ival.zero)
        (angle (c - 1) (-1)) :=
      angleHi_sound (by simpa using hpx.sub he) (by simpa using hpy) (by simpa using he.neg)
        (by simpa using ho)
    have hb2 : Hi (angleHi (Ival.point zx).neg (Ival.point zy).neg (Ival.one.sub (Ival.point zx))
        (Ival.point zy).neg) (angle (-c) (1 - c)) :=
      angleHi_sound (by simpa using hpx.neg) (by simpa using hpy.neg) (by simpa using he.sub hpx)
        (by simpa using hpy.neg)
    have t0 : triAngle z 0 ≤ angle 1 c + angle c w := by
      rw [triAngle_zero]
      exact angle_le_angle_add_angle 1 c w
    have t1 : triAngle z 1 ≤ angle (c - 1) (-1) + angle (c - 1) (w - 1) := by
      rw [triAngle_one, angle_comm (c - 1) (w - 1), add_comm]
      exact angle_le_angle_add_angle (w - 1) (c - 1) (-1)
    have t2 : triAngle z 2 ≤ angle (-c) (1 - c) + angle c w + angle (c - 1) (w - 1) := by
      rw [triAngle_two]
      have h1 := angle_le_angle_add_angle (-w) (-c) (1 - w)
      have h2 := angle_le_angle_add_angle (-c) (1 - c) (1 - w)
      have e1 : angle (-w) (-c) = angle c w := by rw [angle_neg_neg, angle_comm]
      have e2 : angle (1 - c) (1 - w) = angle (c - 1) (w - 1) := by
        rw [← neg_sub c 1, ← neg_sub w 1, angle_neg_neg]
      linarith
    have H0 : Hi (minHi (addHi (angleHi Ival.one Ival.zero (Ival.point zx) (Ival.point zy))
        (marginHi δ (distIv zx zy Ival.zero Ival.zero))) piHi) (triAngle z 0) :=
      hi_min ((hi_add hb0 hm0).mono t0) (piHi_sound.mono (angle_le_pi _ _))
    have H1 : Hi (minHi (addHi (angleHi ((Ival.point zx).sub Ival.one) (Ival.point zy)
        Ival.one.neg Ival.zero) (marginHi δ (distIv zx zy Ival.one Ival.zero))) piHi)
        (triAngle z 1) :=
      hi_min ((hi_add hb1 hm1).mono t1) (piHi_sound.mono (angle_le_pi _ _))
    have H2 : Hi (minHi (addHi (addHi (angleHi (Ival.point zx).neg (Ival.point zy).neg
        (Ival.one.sub (Ival.point zx)) (Ival.point zy).neg)
        (marginHi δ (distIv zx zy Ival.zero Ival.zero)))
        (marginHi δ (distIv zx zy Ival.one Ival.zero))) piHi) (triAngle z 2) :=
      hi_min ((hi_add (hi_add hb2 hm0) hm1).mono t2) (piHi_sound.mono (angle_le_pi _ _))
    have hok' : ((minHi (addHi (angleHi Ival.one Ival.zero (Ival.point zx) (Ival.point zy))
        (marginHi δ (distIv zx zy Ival.zero Ival.zero))) piHi).2 &&
        (minHi (addHi (angleHi ((Ival.point zx).sub Ival.one) (Ival.point zy)
        Ival.one.neg Ival.zero) (marginHi δ (distIv zx zy Ival.one Ival.zero))) piHi).2 &&
        (minHi (addHi (addHi (angleHi (Ival.point zx).neg (Ival.point zy).neg
        (Ival.one.sub (Ival.point zx)) (Ival.point zy).neg)
        (marginHi δ (distIv zx zy Ival.zero Ival.zero)))
        (marginHi δ (distIv zx zy Ival.one Ival.zero))) piHi).2) = true → _ := fun h => h
    refine ⟨fun hok => ?_, fun hok => ?_, fun hok => ?_⟩ <;>
      have h3 := hok' hok <;> simp only [Bool.and_eq_true] at h3
    · exact H0 h3.1.1
    · exact H1 h3.1.2
    · exact H2 h3.2


/-- **Soundness of the cell of a grid square** (Proposition 6.7 (i), (iii)): if `(cell i j k).ok`
holds, the square `sqr (i/2^k) (j/2^k) (1/2^k)` lies in `D`, and every `z` in it is within `δ` of
`ẑ`, has its sides enclosed by `l02`, `l12` and its angles bounded by `(om0, ok)`, `(om1, ok)`,
`(om2, ok)` of the geometry. -/
theorem cell_sound (i j : ℤ) (k : ℕ) (h : (cell i j k : Cell α).ok = true) :
    sqr ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k) (1 / 2 ^ k) ⊆ shapeD ∧
      ∀ z ∈ sqr ((i : ℝ) / 2 ^ k) ((j : ℝ) / 2 ^ k) (1 / 2 ^ k),
        euclidDist z (val (cell i j k : Cell α).zx, val (cell i j k : Cell α).zy) ≤
          val (cell i j k : Cell α).delta ∧
        Encl (cell i j k : Cell α).geo.l02 (side z 0 2) ∧
        Encl (cell i j k : Cell α).geo.l12 (side z 1 2) ∧
        Hi ((cell i j k : Cell α).geo.om0, (cell i j k : Cell α).geo.ok) (triAngle z 0) ∧
        Hi ((cell i j k : Cell α).geo.om1, (cell i j k : Cell α).geo.ok) (triAngle z 1) ∧
        Hi ((cell i j k : Cell α).geo.om2, (cell i j k : Cell α).geo.ok) (triAngle z 2) := by
  have h' : (sqInD i j k && (radius i j k (centerC i k : α) (centerC j k)).2 &&
      (geoAt (centerC i k : α) (centerC j k)
        (radius i j k (centerC i k : α) (centerC j k)).1).ok) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨hD, hr⟩, hg⟩ := h'
  refine ⟨sqInD_sound hD, fun z hz => ?_⟩
  have hd := radius_sound i j k (centerC i k : α) (centerC j k) hr hz
  exact ⟨hd, geoAt_sound (centerC i k : α) (centerC j k)
    (radius i j k (centerC i k : α) (centerC j k)).1 hd⟩

/-- The sides of `triV z` are symmetric. -/
theorem side_comm (z : Pt) (i j : Fin 3) : side z i j = side z j i :=
  BHHBounds.euclidDist_symm _ _

/-- The side `λ₁₂` of `triV z` is `1`. -/
theorem side_zero_one (z : Pt) : side z 0 1 = 1 := by
  simp [side, triV, euclidDist, sqDist]

end TriCell

end TSPConstant
