/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.RingIn
import TSPConstant.Cert.T2Sound.Vertex
import TSPConstant.Cert.T2RingSound.Fast
import TSPCheck.Lower.T2Ring.Code

/-!
# The ring term of the check of `T₂`

Helper module of WP-N12a for Proposition 8.12 (vii) (`prop:cells2`, paper:1510-1555): the
soundness of the new pieces of `TSPCheck/Lower/T2Ring/Code.lean` for every model
`DirArithModel`.

* `angleLo_sound`, `omegaLoAt_sound`: the lower bound `ω̲_v` of the interior angle at `v` over
  the cell (the angle at the centre minus the margins of `TriCell.geoAt`, paper:4236-4243);
* `posPartHi_sound`, `ringInLo_sound`: the rounded bound of Lemma 8.11;
* `ringInK_sound`: the ring term `Λ̲^ring_j` of a strip is a positive lower bound of the area of
  the ring `s_j < |q - v_e| ≤ s_{j-1}` inside `B(v_k, μ_k)` and outside `B(v_f, b_j)`, the area of
  the condition `T2Data.Admissible.strip_ok` (Proposition 8.12, proof of (vii), with
  `RingIn.area_ge_of_le`).
-/

open MeasureTheory Set InnerProductGeometry

namespace TSPConstant

open BHHBounds (Pt euclidDist)
open TSPCheck DirArithModel

namespace WP_N12a

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-! ## Half-angles and angles from below -/

/-- **`angleLo` bounds the angle from below** between two complex vectors from enclosures of
their coordinates. -/
theorem angleLo_sound {a1 a2 b1 b2 : Ival α} {x y : ℂ} (h1 : Encl a1 x.re) (h2 : Encl a2 x.im)
    (h3 : Encl b1 y.re) (h4 : Encl b2 y.im) :
    Elem.Lo (T2Ring.angleLo a1 a2 b1 b2) (angle x y) := by
  have hc := ((h1.mul h3).add (h2.mul h4)).div
    ((h1.sqr.add h2.sqr).sqrt.mul (h3.sqr.add h4.sqr).sqrt)
  have hc' : Encl _ (inner ℝ x y / (‖x‖ * ‖y‖)) :=
    hc.congr (by rw [WP_N3b.inner_eq, WP_N3b.norm_eq_sqrt, WP_N3b.norm_eq_sqrt])
  unfold T2Ring.angleLo
  exact acosLoT_sound (Elem.lo_hi_of_encl hc').2

/-- **The lower angle bound of a cell** (Proposition 8.12 (vii), the angle `ω̲_e`): for every `z`
within `δ` of `ẑ`, `omegaLoAt cd v` is a lower bound of the angle of the triangle
`(0, 0), (1, 0), z` at the vertex `v`. -/
theorem omegaLoAt_sound (cd : TriCell.Cell α) {z : Pt}
    (hz : euclidDist z (vl cd.zx, vl cd.zy) ≤ vl cd.delta) (v : Fin 3) :
    Elem.Lo (T2Ring.omegaLoAt cd v) (triAngle z v) := by
  have ho : Encl (Ival.zero : Ival α) 0 := Encl.zero
  have he : Encl (Ival.one : Ival α) 1 := Encl.one
  set c := ptC (vl cd.zx, vl cd.zy) with hcdef
  set w := ptC z with hwdef
  have hwc : ‖w - c‖ ≤ vl cd.delta := by rwa [hwdef, hcdef, WP_N3b.norm_ptC_sub]
  have hpx : Encl (Ival.point cd.zx) c.re := Encl.point cd.zx
  have hpy : Encl (Ival.point cd.zy) c.im := Encl.point cd.zy
  have hd0 : Encl (TriCell.distIv cd.zx cd.zy Ival.zero Ival.zero) ‖c‖ := by
    have := TriCell.distIv_sound cd.zx cd.zy (p := ((0 : ℝ), (0 : ℝ))) ho ho
    rwa [← WP_N3b.norm_ptC_sub, WP_N3b.ptC_zero, sub_zero] at this
  have hd1 : Encl (TriCell.distIv cd.zx cd.zy Ival.one Ival.zero) ‖c - 1‖ := by
    have := TriCell.distIv_sound cd.zx cd.zy (p := ((1 : ℝ), (0 : ℝ))) he ho
    rwa [← WP_N3b.norm_ptC_sub, WP_N3b.ptC_one] at this
  have hm0 : Elem.Hi (TriCell.marginHi cd.delta (TriCell.distIv cd.zx cd.zy Ival.zero Ival.zero))
      (angle c w) := TriCell.marginHi_sound hd0 hwc
  have hm1 : Elem.Hi (TriCell.marginHi cd.delta (TriCell.distIv cd.zx cd.zy Ival.one Ival.zero))
      (angle (c - 1) (w - 1)) :=
    TriCell.marginHi_sound hd1 (by rwa [sub_sub_sub_cancel_right])
  have h0 : ∀ x : ℝ, 0 ≤ x → Elem.Lo (Elem.zLo : α × Bool) x := fun x hx => Elem.lo_zLo hx
  rcases v with ⟨_ | _ | _ | n, hv⟩
  · -- the vertex `(0, 0)`
    have hb0 : Elem.Lo (T2Ring.angleLo Ival.one Ival.zero (Ival.point cd.zx)
        (Ival.point cd.zy)) (angle 1 c) :=
      angleLo_sound (by simpa using he) (by simpa using ho) hpx hpy
    have t0 : angle 1 c - angle c w ≤ triAngle z ⟨0, hv⟩ := by
      have e : triAngle z ⟨0, hv⟩ = angle 1 w := WP_N3b.triAngle_zero z
      have := angle_le_angle_add_angle 1 w c
      rw [angle_comm w c] at this
      linarith
    simp only [T2Ring.omegaLoAt, ↓reduceIte]
    exact Elem.lo_max ((Elem.lo_sub hb0 hm0).mono t0) (h0 _ (angle_nonneg _ _))
  · -- the vertex `(1, 0)`: the bound `0`
    simp only [T2Ring.omegaLoAt]
    exact h0 _ (angle_nonneg _ _)
  · -- the vertex `z`
    have hb2 : Elem.Lo (T2Ring.angleLo (Ival.point cd.zx).neg (Ival.point cd.zy).neg
        (Ival.one.sub (Ival.point cd.zx)) (Ival.point cd.zy).neg) (angle (-c) (1 - c)) :=
      angleLo_sound (by simpa using hpx.neg) (by simpa using hpy.neg)
        (by simpa using he.sub hpx) (by simpa using hpy.neg)
    have t2 : angle (-c) (1 - c) - angle c w - angle (c - 1) (w - 1) ≤ triAngle z ⟨2, hv⟩ := by
      have e : triAngle z ⟨2, hv⟩ = angle (-w) (1 - w) := WP_N3b.triAngle_two z
      have h1 := angle_le_angle_add_angle (-c) (-w) (1 - c)
      have h2 := angle_le_angle_add_angle (-w) (1 - w) (1 - c)
      have e1 : angle (-c) (-w) = angle c w := angle_neg_neg c w
      have e2 : angle (1 - w) (1 - c) = angle (c - 1) (w - 1) := by
        rw [← neg_sub c 1, ← neg_sub w 1, angle_neg_neg, angle_comm]
      linarith
    simp only [T2Ring.omegaLoAt]
    exact Elem.lo_max ((Elem.lo_sub (Elem.lo_sub hb2 hm0) hm1).mono t2)
      (h0 _ (angle_nonneg _ _))
  · omega

/-! ## The bound of Lemma 8.11 -/

/-- The upper bound of `max 0 x`. -/
theorem posPartHi_sound {t : α × Bool} {x : ℝ} (ht : Elem.Hi t x) :
    Elem.Hi (T2Ring.posPartHi t) (max 0 x) := by
  unfold T2Ring.posPartHi
  split_ifs with h1 h2
  · intro hf
    simp only [Elem.withFlag, Bool.and_eq_true] at hf
    have hx := (ht hf.1).2
    have hneg := (Elem.nonpos_spec h1).2
    have := (Elem.hi_zHi (α := α) (le_refl (0 : ℝ))) hf.2
    rw [max_eq_left (by linarith)]
    exact this
  · intro hf
    have hx := ht hf
    have hnn := (Elem.nonneg_spec h2).2
    exact ⟨hx.1, max_le hnn hx.2⟩
  · intro hf
    simp at hf

omit [DirArithModel α] in
/-- The flags of the entries of `ringInLo`. -/
theorem ringInLo_flags {s s' : α} {pa pb wl wh : α × Bool}
    (h : (T2Ring.ringInLo s s' pa pb wl wh).2 = true) :
    pa.2 = true ∧ pb.2 = true ∧ wl.2 = true ∧ wh.2 = true := by
  simp only [T2Ring.ringInLo, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2⟩

/-- **The rounded bound of Lemma 8.11**: if the flag of `ringInLo s s' pa pb wl wh` is set, its
value is positive and at most `½ (s'² - s²)` times the bracket of Lemma 8.11 at the values of
`pa`, `pb`, `wl`, `wh`, and the four flags are set. -/
theorem ringInLo_sound (s s' : α) (pa pb wl wh : α × Bool) (hs : 0 ≤ vl s)
    (hss : vl s ≤ vl s') (h : (T2Ring.ringInLo s s' pa pb wl wh).2 = true) :
    0 < vl (T2Ring.ringInLo s s' pa pb wl wh).1 ∧
      vl (T2Ring.ringInLo s s' pa pb wl wh).1 ≤ (vl s' ^ 2 - vl s ^ 2) / 2 *
        RingIn.bracket (vl pa.1) (vl pb.1) (vl wl.1) (vl wh.1) ∧
      pa.2 = true ∧ pb.2 = true ∧ wl.2 = true ∧ wh.2 = true := by
  have hab : Elem.Hi (Elem.addHi (Elem.chk pa.1) (Elem.chk pb.1)) (vl pa.1 + vl pb.1) :=
    Elem.hi_add (Elem.hi_chk _) (Elem.hi_chk _)
  have h2pi : Elem.Lo (Elem.addLo Elem.piLo Elem.piLo : α × Bool) (2 * Real.pi) :=
    (Elem.lo_add Elem.piLo_sound Elem.piLo_sound).mono (by linarith)
  have ht1 := posPartHi_sound (Elem.hi_sub hab (Elem.lo_chk wl.1))
  have ht2 := posPartHi_sound (Elem.hi_sub (Elem.hi_add hab (Elem.hi_chk wh.1)) h2pi)
  have hang := Elem.lo_sub (Elem.lo_sub (Elem.lo_add (Elem.lo_chk pa.1) (Elem.lo_chk pa.1)) ht1)
    ht2
  have hhalf : Elem.Lo (Elem.cDn 1 1 : α × Bool) (1 / 2) := (Elem.lo_cDn 1 1).mono (by norm_num)
  have hsq := Elem.lo_sub (Elem.lo_mul (Elem.lo_chk s') (Elem.lo_chk s') (hs.trans hss)
    (hs.trans hss)) (Elem.hi_mul (Elem.hi_chk s) (Elem.hi_chk s) hs hs)
  have hds : 0 ≤ vl s' * vl s' - vl s * vl s := by nlinarith
  have hpre := Elem.lo_mul hhalf hsq (by norm_num) hds
  simp only [T2Ring.ringInLo, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨hpa, hpb⟩, hwl⟩, hwh⟩, hang2⟩, hangp⟩, hr2⟩, hrp⟩ := h
  have hbr : 0 < vl pa.1 + vl pa.1 - max 0 (vl pa.1 + vl pb.1 - vl wl.1) -
      max 0 (vl pa.1 + vl pb.1 + vl wh.1 - 2 * Real.pi) :=
    (Elem.pos_spec hangp).2.trans_le (hang hang2).2
  have hr := (Elem.lo_mul hpre hang (by positivity) hbr.le) hr2
  refine ⟨(Elem.pos_spec hrp).2, hr.2.trans (le_of_eq ?_), hpa, hpb, hwl, hwh⟩
  unfold RingIn.bracket
  ring

/-! ## The ring term of a strip -/

/-- **The ring term of a strip** (Proposition 8.12 (vii), Lemma 8.11 at `v_e`): if the flag of
`ringInK` is set, its value is positive and at most the area of the ring `s < |q - v_e| ≤ sp`
inside `B(v_k, μ_k)` and outside `B(v_f, b)`, for every point `z` of the cell, when
`μ̲_k ≤ μ_k`, `λ_ef ≤ b`, `s ≤ sp` and `wl` is a lower bound of the angle at `v_e`. -/
theorem ringInK_sound {cd : TriCell.Cell α} {z : Pt} (hg : WP_N5.GeoOK cd z) (k : Fin 3)
    (s sp mlo b : α) (hmlo : vl mlo ≤ longSide z k) (hb : side z (nearV k) (farV k) ≤ vl b)
    (hss : vl s ≤ vl sp) {wl : α × Bool} (hwl : Elem.Lo wl (triAngle z (nearV k)))
    (h : (T2Ring.ringInK cd.geo k s sp mlo (T2Ring.psiFD cd.geo k s b) wl).2 = true) :
    0 < vl (T2Ring.ringInK cd.geo k s sp mlo (T2Ring.psiFD cd.geo k s b) wl).1 ∧
      vl (T2Ring.ringInK cd.geo k s sp mlo (T2Ring.psiFD cd.geo k s b) wl).1 ≤
        area ((annulus (triV z (nearV k)) (vl s) (vl sp) ∩ cdisk (triV z k) (longSide z k)) \
          cdisk (triV z (farV k)) (vl b)) := by
  unfold T2Ring.ringInK at h ⊢
  by_cases hm : Elem.nonneg mlo = true
  swap
  · simp [hm] at h
  simp only [hm, ↓reduceIte] at h ⊢
  set pk := T2Ring.psiLoD sp mlo (T2.sideEK cd.geo k) with hpk
  set pf := T2Ring.psiFD cd.geo k s b with hpf
  set om := T.omegaAt cd.geo (T2.nearI k) with hom
  -- the half-angle `ψ̄(s; λ_ef, b)`
  have hEF : Encl (T.sideOpp cd.geo k) (euclidDist (triV z (farV k)) (triV z (nearV k))) :=
    (WP_N5.sideOpp_encl hg k).congr (by rw [WP_N6.dist_triV, WP_N6.side_ef])
  obtain ⟨hpfH, hpfP⟩ := psiHiD_sound s b hEF
  -- the half-angle `ψ(sp; λ_ek, μ̲_k)` from below
  have hEK : Encl (T2.sideEK cd.geo k) (euclidDist (triV z k) (triV z (nearV k))) :=
    (WP_N6.sideEK_encl hg k).congr (by rw [WP_N6.dist_triV])
  obtain ⟨hpkL, hpkP⟩ := psiLoD_sound sp mlo hEK
  have hfl := ringInLo_flags h
  obtain ⟨hs0, hlef, -⟩ := hpfP hfl.2.1
  obtain ⟨hr0, hrle, hpk2, hpf2, hwl2, hom2⟩ := ringInLo_sound s sp pk pf wl om hs0.le hss h
  obtain ⟨hsp0, hlek, -⟩ := hpkP hpk2
  -- the entries of Lemma 8.11
  have hA : vl pk.1 ≤ ringPsi (vl sp) (euclidDist (triV z k) (triV z (nearV k)))
      (longSide z k) :=
    ((hpkL hpk2).2).trans (RingIn.ringPsi_le_of_le hsp0 hlek (Elem.nonneg_spec hm).2 hmlo)
  have hB : ringPsi (vl s) (euclidDist (triV z (farV k)) (triV z (nearV k))) (vl b) ≤ vl pf.1 :=
    (hpfH hpf2).2
  have hW1 : vl wl.1 ≤ vAngle (triV z (nearV k)) (triV z (farV k)) (triV z k) := by
    rw [vAngle_near]
    exact (hwl hwl2).2
  have hW2 : vAngle (triV z (nearV k)) (triV z (farV k)) (triV z k) ≤ vl om.1 := by
    rw [vAngle_near, ← WP_N6.nearI_eq]
    exact (WP_N5.omegaAt_hi hg (T2.nearI k) hom2).2
  have hbf : euclidDist (triV z (farV k)) (triV z (nearV k)) ≤ vl b := by
    rw [WP_N6.dist_triV]
    exact hb
  have hbk : euclidDist (triV z k) (triV z (nearV k)) ≤ longSide z k := by
    rw [WP_N6.dist_triV]
    exact WP_N6.side_ek_le_long_k z k
  have harea := RingIn.area_ge_of_le hs0 hss hlef hlek hbf hbk hA hB hW1 hW2
  refine ⟨hr0, hrle.trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) ?_).trans harea)⟩
  nlinarith

end WP_N12a

end TSPConstant
