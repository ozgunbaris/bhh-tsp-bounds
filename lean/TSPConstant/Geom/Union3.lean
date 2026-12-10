/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union3.Area
import TSPConstant.Geom.Union3.Cover
import TSPConstant.Geom.Lens
import TSPCheck.Geom.Union3

/-!
# Union of three disks

Owned by WP-N3 (BLUEPRINT.md Sections 4.2 and 5.6), written by its second part WP-N3b: the
soundness of `TSPCheck/Geom/Union3.lean` for every model `TSPConstant.DirArithModel` of a
`TSPCheck.DirArith` instance. The real facts are in the helper module
`TSPConstant/Geom/Union3/Area.lean`: inclusion and exclusion for three disks
(`area_union3_cdisk`), the closed form of a cap (`capArea_eq`) and the triangle-plus-caps bound of
the triple intersection (`area_inter3_le_triCaps`, BLUEPRINT.md Section 1.2, item 6), which
replace the Green formula of case (G) of Lemma A.2 (`lem:union`, paper:4141-4170) and need no
case hypothesis; and `TSPConstant/Geom/Union3/Cover.lean`: case (C) of Lemma A.2
(`cdisk_subset_of_caseC`, by the paper's arc and ray argument).

Main results (namespace `TSPConstant.Union3`; `Encl` is WP-N1's enclosure, `Lo`, `Hi` are WP-N2a's
one-sided bounds):

* `union3Hi_sound : Hi (union3Hi cx cy r1 r2 r3)
  (area (cdisk (0, 0) (val r1) ∪ cdisk (1, 0) (val r2) ∪ cdisk (val cx, val cy) (val r3)))`;
* `union3Hi_triV`: for every `z` within `δ` of `ẑ = (cx, cy)` and radii `R` with
  `R 0 ≤ val r1`, `R 1 ≤ val r2`, `R 2 + val δ ≤ val r3`,
  `Hi (union3Hi cx cy r1 r2 r3) (unionArea (triV z) R)`, the form that `TData.Admissible` asks
  for (`Uplus_ge` and the union bound of `strip_ok`; Proposition 6.7 (iv), (vi));
* the building blocks `distIv_sound`, `crossIv_sound`, `diskHi_sound`, `capHi_sound`,
  `lineDistIv_sound`, `triCapsAt_sound`, `triCapsHi_sound`, `union3HiIE_sound`, `phiLo_sound`,
  `angleLo_sound`, `caseC_sound`, `caseCHi_sound`.
-/

open MeasureTheory Set

namespace TSPConstant

open BHHBounds (Pt euclidDist sqDist)
open TSPCheck TSPCheck.Union3 DirArithModel Elem WP_N3b

namespace Union3

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `distIv` encloses the distance of two points. -/
theorem distIv_sound {px py qx qy : Ival α} {p q : Pt} (h1 : Encl px p.1) (h2 : Encl py p.2)
    (h3 : Encl qx q.1) (h4 : Encl qy q.2) : Encl (distIv px py qx qy) (euclidDist p q) :=
  ((h1.sub h3).sqr.add (h2.sub h4).sqr).sqrt

/-- `crossIv` encloses the cross product. -/
theorem crossIv_sound {a1 a2 b1 b2 : Ival α} {a b : Pt} (h1 : Encl a1 a.1) (h2 : Encl a2 a.2)
    (h3 : Encl b1 b.1) (h4 : Encl b2 b.2) : Encl (crossIv a1 a2 b1 b2) (cross2 a b) :=
  ((h1.mul h4).sub (h2.mul h3))

/-- `diskHi r` bounds the area of every disk of radius `val r`. -/
theorem diskHi_sound (r : α) (p : Pt) : Hi (diskHi r) (area (cdisk p (val r))) := by
  have h := Lens.piIv_sound.mul (Encl.point r).sqr
  exact ((lo_hi_of_encl h).2).mono (area_cdisk_le p (val r))

/-- **`capHi` bounds the cap** `capArea (val r) (val e)`. -/
theorem capHi_sound (r e : α) : Hi (capHi r e) (capArea (val r) (val e)) := by
  intro h
  simp only [capHi, Bool.and_eq_true] at h
  have hr := (Encl.point r).pos_of_certPos h.2
  have hv := ((Encl.point r).sqr.mul (Lens.acosIv_sound .hi ((Encl.point e).div
    (Encl.point r)))).sub ((Encl.point e).mul ((Encl.point r).sqr.sub (Encl.point e).sqr).sqrt)
  rw [capArea_eq hr]
  exact ⟨hv.fin_hi h.1, hv.le_hi h.1⟩

/-- `lineDistIv` encloses the signed distance from the line through two machine points. -/
theorem lineDistIv_sound (px py qx qy : α) {vx vy : Ival α} {v : Pt} (h1 : Encl vx v.1)
    (h2 : Encl vy v.2) :
    Encl (lineDistIv px py qx qy vx vy) (lineDist (val px, val py) (val qx, val qy) v) := by
  have hp1 := Encl.point px
  have hp2 := Encl.point py
  have hq1 := Encl.point qx
  have hq2 := Encl.point qy
  exact (crossIv_sound (a := ((val qx, val qy) - (val px, val py)))
    (b := (v - (val px, val py))) (hq1.sub hp1) (hq2.sub hp2) (h1.sub hp1) (h2.sub hp2)).div
    (distIv_sound (p := (val qx, val qy)) (q := (val px, val py)) hq1 hq2 hp1 hp2)

/-- **Soundness of triangle and caps at three machine points**. -/
theorem triCapsAt_sound (A B C : α × α) {p1x p1y p2x p2y p3x p3y : Ival α} {r1 r2 r3 : α}
    {p1 p2 p3 : Pt} (h1x : Encl p1x p1.1) (h1y : Encl p1y p1.2) (h2x : Encl p2x p2.1)
    (h2y : Encl p2y p2.2) (h3x : Encl p3x p3.1) (h3y : Encl p3y p3.2) :
    Hi (triCapsAt A B C p1x p1y r1 p2x p2y r2 p3x p3y r3)
      (area (cdisk p1 (val r1) ∩ cdisk p2 (val r2) ∩ cdisk p3 (val r3))) := by
  unfold triCapsAt
  dsimp only
  split_ifs with hD
  · set A' : Pt := (val A.1, val A.2)
    set B' : Pt := (val B.1, val B.2)
    set C' : Pt := (val C.1, val C.2)
    have hDe := crossIv_sound (a := B' - A') (b := C' - A')
      ((Encl.point B.1).sub (Encl.point A.1)) ((Encl.point B.2).sub (Encl.point A.2))
      ((Encl.point C.1).sub (Encl.point A.1)) ((Encl.point C.2).sub (Encl.point A.2))
    have hDpos : 0 < cross2 (B' - A') (C' - A') := hDe.pos_of_certPos hD
    have he1 := lineDistIv_sound B.1 B.2 C.1 C.2 h1x h1y
    have he2 := lineDistIv_sound C.1 C.2 A.1 A.2 h2x h2y
    have he3 := lineDistIv_sound A.1 A.2 B.1 B.2 h3x h3y
    have htri := (Encl.ofDyadic (α := α) 1 1).mul hDe
    have hbound := area_inter3_le_triCaps (v1 := p1) (v2 := p2) (v3 := p3) (r1 := val r1)
      (r2 := val r2) (r3 := val r3) hDpos
    intro hflag
    simp only [Bool.and_eq_true] at hflag
    obtain ⟨⟨⟨htot, hok1⟩, hok2⟩, hok3⟩ := hflag
    have c1 := (capHi_sound r1 (lineDistIv B.1 B.2 C.1 C.2 p1x p1y).lo).mono
      (capArea_mono le_rfl (he1.lo_le hok1))
    have c2 := (capHi_sound r2 (lineDistIv C.1 C.2 A.1 A.2 p2x p2y).lo).mono
      (capArea_mono le_rfl (he2.lo_le hok2))
    have c3 := (capHi_sound r3 (lineDistIv A.1 A.2 B.1 B.2 p3x p3y).lo).mono
      (capArea_mono le_rfl (he3.lo_le hok3))
    have ht := ((lo_hi_of_encl htri).2).mono (le_of_eq (show cross2 (B' - A') (C' - A') / 2 =
      ((1 : ℤ) : ℝ) / 2 ^ 1 * cross2 (B' - A') (C' - A') by push_cast; ring))
    obtain ⟨hf, hv⟩ := hi_add (hi_add (hi_add ht c1) c2) c3 htot
    exact ⟨hf, hbound.trans hv⟩
  · intro h
    exact absurd h (by simp)

/-- **Soundness of triangle and caps**: `triCapsHi` bounds the area of the triple intersection. -/
theorem triCapsHi_sound (cx cy r1 r2 r3 : α) :
    Hi (triCapsHi cx cy r1 r2 r3) (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∩
      cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∩ cdisk (val cx, val cy) (val r3))) := by
  have hcomm : cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∩ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∩
      cdisk (val cx, val cy) (val r3) = cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∩
      cdisk (val cx, val cy) (val r3) ∩ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  unfold triCapsHi
  dsimp only
  split_ifs with hg hf
  · rw [hcomm]
    exact triCapsAt_sound _ _ _ Encl.zero Encl.zero (Encl.point cx) (Encl.point cy) Encl.one
      Encl.zero
  · exact triCapsAt_sound _ _ _ Encl.zero Encl.zero Encl.one Encl.zero (Encl.point cx)
      (Encl.point cy)
  · intro h
    exact absurd h (by simp)

/-- **Soundness of the inclusion-and-exclusion bound**: `union3HiIE cx cy r1 r2 r3` bounds the area
of `B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)`. -/
theorem union3HiIE_sound (cx cy r1 r2 r3 : α) :
    Hi (union3HiIE cx cy r1 r2 r3) (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪ cdisk (val cx, val cy) (val r3))) := by
  set c : Pt := (val cx, val cy)
  have hd13 : Encl (distIv (Ival.point cx) (Ival.point cy) Ival.zero Ival.zero)
      (euclidDist ((0 : ℝ), (0 : ℝ)) c) := by
    rw [BHHBounds.euclidDist_symm]
    exact distIv_sound (Encl.point cx) (Encl.point cy) Encl.zero Encl.zero
  have hd23 : Encl (distIv (Ival.point cx) (Ival.point cy) Ival.one Ival.zero)
      (euclidDist ((1 : ℝ), (0 : ℝ)) c) := by
    rw [BHHBounds.euclidDist_symm]
    exact distIv_sound (Encl.point cx) (Encl.point cy) Encl.one Encl.zero
  have hd12 : euclidDist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by
    simp [euclidDist, sqDist]
  have h1 : Hi (cUp 1 0 : α × Bool) (euclidDist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))) :=
    (hi_cUp (α := α) 1 0).mono (by rw [hd12]; norm_num)
  have h1' : Lo (cDn 1 0 : α × Bool) (euclidDist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ))) :=
    (lo_cDn (α := α) 1 0).mono (by rw [hd12]; norm_num)
  have hS := hi_add (hi_add (diskHi_sound r1 ((0 : ℝ), (0 : ℝ))) (diskHi_sound r2
    ((1 : ℝ), (0 : ℝ)))) (diskHi_sound r3 c)
  have hL12 := Lens.lensLo_sound (lo_chk r1) (lo_chk r2) h1 (BHHBounds.euclidDist_nonneg _ _)
  have hL13 := Lens.lensLo_sound (lo_chk r1) (lo_chk r3) (lo_hi_of_encl hd13).2
    (BHHBounds.euclidDist_nonneg _ _)
  have hL23 := Lens.lensLo_sound (lo_chk r2) (lo_chk r3) (lo_hi_of_encl hd23).2
    (BHHBounds.euclidDist_nonneg _ _)
  obtain ⟨t12, t13, t23⟩ := area_inter3_le_lens ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) c
    (val r1) (val r2) (val r3)
  have hU12 := (Lens.lensHi_sound (hi_chk r1) (hi_chk r2) h1').mono t12
  have hU13 := (Lens.lensHi_sound (hi_chk r1) (hi_chk r3) (lo_hi_of_encl hd13).1).mono t13
  have hU23 := (Lens.lensHi_sound (hi_chk r2) (hi_chk r3) (lo_hi_of_encl hd23).1).mono t23
  have hU : Hi (if DirArith.le (Lens.lensLo (chk r1) (chk r2) (cUp 1 0)).1
        (Lens.lensLo (chk r1) (chk r3) ((distIv (Ival.point cx) (Ival.point cy) Ival.zero
          Ival.zero).hi, (distIv (Ival.point cx) (Ival.point cy) Ival.zero Ival.zero).ok)).1 &&
        DirArith.le (Lens.lensLo (chk r1) (chk r2) (cUp 1 0)).1
        (Lens.lensLo (chk r2) (chk r3) ((distIv (Ival.point cx) (Ival.point cy) Ival.one
          Ival.zero).hi, (distIv (Ival.point cx) (Ival.point cy) Ival.one Ival.zero).ok)).1 then
      Lens.lensHi (chk r1) (chk r2) (cDn 1 0)
      else if DirArith.le (Lens.lensLo (chk r1) (chk r3) ((distIv (Ival.point cx) (Ival.point cy)
          Ival.zero Ival.zero).hi, (distIv (Ival.point cx) (Ival.point cy) Ival.zero
          Ival.zero).ok)).1
        (Lens.lensLo (chk r2) (chk r3) ((distIv (Ival.point cx) (Ival.point cy) Ival.one
          Ival.zero).hi, (distIv (Ival.point cx) (Ival.point cy) Ival.one Ival.zero).ok)).1 then
        Lens.lensHi (chk r1) (chk r3) ((distIv (Ival.point cx) (Ival.point cy) Ival.zero
          Ival.zero).lo, (distIv (Ival.point cx) (Ival.point cy) Ival.zero Ival.zero).ok)
      else Lens.lensHi (chk r2) (chk r3) ((distIv (Ival.point cx) (Ival.point cy) Ival.one
          Ival.zero).lo, (distIv (Ival.point cx) (Ival.point cy) Ival.one Ival.zero).ok))
      (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∩ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∩
        cdisk c (val r3))) := by
    split_ifs
    · exact hU12
    · exact hU13
    · exact hU23
  have hT := hi_min hU (triCapsHi_sound cx cy r1 r2 r3)
  have hB := hi_add (hi_sub (hi_sub (hi_sub hS hL12) hL13) hL23) hT
  have hie := area_union3_cdisk ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) c (val r1) (val r2) (val r3)
  exact hi_min (hB.mono hie.le) (hS.mono (area_union3_le_sum _ _ _ _ _ _))

/-- **`phiLo` bounds the half-width of an arc from below**; its flag also gives `r > 0`, `ℓ > 0`
and that the cosine is at most `1`. -/
theorem phiLo_sound (r b : α) {l : Ival α} {ℓ : ℝ} (hl : Encl l ℓ) :
    Lo (phiLo r b l) (ringPsi (val r) ℓ (val b)) ∧
      ((phiLo r b l).2 = true → 0 < val r ∧ 0 < ℓ ∧
        (val r ^ 2 + ℓ ^ 2 - val b ^ 2) / (2 * val r * ℓ) ≤ 1) := by
  have hr := Encl.point (α := α) r
  have hc := ((hr.sqr.add hl.sqr).sub (Encl.point b).sqr).div ((hr.mul hl).add (hr.mul hl))
  have e : (val r ^ 2 + ℓ ^ 2 - val b ^ 2) / (val r * ℓ + val r * ℓ) =
      (val r ^ 2 + ℓ ^ 2 - val b ^ 2) / (2 * val r * ℓ) := by ring_nf
  rw [e] at hc
  constructor
  · intro h
    simp only [phiLo, Bool.and_eq_true] at h
    exact acosLo_sound (lo_hi_of_encl hc).2 h.1.1.1
  · intro h
    simp only [phiLo, Bool.and_eq_true] at h
    exact ⟨hr.pos_of_certPos h.1.2, hl.pos_of_certPos h.2, hc.le_of_certLe h.1.1.2 |>.trans
      (by
        have hf : DirArith.isFin (DirArith.ofDyadicDn (α := α) 1 0) = true := by
          have := h.1.1.2
          simp only [Ival.certLe, DirArith.leFin, Bool.and_eq_true] at this
          exact this.2.1.2
        have := ofDyadicDn_le (α := α) 1 0 hf
        norm_num at this
        exact this)⟩

/-- **`angleLo` bounds the angle between two vectors from below**. -/
theorem angleLo_sound {a1 a2 b1 b2 : Ival α} {x y : ℂ} (h1 : Encl a1 x.re) (h2 : Encl a2 x.im)
    (h3 : Encl b1 y.re) (h4 : Encl b2 y.im) :
    Lo (angleLo a1 a2 b1 b2) (InnerProductGeometry.angle x y) := by
  have hc := ((h1.mul h3).add (h2.mul h4)).div
    ((h1.sqr.add h2.sqr).sqrt.mul (h3.sqr.add h4.sqr).sqrt)
  have hc' : Encl _ (inner ℝ x y / (‖x‖ * ‖y‖)) :=
    hc.congr (by rw [inner_eq, norm_eq_sqrt, norm_eq_sqrt])
  exact acosLo_sound (lo_hi_of_encl hc').2

omit [DirArithModel α] in
/-- The flag of `addLo` contains the flags of its arguments. -/
theorem _root_.TSPConstant.WP_N3b.addLo_flag {a b : α × Bool}
    (h : (TSPCheck.Elem.addLo a b).2 = true) : a.2 = true ∧ b.2 = true := by
  unfold TSPCheck.Elem.addLo at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- **Soundness of case (C)**: `caseC` bounds the area of `B_i ∪ B_j ∪ B_k`. -/
theorem caseC_sound {vix viy vjx vjy vkx vky : Ival α} {ri rj rk : α} {vi vj vk : Pt}
    (h1 : Encl vix vi.1) (h2 : Encl viy vi.2) (h3 : Encl vjx vj.1) (h4 : Encl vjy vj.2)
    (h5 : Encl vkx vk.1) (h6 : Encl vky vk.2) :
    Hi (caseC vix viy vjx vjy vkx vky ri rj rk)
      (area (cdisk vi (val ri) ∪ cdisk vj (val rj) ∪ cdisk vk (val rk))) := by
  unfold caseC
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hs, ht⟩, hle⟩, hnj⟩, hnk⟩ := hc
    have hdj := distIv_sound h3 h4 h1 h2
    have hdk := distIv_sound h5 h6 h1 h2
    obtain ⟨pj, pj'⟩ := phiLo_sound ri rj hdj
    obtain ⟨pk, pk'⟩ := phiLo_sound ri rk hdk
    have hw := angleLo_sound (x := ptC vj - ptC vi) (y := ptC vk - ptC vi)
      (by simpa using h3.sub h1) (by simpa using h4.sub h2) (by simpa using h5.sub h1)
      (by simpa using h6.sub h2)
    have hsum := lo_add (lo_add pj pk) hw
    have htwo := hi_add (piHi_sound (α := α)) piHi_sound
    obtain ⟨_, hsv⟩ := hsum hs
    obtain ⟨_, htv⟩ := htwo ht
    have hlev := (leC_spec hle).2.2
    obtain ⟨hpjk, _⟩ := addLo_flag hs
    obtain ⟨hpj1, hpk1⟩ := addLo_flag hpjk
    obtain ⟨hr, hlj, hcj⟩ := pj' hpj1
    obtain ⟨_, hlk, hck⟩ := pk' hpk1
    have hC : 2 * Real.pi - vAngle vi vj vk ≤ ringPsi (val ri) (euclidDist vj vi) (val rj) +
        ringPsi (val ri) (euclidDist vk vi) (val rk) := by
      simp only [vAngle]
      linarith
    have hsub := cdisk_subset_of_caseC hr (nonneg_spec hnj).2 (nonneg_spec hnk).2 hlj hlk hcj
      hck hC
    have heq : cdisk vi (val ri) ∪ cdisk vj (val rj) ∪ cdisk vk (val rk) =
        cdisk vj (val rj) ∪ cdisk vk (val rk) := by
      rw [union_assoc]
      exact union_eq_right.2 hsub
    rw [heq, area_union2_cdisk vj vk (nonneg_spec hnj).2 (nonneg_spec hnk).2]
    exact Lens.unionHi_sound (hi_chk rj) (hi_chk rk) (lo_hi_of_encl (distIv_sound h3 h4 h5 h6)).2
      (nonneg_spec hnj).2 (nonneg_spec hnk).2 (BHHBounds.euclidDist_nonneg _ _)
  · intro h
    exact absurd h (by simp)

/-- **Soundness of case (C) for the union of `triV`-type disks**. -/
theorem caseCHi_sound (cx cy r1 r2 r3 : α) :
    Hi (caseCHi cx cy r1 r2 r3) (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪ cdisk (val cx, val cy) (val r3))) := by
  have e2 : cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪
      cdisk (val cx, val cy) (val r3) = cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪
      cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪ cdisk (val cx, val cy) (val r3) := by
    rw [union_comm (cdisk ((0 : ℝ), (0 : ℝ)) (val r1))]
  have e3 : cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪
      cdisk (val cx, val cy) (val r3) = cdisk (val cx, val cy) (val r3) ∪
      cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) := by
    rw [union_comm _ (cdisk (val cx, val cy) (val r3)), union_assoc]
  have hc1 := caseC_sound (ri := r1) (rj := r2) (rk := r3) (vi := ((0 : ℝ), (0 : ℝ)))
    (vj := ((1 : ℝ), (0 : ℝ))) (vk := (val cx, val cy)) Encl.zero Encl.zero Encl.one Encl.zero
    (Encl.point cx) (Encl.point cy)
  have hc2 := caseC_sound (ri := r2) (rj := r1) (rk := r3) (vi := ((1 : ℝ), (0 : ℝ)))
    (vj := ((0 : ℝ), (0 : ℝ))) (vk := (val cx, val cy)) Encl.one Encl.zero Encl.zero Encl.zero
    (Encl.point cx) (Encl.point cy)
  have hc3 := caseC_sound (ri := r3) (rj := r1) (rk := r2) (vi := (val cx, val cy))
    (vj := ((0 : ℝ), (0 : ℝ))) (vk := ((1 : ℝ), (0 : ℝ))) (Encl.point cx) (Encl.point cy)
    Encl.zero Encl.zero Encl.one Encl.zero
  rw [← e2] at hc2
  rw [← e3] at hc3
  have hfalse : ∀ (a : α) (x : ℝ), Hi (a, false) x := fun _ _ h => absurd h (by simp)
  unfold caseCHi
  dsimp only
  split_ifs <;> first | exact hc1 | exact hc2 | exact hc3 | exact hfalse _ _

/-- **Soundness of the union bound**: `union3Hi cx cy r1 r2 r3` bounds the area of
`B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)`. -/
theorem union3Hi_sound (cx cy r1 r2 r3 : α) :
    Hi (union3Hi cx cy r1 r2 r3) (area (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪
      cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪ cdisk (val cx, val cy) (val r3))) :=
  hi_min (union3HiIE_sound cx cy r1 r2 r3) (caseCHi_sound cx cy r1 r2 r3)

/-- **The union bound over a cell** (Proposition 6.7 (iv), (vi); paper:970, :976): if `z` is
within `δ` of `ẑ = (cx, cy)`, the radii satisfy `R₀ ≤ r1`, `R₁ ≤ r2` and `R₂ + δ ≤ r3`, then
`union3Hi cx cy r1 r2 r3` bounds `unionArea (triV z) R`, because `B(z, R₂) ⊆ B(ẑ, R₂ + δ)` and the
union grows with the radii. -/
theorem union3Hi_triV (cx cy δ r1 r2 r3 : α) {z : Pt} (hz : euclidDist z (val cx, val cy) ≤ val δ)
    {R : Fin 3 → ℝ} (h0 : R 0 ≤ val r1) (h1 : R 1 ≤ val r2) (h2 : R 2 + val δ ≤ val r3) :
    Hi (union3Hi cx cy r1 r2 r3) (unionArea (triV z) R) := by
  refine (union3Hi_sound cx cy r1 r2 r3).mono ?_
  have hfin : volume (cdisk ((0 : ℝ), (0 : ℝ)) (val r1) ∪ cdisk ((1 : ℝ), (0 : ℝ)) (val r2) ∪
      cdisk (val cx, val cy) (val r3)) ≠ ⊤ :=
    measure_union_ne_top (measure_union_ne_top (WP_N3a.volume_cdisk_ne_top _ _)
      (WP_N3a.volume_cdisk_ne_top _ _)) (WP_N3a.volume_cdisk_ne_top _ _)
  refine ENNReal.toReal_mono hfin (measure_mono fun q hq => ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  simp only [cdisk, mem_ofPred_eq] at hi
  fin_cases i
  · refine Or.inl (Or.inl ?_)
    simp only [cdisk, mem_ofPred_eq]
    simp only [triV, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hi
    linarith
  · refine Or.inl (Or.inr ?_)
    simp only [cdisk, mem_ofPred_eq]
    simp only [triV, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hi
    linarith
  · refine Or.inr ?_
    simp only [cdisk, mem_ofPred_eq]
    simp only [triV, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at hi
    have := BHHBounds.euclidDist_triangle q z (val cx, val cy)
    linarith

end Union3

end TSPConstant
