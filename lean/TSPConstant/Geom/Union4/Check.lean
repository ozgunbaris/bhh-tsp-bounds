/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union4.Sector
import TSPConstant.Geom.Lens
import TSPCheck.Geom.Union4

/-!
# Soundness of the enclosure of the area of an intersection of disks

Helper module of WP-N8 (written by WP-N8b): `interIv_sound`, the soundness of
`TSPCheck.Union4.interIv`, which gives both bounds of Lemma A.1 (`lem:power`, paper:4049-4105)
for intersections of up to four disks (Option 1 of the WP-N8 record: exact areas).

* one disk: `diskIv_sound`; two disks: `lens2_sound` (WP-N3a's lens);
* the removal of disks that contain another disk keeps the intersection (`prune_sound`);
* the exact formula (`certAll_sound`): the certificates of `TSPCheck.Union4.certAll` give the
  hypotheses of `volume_eq_sum` (`Geom/Union4/Sector`); the caps lie in the disks by one of the
  four tests `kktOK`, `parOK`, `slabOK`, `diskOK` (`capOK_sound`), the sectors are separated by
  lines (`sepOK_sound`), and `capIv_sound` encloses the cap areas (`capArea_chord`);
* empty intersections (`emptyOK_sound`, `emptyAny_sound`) and the fallback enclosure
  `[0, min lens]` (`fallbackIv_sound`).
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Union4 DirArithModel WP_N3b

variable {α : Type} [DirArith α] [DirArithModel α]

noncomputable section

/-! ## The real disks of the records -/

/-- The centre of a disk record. -/
def ctr (d : Dk α) : Pt := (val d.x, val d.y)

/-- The closed disk of a record. -/
def dsk (d : Dk α) : Set Pt := cdisk (ctr d) (val d.r)

/-- The intersection of the disks of a list. -/
def interS (ds : List (Dk α)) : Set Pt := {z | ∀ d ∈ ds, z ∈ dsk d}

theorem pt_sound (x : α) : Encl (pt x) (val x) := Encl.point x

theorem crossIv_sound {ux uy wx wy : Ival α} {u w : Pt} (h1 : Encl ux u.1) (h2 : Encl uy u.2)
    (h3 : Encl wx w.1) (h4 : Encl wy w.2) : Encl (Union4.crossIv ux uy wx wy) (cross2 u w) :=
  (h1.mul h4).sub (h2.mul h3)

theorem pwIv_sound (d : Dk α) {zx zy : Ival α} {z : Pt} (h1 : Encl zx z.1) (h2 : Encl zy z.2) :
    Encl (pwIv d zx zy) (pw (ctr d) (val d.r) z) :=
  ((h1.sub (pt_sound d.x)).sqr.add (h2.sub (pt_sound d.y)).sqr).sub (pt_sound d.r).sqr

theorem d2Iv_sound (d e : Dk α) : Encl (d2Iv d e) (sqDist (ctr e) (ctr d)) :=
  ((pt_sound e.x).sub (pt_sound d.x)).sqr.add ((pt_sound e.y).sub (pt_sound d.y)).sqr

theorem diskIv_sound (d : Dk α) (hr : 0 ≤ val d.r) : Encl (diskIv d) (area (dsk d)) :=
  (Lens.piIv_sound.mul (pt_sound d.r).sqr).congr (WP_N3a.area_cdisk_eq _ hr).symm

theorem lens2_sound (d e : Dk α) : Encl (lens2 d e) (area (dsk d ∩ dsk e)) := by
  refine (Lens.lensIv_sound (pt_sound d.r) (pt_sound e.r) (d2Iv_sound d e).sqrt).congr ?_
  rw [dsk, dsk, area_cdisk_inter, BHHBounds.euclidDist_symm]
  rfl

theorem dsk_subset_of_inside {d e : Dk α} (h : inside d e = true) : dsk d ⊆ dsk e := by
  simp only [inside, Bool.and_eq_true] at h
  have hq := ((pt_sound e.r).sub (pt_sound d.r)).nonneg_of_certNonneg h.1
  have hd := (d2Iv_sound d e).le_of_certLeIv ((pt_sound e.r).sub (pt_sound d.r)).sqr h.2
  have hde : euclidDist (ctr e) (ctr d) ≤ val e.r - val d.r := by
    rw [euclidDist]
    calc Real.sqrt (sqDist (ctr e) (ctr d)) ≤ Real.sqrt ((val e.r - val d.r) ^ 2) :=
          Real.sqrt_le_sqrt hd
      _ = val e.r - val d.r := Real.sqrt_sq hq
  intro z hz
  simp only [dsk, cdisk, mem_ofPred_eq] at hz ⊢
  have := BHHBounds.euclidDist_triangle z (ctr d) (ctr e)
  rw [BHHBounds.euclidDist_symm (ctr d) (ctr e)] at this
  linarith

/-! ## Removing disks that contain another disk -/

theorem pruneStep_sound {ds ds' : List (Dk α)} (h : pruneStep ds = some ds') :
    interS ds' = interS ds ∧ (∀ d ∈ ds', d ∈ ds) ∧ ds'.length < ds.length := by
  unfold pruneStep at h
  split at h
  · rename_i m hm
    obtain rfl : ds.eraseIdx m = ds' := Option.some.inj h
    have hm1 := List.find?_some hm
    have hm2 := List.mem_of_find?_eq_some hm
    rw [List.mem_range] at hm2
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm1
    obtain ⟨i, hi, him, hin⟩ := hm1
    rw [getElem!_pos ds i hi, getElem!_pos ds m hm2] at hin
    have hsub := dsk_subset_of_inside hin
    have hmem : ∀ d ∈ ds.eraseIdx m, d ∈ ds := fun d hd => List.mem_of_mem_eraseIdx hd
    refine ⟨?_, hmem, ?_⟩
    · ext z
      simp only [interS, mem_ofPred_eq]
      constructor
      · intro hz d hd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
        by_cases hkm : k = m
        · subst hkm
          exact hsub (hz _ (List.mem_eraseIdx_iff_getElem.2 ⟨i, hi, him, rfl⟩))
        · exact hz _ (List.mem_eraseIdx_iff_getElem.2 ⟨k, hk, hkm, rfl⟩)
      · intro hz d hd
        exact hz d (hmem d hd)
    · rw [List.length_eraseIdx_of_lt hm2]
      omega
  · exact absurd h (by simp)

theorem prune_sound : ∀ (f : ℕ) (ds : List (Dk α)),
    interS (prune f ds) = interS ds ∧ ∀ d ∈ prune f ds, d ∈ ds
  | 0, ds => ⟨rfl, fun _ h => h⟩
  | f + 1, ds => by
    unfold prune
    split
    · rename_i ds' h
      obtain ⟨h1, h2, -⟩ := pruneStep_sound h
      obtain ⟨h3, h4⟩ := prune_sound f ds'
      exact ⟨h3.trans h1, fun d hd => h2 d (h4 d hd)⟩
    · exact ⟨rfl, fun _ h => h⟩

/-! ## Flags of interval operations -/

omit [DirArithModel α] in
theorem ok_add {I J : Ival α} (h : (I.add J).ok = true) : I.ok = true ∧ J.ok = true := by
  simp only [Ival.add, Ival.mkChk, Bool.and_eq_true] at h
  exact h.1.1

omit [DirArithModel α] in
theorem ok_sub {I J : Ival α} (h : (I.sub J).ok = true) : I.ok = true ∧ J.ok = true := by
  simp only [Ival.sub, Ival.mkChk, Bool.and_eq_true] at h
  exact h.1.1

theorem pos_of_ok_div {I J : Ival α} {y : ℝ} (hJ : Encl J y) (h : (I.div J).ok = true) :
    0 < y := by
  unfold Ival.div at h
  split_ifs at h with hp
  simp only [Ival.mkChk, Bool.and_eq_true] at h
  exact (isPos_sound hp).2.trans_le (hJ.lo_le h.1.1.1.1.2)

omit [DirArithModel α] in
theorem ok_mul {I J : Ival α} (h : (I.mul J).ok = true) : I.ok = true ∧ J.ok = true := by
  unfold Ival.mul at h
  split at h <;> simp_all [Ival.mkChk]

omit [DirArithModel α] in
theorem ok_of_certNonneg {I : Ival α} (h : I.certNonneg = true) : I.ok = true := by
  simp only [Ival.certNonneg, Bool.and_eq_true] at h
  exact h.1

/-! ## Vertices -/

/-- The real point of a vertex record: the intersection point of the circles `i`, `j`, or the
point of the circle `i` in the direction `(wx, wy)`. -/
def vreal (ds : List (Dk α)) (V : Vt α) : Pt :=
  if V.sp then spt (ctr ds[V.i]!) (val ds[V.i]!.r) (val V.wx, val V.wy)
  else vtx (ctr ds[V.i]!) (ctr ds[V.j]!) (val ds[V.i]!.r) (val ds[V.j]!.r)

/-- A vertex record as the checker builds it. -/
def GoodV (ds : List (Dk α)) (V : Vt α) : Prop :=
  V.i < ds.length ∧ V.j < ds.length ∧
    ((V.sp = false ∧ V.px = (vtxIv ds[V.i]! ds[V.j]!).1 ∧
        V.py = (vtxIv ds[V.i]! ds[V.j]!).2) ∨
     (V.sp = true ∧ V.i = V.j ∧ V.px = (sptIv ds[V.i]! V.wx V.wy).1 ∧
        V.py = (sptIv ds[V.i]! V.wx V.wy).2))

theorem vtxIv_sound (d e : Dk α) :
    Encl (vtxIv d e).1 (vtx (ctr d) (ctr e) (val d.r) (val e.r)).1 ∧
    Encl (vtxIv d e).2 (vtx (ctr d) (ctr e) (val d.r) (val e.r)).2 ∧
    ((vtxIv d e).1.ok = true →
      pw (ctr d) (val d.r) (vtx (ctr d) (ctr e) (val d.r) (val e.r)) = 0 ∧
      pw (ctr e) (val e.r) (vtx (ctr d) (ctr e) (val d.r) (val e.r)) = 0) := by
  set Dx := (pt e.x).sub (pt d.x)
  set Dy := (pt e.y).sub (pt d.y)
  have hDx : Encl Dx (val e.x - val d.x) := (pt_sound e.x).sub (pt_sound d.x)
  have hDy : Encl Dy (val e.y - val d.y) := (pt_sound e.y).sub (pt_sound d.y)
  set D2 := (val e.x - val d.x) ^ 2 + (val e.y - val d.y) ^ 2
  have hd2 : Encl (Dx.sqr.add Dy.sqr) D2 := hDx.sqr.add hDy.sqr
  have hr2 : Encl (pt d.r).sqr (val d.r ^ 2) := (pt_sound d.r).sqr
  set T := (D2 + val d.r ^ 2 - val e.r ^ 2) / (2 * D2)
  have hτ : Encl ((((Dx.sqr.add Dy.sqr).add (pt d.r).sqr).sub (pt e.r).sqr).div
      ((Dx.sqr.add Dy.sqr).add (Dx.sqr.add Dy.sqr))) T :=
    (((hd2.add hr2).sub (pt_sound e.r).sqr).div (hd2.add hd2)).congr (by
      simp only [T]
      ring)
  have hq := (hr2.div hd2).sub hτ.sqr
  have hl := hq.sqrt
  have hpx := ((pt_sound d.x).add (hτ.mul hDx)).sub (hl.mul hDy)
  have hpy := ((pt_sound d.y).add (hτ.mul hDy)).add (hl.mul hDx)
  have ev : vtx (ctr d) (ctr e) (val d.r) (val e.r) =
      (val d.x + T * (val e.x - val d.x) - Real.sqrt (val d.r ^ 2 / D2 - T ^ 2) *
        (val e.y - val d.y),
       val d.y + T * (val e.y - val d.y) + Real.sqrt (val d.r ^ 2 / D2 - T ^ 2) *
        (val e.x - val d.x)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ev]
    intro hok
    simp only [vtxIv, Bool.and_eq_true] at hok
    exact hpx hok.1
  · rw [ev]
    intro hok
    simp only [vtxIv, Bool.and_eq_true] at hok
    exact hpy hok.1
  · intro hok
    simp only [vtxIv, Bool.and_eq_true] at hok
    have hqn := hq.nonneg_of_certNonneg hok.2
    have hqo := ok_sub (ok_of_certNonneg hok.2)
    have hD2 : 0 < D2 := pos_of_ok_div hd2 hqo.1
    exact pw_vtx hD2 (by change T ^ 2 ≤ val d.r ^ 2 / D2; linarith)

theorem sptIv_sound (d : Dk α) (wx wy : α) :
    Encl (sptIv d wx wy).1 (spt (ctr d) (val d.r) (val wx, val wy)).1 ∧
    Encl (sptIv d wx wy).2 (spt (ctr d) (val d.r) (val wx, val wy)).2 ∧
    ((sptIv d wx wy).1.ok = true →
      pw (ctr d) (val d.r) (spt (ctr d) (val d.r) (val wx, val wy)) = 0) := by
  have hn : Encl ((pt wx).sqr.add (pt wy).sqr).sqrt (Real.sqrt (val wx ^ 2 + val wy ^ 2)) :=
    ((pt_sound wx).sqr.add (pt_sound wy).sqr).sqrt
  have hf := (pt_sound d.r).div hn
  refine ⟨(pt_sound d.x).add (hf.mul (pt_sound wx)), (pt_sound d.y).add (hf.mul (pt_sound wy)),
    fun hok => ?_⟩
  simp only [sptIv] at hok
  have h1 := (ok_mul (ok_add hok).2).1
  have h2 := pos_of_ok_div hn h1
  exact pw_spt _ (Real.sqrt_pos.1 h2)

theorem vreal_sound {ds : List (Dk α)} {V : Vt α} (hV : GoodV ds V) :
    Encl V.px (vreal ds V).1 ∧ Encl V.py (vreal ds V).2 ∧
    (V.px.ok = true → pw (ctr ds[V.i]!) (val ds[V.i]!.r) (vreal ds V) = 0 ∧
      pw (ctr ds[V.j]!) (val ds[V.j]!.r) (vreal ds V) = 0) := by
  obtain ⟨-, -, ⟨hs, hx, hy⟩ | ⟨hs, hij, hx, hy⟩⟩ := hV
  · obtain ⟨h1, h2, h3⟩ := vtxIv_sound ds[V.i]! ds[V.j]!
    simp only [vreal, hs, Bool.false_eq_true, ↓reduceIte, hx, hy]
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := sptIv_sound ds[V.i]! V.wx V.wy
    simp only [vreal, hs, ↓reduceIte, hx, hy]
    refine ⟨h1, h2, fun hok => ?_⟩
    rw [← hij]
    exact ⟨h3 hok, h3 hok⟩

/-! ## Caps -/

/-- **The area of a cap beyond a chord** whose ends lie on the circle: with `L = |w - v| > 0`
and `e` the signed distance of the centre from the line `v → w`,
`capArea r e = r² · 2 arctan ((L/2)/(r + e)) - e L/2`; also `r + e > 0`. -/
theorem capArea_chord {a v w : Pt} {r : ℝ} (hr : 0 ≤ r) (hv : pw a r v = 0) (hw : pw a r w = 0)
    (hvw : 0 < euclidDist w v) :
    0 < r + lineDist v w a ∧
    capArea r (lineDist v w a) = r ^ 2 * (Real.arctan (1 / 2 * euclidDist w v /
      (r + lineDist v w a)) + Real.arctan (1 / 2 * euclidDist w v / (r + lineDist v w a))) -
      lineDist v w a * (1 / 2 * euclidDist w v) := by
  set L := euclidDist w v with hL
  set E := lineDist v w a with hE
  have hL2 : L ^ 2 = (w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2 := by
    rw [hL, BHHBounds.euclidDist_sq]
    rfl
  have hEL : E * L = cross2 (w - v) (a - v) := by
    rw [hE, lineDist, ← hL]
    field_simp
  have hb : (a.1 - v.1) ^ 2 + (a.2 - v.2) ^ 2 = r ^ 2 := by
    simp only [pw] at hv
    linarith
  have hub : (w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2 =
      2 * ((w.1 - v.1) * (a.1 - v.1) + (w.2 - v.2) * (a.2 - v.2)) := by
    simp only [pw] at hv hw
    linarith
  -- `E² + (L/2)² = r²`
  have hE2 : E ^ 2 + (L / 2) ^ 2 = r ^ 2 := by
    have h1 : (E * L) ^ 2 = L ^ 2 * r ^ 2 - (L ^ 2) ^ 2 / 4 := by
      rw [hEL, hL2, ← hb]
      have key : cross2 (w - v) (a - v) ^ 2 =
          ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) * ((a.1 - v.1) ^ 2 + (a.2 - v.2) ^ 2) -
            ((w.1 - v.1) * (a.1 - v.1) + (w.2 - v.2) * (a.2 - v.2)) ^ 2 := by
        simp only [cross2, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [key]
      linear_combination (1 / 4 : ℝ) * ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2 +
        2 * ((w.1 - v.1) * (a.1 - v.1) + (w.2 - v.2) * (a.2 - v.2))) * hub
    have hL0 : 0 < L ^ 2 := by positivity
    have : L ^ 2 * (E ^ 2 + (L / 2) ^ 2) = L ^ 2 * r ^ 2 := by nlinarith
    exact mul_left_cancel₀ hL0.ne' this
  have hEr : E ^ 2 < r ^ 2 := by nlinarith
  have hr0 : 0 < r := by
    rcases hr.lt_or_eq with h | h
    · exact h
    · rw [← h] at hEr
      nlinarith [sq_nonneg E]
  have hEa : |E| < r := by
    rw [← abs_of_pos hr0]
    exact sq_lt_sq.1 hEr
  have hrE : 0 < r + E := by linarith [neg_abs_le E]
  refine ⟨hrE, ?_⟩
  have hsq : Real.sqrt (r ^ 2 - E ^ 2) = L / 2 := by
    rw [show r ^ 2 - E ^ 2 = (L / 2) ^ 2 by linarith]
    exact Real.sqrt_sq (by positivity)
  have hP1 : -1 < E / r := by
    rw [lt_div_iff₀ hr0]
    linarith [neg_abs_le E]
  have hP2 : E / r ≤ 1 := by
    rw [div_le_iff₀ hr0]
    linarith [le_abs_self E]
  have harg : Real.sqrt ((1 - E / r) / (1 + E / r)) = 1 / 2 * L / (r + E) := by
    have e1 : (1 - E / r) / (1 + E / r) = (1 / 2 * L / (r + E)) ^ 2 := by
      field_simp
      nlinarith
    rw [e1]
    exact Real.sqrt_sq (by positivity)
  rw [capArea_eq hr0, hsq, TSPConstant.Elem.WP_N2a.arccos_eq_two_mul_arctan hP1 hP2, harg]
  ring

theorem capIv_sound (d : Dk α) {vx vy wx wy : Ival α} {v w : Pt} (h1 : Encl vx v.1)
    (h2 : Encl vy v.2) (h3 : Encl wx w.1) (h4 : Encl wy w.2) (hr : 0 ≤ val d.r)
    (hv : pw (ctr d) (val d.r) v = 0) (hw : pw (ctr d) (val d.r) w = 0)
    (hvw : 0 < euclidDist w v) :
    Encl (capIv d vx vy wx wy) (capArea (val d.r) (lineDist v w (ctr d))) := by
  obtain ⟨hrE, hcap⟩ := capArea_chord hr hv hw hvw
  set L := euclidDist w v
  set E := lineDist v w (ctr d)
  set X := 1 / 2 * L / (val d.r + E) with hX
  have hX0 : 0 ≤ X := div_nonneg (by positivity) hrE.le
  have hu1 : Encl (wx.sub vx) (w - v).1 := h3.sub h1
  have hu2 : Encl (wy.sub vy) (w - v).2 := h4.sub h2
  have hL : Encl ((wx.sub vx).sqr.add (wy.sub vy).sqr).sqrt L := (hu1.sqr.add hu2.sqr).sqrt
  have hb1 : Encl ((pt d.x).sub vx) (ctr d - v).1 := (pt_sound d.x).sub h1
  have hb2 : Encl ((pt d.y).sub vy) (ctr d - v).2 := (pt_sound d.y).sub h2
  have he := (crossIv_sound hu1 hu2 hb1 hb2).div hL
  have hhl : Encl ((Ival.ofDyadic 1 1 : Ival α).mul ((wx.sub vx).sqr.add (wy.sub vy).sqr).sqrt)
      (1 / 2 * L) := ((Encl.ofDyadic (α := α) 1 1).mul hL).congr (by norm_num)
  set qI := ((Ival.ofDyadic 1 1 : Ival α).mul ((wx.sub vx).sqr.add (wy.sub vy).sqr).sqrt).div
    ((pt d.r).add ((Union4.crossIv (wx.sub vx) (wy.sub vy) ((pt d.x).sub vx)
      ((pt d.y).sub vy)).div ((wx.sub vx).sqr.add (wy.sub vy).sqr).sqrt)) with hqI
  have hq : Encl qI X := hhl.div ((pt_sound d.r).add he)
  have hqlo : Elem.Lo (qI.lo, qI.ok) X := fun hok => ⟨hq.fin_lo hok, hq.lo_le hok⟩
  have hqhi : Elem.Hi (qI.hi, qI.ok) X := fun hok => ⟨hq.fin_hi hok, hq.le_hi hok⟩
  have halo := Elem.atanLo_sound hqlo hX0
  have hahi := Elem.atanHi_sound hqhi
  have hang : Encl (Ival.mkChk (Elem.atanLo (qI.lo, qI.ok)).1 (Elem.atanHi (qI.hi, qI.ok)).1
      ((Elem.atanLo (qI.lo, qI.ok)).2 && (Elem.atanHi (qI.hi, qI.ok)).2)) (Real.arctan X) := by
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    exact ⟨(halo hok.1).2, (hahi hok.2).2⟩
  have hres := ((pt_sound d.r).sqr.mul (hang.add hang)).sub (he.mul hhl)
  refine hres.congr ?_
  rw [hcap]
  rfl

/-! ## The certificates of a cap -/

theorem coneOK_sound {u1x u1y u2x u2y gx gy : Ival α} {u1 u2 g : Pt} (h1 : Encl u1x u1.1)
    (h2 : Encl u1y u1.2) (h3 : Encl u2x u2.1) (h4 : Encl u2y u2.2) (h5 : Encl gx g.1)
    (h6 : Encl gy g.2) (h : coneOK u1x u1y u2x u2y gx gy = true) : InCone u1 u2 g := by
  have hs := crossIv_sound h1 h2 h3 h4
  have hc1 := crossIv_sound h1 h2 h5 h6
  have hc2 := crossIv_sound h5 h6 h3 h4
  simp only [coneOK, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩
  · exact Or.inl ⟨hs.pos_of_certPos ha, hc1.nonneg_of_certNonneg hb,
      hc2.nonneg_of_certNonneg hc⟩
  · exact Or.inr ⟨by linarith [hs.neg.pos_of_certPos ha], hc1.nonpos_of_certNonpos hb,
      hc2.nonpos_of_certNonpos hc⟩

/-- The multiplier certificate at the point `C` of the circle and of the chord: an affine function
with gradient `g` is at most its value at `C` on the cap. -/
theorem kktOK_sound (d : Dk α) {vx vy wx wy cx cy gx gy : Ival α} {gC : Option (Ival α)}
    {v w C g : Pt} (g0 : ℝ) (h1 : Encl vx v.1) (h2 : Encl vy v.2) (h3 : Encl wx w.1)
    (h4 : Encl wy w.2) (h5 : Encl cx C.1) (h6 : Encl cy C.2) (h7 : Encl gx g.1)
    (h8 : Encl gy g.2) (hC : pw (ctr d) (val d.r) C = 0) (hCl : cross2 (w - v) (C - v) = 0)
    (h : kktOK d vx vy wx wy cx cy gx gy gC = true) {x : Pt} (hx : x ∈ cdisk (ctr d) (val d.r))
    (hxl : cross2 (w - v) (x - v) ≤ 0) : aff g g0 x ≤ aff g g0 C := by
  simp only [kktOK, Bool.and_eq_true] at h
  have hcone := coneOK_sound (u1 := C - ctr d) (u2 := rot (w - v)) (h5.sub (pt_sound d.x))
    (h6.sub (pt_sound d.y)) (h4.sub h2).neg (h3.sub h1) h7 h8 h.1
  exact aff_le_of_inCone hC hCl g0 hcone hx hxl

omit [DirArithModel α] in
theorem kktOK_gC {d : Dk α} {vx vy wx wy cx cy gx gy I : Ival α}
    (h : kktOK d vx vy wx wy cx cy gx gy (some I) = true) : I.certNonpos = true := by
  simp only [kktOK, Bool.and_eq_true] at h
  exact h.2

theorem parOK_sound {vx vy wx wy gx gy : Ival α} {v w g : Pt} {g0 : ℝ} (h1 : Encl vx v.1)
    (h2 : Encl vy v.2) (h3 : Encl wx w.1) (h4 : Encl wy w.2) (h5 : Encl gx g.1)
    (h6 : Encl gy g.2) (hvw : 0 < (w - v).1 ^ 2 + (w - v).2 ^ 2) (hv : aff g g0 v = 0)
    (hw : aff g g0 w = 0) (h : parOK vx vy wx wy gx gy = true) {x : Pt}
    (hxl : cross2 (w - v) (x - v) ≤ 0) : aff g g0 x ≤ 0 :=
  aff_nonpos_of_par hvw hv hw ((h5.mul (h4.sub h2).neg).add (h6.mul (h3.sub h1))
    |>.nonneg_of_certNonneg h) hxl

theorem slabOK_sound (d : Dk α) {vx vy wx wy gx gy gv gw : Ival α} {v w g : Pt} {g0 : ℝ}
    (h1 : Encl vx v.1) (h2 : Encl vy v.2) (h3 : Encl wx w.1) (h4 : Encl wy w.2)
    (h5 : Encl gx g.1) (h6 : Encl gy g.2) (h7 : Encl gv (aff g g0 v)) (h8 : Encl gw (aff g g0 w))
    (hv : pw (ctr d) (val d.r) v = 0) (hw : pw (ctr d) (val d.r) w = 0)
    (hvw : 0 < (w - v).1 ^ 2 + (w - v).2 ^ 2) (h : slabOK d vx vy wx wy gx gy gv gw = true)
    {x : Pt} (hx : x ∈ cdisk (ctr d) (val d.r)) (hxl : cross2 (w - v) (x - v) ≤ 0) :
    aff g g0 x ≤ 0 := by
  simp only [slabOK, Bool.and_eq_true] at h
  have hu1 : Encl (wx.sub vx) (w - v).1 := h3.sub h1
  have hu2 : Encl (wy.sub vy) (w - v).2 := h4.sub h2
  have hb1 : Encl ((pt d.x).sub vx) (ctr d - v).1 := (pt_sound d.x).sub h1
  have hb2 : Encl ((pt d.y).sub vy) (ctr d - v).2 := (pt_sound d.y).sub h2
  have hc := crossIv_sound (u := w - v) (w := ctr d - v) hu1 hu2 hb1 hb2
  have hn2 := hu1.sqr.add hu2.sqr
  have hk := (h5.mul hu2.neg).add (h6.mul hu1)
  have hq := (((hc.sqr.add hc.sqr).add (hc.sqr.add hc.sqr)).add hn2.sqr).sqrt
  have he := ((Encl.zero.max hk.neg).mul hn2).add ((hq.add (hc.add hc)).mul (h7.max h8))
  refine aff_nonpos_of_slab hv hw hvw (hc.nonneg_of_certNonneg h.1) hx hxl ?_
  have := he.nonpos_of_certNonpos h.2
  set c := cross2 (w - v) (ctr d - v)
  set n2 := (w - v).1 ^ 2 + (w - v).2 ^ 2
  set M := max (aff g g0 v) (aff g g0 w)
  set K := max 0 (-(g.1 * -(w - v).2 + g.2 * (w - v).1)) with hK
  have e1 : Real.sqrt (4 * c ^ 2 + n2 ^ 2) =
      Real.sqrt (c ^ 2 + c ^ 2 + (c ^ 2 + c ^ 2) + n2 ^ 2) := by
    congr 1
    ring
  calc n2 * max 0 (-(g.1 * (rot (w - v)).1 + g.2 * (rot (w - v)).2)) +
        (Real.sqrt (4 * c ^ 2 + n2 ^ 2) + 2 * c) * M =
      K * n2 + (Real.sqrt (c ^ 2 + c ^ 2 + (c ^ 2 + c ^ 2) + n2 ^ 2) + (c + c)) * M := by
        rw [e1, hK]
        simp only [rot]
        ring
    _ ≤ 0 := this

theorem diskOK_sound (d : Dk α) {gx gy gc : Ival α} {g : Pt} {g0 : ℝ} (h5 : Encl gx g.1)
    (h6 : Encl gy g.2) (h7 : Encl gc (aff g g0 (ctr d))) (h : diskOK d gx gy gc = true) {x : Pt}
    (hx : x ∈ cdisk (ctr d) (val d.r)) : aff g g0 x ≤ 0 := by
  simp only [diskOK, Bool.and_eq_true] at h
  exact aff_nonpos_of_disk (h7.nonpos_of_certNonpos h.1)
    (((pt_sound d.r).sqr.mul (h5.sqr.add h6.sqr)).le_of_certLeIv h7.sqr h.2) hx

/-- The membership of a point in the intersection from the indices of the list. -/
theorem mem_interS_iff {ds : List (Dk α)} {x : Pt} :
    x ∈ interS ds ↔ ∀ m < ds.length, x ∈ dsk ds[m]! := by
  constructor
  · intro h m hm
    rw [getElem!_pos ds m hm]
    exact h _ (List.getElem_mem hm)
  · intro h d hd
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
    have := h m hm
    rwa [getElem!_pos ds m hm] at this

theorem gEncl (d e : Dk α) :
    Encl (((pt d.x).sub (pt e.x)).add ((pt d.x).sub (pt e.x))) (2 * ((ctr d).1 - (ctr e).1)) ∧
    Encl (((pt d.y).sub (pt e.y)).add ((pt d.y).sub (pt e.y))) (2 * ((ctr d).2 - (ctr e).2)) :=
  ⟨(((pt_sound d.x).sub (pt_sound e.x)).add ((pt_sound d.x).sub (pt_sound e.x))).congr
      (by simp only [ctr]; ring),
    (((pt_sound d.y).sub (pt_sound e.y)).add ((pt_sound d.y).sub (pt_sound e.y))).congr
      (by simp only [ctr]; ring)⟩

/-- **The cap certificates** (`capOK`): the cap of the disk of the arc after `V` lies in the
intersection and in the sector of `p` between `v` and `w`. -/
theorem capOK_sound {ds : List (Dk α)} (hr : ∀ d ∈ ds, 0 ≤ val d.r) {V W : Vt α}
    {dvx dvy dwx dwy : Ival α} {v w p : Pt} (hV1 : Encl V.px v.1) (hV2 : Encl V.py v.2)
    (hW1 : Encl W.px w.1) (hW2 : Encl W.py w.2) (hd1 : Encl dvx (v - p).1)
    (hd2 : Encl dvy (v - p).2) (he1 : Encl dwx (w - p).1) (he2 : Encl dwy (w - p).2)
    (hvi : pw (ctr ds[V.i]!) (val ds[V.i]!.r) v = 0)
    (hvj : pw (ctr ds[V.j]!) (val ds[V.j]!.r) v = 0)
    (hwi : pw (ctr ds[W.i]!) (val ds[W.i]!.r) w = 0)
    (hwj : pw (ctr ds[W.j]!) (val ds[W.j]!.r) w = 0) (hij : W.i = V.j)
    (hvw : 0 < (w - v).1 ^ 2 + (w - v).2 ^ 2) (h : capOK ds V W dvx dvy dwx dwy = true) :
    capS (ctr ds[V.j]!) (val ds[V.j]!.r) v w ⊆ interS ds ∩ sec p (v - p) (w - p) := by
  rw [hij] at hwi
  simp only [capOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hk1, hk2⟩, hall⟩ := h
  rintro x ⟨hx, hxl'⟩
  have hxl := hxl'.le
  refine ⟨?_, ?_, ?_⟩
  · -- the disks
    rw [mem_interS_iff]
    intro m hm
    have hm' := hall m hm
    by_cases hmc : m = V.j
    · rw [hmc]
      exact hx
    have hre : 0 ≤ val ds[m]!.r := by
      rw [getElem!_pos ds m hm]
      exact hr _ (List.getElem_mem hm)
    obtain ⟨hgx, hgy⟩ := gEncl ds[V.j]! ds[m]!
    set d := ds[V.j]!
    set e := ds[m]!
    set g : Pt := (2 * ((ctr d).1 - (ctr e).1), 2 * ((ctr d).2 - (ctr e).2))
    set g0 := (ctr e).1 ^ 2 + (ctr e).2 ^ 2 - val e.r ^ 2 - (ctr d).1 ^ 2 - (ctr d).2 ^ 2 +
      val d.r ^ 2
    have hG : ∀ z, aff g g0 z = pw (ctr e) (val e.r) z - pw (ctr d) (val d.r) z :=
      fun z => (pw_sub_pw (ctr d) (ctr e) (val d.r) (val e.r) z).symm
    have hGv : aff g g0 v = pw (ctr e) (val e.r) v := by rw [hG, hvj, sub_zero]
    have hGw : aff g g0 w = pw (ctr e) (val e.r) w := by rw [hG, hwi, sub_zero]
    refine mem_cdisk_of_aff hre hx ?_
    simp only [beq_iff_eq, hmc, false_or, Bool.or_eq_true, Bool.and_eq_true] at hm'
    rcases hm' with (((⟨⟨hmi, hmj⟩, hp⟩ | hk) | hk) | hs) | hd
    · refine parOK_sound (g := g) hV1 hV2 hW1 hW2 hgx hgy hvw ?_ ?_ hp hxl
      · rw [hGv]
        subst hmi
        exact hvi
      · rw [hGw]
        subst hmj
        exact hwj
    · have h1 := kktOK_sound d g0 (g := g) hV1 hV2 hW1 hW2 hV1 hV2 hgx hgy hvj
        (by simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring) hk hx hxl
      refine h1.trans ?_
      rw [hGv]
      by_cases hmi : m = V.i
      · subst hmi
        exact hvi.le
      · simp only [hmi, ↓reduceIte] at hk
        exact (pwIv_sound e hV1 hV2).nonpos_of_certNonpos (kktOK_gC hk)
    · have h1 := kktOK_sound d g0 (g := g) hV1 hV2 hW1 hW2 hW1 hW2 hgx hgy hwi
        (by simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring) hk hx hxl
      refine h1.trans ?_
      rw [hGw]
      by_cases hmj : m = W.j
      · subst hmj
        exact hwj.le
      · simp only [hmj, ↓reduceIte] at hk
        exact (pwIv_sound e hW1 hW2).nonpos_of_certNonpos (kktOK_gC hk)
    · exact slabOK_sound d (g := g) hV1 hV2 hW1 hW2 hgx hgy
        ((pwIv_sound e hV1 hV2).congr hGv.symm) ((pwIv_sound e hW1 hW2).congr hGw.symm) hvj hwi
        hvw hs hx hxl
    · refine diskOK_sound d (g := g) hgx hgy ?_ hd hx
      refine ((pwIv_sound (z := ctr d) e (pt_sound d.x) (pt_sound d.y)).add
        (pt_sound d.r).sqr).congr ?_
      rw [hG]
      simp only [pw, ctr]
      ring
  · -- the first edge of the sector
    have h1 := kktOK_sound ds[V.j]! ((v - p).1 * p.2 - (v - p).2 * p.1)
      (g := ((v - p).2, -(v - p).1)) hV1 hV2 hW1 hW2 hV1 hV2 hd2 hd1.neg hvj
      (by simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring) hk1 hx hxl
    simp only [aff, cross2, Prod.fst_sub, Prod.snd_sub] at h1 ⊢
    nlinarith
  · have h1 := kktOK_sound ds[V.j]! ((w - p).2 * p.1 - (w - p).1 * p.2)
      (g := (-(w - p).2, (w - p).1)) hV1 hV2 hW1 hW2 hW1 hW2 he2.neg he1 hwi
      (by simp only [cross2, Prod.fst_sub, Prod.snd_sub]; ring) hk2 hx hxl
    simp only [aff, cross2, Prod.fst_sub, Prod.snd_sub] at h1 ⊢
    nlinarith

/-! ## Separation of the sectors -/

theorem sec_inter_null_adj {p a b c : Pt} (hab : 0 < cross2 a b) :
    volume (sec p a b ∩ sec p b c) = 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp [cross2] at hab
  refine measure_mono_null (fun z hz => ?_) (volume_line hb p)
  exact le_antisymm hz.1.2 hz.2.1

theorem sec_inter_null_sep {p a0 a1 b0 b1 w : Pt} (ha : 0 < cross2 a0 a1)
    (hb : 0 < cross2 b0 b1) (h1 : cross2 w a0 < 0) (h2 : cross2 w a1 < 0) (h3 : 0 < cross2 w b0)
    (h4 : 0 < cross2 w b1) : volume (sec p a0 a1 ∩ sec p b0 b1) = 0 := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp [cross2] at h1
  have hn : ∀ x : Pt, cross2 (-w) x = -cross2 w x := fun x => by
    simp only [cross2, Prod.fst_neg, Prod.snd_neg]
    ring
  have hA := sec_subset_of_cross (p := p) ha h1.le h2.le
  have hB := sec_subset_of_cross (p := p) (w := -w) hb (by rw [hn]; linarith)
    (by rw [hn]; linarith)
  refine measure_mono_null (fun z hz => ?_) (volume_line hw p)
  have e1 : cross2 w (z - p) ≤ 0 := hA hz.1
  have e2 : cross2 (-w) (z - p) ≤ 0 := hB hz.2
  rw [hn] at e2
  exact le_antisymm e1 (by linarith)

theorem sepOK_sound {wx wy a0x a0y a1x a1y b0x b0y b1x b1y : Ival α} {w a0 a1 b0 b1 : Pt}
    (hw1 : Encl wx w.1) (hw2 : Encl wy w.2) (h1 : Encl a0x a0.1) (h2 : Encl a0y a0.2)
    (h3 : Encl a1x a1.1) (h4 : Encl a1y a1.2) (h5 : Encl b0x b0.1) (h6 : Encl b0y b0.2)
    (h7 : Encl b1x b1.1) (h8 : Encl b1y b1.2)
    (h : sepOK wx wy a0x a0y a1x a1y b0x b0y b1x b1y = true) :
    cross2 w a0 < 0 ∧ cross2 w a1 < 0 ∧ 0 < cross2 w b0 ∧ 0 < cross2 w b1 := by
  simp only [sepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
  refine ⟨?_, ?_, (crossIv_sound hw1 hw2 h5 h6).pos_of_certPos hc,
    (crossIv_sound hw1 hw2 h7 h8).pos_of_certPos hd⟩
  · linarith [(crossIv_sound hw1 hw2 h1 h2).neg.pos_of_certPos ha]
  · linarith [(crossIv_sound hw1 hw2 h3 h4).neg.pos_of_certPos hb]

/-! ## The exact formula -/

theorem convex_interS (ds : List (Dk α)) : Convex ℝ (interS ds) := by
  intro x hx y hy a b ha hb hab d hd
  exact convex_cdisk _ _ (hx d hd) (hy d hd) ha hb hab

theorem measurableSet_interS (ds : List (Dk α)) : MeasurableSet (interS ds) := by
  have e : interS ds = ⋂ d ∈ {d | d ∈ ds}, dsk d := by
    ext z
    simp [interS]
  rw [e]
  exact MeasurableSet.biInter (List.finite_toSet ds).countable
    fun d _ => WP_N3a.measurableSet_cdisk _ _

/-- **Soundness of the exact formula**: when `certAll` passes for the vertex records `vs` (built
as the checker builds them) and the point `p`, `formulaIv` encloses the area of the intersection
(`volume_eq_sum`). -/
theorem certAll_sound {ds : List (Dk α)} (hr : ∀ d ∈ ds, 0 ≤ val d.r) {p : α × α}
    {vs : List (Vt α)} (hg : ∀ V ∈ vs, GoodV ds V) (h : certAll ds p vs = true) :
    Encl (formulaIv ds p vs) (area (interS ds)) := by
  set n := vs.length with hn
  unfold certAll at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3, hcons⟩, hidx⟩, hok⟩, hp⟩, hvin⟩, hcross⟩, hsep⟩, hcaps⟩ :=
    h
  have : NeZero n := ⟨by omega⟩
  set V : ℕ → Vt α := fun k => vs[k % n]! with hVd
  set P : ℕ → Pt := fun k => vreal ds (V k) with hPd
  set pR : Pt := (val p.1, val p.2) with hpR
  have hn0 : 0 < n := by omega
  have hVmod : ∀ k, V (k % n) = V k := fun k => by simp only [hVd, Nat.mod_mod]
  have hPmod : ∀ k, P (k % n) = P k := fun k => by simp only [hPd, hVmod]
  have hsucc : ∀ k, (k % n + 1) % n = (k + 1) % n := fun k => by
    rw [Nat.add_mod (k % n), Nat.mod_mod, ← Nat.add_mod]
  have hVsucc : ∀ k, V (k % n + 1) = V (k + 1) := fun k => by
    rw [← hVmod (k % n + 1), hsucc, hVmod]
  have hPsucc : ∀ k, P (k % n + 1) = P (k + 1) := fun k => by
    simp only [hPd, hVsucc]
  have hVmem : ∀ k, V k ∈ vs := fun k => by
    simp only [hVd]
    rw [getElem!_pos vs (k % n) (Nat.mod_lt _ hn0)]
    exact List.getElem_mem _
  have hVg : ∀ k, GoodV ds (V k) := fun k => hg _ (hVmem k)
  have hall : ∀ {Q : ℕ → Prop}, (∀ k < n, Q k) → (∀ k, Q (k % n) → Q k) →
      ∀ k, Q k :=
    fun hQ hQm k => hQm k (hQ _ (Nat.mod_lt _ hn0))
  -- the facts for every index
  have hokk : ∀ k, (V k).px.ok = true := hall (fun k hk => (hok k hk).1)
    (fun k h => by rwa [hVmod] at h)
  have hconsk : ∀ k, (V k).j = (V (k + 1)).i := hall (fun k hk => by
      have := hcons k hk
      simpa [hVd] using this)
    (fun k h => by rwa [hVmod, hVsucc] at h)
  have hsound : ∀ k, Encl (V k).px (P k).1 ∧ Encl (V k).py (P k).2 ∧
      (pw (ctr ds[(V k).i]!) (val ds[(V k).i]!.r) (P k) = 0 ∧
        pw (ctr ds[(V k).j]!) (val ds[(V k).j]!.r) (P k) = 0) := fun k => by
    obtain ⟨h1, h2, h3⟩ := vreal_sound (hVg k)
    exact ⟨h1, h2, h3 (hokk k)⟩
  have hdx : ∀ k, Encl ((V k).px.sub (pt p.1)) (P k - pR).1 := fun k =>
    (hsound k).1.sub (pt_sound p.1)
  have hdy : ∀ k, Encl ((V k).py.sub (pt p.2)) (P k - pR).2 := fun k =>
    (hsound k).2.1.sub (pt_sound p.2)
  have hD : ∀ k, 0 < cross2 (P k - pR) (P (k + 1) - pR) := hall (fun k hk => by
      have := hcross k hk
      exact (crossIv_sound (hdx k) (hdy k) (hdx (k + 1)) (hdy (k + 1))).pos_of_certPos this)
    (fun k h => by rwa [hPmod, hPsucc] at h)
  have hrj : ∀ k, 0 ≤ val ds[(V k).j]!.r := fun k => by
    have hj := (hVg k).2.1
    rw [getElem!_pos ds _ hj]
    exact hr _ (List.getElem_mem hj)
  have hrm : ∀ m < ds.length, 0 ≤ val ds[m]!.r := fun m hm => by
    rw [getElem!_pos ds m hm]
    exact hr _ (List.getElem_mem hm)
  have hpK : pR ∈ interS ds := by
    rw [mem_interS_iff]
    intro m hm
    exact mem_cdisk_of_pw (hrm m hm) ((pwIv_sound (z := pR) ds[m]! (pt_sound p.1)
      (pt_sound p.2)).nonpos_of_certNonpos (hp m hm))
  have hvK : ∀ k < n, P k ∈ interS ds := fun k hk => by
    rw [mem_interS_iff]
    intro m hm
    have h1 := hvin k hk m hm
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (h1 | h1) | h1
    · subst h1
      exact mem_cdisk_of_pw (hrm _ hm) (hsound k).2.2.1.le
    · subst h1
      exact mem_cdisk_of_pw (hrm _ hm) (hsound k).2.2.2.le
    · exact mem_cdisk_of_pw (hrm m hm)
        ((pwIv_sound ds[m]! (hsound k).1 (hsound k).2.1).nonpos_of_certNonpos h1)
  have hvw : ∀ k, 0 < (P (k + 1) - P k).1 ^ 2 + (P (k + 1) - P k).2 ^ 2 := fun k => by
    have h1 := pow_pos (dist_pos_of_cross_pos (hD k)).1 2
    rw [BHHBounds.euclidDist_sq] at h1
    exact h1
  have hcapk : ∀ k < n, capS (ctr ds[(V k).j]!) (val ds[(V k).j]!.r) (P k) (P (k + 1)) ⊆
      interS ds ∩ sec pR (P k - pR) (P (k + 1) - pR) := fun k hk =>
    capOK_sound hr (hsound k).1 (hsound k).2.1 (hsound (k + 1)).1 (hsound (k + 1)).2.1
      (hdx k) (hdy k) (hdx (k + 1)) (hdy (k + 1)) (hsound k).2.2.1 (hsound k).2.2.2
      (hsound (k + 1)).2.2.1 (hsound (k + 1)).2.2.2 (hconsk k).symm (hvw k) (hcaps k hk)
  have hFin : ∀ k : Fin n, P ((k + 1 : Fin n) : ℕ) = P (k.val + 1) := fun k => by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hPmod]
  have hsepk : ∀ k l : Fin n, k ≠ l →
      volume (sec pR (P k - pR) (P (k.val + 1) - pR) ∩ sec pR (P l - pR) (P (l.val + 1) - pR))
        = 0 := by
    intro k l hkl
    have hkl' : k.val ≠ l.val := fun h => hkl (Fin.ext h)
    by_cases h1 : l.val = (k.val + 1) % n
    · rw [show P l = P (k.val + 1) by rw [h1, hPmod]]
      exact sec_inter_null_adj (hD k)
    by_cases h2 : k.val = (l.val + 1) % n
    · rw [inter_comm, show P k = P (l.val + 1) by rw [h2, hPmod]]
      exact sec_inter_null_adj (hD l)
    have h3 := hsep k.val k.2 l.val l.2
    simp only [Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with ((h3 | h3) | h3) | h3
    · exact absurd h3 hkl'.symm
    · exact absurd h3 h1
    · exact absurd h3 h2
    obtain ⟨hw1, hw2, hw3, hw4⟩ := sepOK_sound (w := (val _, val _)) (pt_sound _) (pt_sound _)
      (hdx k) (hdy k) (hdx (k + 1)) (hdy (k + 1)) (hdx l) (hdy l) (hdx (l + 1)) (hdy (l + 1)) h3
    exact sec_inter_null_sep (hD k) (hD l) hw1 hw2 hw3 hw4
  have hvol := volume_eq_sum (n := n) (convex_interS ds) (measurableSet_interS ds) pR
    (fun k => P k) (fun k => ctr ds[(V k).j]!) (fun k => val ds[(V k).j]!.r) hpK
    (fun k => hvK k k.2) (fun k => by rw [hFin]; exact hD k) (fun k => hrj k)
    (fun k x hx => (mem_interS_iff.1 hx) _ (hVg k).2.1)
    (fun k => by rw [hFin]; exact hcapk k k.2)
    (fun k l hkl => by rw [hFin, hFin]; exact hsepk k l hkl)
  set g : ℕ → ℝ := fun k => cross2 (P k - pR) (P (k + 1) - pR) / 2 +
    capArea (val ds[(V k).j]!.r) (lineDist (P k) (P (k + 1)) (ctr ds[(V k).j]!)) with hgd
  have hA : area (interS ds) = ∑ k ∈ Finset.range n, g k := by
    rw [area, hvol, ENNReal.toReal_sum (fun k _ => ENNReal.ofReal_ne_top),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFin, ENNReal.toReal_ofReal (add_nonneg (by linarith [hD k]) (capArea_nonneg _ _))]
  refine (Encl.sum _ g 0 n fun k _ _ => ?_).congr (by simp only [zero_add]; exact hA.symm)
  have hw : pw (ctr ds[(V k).j]!) (val ds[(V k).j]!.r) (P (k + 1)) = 0 := by
    rw [hconsk k]
    exact (hsound (k + 1)).2.2.1
  exact (((Encl.ofDyadic 1 1).mul (crossIv_sound (hdx k) (hdy k) (hdx (k + 1))
    (hdy (k + 1)))).add (capIv_sound ds[(V k).j]! (hsound k).1 (hsound k).2.1
    (hsound (k + 1)).1 (hsound (k + 1)).2.1 (hrj k) (hsound k).2.2.2 hw
    (dist_pos_of_cross_pos (hD k)).1)).congr (by simp only [hgd]; push_cast; ring)

/-! ## Empty intersections -/

/-- The real sums `Λ = ∑ λ`, `s = ∑ λ c` and `t = ∑ λ (|c|² - r²)` that `emptySums` encloses. -/
def eSums : List (α × Dk α) → ℝ × ℝ × ℝ × ℝ
  | [] => (0, 0, 0, 0)
  | (l, d) :: ws =>
    ((eSums ws).1 + val l, (eSums ws).2.1 + val l * val d.x, (eSums ws).2.2.1 + val l * val d.y,
      (eSums ws).2.2.2 + val l * ((val d.x ^ 2 + val d.y ^ 2) - val d.r ^ 2))

theorem emptySums_sound : ∀ ws : List (α × Dk α),
    Encl (emptySums ws).1 (eSums ws).1 ∧ Encl (emptySums ws).2.1 (eSums ws).2.1 ∧
      Encl (emptySums ws).2.2.1 (eSums ws).2.2.1 ∧ Encl (emptySums ws).2.2.2 (eSums ws).2.2.2
  | [] => ⟨Encl.zero, Encl.zero, Encl.zero, Encl.zero⟩
  | (l, d) :: ws => by
    obtain ⟨h1, h2, h3, h4⟩ := emptySums_sound ws
    exact ⟨h1.add (pt_sound l), h2.add ((pt_sound l).mul (pt_sound d.x)),
      h3.add ((pt_sound l).mul (pt_sound d.y)), h4.add ((pt_sound l).mul
        (((pt_sound d.x).sqr.add (pt_sound d.y).sqr).sub (pt_sound d.r).sqr))⟩

theorem eSums_pw (x : Pt) : ∀ ws : List (α × Dk α),
    (ws.map fun q => val q.1 * pw (ctr q.2) (val q.2.r) x).sum =
      (eSums ws).1 * (x.1 ^ 2 + x.2 ^ 2) - 2 * (x.1 * (eSums ws).2.1 + x.2 * (eSums ws).2.2.1) +
        (eSums ws).2.2.2
  | [] => by simp [eSums]
  | (l, d) :: ws => by
    rw [List.map_cons, List.sum_cons, eSums_pw x ws]
    simp only [eSums, pw, ctr]
    ring

theorem sum_nonpos_of_list : ∀ l : List ℝ, (∀ y ∈ l, y ≤ 0) → l.sum ≤ 0
  | [], _ => le_rfl
  | y :: l, h => by
    rw [List.sum_cons]
    linarith [h y List.mem_cons_self,
      sum_nonpos_of_list l fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem eSums_nonneg : ∀ ws : List (α × Dk α), (∀ q ∈ ws, 0 ≤ val q.1) → 0 ≤ (eSums ws).1
  | [] => fun _ => le_rfl
  | (l, d) :: ws => fun h => by
    have h1 := eSums_nonneg ws fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := h (l, d) List.mem_cons_self
    simp only [eSums]
    linarith

/-- The emptiness certificate: if `emptyOK ds lam` passes, no point lies in every disk
(`∑ λ_i pw_i` is a positive quadratic). -/
theorem emptyOK_sound {ds : List (Dk α)} {lam : List α} (h : emptyOK ds lam = true) (x : Pt) :
    x ∉ interS ds := by
  intro hx
  unfold emptyOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hl⟩, hc⟩ := h
  have hl' : ∀ q ∈ List.zip lam ds, 0 ≤ val q.1 := fun q hq => (isNonneg_sound (hl q hq)).2
  obtain ⟨h1, h2, h3, h4⟩ := emptySums_sound (List.zip lam ds)
  have hpos := ((h1.mul h4).sub (h2.sqr.add h3.sqr)).pos_of_certPos hc
  have hsum : ((List.zip lam ds).map fun q => val q.1 * pw (ctr q.2) (val q.2.r) x).sum ≤ 0 := by
    refine sum_nonpos_of_list _ fun y hy => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact mul_nonpos_of_nonneg_of_nonpos (hl' q hq)
      (pw_nonpos_of_mem (hx _ (List.of_mem_zip hq).2))
  rw [eSums_pw] at hsum
  have hL := eSums_nonneg _ hl'
  nlinarith [sq_nonneg ((eSums (List.zip lam ds)).1 * x.1 - (eSums (List.zip lam ds)).2.1),
    sq_nonneg ((eSums (List.zip lam ds)).1 * x.2 - (eSums (List.zip lam ds)).2.2.1),
    mul_nonpos_of_nonneg_of_nonpos hL hsum]

theorem emptyAny_sound {ds : List (Dk α)} (h : emptyAny ds = true) : interS ds = ∅ := by
  unfold emptyAny at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, j, hj, k, hk, -, he⟩ := h
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  refine emptyOK_sound he x ?_
  intro d hd
  rw [mem_interS_iff] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  exacts [hx i hi, hx j hj, hx k hk]

/-! ## The vertex records -/

omit [DirArithModel α] in
theorem keptVerts_good {ds : List (Dk α)} {V : Vt α} (h : V ∈ keptVerts ds) : GoodV ds V := by
  unfold keptVerts at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨i, hi, j, hj, hV⟩ := h
  split_ifs at hV
  cases hV
  exact ⟨hi, hj, Or.inl ⟨rfl, rfl, rfl⟩⟩

omit [DirArithModel α] in
theorem splitAfter_good {ds : List (Dk α)} {V : Vt α} (h : GoodV ds V) :
    GoodV ds (splitAfter ds V) :=
  ⟨h.2.1, h.2.1, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

omit [DirArithModel α] in
theorem structVerts_good {ds : List (Dk α)} {V : Vt α} (h : V ∈ structVerts ds) :
    GoodV ds V := by
  unfold structVerts at h
  split at h
  · rename_i v0 v1 hk
    have h0 : v0 ∈ keptVerts ds := by rw [hk]; simp
    have h1 : v1 ∈ keptVerts ds := by rw [hk]; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact keptVerts_good h0
    · exact splitAfter_good (keptVerts_good h0)
    · exact keptVerts_good h1
    · exact splitAfter_good (keptVerts_good h1)
  · exact keptVerts_good h

/-! ## The intersection -/

theorem generalIv_sound {ds : List (Dk α)} (hr : ∀ d ∈ ds, 0 ≤ val d.r) :
    Encl (generalIv ds) (area (interS ds)) := by
  unfold generalIv
  dsimp only
  split_ifs with h0 he hc
  · rw [emptyAny_sound he]
    simpa [area] using (Encl.zero : Encl (Ival.zero : Ival α) 0)
  · exact Encl.of_not_ok rfl
  · exact certAll_sound hr (fun V hV => structVerts_good (List.mem_mergeSort.1 hV)) hc
  · exact Encl.of_not_ok rfl

theorem area_interS_le {ds : List (Dk α)} {d e : Dk α} (hd : d ∈ ds) (he : e ∈ ds) :
    area (interS ds) ≤ area (dsk d ∩ dsk e) :=
  ENNReal.toReal_mono (((measure_mono inter_subset_left).trans_lt
    (WP_N3a.volume_cdisk_ne_top _ _).lt_top).ne) (measure_mono fun _ hz => ⟨hz d hd, hz e he⟩)

theorem fallbackIv_sound (ds : List (Dk α)) : Encl (fallbackIv ds) (area (interS ds)) := by
  set A := area (interS ds)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hz : DirArith.isFin (DirArith.zeroDn : α) = true → val (DirArith.zeroDn : α) ≤ A :=
    fun h =>
    (ofDyadicDn_le 0 0 h).trans (by simpa using hA)
  have hstart : ∀ I : Ival α, (I.ok = true → A ≤ val I.hi) →
      Encl (Ival.mkChk DirArith.zeroDn I.hi I.ok) A := fun I hI =>
    Encl.mkChk fun hok hlo _ => ⟨hz hlo, hI hok⟩
  have hstep : ∀ acc J : Ival α, Encl acc A → (J.ok = true → A ≤ val J.hi) →
      Encl (Ival.mkChk DirArith.zeroDn (if DirArith.le acc.hi J.hi then acc.hi else J.hi)
        (acc.ok && J.ok)) A := by
    intro acc J h1 h2
    refine Encl.mkChk fun hok hlo _ => ⟨hz hlo, ?_⟩
    simp only [Bool.and_eq_true] at hok
    split_ifs
    · exact h1.le_hi hok.1
    · exact h2 hok.2
  have hfold : ∀ (Is : List (Ival α)) (acc : Ival α), Encl acc A →
      (∀ J ∈ Is, J.ok = true → A ≤ val J.hi) →
      Encl (Is.foldl (fun acc J => Ival.mkChk DirArith.zeroDn
        (if DirArith.le acc.hi J.hi then acc.hi else J.hi)
        (acc.ok && J.ok)) acc) A := by
    intro Is
    induction Is with
    | nil => intro acc h _; exact h
    | cons J Is ih =>
      intro acc h hJ
      exact ih _ (hstep acc J h (hJ J List.mem_cons_self))
        fun K hK => hJ K (List.mem_cons_of_mem _ hK)
  have hlens : ∀ I ∈ (List.range ds.length).flatMap (fun i => (List.range ds.length).filterMap
      fun j => if decide (i < j) then some (lens2 ds[i]! ds[j]!) else none),
      I.ok = true → A ≤ val I.hi := by
    intro I hI hok
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hI
    obtain ⟨i, hi, j, hj, hI⟩ := hI
    split_ifs at hI
    cases hI
    refine (area_interS_le ?_ ?_).trans ((lens2_sound _ _).le_hi hok)
    · rw [getElem!_pos ds i hi]
      exact List.getElem_mem hi
    · rw [getElem!_pos ds j hj]
      exact List.getElem_mem hj
  unfold fallbackIv
  dsimp only
  split
  · exact Encl.of_not_ok rfl
  · rename_i I Is hL
    rw [hL] at hlens
    exact hfold Is _ (hstart I (hlens I List.mem_cons_self))
      fun K hK => hlens K (List.mem_cons_of_mem _ hK)

theorem interS_one (d : Dk α) : interS [d] = dsk d := by
  ext z
  simp [interS]

theorem interS_two (d e : Dk α) : interS [d, e] = dsk d ∩ dsk e := by
  ext z
  simp [interS]

/-- **Soundness of `Union4.interIv`** (Lemma A.1): for disks with nonnegative radii, `interIv ds`
encloses the area of the intersection of the disks. -/
theorem interIv_sound {ds : List (Dk α)} (hr : ∀ d ∈ ds, 0 ≤ val d.r) :
    Encl (interIv ds) (area (interS ds)) := by
  unfold interIv
  split
  · exact Encl.of_not_ok rfl
  · rw [interS_one]
    exact diskIv_sound _ (hr _ List.mem_cons_self)
  · rw [interS_two]
    exact lens2_sound _ _
  · obtain ⟨hP, hPm⟩ := prune_sound ds.length ds
    split
    · exact Encl.of_not_ok rfl
    · rename_i d hd
      rw [← hP, hd, interS_one]
      exact diskIv_sound _ (hr _ (hPm _ (by rw [hd]; exact List.mem_cons_self)))
    · rename_i d e hd
      rw [← hP, hd, interS_two]
      exact lens2_sound _ _
    · dsimp only
      split_ifs
      · rw [← hP]
        exact generalIv_sound fun d hd => hr d (hPm d hd)
      · exact fallbackIv_sound ds

end

end WP_N8b

end TSPConstant
