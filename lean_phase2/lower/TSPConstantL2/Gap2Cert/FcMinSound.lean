/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FcSound
import TSPConstantL2.Gap2Cert.FcDeriv
import TSPConstantL2.Gap2Cert.GboxSound
import TSPCheckL2.Gap2.FcMin

/-!
# Soundness of `fcMinBox` (`TSPCheckL2/Gap2/FcMin.lean`)

`fcR κ c t u r₃ s = Λ(r₂, g, ρ)/(π r₂²)` with `r₂ = r₃ - s`, `g = g_{r₃}(r₃ + u)`, `ρ = r₃ + u`
is `fc` at every far point of norm `r₃ + u` (`fcx_eq_fcR`). On the box:

* `fcLoBox_le_fcR`, `fcHiBox_ge_fcR`: the plain box bounds;
* `fcDer_encl`: the two derivative enclosures contain `fcDL` with the rates `(1, 1/κ - 1, 1)`
  (along `r₃`) and `(-1, 0, 0)` (along `s`) at every point of the box;
* `fcMinBox_le_fcR`, **`fcMinBox_sound`**: `fcMinBox ≤ fc` at every configuration of the box, for
  `1/2 ≤ κ < 1`, by the mean-value rule `box_min_off` of `FcDeriv.lean` along the segments of
  the box (on each segment `Λ/(π r₂²)` is continuous and has the derivative `fcDL` off at most
  three points, `fcLine_slope`).
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC gPt rhoPt fcLoBox fcHiBox fcA fcB fcD fcCos FcDer fcDer fcMinBox
  pickA)
open TSPConstant.DirArithModel (val)
open BHHBounds (Pt euclidDist)
open TSPCheck.Elem (mulHi mulLo piHi piLo)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `fc` as a function of `(r₃, s)` at the radius `r₃ + u`. -/
def fcR (κ c t u r3 s : ℝ) : ℝ := fcQ (r3 - s) (Overlap.gR κ c t r3 (r3 + u)) (r3 + u)

theorem fcx_eq_fcR (κ c t : ℝ) {r3 s φ u : ℝ} (hr3 : 0 ≤ r3) (hr2 : 0 ≤ r3 - s) {x : Pt}
    (hx : nrm x = r3 + u) : fcx κ c t (pt2 r3 s φ) (pt3 r3) x = fcR κ c t u r3 s := by
  rw [fcx_eq_lens, nrm_pt2' hr2, nrm_pt3' hr3, hx]
  rfl

/-- The plain lower bound `fbl` at a point of the box. -/
theorem fcLoBox_le_fcR {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : 1 ≤ 1 / κ)
    {u r3lo r3hi slo shi : α} {r3 s : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi))
    (hs : s ∈ Icc (val slo) (val shi)) (hs0 : 0 ≤ s) (hr2 : 0 < r3 - s) (hu : 0 ≤ val u) :
    Lo (fcLoBox L u r3lo r3hi slo shi) (fcR κ c t (val u) r3 s) := by
  have hρ : 0 ≤ r3 + val u := by linarith
  have h := fcLoBox_sound hL hk (φ := 0) hr3 hs hs0 hr2 hu (x := pt3 (r3 + val u)) (nrm_pt3' hρ)
  rwa [fcx_eq_fcR κ c t (by linarith) hr2.le (nrm_pt3' hρ)] at h

/-- The plain upper bound `fbh` at a point of the box. -/
theorem fcHiBox_ge_fcR {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : 1 ≤ 1 / κ)
    {u r3lo r3hi slo shi : α} {r3 s : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi))
    (hs : s ∈ Icc (val slo) (val shi)) (hr2 : 0 < r3 - s) :
    Hi (fcHiBox L u r3lo r3hi slo shi) (fcR κ c t (val u) r3 s) := by
  unfold fcHiBox
  dsimp only
  rw [AF.lensHiF_fun]
  have hl0 := lens_nonneg (r3 - s) (Overlap.gR κ c t r3 (r3 + val u)) (r3 + val u)
  have hle1 : fcR κ c t (val u) r3 s ≤ 1 := by
    unfold fcR fcQ
    have := lens_le_pi_mul_sq_left hr2.le (Overlap.gR κ c t r3 (r3 + val u)) (r3 + val u)
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  refine hi_min ?_ ((hi_cUp (α := α) 1 0).mono (by simpa using hle1))
  have e : fcR κ c t (val u) r3 s = lens (r3 - s) (Overlap.gR κ c t r3 (r3 + val u)) (r3 + val u) /
      (Real.pi * (r3 - s) ^ 2) := by
    unfold fcR fcQ; rw [div_eq_inv_mul]
  rw [e]
  have hr2h : Hi (subUp r3hi slo, isFin r3hi && isFin slo && isFin (subUp r3hi slo)) (r3 - s) :=
    fun hf => by
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨f1, f2⟩, f3⟩ := hf
      have := DirArithModel.le_subUp r3hi slo f1 f2 f3
      exact ⟨f3, by linarith [hr3.2, hs.1]⟩
  have hr2l : Lo (subDn r3lo shi, isFin r3lo && isFin shi && isFin (subDn r3lo shi)) (r3 - s) :=
    fun hf => by
      simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨f1, f2⟩, f3⟩ := hf
      have := DirArithModel.subDn_le r3lo shi f1 f2 f3
      exact ⟨f3, by linarith [hr3.1, hs.2]⟩
  have hg : Hi ((gPt L u r3hi).hi, (gPt L u r3hi).ok) (Overlap.gR κ c t r3 (r3 + val u)) := by
    refine (hi_of_encl (gPt_encl hL u r3hi)).mono ?_
    unfold Overlap.gR
    have h1 : 0 ≤ (val r3hi - r3) * (1 / κ - 1) := mul_nonneg (by linarith [hr3.2]) (by linarith)
    have e : (val r3hi + val u - c - t) / κ - val r3hi - ((r3 + val u - c - t) / κ - r3) =
        (val r3hi - r3) * (1 / κ - 1) := by ring
    linarith
  have hρ : Lo ((rhoPt u r3lo).lo, (rhoPt u r3lo).ok) (r3 + val u) :=
    (lo_of_encl (rhoPt_encl u r3lo)).mono (by linarith [hr3.1])
  have hlh := Lens.lensHi_sound hr2h hg hρ
  have hden : Lo (mulLo piLo (mulLo (subDn r3lo shi, isFin r3lo && isFin shi &&
      isFin (subDn r3lo shi)) (subDn r3lo shi, isFin r3lo && isFin shi &&
      isFin (subDn r3lo shi)))) (Real.pi * (r3 - s) ^ 2) :=
    (lo_mul piLo_sound (lo_mul hr2l hr2l hr2.le hr2.le) Real.pi_pos.le
      (mul_nonneg hr2.le hr2.le)).mono (le_of_eq (by ring))
  exact hi_div hlh hden hl0

/-! ## The enclosures over the box -/

theorem encl_mkBox (lo hi : α) {x : ℝ} (h : x ∈ Icc (val lo) (val hi)) :
    Encl (Ival.mkChk lo hi true) x := Encl.mkChk fun _ _ _ => h

theorem fcA_encl {r3lo r3hi slo shi : α} {r3 s : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi))
    (hs : s ∈ Icc (val slo) (val shi)) : Encl (fcA r3lo r3hi slo shi) (r3 - s) :=
  (encl_mkBox r3lo r3hi hr3).sub (encl_mkBox slo shi hs)

theorem fcB_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (u : α) {r3lo r3hi : α}
    {r3 : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi)) :
    Encl (fcB L u r3lo r3hi) (Overlap.gR κ c t r3 (r3 + val u)) :=
  ((((Encl.point u).add hL.2.2.1).mul hL.1).add (hL.2.1.mul (encl_mkBox r3lo r3hi hr3))).congr
    (by unfold Overlap.gR; ring)

theorem fcD_encl (u : α) {r3lo r3hi : α} {r3 : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi)) :
    Encl (fcD u r3lo r3hi) (r3 + val u) :=
  (encl_mkBox r3lo r3hi hr3).add (Encl.point u)

theorem fcCos_encl {a b d : Ival α} {A B D : ℝ} (ha : Encl a A) (hb : Encl b B) (hd : Encl d D) :
    Encl (fcCos a b d) (lensCos A B D) :=
  (((hd.sqr.add ha.sqr).sub hb.sqr).div (((Encl.ofInt 2).mul hd).mul ha)).congr
    (by unfold lensCos; push_cast; ring)

/-- The derivative enclosures contain `fcDL` with the rates of the two coordinates. -/
theorem fcDer_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) {a b d F : Ival α}
    {A B D Fv : ℝ} (ha : Encl a A) (hb : Encl b B) (hd : Encl d D) (hF : Encl F Fv) (hA : A ≠ 0) :
    Encl (fcDer L a b d F).d3 (fcDL A B D Fv 1 (1 / κ - 1) 1) ∧
      Encl (fcDer L a b d F).ds (fcDL A B D Fv (-1) 0 0) := by
  have hca := fcCos_encl ha hb hd
  have hcb := fcCos_encl hb ha hd
  have hta := Lens.acosIv_sound .both hca
  have htb := Lens.acosIv_sound .both hcb
  rw [← AF.acosIvF_eq] at hta htb
  have hsa := (Encl.one.sub hca.sqr).sqrt
  have two : Encl (Ival.ofInt 2 : Ival α) 2 := (Encl.ofInt 2).congr (by norm_num)
  have hnum := ((two.mul ((hb.mul hL.2.1).mul htb)).sub (two.mul (ha.mul hsa))).add
    (two.mul (ha.mul hta))
  constructor
  · refine ((hnum.div (Lens.piIv_sound.mul ha.sqr)).sub ((two.mul hF).div ha)).congr ?_
    unfold fcDL lensDC
    ring
  · refine ((two.mul (hF.sub (hta.div Lens.piIv_sound))).div ha).congr ?_
    unfold fcDL lensDC
    field_simp
    ring

/-- `pickA` for a minimum gives the choice `PickMin` of `Pick.lean`. -/
theorem pickMin_of_pickA {lo hi dl dh : α} (hok : (pickA lo hi dl dh false).2.2 = true)
    (hlh : val lo ≤ val hi) :
    PickMin (val lo) (val hi) (val dl) (val dh) (val (pickA lo hi dl dh false).1)
      (val (pickA lo hi dl dh false).2.1) := by
  obtain ⟨hx, -, he, hc⟩ := pickA_spec false hok hlh
  refine ⟨hx, he, ?_⟩
  rcases hc with ⟨h0, h⟩ | ⟨h0, h⟩ | h
  · exact Or.inl ⟨h0, by rw [h]; rfl⟩
  · exact Or.inr (Or.inl ⟨h0, by rw [h]; rfl⟩)
  · exact Or.inr (Or.inr h)

/-! ## The main theorem -/

/-- **`fcMinBox` is a lower bound of `fc` over the box** (in the coordinates `(r₃, s)`). -/
theorem fcMinBox_le_fcR {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 1 / 2 ≤ κ)
    (hκ1 : κ < 1) {u r3lo r3hi slo shi : α} {r3 s : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi))
    (hs : s ∈ Icc (val slo) (val shi)) (hs0 : 0 ≤ s) (hr2 : 0 < r3 - s) (hu : 0 ≤ val u) :
    Lo (fcMinBox L u r3lo r3hi slo shi) (fcR κ c t (val u) r3 s) := by
  have hκ0 : 0 < κ := by linarith
  have hk : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
  have hk1 : 1 / κ - 1 ≠ 0 := by
    have : 1 < 1 / κ := by rw [lt_div_iff₀ hκ0]; linarith
    linarith
  have hk2 : 1 / κ ≤ 2 := by rw [div_le_iff₀ hκ0]; linarith
  have sk1 : (1 : ℝ) - 1 - (1 / κ - 1) ≠ 0 := by intro h; apply hk1; linarith
  have sk2 : (1 : ℝ) - 1 + (1 / κ - 1) ≠ 0 := by intro h; apply hk1; linarith
  have sk3 : (1 : ℝ) + 1 - (1 / κ - 1) ≠ 0 := by intro h; linarith
  have hfb := fcLoBox_le_fcR hL hk hr3 hs hs0 hr2 hu
  unfold fcMinBox
  dsimp only
  split_ifs with hok
  swap
  · exact hfb
  refine lo_max ?_ hfb
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, h3⟩, hS⟩, hp3⟩, hps⟩, hfp⟩, hv1⟩, hv⟩, hlr⟩, hls⟩, hsn⟩ := hok
  have vlr := (DirArithModel.leFin_sound hlr).2.2
  have vls := (DirArithModel.leFin_sound hls).2.2
  have vsn := (DirArithModel.isNonneg_sound hsn).2
  -- abbreviations
  set fb := fcLoBox L u r3lo r3hi slo shi with hfb_def
  set fh := fcHiBox L u r3lo r3hi slo shi with hfh_def
  set Fi : Ival α := Ival.mkChk fb.1 fh.1 (fb.2 && fh.2) with hFi
  set Dv := fcDer L (fcA r3lo r3hi slo shi) (fcB L u r3lo r3hi) (fcD u r3lo r3hi) Fi with hDv
  set G : ℝ → ℝ → ℝ := fun r s => fcR κ c t (val u) r s with hG
  -- positivity on the box
  have pos : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      0 < r - s ∧ 0 < Overlap.gR κ c t r (r + val u) ∧ 0 < r + val u := fun r hr s hs =>
    ⟨Encl.pos_of_certPos (fcA_encl hr hs) hA, Encl.pos_of_certPos (fcB_encl hL u hr) hB,
      Encl.pos_of_certPos (fcD_encl u hr) hD⟩
  -- the enclosure of `fc` over the box
  have hF : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      Encl Fi (G r s) := fun r hr s hs => by
    refine Encl.mkChk fun hok _ _ => ?_
    simp only [Bool.and_eq_true] at hok
    have h0 : 0 ≤ s := vsn.trans hs.1
    exact ⟨(fcLoBox_le_fcR hL hk hr hs h0 (pos r hr s hs).1 hu hok.1).2,
      (fcHiBox_ge_fcR hL hk hr hs (pos r hr s hs).1 hok.2).2⟩
  have hDer : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      Encl Dv.d3 (fcDL (r - s) (Overlap.gR κ c t r (r + val u)) (r + val u) (G r s) 1
        (1 / κ - 1) 1) ∧
      Encl Dv.ds (fcDL (r - s) (Overlap.gR κ c t r (r + val u)) (r + val u) (G r s) (-1) 0 0) :=
    fun r hr s hs => fcDer_encl hL (fcA_encl hr hs) (fcB_encl hL u hr) (fcD_encl u hr)
      (hF r hr s hs) (pos r hr s hs).1.ne'
  -- the two picks
  have P3 := pickMin_of_pickA hp3 vlr
  have Ps := pickMin_of_pickA hps vls
  -- the mean-value rule over the box
  have hbox := box_min_off (F := G)
    (F3 := fun r s => fcDL (r - s) (Overlap.gR κ c t r (r + val u)) (r + val u) (G r s) 1
      (1 / κ - 1) 1)
    (Fs := fun r s => fcDL (r - s) (Overlap.gR κ c t r (r + val u)) (r + val u) (G r s) (-1) 0 0)
    (a3 := val r3lo) (b3 := val r3hi) (as := val slo) (bs := val shi)
    (fun s hs => (fcLine_slope (a := fun r => r - s) (b := fun r => Overlap.gR κ c t r (r + val u))
      (d := fun r => r + val u) (a0 := -s) (a1 := 1) (b0 := (val u - c - t) / κ) (b1 := 1 / κ - 1)
      (d0 := val u) (d1 := 1) (fun x => by ring) (fun x => by unfold Overlap.gR; ring)
      (fun x => by ring) (fun r hr => pos r hr s hs) sk1
      sk2 sk3).1)
    (fun r hr => (fcLine_slope (a := fun s => r - s)
      (b := fun _ => Overlap.gR κ c t r (r + val u)) (d := fun _ => r + val u) (a0 := r) (a1 := -1)
      (b0 := Overlap.gR κ c t r (r + val u)) (b1 := 0) (d0 := r + val u) (d1 := 0)
      (fun x => by ring) (fun x => by ring) (fun x => by ring) (fun s hs => pos r hr s hs)
      (by norm_num) (by norm_num) (by norm_num)).1)
    (fun s hs => (fcLine_slope (a := fun r => r - s)
      (b := fun r => Overlap.gR κ c t r (r + val u)) (d := fun r => r + val u) (a0 := -s) (a1 := 1)
      (b0 := (val u - c - t) / κ) (b1 := 1 / κ - 1) (d0 := val u) (d1 := 1) (fun x => by ring)
      (fun x => by unfold Overlap.gR; ring) (fun x => by ring) (fun r hr => pos r hr s hs)
      sk1 sk2
      sk3).2)
    (fun r hr => (fcLine_slope (a := fun s => r - s)
      (b := fun _ => Overlap.gR κ c t r (r + val u)) (d := fun _ => r + val u) (a0 := r) (a1 := -1)
      (b0 := Overlap.gR κ c t r (r + val u)) (b1 := 0) (d0 := r + val u) (d1 := 0)
      (fun x => by ring) (fun x => by ring) (fun x => by ring) (fun s hs => pos r hr s hs)
      (by norm_num) (by norm_num) (by norm_num)).2)
    (d3l := val Dv.d3.lo) (d3h := val Dv.d3.hi) (dsl := val Dv.ds.lo) (dsh := val Dv.ds.hi)
    (fun r hr s hs => ⟨(hDer r hr s hs).1.lo_le h3, (hDer r hr s hs).1.le_hi h3⟩)
    (fun r hr s hs => ⟨(hDer r hr s hs).2.lo_le hS, (hDer r hr s hs).2.le_hi hS⟩)
    P3 Ps hr3 hs
  -- the point bound at the pick
  have hx3 := P3.1
  have hxs := Ps.1
  have hpt := fcLoBox_le_fcR hL hk (u := u) (r3lo := (pickA r3lo r3hi Dv.d3.lo Dv.d3.hi false).1)
    (r3hi := (pickA r3lo r3hi Dv.d3.lo Dv.d3.hi false).1)
    (slo := (pickA slo shi Dv.ds.lo Dv.ds.hi false).1)
    (shi := (pickA slo shi Dv.ds.lo Dv.ds.hi false).1) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    (vsn.trans hxs.1) (pos _ hx3 _ hxs).1 hu hfp
  have fe3 := (pickA_spec false hp3 vlr).2.1
  have fes := (pickA_spec false hps vls).2.1
  have r1 := DirArithModel.subDn_le _ _ hpt.1 fe3 hv1
  have r2 := DirArithModel.subDn_le _ _ hv1 fes hv
  intro _
  refine ⟨hv, ?_⟩
  have : G (val (pickA r3lo r3hi Dv.d3.lo Dv.d3.hi false).1)
      (val (pickA slo shi Dv.ds.lo Dv.ds.hi false).1) -
      val (pickA r3lo r3hi Dv.d3.lo Dv.d3.hi false).2.1 -
      val (pickA slo shi Dv.ds.lo Dv.ds.hi false).2.1 ≤ G r3 s := hbox
  simp only [hG] at this
  linarith [hpt.2]

/-- **`fcMinBox` is a lower bound of `fc`** at every configuration of the box and every far point
of norm `r₃ + u`. -/
theorem fcMinBox_sound {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hκ : 1 / 2 ≤ κ)
    (hκ1 : κ < 1) {u r3lo r3hi slo shi : α} {r3 s φ : ℝ} (hr3 : r3 ∈ Icc (val r3lo) (val r3hi))
    (hs : s ∈ Icc (val slo) (val shi)) (hs0 : 0 ≤ s) (hr2 : 0 < r3 - s) (hu : 0 ≤ val u) {x : Pt}
    (hx : nrm x = r3 + val u) :
    Lo (fcMinBox L u r3lo r3hi slo shi) (fcx κ c t (pt2 r3 s φ) (pt3 r3) x) := by
  rw [fcx_eq_fcR κ c t (by linarith) hr2.le hx]
  exact fcMinBox_le_fcR hL hκ hκ1 hr3 hs hs0 hr2 hu

end Gap2

end

end TSPConstantL2
