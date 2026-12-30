/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FarStepSound
import TSPConstantL2.Gap2Cert.AreaSound
import TSPConstantL2.Gap2Cert.FcMinSound
import TSPCheckL2.Gap2.FarTab

/-!
# Soundness of the far tables, part 4: the data of a normal step (`farPoint`, `normalStep`)

For a box `B`, a configuration `(r₃, s, φ)` in `B × [φ_lo, φ_hi]` and a step `[u_a, u_b]` with
`0 ≤ u_a ≤ u_b`:

* `famIv_encl`: the affine interval forms of `_far_point` enclose the coefficients of `famBox`;
  `hwS_sound`, `hwP_sound`: the half-widths are sure and possible arcs of the family on the step.
* `normalStep_arcsOK`: the twelve lists of a normal step are sure and possible lists (`ArcsOK`).
* `stepQ_ok`: the Poisson data of the step are valid (`StepOK`), with Lemma A for the areas
  (`κ` with `π²/12 ≤ 1/κ - 1`), the concavity rule `dQf_min_le` for `dQ`, and the tests of `o ∈ X`
  (monotone in `r₃` and `u` for `κ ≥ 1/2`).
* `fcl_le`: the box lower bound of `fc` at `u_a` bounds `fc` on the step (monotone along rays).
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (Hw AI ArcSets StepQ Acc8 AffIv gboxIv GboxRes haMinus haPlus LevelC aLo aHi
  koSure koNever fcLoBox Box famP famQ3 famQ2 famRR3 famRG famRB3 famRR2 famRB2 FarPt farPoint hwS
  hwP areaLo stepQ normalStep StepRec arc0S arc0P arcSure arcPoss angOk minLo)
open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)
open TSPCheck.Elem (withFlag zHi zLo)
open TSPCheckL2.Gap2 (qUp dqLo)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The conditions on `κ`: `1/2 ≤ κ < 1` and `π²/12 ≤ 1/κ - 1` (Lemma A); `κ = 0.54` meets them. -/
structure KapOk (κ : ℝ) : Prop where
  half : 1 / 2 ≤ κ
  lt1 : κ < 1
  lemA : Real.pi ^ 2 / 12 ≤ 1 / κ - 1

theorem KapOk.pos {κ : ℝ} (h : KapOk κ) : 0 < κ := by linarith [h.half]

theorem KapOk.lt2 {κ : ℝ} (h : KapOk κ) : 1 / κ - 1 < 2 := by
  have := h.pos
  have : 1 / κ ≤ 2 := by rw [div_le_iff₀ this]; linarith [h.half]
  linarith

/-! ## The six families at a grid point -/

/-- The `gbox` result of a family. -/
def fpG (P : FarPt α) : Fam → GboxRes α
  | .R3 => P.gR3
  | .G3 => P.gG3
  | .B3 => P.gB3
  | .R2 => P.gR2
  | .G2 => P.gG2
  | .B2 => P.gB2

/-- The interval forms of a family. -/
def famIv (L : LevelC α) (u : α) : Fam → AffIv α × AffIv α × AffIv α
  | .R3 => (famP u, famQ3, famRR3 L u)
  | .G3 => (famP u, famQ3, famRG L u)
  | .B3 => (famP u, famQ3, famRB3 L)
  | .R2 => (famP u, famQ2, famRR2 L u)
  | .G2 => (famP u, famQ2, famRG L u)
  | .B2 => (famP u, famQ2, famRB2 L)

theorem farPoint_g (L : LevelC α) (B : Box α) (u : α) (F : Fam) :
    fpG (farPoint L B u) F = gboxIv (famIv L u F).1 (famIv L u F).2.1 (famIv L u F).2.2 B.r3lo B.r3hi
      B.slo B.shi := by
  cases F <;> rfl

theorem encl_int (n : ℤ) {x : ℝ} (h : (n : ℝ) = x) : Encl (Ival.ofInt n : Ival α) x :=
  (Encl.ofInt n).congr h

theorem famIv_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (u : α) (F : Fam) :
    BoxEncl (famIv L u F).1 (famIv L u F).2.1 (famIv L u F).2.2 (famBox κ c t (val u) F) := by
  have hP : AffEncl (famP u) (val u) 1 0 :=
    ⟨Encl.point u, encl_int 1 (by simp [famBox]), encl_int 0 (by simp [famBox])⟩
  have hQ3 : AffEncl (famQ3 : AffIv α) 0 1 0 :=
    ⟨encl_int 0 (by simp [famBox]), encl_int 1 (by simp [famBox]), encl_int 0 (by simp [famBox])⟩
  have hQ2 : AffEncl (famQ2 : AffIv α) 0 1 (-1) :=
    ⟨encl_int 0 (by simp [famBox]), encl_int 1 (by simp [famBox]), encl_int (-1) (by simp [famBox])⟩
  have hU : Encl ((Ival.point u).mul L.ik) (val u / κ) :=
    ((Encl.point u).mul hL.1).congr (by ring)
  have hG : Encl (((Ival.point u).add L.ct).mul L.ik) ((val u - c - t) / κ) :=
    (((Encl.point u).add hL.2.2.1).mul hL.1).congr (by ring)
  cases F
  · exact ⟨hP, hQ3, hU, encl_int 0 (by simp [famBox]), encl_int 0 (by simp [famBox])⟩
  · exact ⟨hP, hQ3, hG, hL.2.1, encl_int 0 (by simp [famBox])⟩
  · exact ⟨hP, hQ3, hL.2.2.2, hL.2.1, encl_int 0 (by simp [famBox])⟩
  · exact ⟨hP, hQ2, hU, encl_int 0 (by simp [famBox]), hL.1⟩
  · exact ⟨hP, hQ2, hG, hL.2.1, encl_int 0 (by simp [famBox])⟩
  · exact ⟨hP, hQ2, hL.2.2.2, hL.2.1, hL.1.neg.congr (by simp [famBox])⟩

/-- The configuration lies in the box. -/
structure InBox (B : Box α) (r3 s : ℝ) : Prop where
  mr3 : r3 ∈ Icc (val B.r3lo) (val B.r3hi)
  ms : s ∈ Icc (val B.slo) (val B.shi)
  r3pos : 0 < r3
  r2pos : 0 < r3 - s
  s0 : 0 ≤ s
  r3loPos : 0 < val B.r3lo

/-- **Sure half-width of a family at a grid point.** -/
theorem hwS_sound {L : LevelC α} {κ c t r3 s φ ρa ρb : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {B : Box α} (hB : InBox B r3 s) (u : α) (F : Fam) (hρg : 0 < r3 + val u)
    (hstep : ∀ x, InStep ρa ρb x →
      if F.grows then r3 + val u ≤ nrm x else famR r3 s F ≤ nrm x ∧ nrm x ≤ r3 + val u) :
    SureAng (hwS (fpG (farPoint L B u) F)) (famMem κ c t r3 s φ F) (famAng φ F) ρa ρb := by
  intro x hx k hin
  rw [farPoint_g] at hin
  unfold hwS at hin
  split_ifs at hin with hok
  · obtain ⟨-, fg, -, hb⟩ := gboxIv_sound (famIv_encl hL u F) hok
    obtain ⟨-, h2, h3⟩ := hb r3 hB.mr3 s hB.ms
    obtain ⟨e1, e2⟩ := famBox_G κ c t (val u) r3 s F
    rw [e1] at h2
    rw [e2] at h3
    obtain ⟨hS, hR⟩ := haMinus_sound fg h2 h3
    exact fam_mem_of_sure hκ hκ1 F hB.r3pos hB.r2pos hρg hS hR (hstep x hx) k hin
  · exact absurd hin id

/-- **Possible half-width of a family at a grid point.** -/
theorem hwP_sound {L : LevelC α} {κ c t r3 s φ ρa ρb : ℝ} (hL : LevelValid L κ c t) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {B : Box α} (hB : InBox B r3 s) (u : α) (F : Fam) (hρg : 0 < r3 + val u)
    (hstep : ∀ x, InStep ρa ρb x →
      if F.grows then nrm x ≤ r3 + val u else famR r3 s F ≤ r3 + val u ∧ r3 + val u ≤ nrm x) :
    PossAng (hwP (fpG (farPoint L B u) F)) (famMem κ c t r3 s φ F) (famAng φ F) ρa ρb := by
  intro x hx hm k hk
  rw [farPoint_g]
  unfold hwP
  split_ifs with hok
  · obtain ⟨fg, -, -, hb⟩ := gboxIv_sound (famIv_encl hL u F) hok
    obtain ⟨h1, -, -⟩ := hb r3 hB.mr3 s hB.ms
    obtain ⟨e1, -⟩ := famBox_G κ c t (val u) r3 s F
    rw [e1] at h1
    exact inHw_of_fam_mem hκ hκ1 F hB.r3pos hB.r2pos hρg (haPlus_sound fg h1) (hstep x hx) hm k hk
  · trivial

/-! ## The arcs of a normal step -/

/-- **The twelve lists of a normal step.** -/
theorem normalStep_arcsOK {L : LevelC α} {κ c t r3 s φ : ℝ} (hL : LevelValid L κ c t)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hA : angOk (α := α) = true) {B : Box α} (hB : InBox B r3 s)
    {ua ub phl phh : α} (hua : 0 ≤ val ua) (hφ : φ ∈ Icc (val phl) (val phh)) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ Real.pi) :
    ArcsOK ((normalStep B ua ub (farPoint L B ua) (farPoint L B ub)).arcs phl phh) κ c t r3 s φ
      (r3 + val ua) (r3 + val ub) := by
  have hρa : 0 < r3 + val ua := by linarith [hB.r3pos]
  have hρb (x : Pt) (hx : InStep (r3 + val ua) (r3 + val ub) x) : 0 < r3 + val ub := by
    linarith [hx.1, hx.2]
  have hr2 : r3 - s ≤ r3 := by linarith [hB.s0]
  -- growing families: sure at `u_a`, possible at `u_b`
  have gS : ∀ F : Fam, F.grows = true →
      SureAng (hwS (fpG (farPoint L B ua) F)) (famMem κ c t r3 s φ F) (famAng φ F)
        (r3 + val ua) (r3 + val ub) := fun F hF =>
    hwS_sound hL hκ hκ1 hB ua F hρa fun x hx => by rw [hF]; exact hx.1.le
  have gP : ∀ F : Fam, F.grows = true →
      PossAng (hwP (fpG (farPoint L B ub) F)) (famMem κ c t r3 s φ F) (famAng φ F)
        (r3 + val ua) (r3 + val ub) := by
    intro F hF x hx
    exact hwP_sound hL hκ hκ1 hB ub F (hρb x hx) (fun y hy => by rw [hF]; exact hy.2) x hx
  -- shrinking families: sure at `u_b`, possible at `u_a`
  have bS : ∀ F : Fam, F.grows = false → famR r3 s F ≤ r3 →
      SureAng (hwS (fpG (farPoint L B ub) F)) (famMem κ c t r3 s φ F) (famAng φ F)
        (r3 + val ua) (r3 + val ub) := by
    intro F hF hR x hx
    exact hwS_sound hL hκ hκ1 hB ub F (hρb x hx) (fun y hy => by
      rw [hF]; exact ⟨by linarith [hy.1], hy.2⟩) x hx
  have bP : ∀ F : Fam, F.grows = false → famR r3 s F ≤ r3 →
      PossAng (hwP (fpG (farPoint L B ua) F)) (famMem κ c t r3 s φ F) (famAng φ F)
        (r3 + val ua) (r3 + val ub) := fun F hF hR =>
    hwP_sound hL hκ hκ1 hB ua F hρa fun y hy => by
      rw [hF]; exact ⟨by linarith, hy.1.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact arc0S_sound (gS .R3 rfl)
  · exact arc0S_sound (gS .G3 rfl)
  · exact arc0S_sound (bS .B3 rfl le_rfl)
  · exact arc0P_sound hA (gP .R3 rfl)
  · exact arc0P_sound hA (gP .G3 rfl)
  · exact arc0P_sound hA (bP .B3 rfl le_rfl)
  · exact arcSure_sound hA hφ (gS .R2 rfl)
  · exact arcSure_sound hA hφ (gS .G2 rfl)
  · exact arcSure_sound hA hφ (bS .B2 rfl hr2)
  · exact arcPoss_sound hA hφ hφ0 hφ1 (gP .R2 rfl)
  · exact arcPoss_sound hA hφ hφ0 hφ1 (gP .G2 rfl)
  · exact arcPoss_sound hA hφ hφ0 hφ1 (bP .B2 rfl hr2)

/-! ## The Poisson data of a normal step -/

/-- The clamped lower area bound and its real value. -/
def aLval (p : α × Bool) : ℝ := if (areaLo p).2 then val (areaLo p).1 else 0

theorem areaLo_spec {p : α × Bool} {A : ℝ} (hA0 : 0 ≤ A) (hp : Lo p A) (h : (areaLo p).2 = true) :
    isFin (areaLo p).1 = true ∧ 0 ≤ val (areaLo p).1 ∧ val (areaLo p).1 ≤ A := by
  unfold areaLo at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨f, v⟩ := isNonneg_sound hc.2
    exact ⟨f, v, (hp hc.1).2⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨f, v1⟩ := isNonneg_sound h.1
    obtain ⟨-, v2⟩ := isNonpos_sound h.2
    exact ⟨f, v1, by linarith⟩

theorem aLval_nonneg (p : α × Bool) : 0 ≤ aLval p := by
  unfold aLval
  split_ifs with h
  · unfold areaLo at h ⊢
    split_ifs at h ⊢ with hc
    · simp only [Bool.and_eq_true] at hc
      exact (isNonneg_sound hc.2).2
    · simp only [Bool.and_eq_true] at h
      exact (isNonneg_sound h.1).2
  · exact le_rfl

/-- `Ax` as `A(r₃, |x| - r₃)`. -/
theorem Ax_cfg (κ c t r3 : ℝ) (hr3 : 0 ≤ r3) (x : Pt) :
    Ax κ c t (pt3 r3) x = Aform κ c t r3 (nrm x - r3) := by
  rw [Ax_eq_Aform, nrm_pt3' hr3]

theorem Ax_nonneg (κ c t : ℝ) (p3 x : Pt) : 0 ≤ Ax κ c t p3 x := ENNReal.toReal_nonneg

/-- `o ∈ X` from the test at `(u_a, r₃^{hi})`. -/
theorem origin_mem_of_koSure {L : LevelC α} {κ c t r3 : ℝ} (hL : LevelValid L κ c t) (hK : KapOk κ)
    {u r3hi : α} (h : koSure L u r3hi = true) (hr3 : r3 ≤ val r3hi) {x : Pt}
    (hx : r3 + val u ≤ nrm x) : ((0, 0) : Pt) ∈ gdisk κ c t r3 x := by
  have hκ := hK.pos
  have h1 := koSure_sound hL h
  rw [origin_mem_gdisk_iff hκ (show nrm x = r3 + (nrm x - r3) by ring)]
  unfold Overlap.gR at h1
  have h2 : val r3hi + val u ≤ (val r3hi + val u - c - t) / κ - val r3hi := h1
  rw [le_sub_iff_add_le, le_div_iff₀ hκ] at h2
  have e1 : (2 * κ - 1) * r3 ≤ (2 * κ - 1) * val r3hi :=
    mul_le_mul_of_nonneg_left hr3 (by linarith [hK.half])
  have e2 : (1 - κ) * val u ≤ (1 - κ) * (nrm x - r3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hK.lt1])
  nlinarith

/-- `o ∉ X` from the test at `(u_b, r₃^{lo})`. -/
theorem origin_not_mem_of_koNever {L : LevelC α} {κ c t r3 : ℝ} (hL : LevelValid L κ c t)
    (hK : KapOk κ) {u r3lo : α} (h : koNever L u r3lo = true) (hr3 : val r3lo ≤ r3) {x : Pt}
    (hx : nrm x ≤ r3 + val u) : ((0, 0) : Pt) ∉ gdisk κ c t r3 x := by
  have hκ := hK.pos
  have h1 := koNever_sound hL h
  rw [origin_mem_gdisk_iff hκ (show nrm x = r3 + (nrm x - r3) by ring)]
  unfold Overlap.gR at h1
  have h2 : (val r3lo + val u - c - t) / κ - val r3lo < val r3lo + val u := h1
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hκ] at h2
  have e1 : (2 * κ - 1) * val r3lo ≤ (2 * κ - 1) * r3 :=
    mul_le_mul_of_nonneg_left hr3 (by linarith [hK.half])
  have e2 : (1 - κ) * (nrm x - r3) ≤ (1 - κ) * val u :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hK.lt1])
  intro hc
  nlinarith

theorem hi_withFlag_of {p : α × Bool} {x : ℝ} (c : Bool) (h : c = true → Hi p x) :
    Hi (withFlag c p) x := by
  intro hp
  simp only [withFlag, Bool.and_eq_true] at hp
  exact h hp.1 hp.2

theorem lo_withFlag_of {p : α × Bool} {x : ℝ} (c : Bool) (h : c = true → Lo p x) :
    Lo (withFlag c p) x := by
  intro hp
  simp only [withFlag, Bool.and_eq_true] at hp
  exact h hp.1 hp.2

theorem areaLo_nonneg {p : α × Bool} (h : (areaLo p).2 = true) :
    isFin (areaLo p).1 = true ∧ 0 ≤ val (areaLo p).1 := by
  unfold areaLo at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true] at hc
    exact isNonneg_sound hc.2
  · simp only [Bool.and_eq_true] at h
    exact isNonneg_sound h.1

/-- The step points have `A_x ≥ A(r₃^{lo}, u_a)` and `A_x ≤ A(r₃^{hi}, u_b)` (Lemma A). -/
theorem Ax_step {κ c t r3 s : ℝ} (hK : KapOk κ) {B : Box α} (hB : InBox B r3 s) {ua ub : α}
    (hua : 0 ≤ val ua) {x : Pt} (hx : InStep (r3 + val ua) (r3 + val ub) x) :
    Aform κ c t (val B.r3lo) (val ua) ≤ Ax κ c t (pt3 r3) x ∧
      Ax κ c t (pt3 r3) x ≤ Aform κ c t (val B.r3hi) (val ub) := by
  have hκ := hK.pos
  rw [Ax_cfg κ c t r3 hB.r3pos.le]
  exact ⟨Aform_box hκ hK.lt1.le hK.lemA hK.lt2 hB.r3loPos hB.mr3.1 hua (by linarith [hx.1]),
    Aform_box_hi hκ hK.lt1.le hK.lemA hK.lt2 hB.r3pos hB.mr3.2 (by linarith [hx.1])
      (by linarith [hx.2])⟩

/-- **The Poisson data of a normal step.** -/
theorem stepQ_ok {L : LevelC α} {κ c t r3 s : ℝ} (hL : LevelValid L κ c t) (hK : KapOk κ)
    {B : Box α} (hB : InBox B r3 s) {ua ub : α} (hua : 0 ≤ val ua) :
    StepOK (stepQ (farPoint L B ua) (farPoint L B ub)) κ c t r3 (r3 + val ua) (r3 + val ub)
      (aLval (farPoint L B ua).alo) := by
  have hlo : ∀ x, InStep (r3 + val ua) (r3 + val ub) x →
      Lo (farPoint L B ua).alo (Ax κ c t (pt3 r3) x) := fun x hx =>
    (aLo_sound hL ua B.r3lo).mono (Ax_step hK hB hua hx).1
  have hhi : ∀ x, InStep (r3 + val ua) (r3 + val ub) x →
      Hi (farPoint L B ub).ahi (Ax κ c t (pt3 r3) x) := fun x hx =>
    (aHi_sound hL ub B.r3hi (by linarith [hB.mr3.2, hB.r3pos, hx.1, hx.2])).mono
      (Ax_step hK hB hua hx).2
  refine ⟨aLval_nonneg _, ?_, ?_, ?_, ?_⟩
  · -- `qUp`
    intro k
    have hq : ∀ j, Hi (withFlag (areaLo (farPoint L B ua).alo).2
        (qUp (areaLo (farPoint L B ua).alo).1 j)) (Qf j (aLval (farPoint L B ua).alo)) := by
      intro j
      refine hi_withFlag_of _ fun ha => ?_
      have h0 := (areaLo_nonneg ha).2
      have := qUp_sound h0 j le_rfl
      unfold aLval; rw [if_pos ha]; exact this
    rcases k with _ | _ | _ | k
    · exact hq 0
    · exact hq 1
    · exact hq 2
    · show Hi zHi _
      rw [Qf_three_le (by omega)]; exact hi_zHi le_rfl
  · -- the lower area
    intro x hx
    unfold aLval
    split_ifs with ha
    · exact (areaLo_spec (Ax_nonneg _ _ _ _ _) (hlo x hx) ha).2.2
    · exact Ax_nonneg _ _ _ _ _
  · -- `dQ`
    intro x hx k
    set A := Ax κ c t (pt3 r3) x
    have hd : ∀ j, j < 3 → Lo (minLo (withFlag (areaLo (farPoint L B ua).alo).2
        (dqLo (areaLo (farPoint L B ua).alo).1 j))
        (withFlag (farPoint L B ub).ahi.2 (dqLo (farPoint L B ub).ahi.1 j))) (dQf j A) := by
      intro j _
      refine minLo_sound ?_
      by_cases ha : (areaLo (farPoint L B ua).alo).2 = true
      · by_cases hb : (farPoint L B ub).ahi.2 = true
        · obtain ⟨-, a0, aA⟩ := areaLo_spec (Ax_nonneg _ _ _ _ _) (hlo x hx) ha
          obtain ⟨-, bA⟩ := hhi x hx hb
          rcases min_le_iff.1 (dQf_min_le j a0 aA bA) with h | h
          · exact Or.inl (lo_withFlag _ ((dqLo_sound a0 j).mono h))
          · exact Or.inr (lo_withFlag _ ((dqLo_sound ((Ax_nonneg _ _ _ _ _).trans bA) j).mono h))
        · exact Or.inr (lo_withFlag_of _ fun h => absurd h hb)
      · exact Or.inl (lo_withFlag_of _ fun h => absurd h ha)
    rcases k with _ | _ | _ | k
    · exact hd 0 (by norm_num)
    · exact hd 1 (by norm_num)
    · exact hd 2 (by norm_num)
    · show Lo zLo _
      exact lo_zLo (dQf_nonneg _ _)
  · -- `o ∈ X`
    intro x hx
    simp only [stepQ, farPoint]
    rw [bit_eq_ite]
    by_cases hS : koSure L ua B.r3hi = true
    · have hm := origin_mem_of_koSure hL hK hS hB.mr3.2 hx.1.le
      rw [if_pos hm]
      by_cases hN : koNever L ub B.r3lo = true
      · exact absurd hm (origin_not_mem_of_koNever hL hK hN hB.mr3.1 hx.2)
      · simp [hS, hN]
    · by_cases hN : koNever L ub B.r3lo = true
      · rw [if_neg (origin_not_mem_of_koNever hL hK hN hB.mr3.1 hx.2)]
        simp [hS, hN]
      · simp only [hS, hN, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, true_and]
        split_ifs <;> omega

/-- **`fc` on the step** from the box bound at `u_a`. -/
theorem fcl_le {L : LevelC α} {κ c t r3 s φ : ℝ} (hL : LevelValid L κ c t) (hK : KapOk κ)
    {B : Box α} (hB : InBox B r3 s) {ua ub : α} (hua : 0 ≤ val ua)
    (hf : (farPoint L B ua).fcl.2 = true) {x : Pt} (hx : InStep (r3 + val ua) (r3 + val ub) x) :
    val (farPoint L B ua).fcl.1 ≤ fcx κ c t (pt2 r3 s φ) (pt3 r3) x := by
  have hκ := hK.pos
  have hρ : 0 ≤ r3 + val ua := by linarith [hB.r3pos]
  have hx' : nrm (ray (eθ (argPt x)) (r3 + val ua)) = r3 + val ua := nrm_ray (eθ_norm _) hρ
  have h1 := fcMinBox_sound hL hK.half hK.lt1 (u := ua) (φ := φ) hB.mr3 hB.ms hB.s0 hB.r2pos hua hx'
    hf
  have h2 := fcx_ray_mono (c := c) (t := t) hκ hK.lt1.le (pt2 r3 s φ) (pt3 r3) (eθ_norm (argPt x)) hρ hx.1.le
  rw [← x_eq_ray x] at h2
  exact h1.2.trans h2

end Gap2

end

end TSPConstantL2
