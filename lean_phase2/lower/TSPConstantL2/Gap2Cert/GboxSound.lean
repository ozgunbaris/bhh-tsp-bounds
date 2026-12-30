/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Pick
import TSPConstantL2.Gap2.Monotone
import TSPCheckL2.Gap2.Gbox
import TSPConstant.Num.IntervalSound
import TSPConstant.Num.ElemSound.Trig
import TSPConstantL2.Gap2Cert.AtanFastEq

/-!
# Soundness of `gboxIv`, `haMinus`, `haPlus` (`TSPCheckL2/Gap2/Gbox.lean`)

* `gboxIv_sound`: if the flag of `gboxIv P Q R r3lo r3hi slo shi` is set and `P, Q, R` enclose the
  coefficients of a real `AffBox`, then at every point of the box
  `gmin ≤ γ(r₃, s) ≤ gmax` and `Rmin ≤ R(r₃, s)` (the rule of `Pick.lean` with interval
  enclosures of the partial derivatives).
* `haMinus_sound`: `γ ≤ gmax` and `Rmin ≤ R` give `SureHw (haMinus gmax Rmin) γ` (every angle
  `δ` of the sure arc has `γ ≤ cos δ`) and `R ≥ 0` unless the arc is empty.
* `haPlus_sound`: `gmin ≤ γ` gives `PossHw (haPlus gmin) γ` (every angle `|δ| ≤ π` with
  `γ ≤ cos δ` lies in the possible arc).
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2 (AffIv gamIv dgamIv zeroIv mulZ divZ dgamIvZ pickA GboxRes gboxIv Hw haMinus
  haPlus)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Interval pieces -/

/-- `A` encloses the coefficients `(C₀, C₁, C₂)`. -/
def AffEncl (A : AffIv α) (C0 C1 C2 : ℝ) : Prop :=
  Encl A.c0 C0 ∧ Encl A.c1 C1 ∧ Encl A.c2 C2

theorem AffEncl.eval {A : AffIv α} {C0 C1 C2 : ℝ} (h : AffEncl A C0 C1 C2) {I J : Ival α}
    {x y : ℝ} (hI : Encl I x) (hJ : Encl J y) : Encl (A.eval I J) (C0 + C1 * x + C2 * y) :=
  (h.1.add (h.2.1.mul hI)).add (h.2.2.mul hJ)

theorem gamIv_encl {ρI rI RI : Ival α} {ρ r R : ℝ} (hρ : Encl ρI ρ) (hr : Encl rI r)
    (hR : Encl RI R) : Encl (gamIv ρI rI RI) (gam ρ r R) :=
  (((hρ.sqr.add hr.sqr).sub hR.sqr).div ((Encl.ofInt 2).mul (hρ.mul hr))).congr (by
    unfold gam; push_cast; ring)

theorem dgamIv_encl {ρI rI RI γI pI qI SI : Ival α} {ρ r R px qx Rx : ℝ} (hρ : Encl ρI ρ)
    (hr : Encl rI r) (hR : Encl RI R) (hγ : Encl γI (gam ρ r R)) (hp : Encl pI px)
    (hq : Encl qI qx) (hS : Encl SI Rx) :
    Encl (dgamIv ρI rI RI γI pI qI SI) (dgamF ρ r R px qx Rx) :=
  (((((hρ.mul hp).add (hr.mul hq)).sub (hR.mul hS)).div (hρ.mul hr)).sub
    (hγ.mul ((hp.div hρ).add (hq.div hr)))).congr rfl

/-- A certified zero interval encloses only `0`. -/
theorem zeroIv_eq {I : Ival α} {x : ℝ} (h : Encl I x) (hz : zeroIv I = true) : x = 0 := by
  simp only [zeroIv, Bool.and_eq_true] at hz
  obtain ⟨⟨hok, h1⟩, h2⟩ := hz
  have a := (isNonneg_sound h1).2
  have b := (isNonpos_sound h2).2
  linarith [h.lo_le hok, h.le_hi hok]

theorem encl_zeroIv {x : ℝ} (hx : x = 0) : Encl (Ival.zero : Ival α) x :=
  (Encl.ofInt (α := α) 0).congr (by rw [hx]; simp)

theorem mulZ_encl {I c : Ival α} {x y : ℝ} (hI : Encl I x) (hc : Encl c y) :
    Encl (mulZ I c) (x * y) := by
  unfold mulZ
  split_ifs with hz
  · exact encl_zeroIv (by rw [zeroIv_eq hc hz, mul_zero])
  · exact hI.mul hc

theorem divZ_encl {c I : Ival α} {y x : ℝ} (hc : Encl c y) (hI : Encl I x) :
    Encl (divZ c I) (y / x) := by
  unfold divZ
  split_ifs with hz
  · exact encl_zeroIv (by rw [zeroIv_eq hc hz, zero_div])
  · exact hc.div hI

/-- `dgamIvZ` encloses the derivative `dgamF` (as `dgamIv_encl`). -/
theorem dgamIvZ_encl {ρI rI RI γI pI qI SI : Ival α} {ρ r R px qx Rx : ℝ} (hρ : Encl ρI ρ)
    (hr : Encl rI r) (hR : Encl RI R) (hγ : Encl γI (gam ρ r R)) (hp : Encl pI px)
    (hq : Encl qI qx) (hS : Encl SI Rx) :
    Encl (dgamIvZ ρI rI RI γI pI qI SI) (dgamF ρ r R px qx Rx) := by
  unfold dgamIvZ
  split_ifs with hz
  · simp only [Bool.and_eq_true] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    refine encl_zeroIv ?_
    rw [zeroIv_eq hp h1, zeroIv_eq hq h2, zeroIv_eq hS h3]
    unfold dgamF
    simp
  · exact (((((mulZ_encl hρ hp).add (mulZ_encl hr hq)).sub (mulZ_encl hR hS)).div
      (hρ.mul hr)).sub (hγ.mul ((divZ_encl hp hρ).add (divZ_encl hq hr)))).congr rfl

/-- The interval of the box. -/
theorem encl_box {lo hi : α} {x : ℝ} (h : x ∈ Icc (val lo) (val hi)) :
    Encl (Ival.mkChk lo hi true) x :=
  Encl.mkChk fun _ _ _ => h

/-! ## `pickA` -/

theorem pickA_spec {lo hi dl dh : α} (wantMax : Bool) (hok : (pickA lo hi dl dh wantMax).2.2 = true)
    (hlh : val lo ≤ val hi) :
    val (pickA lo hi dl dh wantMax).1 ∈ Icc (val lo) (val hi) ∧
      isFin (pickA lo hi dl dh wantMax).2.1 = true ∧ 0 ≤ val (pickA lo hi dl dh wantMax).2.1 ∧
      ((0 ≤ val dl ∧ (pickA lo hi dl dh wantMax).1 = (if wantMax then hi else lo)) ∨
        (val dh ≤ 0 ∧ (pickA lo hi dl dh wantMax).1 = (if wantMax then lo else hi)) ∨
        ∀ y ∈ Icc (val lo) (val hi), max (val dh) (-val dl) * |y - val (pickA lo hi dl dh wantMax).1| ≤
          val (pickA lo hi dl dh wantMax).2.1) := by
  have hm1 : ∀ b : Bool, val (if b = true then hi else lo) ∈ Icc (val lo) (val hi) := by
    intro b; cases b <;> simp [hlh]
  have hm2 : ∀ b : Bool, val (if b = true then lo else hi) ∈ Icc (val lo) (val hi) := by
    intro b; cases b <;> simp [hlh]
  unfold pickA at hok ⊢
  by_cases h1 : isNonneg dl = true
  · rw [if_pos h1] at hok ⊢
    exact ⟨hm1 wantMax, hok, zero_le_val_zeroUp hok, Or.inl ⟨(isNonneg_sound h1).2, rfl⟩⟩
  rw [if_neg h1] at hok ⊢
  by_cases h2 : isNonpos dh = true
  · rw [if_pos h2] at hok ⊢
    exact ⟨hm2 wantMax, hok, zero_le_val_zeroUp hok,
      Or.inr (Or.inl ⟨(isNonpos_sound h2).2, rfl⟩)⟩
  rw [if_neg h2] at hok ⊢
  dsimp only at hok ⊢
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨fdl, fdh⟩, hlm⟩, hmh⟩, hhw⟩, hdm⟩, he⟩ := hok
    obtain ⟨-, fm, vlm⟩ := leFin_sound hlm
    obtain ⟨-, -, vmh⟩ := leFin_sound hmh
    set m := mulDn (ofDyadicDn (α := α) 1 1) (addDn lo hi)
    obtain ⟨f1, f2, fhw, vhw⟩ := maxChk_spec hhw
    obtain ⟨fdh', fndl, fdm, vdm⟩ := maxChk_spec hdm
    obtain ⟨fe, ve⟩ := isNonneg_sound he
    have flo : isFin lo = true := (leFin_sound hlm).1
    have fhi : isFin hi = true := (leFin_sound hmh).2.1
    have s1 := le_subUp m lo fm flo f1
    have s2 := le_subUp hi m fhi fm f2
    have hneg := (val_neg dl fdl).2
    rw [hneg] at vdm
    have hmul := le_mulUp _ _ fdm fhw fe
    refine ⟨⟨vlm, vmh⟩, fe, ve, Or.inr (Or.inr fun y hy => ?_)⟩
    have hyw : |y - val m| ≤ val (maxChk (subUp m lo) (subUp hi m)).1 := by
      rw [vhw, abs_le]
      constructor
      · have := le_max_left (val (subUp m lo)) (val (subUp hi m)); linarith [hy.1]
      · have := le_max_right (val (subUp m lo)) (val (subUp hi m)); linarith [hy.2]
    have hw0 : 0 ≤ val (maxChk (subUp m lo) (subUp hi m)).1 := (abs_nonneg _).trans hyw
    rcases le_or_gt 0 (max (val dh) (-val dl)) with hM | hM
    · calc max (val dh) (-val dl) * |y - val m|
          ≤ max (val dh) (-val dl) * val (maxChk (subUp m lo) (subUp hi m)).1 :=
            mul_le_mul_of_nonneg_left hyw hM
        _ = val (maxChk dh (DirArith.neg dl)).1 * val (maxChk (subUp m lo) (subUp hi m)).1 := by
            rw [vdm]
        _ ≤ _ := hmul
    · exact (mul_nonpos_of_nonpos_of_nonneg hM.le (abs_nonneg _)).trans ve

theorem pickA_max {lo hi dl dh : α} (hok : (pickA lo hi dl dh true).2.2 = true)
    (hlh : val lo ≤ val hi) :
    PickMax (val lo) (val hi) (val dl) (val dh) (val (pickA lo hi dl dh true).1)
      (val (pickA lo hi dl dh true).2.1) := by
  obtain ⟨h1, -, h2, h3⟩ := pickA_spec true hok hlh
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | c
  · exact Or.inl ⟨a, by rw [b]; rfl⟩
  · exact Or.inr (Or.inl ⟨a, by rw [b]; rfl⟩)
  · exact Or.inr (Or.inr c)

theorem pickA_min {lo hi dl dh : α} (hok : (pickA lo hi dl dh false).2.2 = true)
    (hlh : val lo ≤ val hi) :
    PickMin (val lo) (val hi) (val dl) (val dh) (val (pickA lo hi dl dh false).1)
      (val (pickA lo hi dl dh false).2.1) := by
  obtain ⟨h1, -, h2, h3⟩ := pickA_spec false hok hlh
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | c
  · exact Or.inl ⟨a, by rw [b]; rfl⟩
  · exact Or.inr (Or.inl ⟨a, by rw [b]; rfl⟩)
  · exact Or.inr (Or.inr c)

/-! ## `gboxIv` -/

/-- The enclosure of `AffBox` coefficients by three affine interval forms. -/
def BoxEncl (P Q R : AffIv α) (B : AffBox) : Prop :=
  AffEncl P B.p0 B.p1 B.p2 ∧ AffEncl Q B.q0 B.q1 B.q2 ∧ AffEncl R B.R0 B.R1 B.R2

/-- **Soundness of `gboxIv`.** -/
theorem gboxIv_sound {P Q R : AffIv α} {B : AffBox} (hB : BoxEncl P Q R B)
    {r3lo r3hi slo shi : α} (hok : (gboxIv P Q R r3lo r3hi slo shi).ok = true) :
    isFin (gboxIv P Q R r3lo r3hi slo shi).gmin = true ∧
      isFin (gboxIv P Q R r3lo r3hi slo shi).gmax = true ∧
      isFin (gboxIv P Q R r3lo r3hi slo shi).Rmin = true ∧
    ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      val (gboxIv P Q R r3lo r3hi slo shi).gmin ≤ B.G r s ∧
        B.G r s ≤ val (gboxIv P Q R r3lo r3hi slo shi).gmax ∧
        val (gboxIv P Q R r3lo r3hi slo shi).Rmin ≤ B.RR r s := by
  obtain ⟨hP, hQ, hR⟩ := hB
  simp only [gboxIv, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr3, hs⟩, hρp⟩, hrp⟩, hgok⟩, hRok⟩, hd3⟩, hds⟩, ha3⟩, has⟩, hb3⟩,
    hbs⟩, hgM⟩, hgm⟩, fM2⟩, fM1⟩, fm2⟩, fm1⟩, hiM⟩, loM⟩ := hok
  obtain ⟨-, -, vr3⟩ := leFin_sound hr3
  obtain ⟨-, -, vs⟩ := leFin_sound hs
  -- the enclosures at a point of the box
  set I3 := Ival.mkChk r3lo r3hi true
  set Is := Ival.mkChk slo shi true
  have eρ : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      Encl (P.eval I3 Is) (B.rho r s) := fun r hr s hs => hP.eval (encl_box hr) (encl_box hs)
  have er : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      Encl (Q.eval I3 Is) (B.rr r s) := fun r hr s hs => hQ.eval (encl_box hr) (encl_box hs)
  have eR : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      Encl (R.eval I3 Is) (B.RR r s) := fun r hr s hs => hR.eval (encl_box hr) (encl_box hs)
  have eg : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      Encl (gamIv (P.eval I3 Is) (Q.eval I3 Is) (R.eval I3 Is)) (B.G r s) :=
    fun r hr s hs => gamIv_encl (eρ r hr s hs) (er r hr s hs) (eR r hr s hs)
  have hpos : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      0 < B.rho r s ∧ 0 < B.rr r s := fun r hr s hs =>
    ⟨Encl.pos_of_certPos (eρ r hr s hs) hρp, Encl.pos_of_certPos (er r hr s hs) hrp⟩
  set g := gamIv (P.eval I3 Is) (Q.eval I3 Is) (R.eval I3 Is)
  set d3 := dgamIvZ (P.eval I3 Is) (Q.eval I3 Is) (R.eval I3 Is) g P.c1 Q.c1 R.c1
  set ds := dgamIvZ (P.eval I3 Is) (Q.eval I3 Is) (R.eval I3 Is) g P.c2 Q.c2 R.c2
  have e3 : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      B.G3 r s ∈ Icc (val d3.lo) (val d3.hi) := fun r hr s hs => by
    have h := dgamIvZ_encl (eρ r hr s hs) (er r hr s hs) (eR r hr s hs) (eg r hr s hs) hP.2.1
      hQ.2.1 hR.2.1
    exact ⟨h.lo_le hd3, h.le_hi hd3⟩
  have es : ∀ r ∈ Icc (val r3lo) (val r3hi), ∀ s ∈ Icc (val slo) (val shi),
      B.Gs r s ∈ Icc (val ds.lo) (val ds.hi) := fun r hr s hs => by
    have h := dgamIvZ_encl (eρ r hr s hs) (er r hr s hs) (eR r hr s hs) (eg r hr s hs) hP.2.2
      hQ.2.2 hR.2.2
    exact ⟨h.lo_le hds, h.le_hi hds⟩
  have hbox := B.gam_box hpos e3 es
  have pM3 := pickA_max ha3 vr3
  have pMs := pickA_max has vs
  have pm3 := pickA_min hb3 vr3
  have pms := pickA_min hbs vs
  -- the values at the picked points
  have epM := gamIv_encl (hP.eval (Encl.point (pickA r3lo r3hi d3.lo d3.hi true).1)
      (Encl.point (pickA slo shi ds.lo ds.hi true).1))
    (hQ.eval (Encl.point (pickA r3lo r3hi d3.lo d3.hi true).1)
      (Encl.point (pickA slo shi ds.lo ds.hi true).1))
    (hR.eval (Encl.point (pickA r3lo r3hi d3.lo d3.hi true).1)
      (Encl.point (pickA slo shi ds.lo ds.hi true).1))
  have epm := gamIv_encl (hP.eval (Encl.point (pickA r3lo r3hi d3.lo d3.hi false).1)
      (Encl.point (pickA slo shi ds.lo ds.hi false).1))
    (hQ.eval (Encl.point (pickA r3lo r3hi d3.lo d3.hi false).1)
      (Encl.point (pickA slo shi ds.lo ds.hi false).1))
    (hR.eval (Encl.point (pickA r3lo r3hi d3.lo d3.hi false).1)
      (Encl.point (pickA slo shi ds.lo ds.hi false).1))
  obtain ⟨fa, fb, fhiM, vhiM⟩ := minChk_spec hiM
  obtain ⟨fc, fd, floM, vloM⟩ := maxChk_spec loM
  refine ⟨floM, fhiM, (eR (val r3lo) ⟨le_rfl, vr3⟩ (val slo) ⟨le_rfl, vs⟩).fin_lo hRok,
    fun r hr s hs => ⟨?_, ?_, (eR r hr s hs).lo_le hRok⟩⟩
  · -- lower bound
    rw [vloM]
    have h1 := hbox.2 pm3 pms r hr s hs
    have h2 := epm.lo_le hgm
    have fe3 := (pickA_spec false hb3 vr3).2.1
    have fes := (pickA_spec false hbs vs).2.1
    have s1 := subDn_le _ _ (epm.fin_lo hgm) fe3 fm1
    have s2 := subDn_le _ _ fm1 fes fm2
    refine max_le ?_ ((eg r hr s hs).lo_le hgok)
    unfold AffBox.G AffBox.rho AffBox.rr AffBox.RR at h1 ⊢
    linarith
  · -- upper bound
    rw [vhiM]
    have h1 := hbox.1 pM3 pMs r hr s hs
    have h2 := epM.le_hi hgM
    have fe3 := (pickA_spec true ha3 vr3).2.1
    have fes := (pickA_spec true has vs).2.1
    have s1 := le_addUp _ _ (epM.fin_hi hgM) fe3 fM1
    have s2 := le_addUp _ _ fM1 fes fM2
    refine le_min ?_ ((eg r hr s hs).le_hi hgok)
    unfold AffBox.G AffBox.rho AffBox.rr AffBox.RR at h1 ⊢
    linarith

/-! ## Half-widths -/

/-- The semantics of a sure half-width at the arc test value `γ`. -/
def SureHw : Hw α → ℝ → Prop
  | .empty, _ => True
  | .full, γ => ∀ δ : ℝ, γ ≤ Real.cos δ
  | .w a, γ => ∀ δ : ℝ, |δ| ≤ val a → γ ≤ Real.cos δ

/-- The semantics of a possible half-width at the arc test value `γ`. -/
def PossHw : Hw α → ℝ → Prop
  | .empty, γ => ∀ δ : ℝ, ¬ γ ≤ Real.cos δ
  | .full, _ => True
  | .w a, γ => ∀ δ : ℝ, |δ| ≤ Real.pi → γ ≤ Real.cos δ → |δ| ≤ val a

theorem abs_le_arccos_of_le_cos {g δ : ℝ} (hδ : |δ| ≤ Real.pi) (h : g ≤ Real.cos δ) :
    |δ| ≤ Real.arccos g := by
  rcases lt_or_ge g (-1) with h1 | h1
  · rw [Real.arccos_eq_pi.2 h1.le]; exact hδ
  · refine abs_le_of_le_cos hδ (Real.arccos_nonneg g) ?_ h
    rcases le_or_gt g 1 with h2 | h2
    · rw [Real.cos_arccos h1 h2]
    · rw [Real.arccos_eq_zero.2 h2.le, Real.cos_zero]; exact h2.le

/-- **Soundness of `haMinus`.** -/
theorem haMinus_sound {gmax Rmin : α} {γ R : ℝ} (hfin : isFin gmax = true) (hg : γ ≤ val gmax)
    (hR : val Rmin ≤ R) : SureHw (haMinus gmax Rmin) γ ∧ (haMinus gmax Rmin ≠ .empty → 0 ≤ R) := by
  unfold haMinus
  rw [AF.acosLoF_fun]
  by_cases h0 : isNonneg Rmin = true
  · have hR0 : 0 ≤ R := (isNonneg_sound h0).2.trans hR
    simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2 h3
    · refine ⟨fun δ => ?_, fun _ => hR0⟩
      obtain ⟨-, f2, v⟩ := Elem.leC_spec h1
      have := ofDyadicDn_le (α := α) (-1) 0 f2
      norm_num at this
      linarith [Real.neg_one_le_cos δ]
    · refine ⟨fun δ hδ => ?_, fun _ => hR0⟩
      obtain ⟨g1, g2⟩ := Elem.acosArgOk_spec h2
      have hlo := Elem.acosLo_sound (x := (gmax, true)) (X := val gmax) fun _ => ⟨hfin, le_rfl⟩
      simp only [Bool.and_eq_true] at h3
      obtain ⟨-, va⟩ := hlo h3.1
      refine le_cos_of_abs_le (hδ.trans va) (Real.arccos_le_pi _) ?_
      rw [Real.cos_arccos g1.le g2]; exact hg
    · exact ⟨trivial, fun h => absurd rfl h⟩
    · exact ⟨trivial, fun h => absurd rfl h⟩
  · simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.not_false, ↓reduceIte]
    exact ⟨trivial, fun h => absurd rfl h⟩

/-- **Soundness of `haPlus`.** -/
theorem haPlus_sound {gmin : α} {γ : ℝ} (hfin : isFin gmin = true) (hg : val gmin ≤ γ) :
    PossHw (haPlus gmin) γ := by
  unfold haPlus
  rw [AF.acosHiF_fun]
  by_cases h1 : (isPos (subDn gmin (ofDyadicUp 1 0)) && isFin (subDn gmin (ofDyadicUp 1 0)) &&
      isFin (ofDyadicUp (α := α) 1 0) && isFin gmin) = true
  · rw [if_pos h1]
    intro δ hδ
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨⟨hp, fs⟩, f1⟩, -⟩ := h1
    have s := subDn_le gmin _ hfin f1 fs
    have v1 := le_ofDyadicUp (α := α) 1 0 f1
    have := (isPos_sound hp).2
    norm_num at v1
    linarith [Real.cos_le_one δ]
  rw [if_neg h1]
  by_cases h2 : Elem.leC gmin (ofDyadicDn (-1) 0) = true
  · rw [if_pos h2]; trivial
  rw [if_neg h2]
  dsimp only
  by_cases h3 : (Elem.acosHi (gmin, isFin gmin)).2 = true
  · rw [if_pos h3]
    intro δ hδ hc
    have hhi := Elem.acosHi_sound (x := (gmin, isFin gmin)) (X := val gmin)
      fun _ => ⟨hfin, le_rfl⟩
    obtain ⟨-, va⟩ := hhi h3
    exact (abs_le_arccos_of_le_cos hδ (hg.trans hc)).trans va
  · rw [if_neg h3]; trivial

end Gap2

end

end TSPConstantL2
